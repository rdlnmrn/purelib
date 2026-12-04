module

public import Purelib.Geometry.Space.Box.Partition
public import Purelib.Geometry.Surfaces.Implicit.Local
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Fin.Check
import Purelib.Geometry.Surfaces.Implicit.ValueRange.Bisection
import Purelib.Data.Fin.Cases
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Regularity tests on all leaves of an implicit surface box -/

namespace Purelib.Geometry.Surfaces.Implicit

open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Fin (Check)
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)

namespace LocalInspection

variable {equation : Sparse Rational 3} {box : Box}

/-- The original leaf has a value exclusion or a certified regular coordinate. -/
@[expose] public def Resolved (leaf : LocalInspection equation box) : Prop :=
  match leaf with
  | .excluded _ _ => True
  | .regular _ _ _ _ _ => True
  | .unresolved _ _ _ _ => False

/-- Decide whether the retained inspection resolved this leaf. -/
public instance (leaf : LocalInspection equation box) : Decidable leaf.Resolved := by
  cases leaf
  · exact isTrue True.intro
  · exact isTrue True.intro
  · exact isFalse id

/-- At a rational zero in a resolved leaf, an original partial derivative is nonzero. -/
public theorem regular_zero (leaf : LocalInspection equation box) (resolved : leaf.Resolved)
    {point : Fin 3 → Rational} (inside : box.Contains point) (zero : equation.eval point = 0) :
    ∃ direction : Fin 3, (equation.coordinateDerivative direction).eval point ≠ 0 := by
  cases leaf with
  | excluded values sign => exact False.elim (values.eval_ne_zero sign inside zero)
  | regular _ _ derivatives direction sign => exact ⟨direction, derivatives.derivative_ne_zero direction sign inside⟩
  | unresolved _ _ _ _ => exact False.elim resolved

end LocalInspection

/-- The retained value and derivative tests of every original leaf of a spatial partition. -/
public abbrev VolumeInspection (equation : Sparse Rational 3) {box : Box} (partition : box.Partition) :=
  DependentVector (fun index : Fin partition.leaves.length =>
    LocalInspection equation (partition.leaves.get index))

namespace VolumeInspection

open Purelib.Data.Fin.Cases (three)
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Data.Rat.Fraction renaming abs → ratAbs
open Purelib.Data.Rat.Fraction.Order

variable {equation : Sparse Rational 3} {box : Box} {partition : box.Partition}

/-- Inspect each original leaf once in the partition's exact order. -/
public def inspect (equation : Sparse Rational 3) (partition : box.Partition) :
    VolumeInspection equation partition :=
  DependentVector.ofFn fun index => LocalInspection.inspect equation (partition.leaves.get index)

/-- Choose enough complete rational rounds to pay the enclosure widths of the equation and its three partials. -/
public def sufficientDepth (equation : Sparse Rational 3) (box : Box) (margin : Rational) : Nat :=
  let derivativeDepth := fun axis => ValueRange.sufficientDepth (equation.coordinateDerivative axis) box margin
  max (ValueRange.sufficientDepth equation box margin)
    (max (derivativeDepth 0) (max (derivativeDepth 1) (derivativeDepth 2)))

/-- The single computed depth pays the request for every original derivative. -/
private theorem derivativeDepth_le (equation : Sparse Rational 3) (box : Box) (margin : Rational) (axis : Fin 3) :
    ValueRange.sufficientDepth (equation.coordinateDerivative axis) box margin ≤
      sufficientDepth equation box margin := by
  rcases three axis with rfl | rfl | rfl
  · exact (Purelib.Data.Nat.Order.le_max_left _ _).trans (Purelib.Data.Nat.Order.le_max_right _ _)
  · exact (Purelib.Data.Nat.Order.le_max_left _ _).trans
      ((Purelib.Data.Nat.Order.le_max_right _ _).trans (Purelib.Data.Nat.Order.le_max_right _ _))
  · exact (Purelib.Data.Nat.Order.le_max_right _ _).trans
      ((Purelib.Data.Nat.Order.le_max_right _ _).trans (Purelib.Data.Nat.Order.le_max_right _ _))

/-- The width of an interval containing zero bounds every absolute value in that interval. -/
private theorem abs_le_width_of_zero {range : Bounds} {value : Rational}
    (zero : range.Contains 0) (inside : range.Contains value) : ratAbs value ≤ range.width := by
  apply Basic.max_le
  · exact inside.2.trans ((show range.upper = range.upper - 0 by ring1).trans_le
      (Arithmetic.sub_le_sub_left_direct zero.1 range.upper))
  · exact (Arithmetic.neg_le_neg_direct inside.1).trans ((show -range.lower = 0 - range.lower by ring1).trans_le
      (Arithmetic.sub_le_sub_right_direct zero.2 range.lower))

/-- A common margin resolves the local check when both enclosure widths are small enough. -/
private theorem inspect_leaf_resolved_of_enclosures (equation : Sparse Rational 3) (box leaf : Box)
    {margin : Rational} (refines : leaf.Refines box)
    (separated : ∀ point : Fin 3 → Rational, box.Contains point →
      margin ≤ ratAbs (equation.eval point) ∨
        ∃ axis : Fin 3, margin ≤ ratAbs ((equation.coordinateDerivative axis).eval point))
    (valueWidth : (equation.enclose leaf.axis).width < margin)
    (derivativeWidth : ∀ axis, ((equation.coordinateDerivative axis).enclose leaf.axis).width < margin) :
    (LocalInspection.inspect equation leaf).Resolved := by
  let corner := fun axis => (leaf.axis axis).lower
  have cornerInside : leaf.Contains corner := fun axis => ⟨le_rfl, (leaf.axis axis).valid⟩
  have originalInside : box.Contains corner := refines.contains cornerInside
  cases LocalInspection.inspect equation leaf with
  | excluded _ _ => exact True.intro
  | regular _ _ _ _ _ => exact True.intro
  | unresolved values possible derivatives unclear =>
    rcases separated corner originalInside with valueMargin | ⟨axis, derivativeMargin⟩
    · have paid := abs_le_width_of_zero possible (values.contains cornerInside)
      exact ((valueMargin.trans paid).trans_lt (values.range_eq ▸ valueWidth)).false
    · have paid := abs_le_width_of_zero (unclear axis) (derivatives.contains axis cornerInside)
      exact ((derivativeMargin.trans paid).trans_lt (derivatives.bounds_eq axis ▸ derivativeWidth axis)).false

/-- Resolve the original value-and-derivative tests on a partition with the certified coordinate widths.

The width contract concerns the actual submitted leaf, so the conclusion
also applies to checked non-midpoint subdivisions and moved endpoints.
-/
public theorem inspect_resolved_of_widths (equation : Sparse Rational 3) (box : Box) (partition : box.Partition)
    {margin : Rational} (positive : 0 < margin)
    (separated : ∀ point : Fin 3 → Rational, box.Contains point →
      margin ≤ ratAbs (equation.eval point) ∨
        ∃ axis : Fin 3, margin ≤ ratAbs ((equation.coordinateDerivative axis).eval point))
    {depth : Nat} (enough : sufficientDepth equation box margin ≤ depth)
    (widths : ∀ index : Fin partition.leaves.length, ∀ axis,
      ((partition.leaves.get index).axis axis).width ≤ (1 / 2 : Rational) ^ depth * (box.axis axis).width) :
    ∀ index : Fin partition.leaves.length, ((inspect equation partition).get index).Resolved := by
  intro index
  unfold inspect
  rw [DependentVector.ofFn_get]
  have refines := partition.leaf_refines (List.get_mem partition.leaves index)
  have cutoff : ValueRange.sufficientDepth equation box margin ≤ sufficientDepth equation box margin :=
    Purelib.Data.Nat.Order.le_max_left _ _
  exact inspect_leaf_resolved_of_enclosures equation box _ refines separated
    (ValueRange.enclose_width_lt_of_widths positive refines (cutoff.trans enough) (widths index))
    (fun axis => ValueRange.enclose_width_lt_of_widths positive refines
      ((derivativeDepth_le equation box margin axis).trans enough) (widths index))

/-- Inspect every original leaf successfully once the common value-and-derivative margin is paid.

The actual inspection runs the existing value and derivative tests on
all leaves of the retained ordinary bisection. The original margin
bounds either the equation or an original coordinate partial at every
rational point of the enclosing box.
-/
public theorem inspect_resolved_of_margin (equation : Sparse Rational 3) (box : Box) {margin : Rational}
    (positive : 0 < margin)
    (separated : ∀ point : Fin 3 → Rational, box.Contains point →
      margin ≤ ratAbs (equation.eval point) ∨
        ∃ axis : Fin 3, margin ≤ ratAbs ((equation.coordinateDerivative axis).eval point))
    {depth : Nat} (enough : sufficientDepth equation box margin ≤ depth) :
    let partition := Box.Partition.bisect (Box.Partition.roundSchedule depth) box
    ∀ index : Fin partition.leaves.length, ((inspect equation partition).get index).Resolved := by
  let partition := Box.Partition.bisect (Box.Partition.roundSchedule depth) box
  apply inspect_resolved_of_widths equation box partition positive separated enough
  intro index axis
  exact (Box.Partition.round_leaf_width depth box _ axis (List.get_mem partition.leaves index)).le

/-- Check all cached leaf decisions, retaining the first unresolved original index on failure. -/
public def verify (inspection : VolumeInspection equation partition) :
    Check (fun index => (inspection.get index).Resolved) :=
  Check.check fun index => (inspection.get index).Resolved

/-- Every rational zero of the equation in the original box is regular if every leaf is resolved.

Use the checked spatial partition to select a leaf containing the point.
An excluded leaf cannot contain the zero. The regular leaf supplies its
retained directional enclosure without re-evaluating the whole box.
-/
public theorem regular_zero (inspection : VolumeInspection equation partition)
    (resolved : ∀ index, (inspection.get index).Resolved) {point : Fin 3 → Rational}
    (inside : box.Contains point) (zero : equation.eval point = 0) :
    ∃ direction : Fin 3, (equation.coordinateDerivative direction).eval point ≠ 0 := by
  let retained := partition.locate point inside
  exact (inspection.get retained.val).regular_zero (resolved retained.val) retained.property zero

end VolumeInspection

end Purelib.Geometry.Surfaces.Implicit
