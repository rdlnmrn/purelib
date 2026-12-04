module

public import Purelib.Geometry.Space.Box.Partition
public import Purelib.Polynomial.Multivariate.Rational.CoordinateDerivative
public import Purelib.Polynomial.Multivariate.Rational.Bounds
public import Purelib.Data.Vector.Basic
public import Purelib.Data.Fin.Check
public import Purelib.Data.Vector.Dependent
import Purelib.Data.Rat.Interval.Bounds
import Purelib.Data.Rat.Sign.Products
import Purelib.Data.Rat.Geometric.Depth
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric
/-!
# Centered regularity tests under midpoint subdivision

The original equation and its three partials retain their coefficient
variation bounds over the parent box. A positive pointwise margin
determines a finite schedule that validates a strict sign in every leaf.
-/

namespace Purelib.Geometry.Surfaces.Implicit

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.List
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Bounds (Horner)
open Purelib.Geometry.Space (Box)

/-- The maximum of a finite family of rational bounds and zero. -/
private def maximum : (size : Nat) → (Fin size → Rational) → Rational
  | 0, _ => 0
  | size + 1, entries => max (entries 0) (maximum size (fun index => entries index.succ))

/-- Every original entry is bounded by the maximum. -/
private theorem le_maximum {size : Nat} (entries : Fin size → Rational) (index : Fin size) :
    entries index ≤ maximum size entries := by
  induction size with
  | zero => exact Fin.elim0 index
  | succ size ih =>
    refine Fin.cases ?_ (fun previous => ?_) index
    · change entries 0 ≤ max (entries 0) (maximum size _)
      exact Basic.le_max_left _ _
    · change entries previous.succ ≤ max (entries 0) (maximum size _)
      exact (ih (fun next => entries next.succ) previous).trans (Basic.le_max_right _ _)

/-- A common nonnegative ceiling bounds the maximum. -/
private theorem maximum_le (size : Nat) (entries : Fin size → Rational) (ceiling : Rational)
    (nonnegative : 0 ≤ ceiling) (bounds : ∀ index, entries index ≤ ceiling) :
    maximum size entries ≤ ceiling := by
  induction size with
  | zero => exact nonnegative
  | succ size ih =>
    exact Basic.max_le (bounds 0) (ih (fun index => entries index.succ) (fun index => bounds index.succ))

/-- The maximum is nonnegative because its finite fold includes zero. -/
private theorem maximum_nonneg (size : Nat) (entries : Fin size → Rational) : 0 ≤ maximum size entries := by
  induction size with
  | zero => exact Basic.le_refl _
  | succ size ih =>
    exact (ih (fun index => entries index.succ)).trans (Basic.le_max_right _ _)

/-- Coordinate zero reads the equation and successor coordinates read the original partials. -/
@[expose] public def centeredSource (equation : Sparse Rational 3) (index : Fin 4) : Sparse Rational 3 :=
  Fin.cases equation (fun direction => equation.coordinateDerivative direction) index

/-- The largest squared coordinate width in the original box. -/
public def boxWidthSq (box : Box) : Rational :=
  maximum 3 (fun direction => (box.axis direction).width ^ 2)

/-- Every original squared axis width is at most the common squared box width. -/
private theorem width_le (box : Box) (direction : Fin 3) : (box.axis direction).width ^ 2 ≤ boxWidthSq box :=
  le_maximum _ direction

/-- Each original leaf shrinks its maximum squared width by the same dyadic rate. -/
private theorem leaf_width_sq_le (depth : Nat) (parent child : Box)
    (member : child ∈ (Box.Partition.bisect (Box.Partition.roundSchedule depth) parent).leaves) :
    boxWidthSq child ≤ (2 / 3 : Rational) ^ depth * boxWidthSq parent := by
  let rate := (1 / 2 : Rational) ^ depth
  let enlarged := (2 / 3 : Rational) ^ depth
  have rateNonneg : 0 ≤ rate := Arithmetic.pow_nonneg_direct (by decide +kernel) depth
  have enlargedNonneg : 0 ≤ enlarged := Arithmetic.pow_nonneg_direct (by decide +kernel) depth
  have rateLe : rate ≤ enlarged := Arithmetic.pow_le_pow_direct
    (by decide +kernel : (0 : Rational) ≤ 1 / 2) (by decide +kernel : (1 / 2 : Rational) ≤ 2 / 3) depth
  have rateLeOne : rate ≤ 1 := by
    have bounded := Arithmetic.pow_le_pow_direct
      (by decide +kernel : (0 : Rational) ≤ 1 / 2) (by decide +kernel : (1 / 2 : Rational) ≤ 1) depth
    rewrite [one_pow] at bounded
    exact bounded
  have rateSqLe : rate ^ 2 ≤ enlarged := by
    rewrite [pow_two]
    have scaled := Arithmetic.mul_le_mul_direct rateLe rateLeOne rateNonneg enlargedNonneg
    rewrite [mul_one] at scaled
    exact scaled
  have widthNonneg : 0 ≤ boxWidthSq parent := maximum_nonneg _ _
  change maximum 3 _ ≤ enlarged * boxWidthSq parent
  apply maximum_le _ _ _ (Arithmetic.mul_nonneg_direct enlargedNonneg widthNonneg)
  intro coordinate
  rewrite [Box.Partition.round_leaf_width depth parent child coordinate member, Fraction.Field.mul_pow_direct]
  exact Arithmetic.mul_le_mul_direct rateSqLe (width_le parent coordinate)
    (Arithmetic.sq_nonneg_direct _) enlargedNonneg

set_option genInjectivity false in
/-- Cached coefficient variation data for the original equation and its original partials. -/
public structure CenteredModel (equation : Sparse Rational 3) (box : Box) where
  /-- The four input polynomials in their original equation and coordinate order. -/
  sources : VectorData (Sparse Rational 3) 4
  /-- Each polynomial is the original equation or its exact partial. -/
  sources_eq : ∀ index, sources.get index = centeredSource equation index
  /-- A squared radius enclosing every coordinate of the parent. -/
  radiusSq : Rational
  /-- The radius bound is valid over the original parent box. -/
  radius_covers : ∀ point, box.Contains point → ∀ direction, point direction ^ 2 ≤ radiusSq
  /-- The four retained Horner bounds at the original squared radius. -/
  variations : VectorData Horner 4
  /-- Each bound was computed from the same original retained polynomial. -/
  variations_eq : ∀ index, variations.get index = Sparse.Bounds.bounds (sources.get index) radiusSq
  /-- One slope ceiling for the four retained variations. -/
  slope : Rational
  /-- The common slope ceiling is nonnegative. -/
  slope_nonneg : 0 ≤ slope
  /-- Every original computed slope belongs to that same ceiling. -/
  slope_covers : ∀ index, (variations.get index).slope ≤ slope

namespace CenteredModel

/-- Compute the original four polynomials and their containing parent's variation ceilings once. -/
public def prepare (equation : Sparse Rational 3) (box : Box) : CenteredModel equation box :=
  let sources := VectorData.Basic.vectorOfFn (centeredSource equation)
  let radiusSq := maximum 3 (fun direction => (box.axis direction).squareBound)
  let radius_covers := fun point (inside : box.Contains point) direction =>
    (Interval.Bounds.sq_le_squareBound (inside direction)).trans (le_maximum _ direction)
  let bound := fun index => Sparse.Bounds.bounds (sources.get index) radiusSq
  let variations := VectorData.Basic.vectorOfFn bound
  let slope := fun index => (variations.get index).slope
  ⟨sources, VectorData.Basic.vectorOfFn_apply _, radiusSq, radius_covers,
    variations, VectorData.Basic.vectorOfFn_apply _, maximum 4 slope, maximum_nonneg _ _, le_maximum _⟩

/-- A positive squared sample margin throughout the original parent box. -/
@[expose] public def Margin {equation : Sparse Rational 3} {box : Box} (model : CenteredModel equation box)
    (marginSq : Rational) : Prop :=
  ∀ point, box.Contains point → ∃ index, marginSq ≤ (model.sources.get index).eval point ^ 2

/-- Choose enough rounds for the original slope ceiling and positive squared sample margin. -/
public def sufficientDepth {equation : Sparse Rational 3} {box : Box} (model : CenteredModel equation box)
    (marginSq : Rational) : Nat :=
  Depth.geometricDepth (model.slope * boxWidthSq box) (marginSq / 2)

/-- The original leaf's lower corner belongs to that original leaf. -/
private theorem anchor_inside (leaf : Box) : leaf.Contains (fun direction => (leaf.axis direction).lower) :=
  fun direction => ⟨Basic.le_refl _, (leaf.axis direction).valid⟩

/-- A leaf member's polynomial values differ from its retained anchor by the same squared allowance. -/
private theorem variation_of_anchor {equation : Sparse Rational 3} {box : Box}
    (model : CenteredModel equation box) (leaf : Box) (refines : leaf.Refines box)
    (index : Fin 4) (point : Fin 3 → Rational) (inside : leaf.Contains point) :
    ((model.sources.get index).eval point -
      (model.sources.get index).eval (fun direction => (leaf.axis direction).lower)) ^ 2 ≤
      model.slope * boxWidthSq leaf := by
  let anchor := fun direction => (leaf.axis direction).lower
  have radiusNonneg : 0 ≤ model.radiusSq := (Arithmetic.sq_nonneg_direct (anchor 0)).trans
    (model.radius_covers anchor (refines.contains (anchor_inside leaf)) 0)
  have widthNonneg := maximum_nonneg 3 (fun direction => (leaf.axis direction).width ^ 2)
  have bound := Sparse.Bounds.difference_sq_le (model.sources.get index) model.radiusSq (boxWidthSq leaf)
    radiusNonneg widthNonneg point anchor (model.radius_covers point (refines.contains inside))
    (model.radius_covers anchor (refines.contains (anchor_inside leaf)))
    (fun direction => (Interval.parameter_sub_sq_le_width_sq (leaf.axis direction) (inside direction)
      (anchor_inside leaf direction)).trans (width_le leaf direction))
  rewrite [← model.variations_eq index] at bound
  exact bound.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct (model.slope_covers index) widthNonneg)

/-- The computed round depth pays the original allowance on every retained leaf. -/
public theorem allowance_le {equation : Sparse Rational 3} {box : Box} (model : CenteredModel equation box)
    {marginSq : Rational} (positive : 0 < marginSq) {leaf : Box}
    (member : leaf ∈ (Box.Partition.bisect (Box.Partition.roundSchedule (model.sufficientDepth marginSq)) box).leaves) :
    model.slope * boxWidthSq leaf ≤ marginSq / 2 := by
  let depth := model.sufficientDepth marginSq
  have small := leaf_width_sq_le depth box leaf member
  have initialNonneg : 0 ≤ model.slope * boxWidthSq box := Arithmetic.mul_nonneg_direct
    model.slope_nonneg (maximum_nonneg _ _)
  have halfPositive : 0 < marginSq / 2 := Field.div_pos_direct positive (by decide +kernel)
  calc
    _ ≤ model.slope * ((2 / 3 : Rational) ^ depth * boxWidthSq box) :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct small model.slope_nonneg
    _ = (2 / 3 : Rational) ^ depth * (model.slope * boxWidthSq box) := by ring1
    _ ≤ _ := Depth.geometricDepth_sufficient initialNonneg halfPositive

end CenteredModel

set_option genInjectivity false in
/-- The four actual leaf-anchor values paired with the original variation allowance. -/
public structure CenteredInspection {equation : Sparse Rational 3} {box : Box}
    (model : CenteredModel equation box) (leaf : Box) where
  /-- The original lower-corner values in original equation and partial order. -/
  samples : VectorData Rational 4
  /-- Each finite reading comes from the actual polynomial at the same original lower corner. -/
  samples_eq : ∀ index,
    samples.get index = (model.sources.get index).eval (fun direction => (leaf.axis direction).lower)
  /-- The saved common squared variation allowance for this exact box. -/
  allowance : Rational
  /-- The allowance uses the retained slope and true largest squared interval width. -/
  allowance_eq : allowance = model.slope * boxWidthSq leaf

namespace CenteredInspection

variable {equation : Sparse Rational 3} {box leaf : Box} {model : CenteredModel equation box}

/-- Evaluate the actual original polynomials at the original lower corner and retain the allowance. -/
public def observe (model : CenteredModel equation box) (leaf : Box) : CenteredInspection model leaf :=
  let entries := fun index => (model.sources.get index).eval (fun direction => (leaf.axis direction).lower)
  ⟨VectorData.Basic.vectorOfFn entries, VectorData.Basic.vectorOfFn_apply entries,
    model.slope * boxWidthSq leaf, rfl⟩

set_option genInjectivity false in
/-- A centered sign check certifies one original source or keeps all unresolved obligations. -/
public inductive Outcome (observed : CenteredInspection model leaf) where
  /-- A retained original sample square strictly exceeds the displacement allowance. -/
  | certified (index : Fin 4) (small : observed.allowance < (observed.samples.get index) ^ 2)
  /-- The allowance covers every retained sample square simultaneously. -/
  | unresolved (unsuccessful : ∀ index, (observed.samples.get index) ^ 2 ≤ observed.allowance)

/-- Inspect all original sample squares and keep the first strict margin. -/
public def verify (observed : CenteredInspection model leaf) : Outcome observed :=
  match Purelib.Data.Fin.Check.check (fun index => (observed.samples.get index) ^ 2 ≤ observed.allowance) with
  | .valid unsuccessful => .unresolved unsuccessful
  | .invalid index strict => .certified index (Arithmetic.lt_of_not_ge_direct strict)

/-- A certified original source has the retained strict sign at every point of this leaf. -/
public theorem sign_at (observed : CenteredInspection model leaf) (refines : leaf.Refines box)
    (index : Fin 4) (small : observed.allowance < (observed.samples.get index) ^ 2)
    {point : Fin 3 → Rational} (inside : leaf.Contains point) :
    0 < (model.sources.get index).eval point * observed.samples.get index := by
  have bound := model.variation_of_anchor leaf refines index point inside
  rewrite [← observed.samples_eq index, ← observed.allowance_eq] at bound
  exact Sign.Products.mul_pos_of_sub_sq_lt_sq (bound.trans_lt small)

/-- A retained outcome found a strict sign for one of the original four sources. -/
@[expose] public def Outcome.Resolved {observed : CenteredInspection model leaf} : Outcome observed → Prop
  | .certified _ _ => True
  | .unresolved _ => False

/-- Decide directly whether the retained centered outcome found a strict sign. -/
public instance {observed : CenteredInspection model leaf} (outcome : Outcome observed) :
    Decidable outcome.Resolved := by
  cases outcome with
  | certified _ _ => exact isTrue True.intro
  | unresolved _ => exact isFalse id

/-- At an original zero a certified centered sample must belong to a nonzero original partial. -/
public theorem regular_zero (observed : CenteredInspection model leaf) (refines : leaf.Refines box)
    (index : Fin 4) (small : observed.allowance < (observed.samples.get index) ^ 2)
    {point : Fin 3 → Rational} (inside : leaf.Contains point) (zero : equation.eval point = 0) :
    ∃ direction : Fin 3, (equation.coordinateDerivative direction).eval point ≠ 0 := by
  revert small
  refine Fin.cases ?_ (fun direction => ?_) index
  · intro small
    have positive := observed.sign_at refines 0 small inside
    rewrite [model.sources_eq 0] at positive
    change 0 < equation.eval point * observed.samples.get 0 at positive
    rewrite [zero, zero_mul] at positive
    exact (lt_irrefl 0 positive).elim
  · intro small
    refine ⟨direction, ?_⟩
    intro vanished
    have positive := observed.sign_at refines direction.succ small inside
    rewrite [model.sources_eq direction.succ] at positive
    change 0 < (equation.coordinateDerivative direction).eval point * observed.samples.get direction.succ at positive
    rewrite [vanished, zero_mul] at positive
    exact lt_irrefl 0 positive

/-- Every leaf at the computed depth passes the actual centered sign check.

The margin is for the original equation or an original coordinate partial
at every parent point. The proof applies it at the saved leaf anchor.
-/
public theorem resolved_at_depth (observed : CenteredInspection model leaf) {marginSq : Rational}
    (positive : 0 < marginSq) (margin : model.Margin marginSq)
    (member : leaf ∈ (Box.Partition.bisect (Box.Partition.roundSchedule (model.sufficientDepth marginSq)) box).leaves) :
    (observed.verify).Resolved := by
  let partition := Box.Partition.bisect (Box.Partition.roundSchedule (model.sufficientDepth marginSq)) box
  have refines : leaf.Refines box := partition.leaf_refines member
  obtain ⟨index, witness⟩ := margin _ (refines.contains (CenteredModel.anchor_inside leaf))
  rewrite [← observed.samples_eq index] at witness
  have paid := model.allowance_le positive member
  rewrite [← observed.allowance_eq] at paid
  have halfLt : marginSq / 2 < marginSq := Field.half_lt_self positive
  have success := (paid.trans_lt halfLt).trans_le witness
  cases observed.verify with
  | certified _ _ => exact True.intro
  | unresolved unsuccessful => exact success.2 (unsuccessful index)

/-- The original centered observations and decisions at every indexed leaf of a partition. -/
public abbrev PartitionAttempt (model : CenteredModel equation box) (partition : box.Partition) :=
  DependentVector (fun index : Fin partition.leaves.length =>
    Σ observed : CenteredInspection model (partition.leaves.get index), Outcome observed)

/-- Evaluate and check the original ordered leaves once, retaining successful and unresolved cases. -/
public def inspectPartition (model : CenteredModel equation box) (partition : box.Partition) :
    PartitionAttempt model partition :=
  DependentVector.ofFn fun index =>
    let observed := observe model (partition.leaves.get index)
    ⟨observed, observed.verify⟩

/-- Read back the exact centered observation and decision originally computed for one leaf. -/
public theorem inspectPartition_get (model : CenteredModel equation box) (partition : box.Partition)
    (index : Fin partition.leaves.length) :
    (inspectPartition model partition).get index =
      (let observed := observe model (partition.leaves.get index); ⟨observed, observed.verify⟩) :=
  DependentVector.ofFn_get _ index

/-- Decide whether all the retained original leaf results resolved, keeping the first unresolved index. -/
public def verifyPartition {partition : box.Partition} (attempt : PartitionAttempt model partition) :
    Purelib.Data.Fin.Check (fun index => (attempt.get index).2.Resolved) :=
  Purelib.Data.Fin.Check.check fun index => (attempt.get index).2.Resolved

/-- Every retained result from the partition at the computed depth certifies a strict sign. -/
public theorem inspectPartition_resolved_at_depth (model : CenteredModel equation box) {marginSq : Rational}
    (positive : 0 < marginSq) (margin : model.Margin marginSq) :
    let partition := Box.Partition.bisect (Box.Partition.roundSchedule (model.sufficientDepth marginSq)) box
    ∀ index, ((inspectPartition model partition).get index).2.Resolved := by
  intro partition index
  rewrite [inspectPartition_get]
  exact (observe model (partition.leaves.get index)).resolved_at_depth positive margin (List.getElem_mem index.isLt)

/-- Every original zero is regular when every retained centered leaf check resolved. -/
public theorem partition_regular_zero {partition : box.Partition} (attempt : PartitionAttempt model partition)
    (resolved : ∀ index, (attempt.get index).2.Resolved)
    {point : Fin 3 → Rational} (inside : box.Contains point) (zero : equation.eval point = 0) :
    ∃ direction : Fin 3, (equation.coordinateDerivative direction).eval point ≠ 0 := by
  let retained := partition.locate point inside
  have refines := partition.leaf_refines (List.getElem_mem retained.val.isLt)
  have ready := resolved retained.val
  cases decision : (attempt.get retained.val).2 with
  | certified direction small =>
    exact (attempt.get retained.val).1.regular_zero refines direction small retained.property zero
  | unresolved _ =>
    rewrite [decision] at ready
    exact False.elim ready

end CenteredInspection

end Purelib.Geometry.Surfaces.Implicit
