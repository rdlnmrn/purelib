module

public import Purelib.Geometry.Space.Box.Partition
public import Purelib.Geometry.Surfaces.Implicit.ValueRange
public import Purelib.Data.Vector.Dependent
import Purelib.Data.Fin.Check
import Purelib.Data.List.Membership
import Purelib.Data.List.FilterMap
import Purelib.Data.List.Flatten
import Purelib.Data.List.OfFn.Basic
import Purelib.Geometry.Surfaces.Implicit.ValueRange.Bisection
import Purelib.Tactic.Ring

/-! # Boundary exclusion for a polynomial on its original box -/

namespace Purelib.Geometry.Surfaces.Implicit

open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Fin (Check)
open Purelib.Data.List
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)

/-- Certified partitions of both original faces of each spatial coordinate. -/
public abbrev BoundaryPartition (box : Box) :=
  DependentVector (fun direction : Fin 3 =>
    (box.face direction false).Partition × (box.face direction true).Partition)

namespace BoundaryPartition

/-- Generate face partitions by the same finite axis schedule on each original face. -/
public def bisect (box : Box) (schedule : List (Fin 3)) : BoundaryPartition box :=
  DependentVector.ofFn fun direction =>
    (Box.Partition.bisect schedule (box.face direction false),
      Box.Partition.bisect schedule (box.face direction true))

/-- Retrieve the retained partition of the specified original face. -/
@[expose] public def getFace {box : Box} (partition : BoundaryPartition box) (direction : Fin 3) :
    (upper : Bool) → (box.face direction upper).Partition
  | false => (partition.get direction).1
  | true => (partition.get direction).2

/-- Read the exact bisection of the requested original face. -/
private theorem getFace_bisect (box : Box) (schedule : List (Fin 3)) (direction : Fin 3) (upper : Bool) :
    (bisect box schedule).getFace direction upper = Box.Partition.bisect schedule (box.face direction upper) := by
  cases upper
  · unfold getFace bisect
    rw [DependentVector.ofFn_get]
  · unfold getFace bisect
    rw [DependentVector.ofFn_get]

/-- Each original face is a coordinatewise refinement of its enclosing box. -/
private theorem face_refines (box : Box) (direction : Fin 3) (upper : Bool) :
    (box.face direction upper).Refines box := by
  let face := box.face direction upper
  let first := fun axis => (face.axis axis).lower
  let last := fun axis => (face.axis axis).upper
  have firstInside : face.Contains first := fun axis => ⟨le_rfl, (face.axis axis).valid⟩
  have lastInside : face.Contains last := fun axis => ⟨(face.axis axis).valid, le_rfl⟩
  have firstOriginal := ((box.face_contains_iff direction upper first).mp firstInside).1
  have lastOriginal := ((box.face_contains_iff direction upper last).mp lastInside).1
  exact fun axis => ⟨(firstOriginal axis).1, (lastOriginal axis).2⟩

/-- Choose enough complete bisection rounds for a positive boundary value margin.

The original polynomial's value range is narrower than the margin on
every retained boundary leaf.
-/
public def sufficientDepth (equation : Sparse Rational 3) (box : Box) (margin : Rational) : Nat :=
  ValueRange.sufficientDepth equation box margin

/-- The original signed enclosure of every face leaf is narrower than the supplied positive margin. -/
private theorem enclose_width_lt {equation : Sparse Rational 3} {box : Box} {margin : Rational}
    (positive : 0 < margin) (direction : Fin 3) (upper : Bool) {rounds : Nat}
    (enough : sufficientDepth equation box margin ≤ rounds) {leaf : Box}
    (member : leaf ∈ ((bisect box (Box.Partition.roundSchedule rounds)).getFace direction upper).leaves) :
    (equation.enclose leaf.axis).width < margin := by
  rw [getFace_bisect] at member
  exact ValueRange.enclose_width_lt_of_round positive (face_refines box direction upper) enough member

end BoundaryPartition

set_option genInjectivity false in
/-- The actual polynomial range and its strict-sign decision on one boundary leaf. -/
public structure BoundaryLeaf (equation : Sparse Rational 3) (box : Box) where
  /-- The cached range of the original polynomial on the specified leaf. -/
  values : ValueRange equation box
  /-- The sign decision on that same cached range. -/
  sign : StrictSign.Check values.range

namespace BoundaryLeaf

/-- Inspect the original leaf without recomputing its polynomial range. -/
public def inspect (equation : Sparse Rational 3) (box : Box) : BoundaryLeaf equation box :=
  let values := ValueRange.ofEquation equation box
  ⟨values, StrictSign.check values.range⟩

/-- The retained sign decision excludes zero on this leaf. -/
@[expose] public def Excluded {equation : Sparse Rational 3} {box : Box}
    (leaf : BoundaryLeaf equation box) : Prop :=
  match leaf.sign with
  | .signed _ => True
  | .possible _ => False

/-- Decide exclusion from the retained sign result. -/
public instance {equation : Sparse Rational 3} {box : Box} (leaf : BoundaryLeaf equation box) :
    Decidable leaf.Excluded := by
  cases leaf with
  | mk values sign =>
    cases sign
    · exact isTrue True.intro
    · exact isFalse id

/-- A certified boundary leaf contains no rational zero of the original polynomial. -/
public theorem eval_ne_zero {equation : Sparse Rational 3} {box : Box}
    (leaf : BoundaryLeaf equation box) (excluded : leaf.Excluded)
    {point : Fin 3 → Rational} (inside : box.Contains point) : equation.eval point ≠ 0 := by
  cases leaf with
  | mk values sign =>
    cases sign with
    | signed evidence => exact values.eval_ne_zero evidence inside
    | possible _ => exact False.elim excluded

/-- A retained range narrower than its original sample's distance from zero has strict sign. -/
private theorem inspect_excluded_of_width {equation : Sparse Rational 3} {box : Box} {point : Fin 3 → Rational}
    (inside : box.Contains point) (width : (equation.enclose box.axis).width < Fraction.abs (equation.eval point)) :
    (inspect equation box).Excluded := by
  let values := ValueRange.ofEquation equation box
  change (BoundaryLeaf.mk values (StrictSign.check values.range)).Excluded
  cases StrictSign.check values.range with
  | signed _ => exact True.intro
  | possible zero =>
    have close := values.range.abs_sub_le_width (values.contains inside) zero
    have value : equation.eval point - 0 = equation.eval point := by ring1
    have original := (congrArg Fraction.abs value).symm.trans_le close
    exact width.2 (original.trans_eq (congrArg Interval.Bounds.width values.range_eq))

end BoundaryLeaf

/-- A materialized bank of signed range checks for the original ordered leaves of one face. -/
public abbrev FaceInspection (equation : Sparse Rational 3) {face : Box} (partition : face.Partition) :=
  DependentVector (fun index : Fin partition.leaves.length =>
    BoundaryLeaf equation (partition.leaves.get index))

/-- All leaf checks over the retained partitions of the six original faces. -/
public abbrev BoundaryInspection (equation : Sparse Rational 3) {box : Box}
    (partition : BoundaryPartition box) :=
  DependentVector (fun direction : Fin 3 =>
    FaceInspection equation (partition.getFace direction false) ×
      FaceInspection equation (partition.getFace direction true))

namespace BoundaryInspection

variable {equation : Sparse Rational 3} {box : Box} {partition : BoundaryPartition box}

/-- Check every original face leaf and retain its range and decision. -/
public def inspect (equation : Sparse Rational 3) (partition : BoundaryPartition box) :
    BoundaryInspection equation partition :=
  let inspectFace := fun (direction : Fin 3) (upper : Bool) =>
    (DependentVector.ofFn fun index =>
      BoundaryLeaf.inspect equation ((partition.getFace direction upper).leaves.get index) :
        FaceInspection equation (partition.getFace direction upper))
  DependentVector.ofFn fun direction => (inspectFace direction false, inspectFace direction true)

/-- Retrieve checks on the requested original face and leaf order. -/
@[expose] public def getFace (inspection : BoundaryInspection equation partition) (direction : Fin 3) :
    (upper : Bool) → FaceInspection equation (partition.getFace direction upper)
  | false => (inspection.get direction).1
  | true => (inspection.get direction).2

/-- Every original boundary leaf has a strict sign. -/
@[expose] public def Ready (inspection : BoundaryInspection equation partition) : Prop :=
  ∀ (direction : Fin 3) (upper : Bool) (index : Fin (partition.getFace direction upper).leaves.length),
    ((inspection.getFace direction upper).get index).Excluded

/-- Read the original inspection at a specified face and leaf. -/
private theorem inspect_get (equation : Sparse Rational 3) (partition : BoundaryPartition box)
    (direction : Fin 3) (upper : Bool) (index : Fin (partition.getFace direction upper).leaves.length) :
    ((inspect equation partition).getFace direction upper).get index =
      BoundaryLeaf.inspect equation ((partition.getFace direction upper).leaves.get index) := by
  cases upper
  · unfold getFace inspect
    rw [DependentVector.ofFn_get, DependentVector.ofFn_get]
  · unfold getFace inspect
    rw [DependentVector.ofFn_get, DependentVector.ofFn_get]

/-- Every actual original face check passes at any sufficient depth for a positive boundary margin.

The hypothesis bounds the magnitude of the original equation pointwise on
the six faces. It need not provide a subdivision, signs, or per-leaf ranges.
-/
public theorem inspect_ready_of_margin (equation : Sparse Rational 3) (box : Box) {margin : Rational}
    (positive : 0 < margin)
    (boundaryMargin : ∀ (direction : Fin 3) (upper : Bool) (point : Fin 3 → Rational),
      (box.face direction upper).Contains point → margin ≤ Fraction.abs (equation.eval point))
    {rounds : Nat} (enough : BoundaryPartition.sufficientDepth equation box margin ≤ rounds) :
    let partition := BoundaryPartition.bisect box (Box.Partition.roundSchedule rounds)
    (inspect equation partition).Ready := by
  intro partition direction upper index
  rw [inspect_get]
  let leaf := (partition.getFace direction upper).leaves.get index
  let anchor := fun axis => (leaf.axis axis).lower
  have member : leaf ∈ (partition.getFace direction upper).leaves := List.getElem_mem index.isLt
  have inside : leaf.Contains anchor := fun axis => ⟨le_rfl, (leaf.axis axis).valid⟩
  have onFace := ((partition.getFace direction upper).leaf_refines member).contains inside
  exact BoundaryLeaf.inspect_excluded_of_width inside
    ((BoundaryPartition.enclose_width_lt positive direction upper enough member).trans_le
      (boundaryMargin direction upper anchor onFace))

/-- The computed depth itself suffices for the same original pointwise boundary margin. -/
public theorem inspect_ready_atDepth (equation : Sparse Rational 3) (box : Box) {margin : Rational}
    (positive : 0 < margin)
    (boundaryMargin : ∀ (direction : Fin 3) (upper : Bool) (point : Fin 3 → Rational),
      (box.face direction upper).Contains point → margin ≤ Fraction.abs (equation.eval point)) :
    let partition := BoundaryPartition.bisect box
      (Box.Partition.roundSchedule (BoundaryPartition.sufficientDepth equation box margin))
    (inspect equation partition).Ready :=
  inspect_ready_of_margin equation box positive boundaryMargin (Nat.le_refl _)

/-- The signed leaf bank excludes zeros over each complete original face.

The retained subdivision covers the entire face. Its coverage proof selects
an original leaf, whose cached range gives the pointwise exclusion.
-/
public theorem eval_ne_zero (inspection : BoundaryInspection equation partition)
    (ready : inspection.Ready) (direction : Fin 3) (upper : Bool)
    {point : Fin 3 → Rational} (inside : (box.face direction upper).Contains point) :
    equation.eval point ≠ 0 := by
  obtain ⟨leaf, member, covered⟩ := (partition.getFace direction upper).cover inside
  obtain ⟨index, bounded, equal⟩ := Membership.getElem_of_mem member
  let retained : Fin (partition.getFace direction upper).leaves.length := ⟨index, bounded⟩
  have covered' : ((partition.getFace direction upper).leaves.get retained).Contains point := by
    change ((partition.getFace direction upper).leaves[index]'bounded).Contains point
    rw [equal]
    exact covered
  exact ((inspection.getFace direction upper).get retained).eval_ne_zero
    (ready direction upper retained) covered'

set_option genInjectivity false in
/-- The bounded result of testing the retained original face partitions. -/
public inductive Outcome (inspection : BoundaryInspection equation partition) where
  /-- All original boundary leaves exclude zero. -/
  | certified (ready : inspection.Ready)
  /-- An original leaf has an unresolved sign, with all checks still retained. -/
  | inconclusive (direction : Fin 3) (upper : Bool)
      (index : Fin (partition.getFace direction upper).leaves.length)
      (unresolved : ¬ ((inspection.getFace direction upper).get index).Excluded)

/-- Check the cached signs and report the first unresolved original face leaf. -/
public def verify (inspection : BoundaryInspection equation partition) : Outcome inspection :=
  let ready := fun (direction : Fin 3) (upper : Bool) =>
    ∀ index : Fin (partition.getFace direction upper).leaves.length,
      ((inspection.getFace direction upper).get index).Excluded
  match Check.check (fun direction => ready direction false ∧ ready direction true) with
  | .valid accepted =>
    .certified (fun direction upper =>
      match upper with
      | false => (accepted direction).1
      | true => (accepted direction).2)
  | .invalid direction unresolved =>
    match Check.check (fun index => ((inspection.getFace direction false).get index).Excluded) with
    | .invalid index unclear => .inconclusive direction false index unclear
    | .valid lower =>
      match Check.check (fun index => ((inspection.getFace direction true).get index).Excluded) with
      | .invalid index unclear => .inconclusive direction true index unclear
      | .valid upper => False.elim (unresolved ⟨lower, upper⟩)

set_option genInjectivity false in
/-- An original boundary leaf whose retained signed enclosure does not exclude zero. -/
public structure Unresolved (inspection : BoundaryInspection equation partition) where
  /-- The spatial axis normal to the original boundary face. -/
  direction : Fin 3
  /-- Whether the leaf lies on the upper or lower face along that axis. -/
  upper : Bool
  /-- The original leaf index within that face's retained partition. -/
  index : Fin (partition.getFace direction upper).leaves.length
  /-- Proof that the retained sign check at this leaf does not exclude zero. -/
  unclear : ¬ ((inspection.getFace direction upper).get index).Excluded

/-- Read the original cached range and strict-sign decision at an unresolved boundary leaf. -/
public abbrev Unresolved.inspection {inspection : BoundaryInspection equation partition} (row : inspection.Unresolved) :
    BoundaryLeaf equation ((partition.getFace row.direction row.upper).leaves.get row.index) :=
  (inspection.getFace row.direction row.upper).get row.index

/-- Keep an original leaf if its saved sign test is unresolved. -/
private def unresolvedAt (inspection : BoundaryInspection equation partition) (direction : Fin 3) (upper : Bool)
    (index : Fin (partition.getFace direction upper).leaves.length) : Option inspection.Unresolved :=
  if excluded : ((inspection.getFace direction upper).get index).Excluded then none
  else some ⟨direction, upper, index, excluded⟩

/-- List every unresolved boundary leaf in original direction, side, and leaf order.

This exhaustive diagnostic reads the already retained boundary bank.
It performs no new enclosures and retains the exact original failed
sign test, including when one corner belongs to several faces.
-/
public def unresolved (inspection : BoundaryInspection equation partition) : List inspection.Unresolved :=
  (List.ofFn (fun direction : Fin 3 => direction)).flatMap fun direction =>
    [false, true].flatMap fun upper =>
      (List.ofFn (fun index => index)).filterMap (inspection.unresolvedAt direction upper)

/-- Every original nonexcluding boundary row occurs in the complete diagnostic list. -/
public theorem unresolved_complete (inspection : BoundaryInspection equation partition) (row : inspection.Unresolved) :
    row ∈ inspection.unresolved := by
  rcases row with ⟨direction, upper, index, unclear⟩
  unfold unresolved
  apply Flatten.mem_flatMap.mpr
  refine ⟨direction, OfFn.Basic.mem_ofFn.mpr ⟨direction, rfl⟩, ?_⟩
  apply Flatten.mem_flatMap.mpr
  refine ⟨upper, ?_, ?_⟩
  · cases upper
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem false List.mem_cons_self
  · apply FilterMap.mem_filterMap.mpr
    exact ⟨index, OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩, by rw [unresolvedAt, dite_eq_right unclear]⟩

end BoundaryInspection

end Purelib.Geometry.Surfaces.Implicit
