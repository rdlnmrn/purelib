module
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Density

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.GridCommon
public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid.Tagged
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Uniform.Grid
public import Purelib.Integration.Box.Common.Tagged
public import Purelib.Integration.Box.Common.Cover
import Purelib.Integration.Box.Common.Grouping
import Purelib.Data.List.Cartesian
import Purelib.Data.List.Range.Nodup
import Purelib.Data.List.Range.Basic
import Purelib.Data.List.Rat.Linear
import Purelib.Data.List.Flatten
import Purelib.Data.List.Filter
import Purelib.Data.List.Map
import Purelib.Data.List.Fold
import Purelib.Data.List.Nodup
import Purelib.Algebra.NatCast
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# Common Cartesian children of a physical grid

A child of an independently chosen Cartesian partition and the original
physical grid retains its actual indexed grid square. Points in the child
therefore share the original square's density and circle-crossing estimates
with the original independently tagged physical reading.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.List
open Purelib.Data.List.Rat.Linear
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Integration.Box.Common
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Algebra.FiniteSum.Rational.Squares (coordinateSum)

/-- Use structural membership for the original natural-number owner keys. -/
local instance (priority := 2000) keyMembershipDecidable (key : Nat × Nat) (keys : List (Nat × Nat)) :
    Decidable (key ∈ keys) := Membership.decideEq key keys

/-- Forget only the bounds on an original square index, retaining both owner numbers. -/
@[expose] def indexKey {n : Nat} (index : Grid.Index n) : Nat × Nat :=
  (index.1.val, index.2.val)

/-- Original bounded square indices are determined by their two owner keys. -/
private theorem indexKey_injective {n : Nat} : Function.Injective (@indexKey n) := by
  intro first second equal
  exact Prod.ext (Fin.ext (congrArg Prod.fst equal)) (Fin.ext (congrArg Prod.snd equal))

/-- Reordering a finite list preserves the sum of its actual rational readings. -/
private theorem sum_permutation {α : Type} (value : α → Rational) {first last : List α}
    (order : List.Perm first last) : (first.map value).sum = (last.map value).sum := by
  induction order with
  | nil => rfl
  | cons head tail ih => exact congrArg (fun x => value head + x) ih
  | swap first second tail =>
      change value second + (value first + (tail.map value).sum) =
        value first + (value second + (tail.map value).sum)
      ring1
  | trans first second ihFirst ihSecond => exact ihFirst.trans ihSecond

/-- A test accepting every displayed entry retains the same ordered list. -/
private theorem filter_all {α : Type} (predicate : α → Bool) : ∀ values : List α,
    (∀ value ∈ values, predicate value = true) → values.filter predicate = values
  | [], _ => rfl
  | head :: tail, accepted => by
      rw [Filter.filter_cons_of_pos (accepted head (List.Mem.head tail))]
      exact congrArg (List.cons head) (filter_all predicate tail
        (fun value member => accepted value (List.Mem.tail head member)))

/-- The actual signed sector-density reading at an independently supplied unrotated point. -/
@[expose] def signedReading (quarter : Quadrant) (point : Canonical) : Rational :=
  let rotated := Quadrant.rotate quarter (⟨point.re, point.im⟩ : Point Rational)
  if decide (Contains quarter rotated) then -density.eval (Point.environment rotated) else 0

/-- The physical tag's signed reading is its retained grid contribution. -/
theorem signedReading_gridTag {quarter : Quadrant} {depth : Nat} (tagged : Tagged quarter depth)
    (index : Grid.Index (2 ^ depth)) :
    signedReading quarter ⟨(tagged.tag index).x, (tagged.tag index).y⟩ = tagged.contribution index := (rfl)

/-- The original square's mesh payment, or its retained circle-crossing payment. -/
@[expose] def boundaryPayment {n : Nat} (grid : Grid.BoundaryGrid n) (index : Grid.Index n) : Rational :=
  letI : Decidable (index ∈ grid.circleCells) := Membership.decideEq index grid.circleCells
  if index ∈ grid.circleCells then 4 else 2000 * (1 / (n : Rational))

/-- A bounded signed density retains the same global range after Boolean masking. -/
private theorem masked_range (value : Rational) (range : -4 ≤ value ∧ value ≤ 0) (selected : Bool) :
    -4 ≤ (if selected then value else 0) ∧ (if selected then value else 0) ≤ 0 := by
  cases selected with
  | false =>
      change (-4 : Rational) ≤ 0 ∧ (0 : Rational) ≤ 0
      exact ⟨by decide, le_rfl⟩
  | true => exact range

/-- Same-mask oscillation and witnessed mismatches pay the actual masked difference. -/
private theorem masked_density_paid (first last payment : Rational) (paymentNonneg : 0 ≤ payment)
    (firstRange : -4 ≤ first ∧ first ≤ 0) (lastRange : -4 ≤ last ∧ last ≤ 0)
    (oscillation : -payment ≤ first - last ∧ first - last ≤ payment)
    (firstSelected lastSelected : Bool) (crossed : Prop) [Decidable crossed]
    (forward : firstSelected = true → lastSelected = false → crossed)
    (reverse : firstSelected = false → lastSelected = true → crossed) :
    -(if crossed then 4 else payment) ≤
        (if firstSelected then first else 0) - (if lastSelected then last else 0) ∧
      (if firstSelected then first else 0) - (if lastSelected then last else 0) ≤
        (if crossed then 4 else payment) := by
  by_cases crossing : crossed
  · rw [ite_eq_left crossing]
    have firstBound := masked_range first firstRange firstSelected
    have lastBound := masked_range last lastRange lastSelected
    have lower := Arithmetic.sub_le_sub_direct firstBound.1 lastBound.2
    have upper := Arithmetic.sub_le_sub_direct firstBound.2 lastBound.1
    constructor
    · have equal : (-4 : Rational) = -4 - 0 := by ring1
      exact equal.trans_le lower
    · have equal : (0 : Rational) - (-4) = 4 := by ring1
      exact upper.trans_eq equal
  · rw [ite_eq_right crossing]
    cases firstSelected with
    | false =>
        cases lastSelected with
        | false =>
            change -payment ≤ (0 : Rational) - 0 ∧ (0 : Rational) - 0 ≤ payment
            have zero : (0 : Rational) - 0 = 0 := by ring1
            rw [zero]
            have negative := Arithmetic.neg_le_neg_direct paymentNonneg
            have negZero : -(0 : Rational) = 0 := by ring1
            rw [negZero] at negative
            exact ⟨negative, paymentNonneg⟩
        | true => exact False.elim (crossing (reverse rfl rfl))
    | true =>
        cases lastSelected with
        | false => exact False.elim (crossing (forward rfl rfl))
        | true => exact oscillation

/-- Convert the retained density-square estimate into its linear mesh payment. -/
private theorem density_square_paid {n : Nat} (positive : 0 < n) (difference : Rational)
    (square : difference ^ 2 ≤ 1351680 * (2 * (1 / (n : Rational)) ^ 2)) :
    -(2000 * (1 / (n : Rational))) ≤ difference ∧ difference ≤ 2000 * (1 / (n : Rational)) := by
  have mesh : (0 : Rational) ≤ 1 / (n : Rational) :=
    (Field.div_pos_direct (by decide) (Fraction.Cast.Order.natCast_pos_direct positive)).le
  have coefficient : (0 : Rational) ≤ 2000 := by
    rw [show (2000 : Rational) = Fraction.Cast.fromInt 2000 from Fraction.Cast.natCast_eq_fromInt 2000]
    decide
  have constants : (1351680 : Rational) * 2 ≤ 2000 ^ 2 := by
    rw [show (1351680 : Rational) = Fraction.Cast.fromInt 1351680 from
      Fraction.Cast.natCast_eq_fromInt 1351680,
      show (2000 : Rational) = Fraction.Cast.fromInt 2000 from Fraction.Cast.natCast_eq_fromInt 2000]
    decide
  have squares := Arithmetic.mul_le_mul_of_nonneg_right_direct constants
    (Arithmetic.sq_nonneg_direct (1 / (n : Rational)))
  have lower : (1351680 : Rational) * (2 * (1 / (n : Rational)) ^ 2) =
      (1351680 * 2) * (1 / (n : Rational)) ^ 2 := by ring1
  have upper : (2000 : Rational) ^ 2 * (1 / (n : Rational)) ^ 2 =
      (2000 * (1 / (n : Rational))) ^ 2 := by ring1
  have paid := square.trans (lower.le.trans (squares.trans_eq upper))
  have radius := Arithmetic.mul_nonneg_direct coefficient mesh
  exact ⟨Arithmetic.neg_le_of_sq_le_sq_direct radius paid, Arithmetic.le_of_sq_le_sq_direct radius paid⟩

/-- Convert the original squared density estimate to a linear payment for any nonnegative mesh. -/
private theorem density_square_paid_radius (radius difference : Rational) (nonnegative : 0 ≤ radius)
    (square : difference ^ 2 ≤ 1351680 * (2 * radius ^ 2)) :
    -(2000 * radius) ≤ difference ∧ difference ≤ 2000 * radius := by
  have coefficient : (0 : Rational) ≤ 2000 := by
    rw [show (2000 : Rational) = Fraction.Cast.fromInt 2000 from Fraction.Cast.natCast_eq_fromInt 2000]
    decide
  have constants : (1351680 : Rational) * 2 ≤ 2000 ^ 2 := by
    rw [show (1351680 : Rational) = Fraction.Cast.fromInt 1351680 from
      Fraction.Cast.natCast_eq_fromInt 1351680,
      show (2000 : Rational) = Fraction.Cast.fromInt 2000 from Fraction.Cast.natCast_eq_fromInt 2000]
    decide
  have squares := Arithmetic.mul_le_mul_of_nonneg_right_direct constants (Arithmetic.sq_nonneg_direct radius)
  have lower : (1351680 : Rational) * (2 * radius ^ 2) = (1351680 * 2) * radius ^ 2 := by ring1
  have upper : (2000 : Rational) ^ 2 * radius ^ 2 = (2000 * radius) ^ 2 := by ring1
  have paid := square.trans (lower.le.trans (squares.trans_eq upper))
  have bound := Arithmetic.mul_nonneg_direct coefficient nonnegative
  exact ⟨Arithmetic.neg_le_of_sq_le_sq_direct bound paid, Arithmetic.le_of_sq_le_sq_direct bound paid⟩

/-- A positive grid size has a nonnegative linear mesh payment. -/
private theorem mesh_payment_nonneg {n : Nat} (positive : 0 < n) :
    (0 : Rational) ≤ 2000 * (1 / (n : Rational)) := by
  have coefficient : (0 : Rational) ≤ 2000 := by
    rw [show (2000 : Rational) = Fraction.Cast.fromInt 2000 from Fraction.Cast.natCast_eq_fromInt 2000]
    decide
  exact Arithmetic.mul_nonneg_direct coefficient
    (Field.div_pos_direct (by decide) (Fraction.Cast.Order.natCast_pos_direct positive)).le

/-- A dyadic grid parent's box has the area of its original indexed square. -/
private theorem grid_parent_content {n : Nat} (positive : 0 < n) (index : Grid.Index n) :
    Box.Content.boxContent
      (parentBox (Grid.productPartition n) index.1.val index.2.val
        (Grid.coordinateInterval index.1) (Grid.coordinateInterval index.2)
        (Grid.coordinatePartition_read positive index.1)
        (Grid.coordinatePartition_read positive index.2)) = Grid.area n := by
  change (Grid.upper index.1 - Grid.lower index.1) *
    (Grid.upper index.2 - Grid.lower index.2) = Grid.area n
  rw [Grid.width index.1, Grid.width index.2]
  rfl

/-- The actual common children of one left grid square conserve its original area. -/
theorem leftGridChildren_content {n : Nat} (positive : 0 < n) (right : ProductPartition)
    (index : Grid.Index n) :
    ((leftChildren (Grid.productPartition n) right index.1.val index.2.val).map
      (fun entry => Box.Content.boxContent entry.box)).sum = Grid.area n := by
  exact (leftChildren_parentContent (Grid.productPartition n) right index.1.val index.2.val
    (Grid.coordinateInterval index.1) (Grid.coordinateInterval index.2)
    (Grid.coordinatePartition_read positive index.1)
    (Grid.coordinatePartition_read positive index.2)).trans (grid_parent_content positive index)

/-- The actual common children of one right grid square conserve its original area. -/
theorem rightGridChildren_content {n : Nat} (positive : 0 < n) (left : ProductPartition)
    (index : Grid.Index n) :
    ((rightChildren left (Grid.productPartition n) index.1.val index.2.val).map
      (fun entry => Box.Content.boxContent entry.box)).sum = Grid.area n := by
  exact (rightChildren_parentContent left (Grid.productPartition n) index.1.val index.2.val
    (Grid.coordinateInterval index.1) (Grid.coordinateInterval index.2)
    (Grid.coordinatePartition_read positive index.1)
    (Grid.coordinatePartition_read positive index.2)).trans (grid_parent_content positive index)

/-- The grouped left-square children are exactly the common entries with selected original owners. -/
theorem mem_leftGridChildren {n m : Nat} (positive : 0 < n)
    (indices : List (Grid.Index n)) (entry : Entry (Grid.productPartition n) (Grid.productPartition m)) :
    entry ∈ indices.flatMap (fun index =>
        leftChildren (Grid.productPartition n) (Grid.productPartition m) index.1.val index.2.val) ↔
      entry ∈ entries (Grid.productPartition n) (Grid.productPartition m) ∧
        Grid.leftIndex positive entry ∈ indices := by
  constructor
  · intro member
    obtain ⟨index, selected, child⟩ := Flatten.mem_flatMap.mp member
    have owners := mem_leftChildren.mp child
    have equal : Grid.leftIndex positive entry = index :=
      Prod.ext (Fin.ext owners.2.1) (Fin.ext owners.2.2)
    exact ⟨owners.1, equal.symm ▸ selected⟩
  · rintro ⟨member, selected⟩
    refine Flatten.mem_flatMap.mpr ⟨Grid.leftIndex positive entry, selected, ?_⟩
    exact mem_leftChildren.mpr ⟨member, rfl, rfl⟩

/-- The grouped right-square children are exactly the common entries with selected original owners. -/
theorem mem_rightGridChildren {n m : Nat} (positive : 0 < n)
    (indices : List (Grid.Index n)) (entry : Entry (Grid.productPartition m) (Grid.productPartition n)) :
    entry ∈ indices.flatMap (fun index =>
        rightChildren (Grid.productPartition m) (Grid.productPartition n) index.1.val index.2.val) ↔
      entry ∈ entries (Grid.productPartition m) (Grid.productPartition n) ∧
        Grid.rightIndex positive entry ∈ indices := by
  constructor
  · intro member
    obtain ⟨index, selected, child⟩ := Flatten.mem_flatMap.mp member
    have owners := mem_rightChildren.mp child
    have equal : Grid.rightIndex positive entry = index :=
      Prod.ext (Fin.ext owners.2.1) (Fin.ext owners.2.2)
    exact ⟨owners.1, equal.symm ▸ selected⟩
  · rintro ⟨member, selected⟩
    refine Flatten.mem_flatMap.mpr ⟨Grid.rightIndex positive entry, selected, ?_⟩
    exact mem_rightChildren.mpr ⟨member, rfl, rfl⟩

/-- Grouping common children by a list of original left square occurrences pays their total area.

Each index supplies its actual ordered child group, including repeated indices
in the supplied list. -/
theorem leftGridChildren_content_sum {n : Nat} (positive : 0 < n) (right : ProductPartition)
    (indices : List (Grid.Index n)) :
    ((indices.flatMap fun index =>
      leftChildren (Grid.productPartition n) right index.1.val index.2.val).map
        (fun entry => Box.Content.boxContent entry.box)).sum = (indices.length : Rational) * Grid.area n := by
  induction indices with
  | nil => change (0 : Rational) = 0 * _; ring1
  | cons index tail ih =>
      rw [Flatten.flatMap_cons, Map.map_append,
        Fold.sum_append Fraction.Field.zero_add
          Fraction.Field.add_assoc, leftGridChildren_content positive right index, ih]
      rw [List.length_cons, Purelib.Algebra.NatCast.add, Nat.cast_one]
      ring1

/-- Grouping common children by a list of original right square occurrences pays their total area. -/
theorem rightGridChildren_content_sum {n : Nat} (positive : 0 < n) (left : ProductPartition)
    (indices : List (Grid.Index n)) :
    ((indices.flatMap fun index =>
      rightChildren left (Grid.productPartition n) index.1.val index.2.val).map
        (fun entry => Box.Content.boxContent entry.box)).sum = (indices.length : Rational) * Grid.area n := by
  induction indices with
  | nil => change (0 : Rational) = 0 * _; ring1
  | cons index tail ih =>
      rw [Flatten.flatMap_cons, Map.map_append,
        Fold.sum_append Fraction.Field.zero_add
          Fraction.Field.add_assoc, rightGridChildren_content positive left index, ih]
      rw [List.length_cons, Purelib.Algebra.NatCast.add, Nat.cast_one]
      ring1

/-- The original left-owner filtered occurrences have exactly the selected squares' total content.

The filter visits the original common-entry word. Distinct original indices
give an occurrence-preserving regrouping into their actual ordered child lists. -/
theorem leftGridEntries_content {n m : Nat} (positive : 0 < n)
    (indices : List (Grid.Index n)) (unique : indices.Nodup) :
    (((entries (Grid.productPartition n) (Grid.productPartition m)).filter (fun entry =>
      decide ((entry.horizontal.val.leftOwner.index, entry.vertical.val.leftOwner.index) ∈
        indices.map indexKey))).map
          (fun entry => Box.Content.boxContent entry.box)).sum =
      (indices.length : Rational) * Grid.area n := by
  have keysUnique : (indices.map indexKey).Nodup := Nodup.nodup_map_of_injective indexKey_injective unique
  have order := leftChildren_regroup (Grid.productPartition n) (Grid.productPartition m)
    (indices.map indexKey) keysUnique
  have flat := Flatten.flatMap_map
    (fun key => leftChildren (Grid.productPartition n) (Grid.productPartition m) key.1 key.2)
    (@indexKey n) indices
  have paid := sum_permutation (fun entry => Box.Content.boxContent entry.box) order
  have rearranged := paid.trans (congrArg
    (fun children => (children.map (fun entry => Box.Content.boxContent entry.box)).sum) flat)
  exact rearranged.trans (leftGridChildren_content_sum positive (Grid.productPartition m) indices)

/-- The original right-owner filtered occurrences have exactly the selected squares' total content. -/
theorem rightGridEntries_content {n m : Nat} (positive : 0 < n)
    (indices : List (Grid.Index n)) (unique : indices.Nodup) :
    (((entries (Grid.productPartition m) (Grid.productPartition n)).filter (fun entry =>
      decide ((entry.horizontal.val.rightOwner.index, entry.vertical.val.rightOwner.index) ∈
        indices.map indexKey))).map
          (fun entry => Box.Content.boxContent entry.box)).sum =
      (indices.length : Rational) * Grid.area n := by
  have keysUnique : (indices.map indexKey).Nodup := Nodup.nodup_map_of_injective indexKey_injective unique
  have order := rightChildren_regroup (Grid.productPartition m) (Grid.productPartition n)
    (indices.map indexKey) keysUnique
  have flat := Flatten.flatMap_map
    (fun key => rightChildren (Grid.productPartition m) (Grid.productPartition n) key.1 key.2)
    (@indexKey n) indices
  have paid := sum_permutation (fun entry => Box.Content.boxContent entry.box) order
  have rearranged := paid.trans (congrArg
    (fun children => (children.map (fun entry => Box.Content.boxContent entry.box)).sum) flat)
  exact rearranged.trans (rightGridChildren_content_sum positive (Grid.productPartition m) indices)

/-- The full common-entry word permutes to the original left squares' ordered child groups. -/
theorem leftGridEntries_permutation {n m : Nat} (positive : 0 < n) :
    List.Perm (entries (Grid.productPartition n) (Grid.productPartition m))
      ((Grid.squares n).flatMap fun index =>
        leftChildren (Grid.productPartition n) (Grid.productPartition m) index.1.val index.2.val) := by
  let keys := (Grid.squares n).map indexKey
  have unique : keys.Nodup := Nodup.nodup_map_of_injective indexKey_injective (Grid.squares_nodup n)
  have filtered : ((entries (Grid.productPartition n) (Grid.productPartition m)).filter (fun entry =>
      decide ((entry.horizontal.val.leftOwner.index, entry.vertical.val.leftOwner.index) ∈ keys))) =
      entries (Grid.productPartition n) (Grid.productPartition m) := by
    apply filter_all
    intro entry _
    apply decide_eq_true
    exact Map.mem_map.mpr ⟨Grid.leftIndex positive entry, Grid.squares_complete _, rfl⟩
  have grouped := leftChildren_regroup (Grid.productPartition n) (Grid.productPartition m) keys unique
  have flat := Flatten.flatMap_map
    (fun key => leftChildren (Grid.productPartition n) (Grid.productPartition m) key.1 key.2)
    (@indexKey n) (Grid.squares n)
  rw [filtered] at grouped
  exact (congrArg (List.Perm (entries (Grid.productPartition n) (Grid.productPartition m))) flat).mp grouped

/-- The full common-entry word permutes to the original right squares' ordered child groups. -/
theorem rightGridEntries_permutation {n m : Nat} (positive : 0 < n) :
    List.Perm (entries (Grid.productPartition m) (Grid.productPartition n))
      ((Grid.squares n).flatMap fun index =>
        rightChildren (Grid.productPartition m) (Grid.productPartition n) index.1.val index.2.val) := by
  let keys := (Grid.squares n).map indexKey
  have unique : keys.Nodup := Nodup.nodup_map_of_injective indexKey_injective (Grid.squares_nodup n)
  have filtered : ((entries (Grid.productPartition m) (Grid.productPartition n)).filter (fun entry =>
      decide ((entry.horizontal.val.rightOwner.index, entry.vertical.val.rightOwner.index) ∈ keys))) =
      entries (Grid.productPartition m) (Grid.productPartition n) := by
    apply filter_all
    intro entry _
    apply decide_eq_true
    exact Map.mem_map.mpr ⟨Grid.rightIndex positive entry, Grid.squares_complete _, rfl⟩
  have grouped := rightChildren_regroup (Grid.productPartition m) (Grid.productPartition n) keys unique
  have flat := Flatten.flatMap_map
    (fun key => rightChildren (Grid.productPartition m) (Grid.productPartition n) key.1 key.2)
    (@indexKey n) (Grid.squares n)
  rw [filtered] at grouped
  exact (congrArg (List.Perm (entries (Grid.productPartition m) (Grid.productPartition n))) flat).mp grouped

/-- Every common entry of an arbitrary left partition regroups by its original right grid square. -/
theorem rightGridEntries_cartesian_permutation {n : Nat} (positive : 0 < n) (left : ProductPartition) :
    List.Perm (entries left (Grid.productPartition n))
      ((Grid.squares n).flatMap fun index => rightChildren left (Grid.productPartition n)
        index.1.val index.2.val) := by
  let keys := (Grid.squares n).map indexKey
  have unique : keys.Nodup := Nodup.nodup_map_of_injective indexKey_injective (Grid.squares_nodup n)
  have filtered : ((entries left (Grid.productPartition n)).filter (fun entry =>
      decide ((entry.horizontal.val.rightOwner.index, entry.vertical.val.rightOwner.index) ∈ keys))) =
      entries left (Grid.productPartition n) := by
    apply filter_all
    intro entry _
    apply decide_eq_true
    let index : Grid.Index n := (Grid.ownerIndex positive entry.horizontal.val.rightOwner,
      Grid.ownerIndex positive entry.vertical.val.rightOwner)
    exact Map.mem_map.mpr ⟨index, Grid.squares_complete _, rfl⟩
  have grouped := rightChildren_regroup left (Grid.productPartition n) keys unique
  have flat := Flatten.flatMap_map
    (fun key => rightChildren left (Grid.productPartition n) key.1 key.2)
    (@indexKey n) (Grid.squares n)
  rw [filtered] at grouped
  exact (congrArg (List.Perm (entries left (Grid.productPartition n))) flat).mp grouped

/-- All common children grouped by the retained left circle cache pay its exact area. -/
theorem leftCircleChildren_content {n : Nat} (grid : Grid.BoundaryGrid n) (right : ProductPartition) :
    ((grid.circleCells.flatMap fun index =>
      leftChildren (Grid.productPartition n) right index.1.val index.2.val).map
        (fun entry => Box.Content.boxContent entry.box)).sum = grid.circleArea :=
  (leftGridChildren_content_sum grid.positive right grid.circleCells).trans grid.circleArea_eq.symm

/-- All common children grouped by the retained right circle cache pay its exact area. -/
theorem rightCircleChildren_content {n : Nat} (grid : Grid.BoundaryGrid n) (left : ProductPartition) :
    ((grid.circleCells.flatMap fun index =>
      rightChildren left (Grid.productPartition n) index.1.val index.2.val).map
        (fun entry => Box.Content.boxContent entry.box)).sum = grid.circleArea :=
  (rightGridChildren_content_sum grid.positive left grid.circleCells).trans grid.circleArea_eq.symm

/-- All common children grouped by the retained left axis cache pay its exact area. -/
theorem leftAxisChildren_content {n : Nat} (grid : Grid.BoundaryGrid n) (right : ProductPartition) :
    ((grid.axisCells.flatMap fun index =>
      leftChildren (Grid.productPartition n) right index.1.val index.2.val).map
        (fun entry => Box.Content.boxContent entry.box)).sum = grid.axisArea :=
  (leftGridChildren_content_sum grid.positive right grid.axisCells).trans grid.axisArea_eq.symm

/-- All common children grouped by the retained right axis cache pay its exact area. -/
theorem rightAxisChildren_content {n : Nat} (grid : Grid.BoundaryGrid n) (left : ProductPartition) :
    ((grid.axisCells.flatMap fun index =>
      rightChildren left (Grid.productPartition n) index.1.val index.2.val).map
        (fun entry => Box.Content.boxContent entry.box)).sum = grid.axisArea :=
  (rightGridChildren_content_sum grid.positive left grid.axisCells).trans grid.axisArea_eq.symm

/-- Select the original uniform-tree sample owned by a common child's left parent.

The sample retains its original box, tag, cached content and source value;
the indices are the actual interval owners of this common child. -/
@[expose] def parentSample {quarter : Quadrant} {depth parentDepth : Nat}
    (tagged : Tagged quarter depth) (source : Canonical → Rational)
    (entry : Entry (Grid.productPartition (2 ^ parentDepth)) tagged.reading.grid.productPartition) :
    Mesh.Sample source :=
  let index := Grid.leftIndex (Nat.pow_pos (by decide)) entry
  Mesh.gridSample Box.unit parentDepth index.1 index.2 source

/-- The selected original uniform-tree sample occurs in the original tree. -/
theorem parentSample_mem {quarter : Quadrant} {depth parentDepth : Nat}
    (tagged : Tagged quarter depth) (source : Canonical → Rational)
    (entry : Entry (Grid.productPartition (2 ^ parentDepth)) tagged.reading.grid.productPartition) :
    parentSample tagged source entry ∈ (Mesh.uniform Box.unit parentDepth).samples source := by
  exact Mesh.gridSample_mem Box.unit parentDepth _ _ source

/-- The original selected sample's box is the actual left parent of the common child. -/
theorem parentSample_box {quarter : Quadrant} {depth parentDepth : Nat}
    (tagged : Tagged quarter depth) (source : Canonical → Rational)
    (entry : Entry (Grid.productPartition (2 ^ parentDepth)) tagged.reading.grid.productPartition) :
    (parentSample tagged source entry).box = entry.leftParent := by
  let index := Grid.leftIndex (Nat.pow_pos (by decide)) entry
  have endpoints := Mesh.gridSample_unit_grid parentDepth index.1 index.2 source
  have parents := Grid.left_parents (Nat.pow_pos (by decide)) entry
  apply Box.ext
  · exact endpoints.1.trans (congrArg (·.start) parents.1).symm
  · exact endpoints.2.1.trans (congrArg (·.finish) parents.1).symm
  · exact endpoints.2.2.1.trans (congrArg (·.start) parents.2).symm
  · exact endpoints.2.2.2.trans (congrArg (·.finish) parents.2).symm

/-- The original sample tag belongs to the actual left parent, even if outside the child. -/
theorem parentSample_tag_inside {quarter : Quadrant} {depth parentDepth : Nat}
    (tagged : Tagged quarter depth) (source : Canonical → Rational)
    (entry : Entry (Grid.productPartition (2 ^ parentDepth)) tagged.reading.grid.productPartition) :
    entry.leftParent.Contains (parentSample tagged source entry).tag.point := by
  rw [← parentSample_box tagged source entry]
  exact (parentSample tagged source entry).tag.inside

/-- Each true child point belongs to the same original sample box as its selected tag. -/
theorem child_inside_parentSample {quarter : Quadrant} {depth parentDepth : Nat}
    (tagged : Tagged quarter depth) (source : Canonical → Rational)
    (entry : Entry (Grid.productPartition (2 ^ parentDepth)) tagged.reading.grid.productPartition)
    (point : Canonical) (inside : entry.box.Contains point) :
    (parentSample tagged source entry).box.Contains point := by
  rw [parentSample_box tagged source entry]
  exact entry.refines_left.contains inside

/-- A point of the original left parent lies in its indexed dyadic square. -/
theorem leftParent_inside_grid {quarter : Quadrant} {depth parentDepth : Nat}
    (tagged : Tagged quarter depth)
    (entry : Entry (Grid.productPartition (2 ^ parentDepth)) tagged.reading.grid.productPartition)
    (point : Canonical) (inside : entry.leftParent.Contains point) :
    Grid.Contains (Grid.leftIndex (Nat.pow_pos (by decide)) entry)
      (⟨point.re, point.im⟩ : Point Rational) := by
  have parents := Grid.left_parents (Nat.pow_pos (by decide)) entry
  change entry.horizontal.val.leftOwner.parent.start ≤ point.re ∧
    point.re ≤ entry.horizontal.val.leftOwner.parent.finish ∧
    entry.vertical.val.leftOwner.parent.start ≤ point.im ∧
    point.im ≤ entry.vertical.val.leftOwner.parent.finish at inside
  rw [parents.1, parents.2] at inside
  exact inside

/-- An arbitrary original Cartesian parent pays its tag-to-child density oscillation.

The two mesh bounds refer to the actual intervals owned by the common entry.
The independent tag remains in its original parent, while the second point
belongs to the actual common child. -/
theorem cartesianParent_child_density_paid {quarter : Quadrant} {depth : Nat}
    (tagged : Tagged quarter depth) {partition : ProductPartition} (tags : ParentTags partition)
    (entry : Entry partition tagged.reading.grid.productPartition) (point : Canonical)
    (inside : entry.box.Contains point) (radius : Rational) (nonnegative : 0 ≤ radius)
    (horizontalFine : ∀ x ∈ partition.horizontal.intervals, x.signedLength ≤ radius)
    (verticalFine : ∀ y ∈ partition.vertical.intervals, y.signedLength ≤ radius) :
    let difference := -density.eval (Point.environment (Quadrant.rotate quarter
        (⟨(tags.forEntry entry).re, (tags.forEntry entry).im⟩ : Point Rational))) -
      -density.eval (Point.environment (Quadrant.rotate quarter (⟨point.re, point.im⟩ : Point Rational)));
    -(2000 * radius) ≤ difference ∧ difference ≤ 2000 * radius := by
  let box := entry.leftParent
  let first := tags.forEntry entry
  have firstInside : box.Contains first := tags.forEntry_inside entry
  have lastInside : box.Contains point := entry.refines_left.contains inside
  have xValid := owner_valid entry.horizontal.val.leftOwner
  have yValid := owner_valid entry.vertical.val.leftOwner
  have firstXLower : (-1 : Rational) ≤ first.re := (show (-1 : Rational) ≤ 0 from by decide).trans
    (xValid.1.trans firstInside.1)
  have firstYLower : (-1 : Rational) ≤ first.im := (show (-1 : Rational) ≤ 0 from by decide).trans
    (yValid.1.trans firstInside.2.2.1)
  have lastXLower : (-1 : Rational) ≤ point.re := (show (-1 : Rational) ≤ 0 from by decide).trans
    (xValid.1.trans lastInside.1)
  have lastYLower : (-1 : Rational) ≤ point.im := (show (-1 : Rational) ≤ 0 from by decide).trans
    (yValid.1.trans lastInside.2.2.1)
  have variation := negative_density_difference_signed_square
    (⟨first.re, first.im⟩ : Point Rational) (⟨point.re, point.im⟩ : Point Rational)
    firstXLower (firstInside.2.1.trans xValid.2.2) firstYLower (firstInside.2.2.2.trans yValid.2.2)
    lastXLower (lastInside.2.1.trans xValid.2.2) lastYLower (lastInside.2.2.2.trans yValid.2.2)
  have xFine : box.widthX ≤ radius := horizontalFine _
    (Purelib.Data.List.mem_of_getElem? _ _ _ entry.horizontal.val.leftOwner.at_index)
  have yFine : box.widthY ≤ radius := verticalFine _
    (Purelib.Data.List.mem_of_getElem? _ _ _ entry.vertical.val.leftOwner.at_index)
  have distance := Box.normSq_sub_le_diagonalSq firstInside lastInside
  change (first.re - point.re) ^ 2 + (first.im - point.im) ^ 2 ≤ box.diagonalSq at distance
  rw [Box.diagonalSq_eq_original] at distance
  have xSquare : box.widthX ^ 2 ≤ radius ^ 2 := by
    rw [pow_two, pow_two]
    exact Arithmetic.mul_le_mul_direct xFine xFine box.widthX_nonneg nonnegative
  have ySquare : box.widthY ^ 2 ≤ radius ^ 2 := by
    rw [pow_two, pow_two]
    exact Arithmetic.mul_le_mul_direct yFine yFine box.widthY_nonneg nonnegative
  have widths := Arithmetic.add_le_add_direct xSquare ySquare
  have slope : (0 : Rational) ≤ 1351680 := by
    rw [← densitySlope_value]
    exact densitySlope_nonnegative
  have distanceBound : (first.re - point.re) ^ 2 + (first.im - point.im) ^ 2 ≤ 2 * radius ^ 2 :=
    distance.trans (widths.trans_eq (by ring1))
  have square := variation.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct distanceBound slope)
  have paid := density_square_paid_radius radius _ nonnegative square
  rw [density_rotate, density_rotate]
  exact paid

/-- An independently supplied parent tag and any true child point satisfy the parent mesh estimate. -/
theorem parentTag_child_density_square {quarter : Quadrant} {depth parentDepth : Nat}
    (tagged : Tagged quarter depth)
    (tags : ParentTags (Grid.productPartition (2 ^ parentDepth)))
    (entry : Entry (Grid.productPartition (2 ^ parentDepth)) tagged.reading.grid.productPartition)
    (point : Canonical) (inside : entry.box.Contains point) :
    (-density.eval (Point.environment (Quadrant.rotate quarter
        (⟨(tags.forEntry entry).re, (tags.forEntry entry).im⟩ : Point Rational))) -
      -density.eval (Point.environment (Quadrant.rotate quarter (⟨point.re, point.im⟩ : Point Rational)))) ^ 2 ≤
      1351680 * (2 * (1 / ((2 ^ parentDepth : Nat) : Rational)) ^ 2) := by
  exact signed_density_square (Nat.pow_pos (by decide)) quarter
    (Grid.leftIndex (Nat.pow_pos (by decide)) entry) (tags.forEntry entry) point
    (leftParent_inside_grid tagged entry _ (tags.forEntry_inside entry))
    (leftParent_inside_grid tagged entry point (entry.refines_left.contains inside))

/-- The signed-density change from an independent parent tag to a true child point is paid by the parent mesh. -/
theorem parentTag_child_density_paid {quarter : Quadrant} {depth parentDepth : Nat}
    (tagged : Tagged quarter depth)
    (tags : ParentTags (Grid.productPartition (2 ^ parentDepth)))
    (entry : Entry (Grid.productPartition (2 ^ parentDepth)) tagged.reading.grid.productPartition)
    (point : Canonical) (inside : entry.box.Contains point) :
    let difference := -density.eval (Point.environment (Quadrant.rotate quarter
        (⟨(tags.forEntry entry).re, (tags.forEntry entry).im⟩ : Point Rational))) -
      -density.eval (Point.environment (Quadrant.rotate quarter (⟨point.re, point.im⟩ : Point Rational)));
    -(2000 * (1 / ((2 ^ parentDepth : Nat) : Rational))) ≤ difference ∧
      difference ≤ 2000 * (1 / ((2 ^ parentDepth : Nat) : Rational)) :=
  density_square_paid (Nat.pow_pos (by decide)) _ (parentTag_child_density_square tagged tags entry point inside)

/-- Opposite decisions of a parent tag and child point select the retained parent circle cache.

Both points remain in the actual dyadic parent square. The retained parent grid
supplies its own original indexed circle list and is not the physical grid. -/
theorem parentTag_child_disagreement_circle {quarter : Quadrant} {depth parentDepth : Nat}
    (tagged : Tagged quarter depth) (parentGrid : Grid.BoundaryGrid (2 ^ parentDepth))
    (tags : ParentTags (Grid.productPartition (2 ^ parentDepth)))
    (entry : Entry (Grid.productPartition (2 ^ parentDepth)) tagged.reading.grid.productPartition)
    (point : Canonical) (inside : entry.box.Contains point)
    (parentSector : Contains quarter (Quadrant.rotate quarter
      (⟨(tags.forEntry entry).re, (tags.forEntry entry).im⟩ : Point Rational)))
    (childOutside : ¬ Contains quarter (Quadrant.rotate quarter (⟨point.re, point.im⟩ : Point Rational))) :
    Grid.leftIndex parentGrid.positive entry ∈ parentGrid.circleCells := by
  apply circle_of_sector_disagreement parentGrid quarter (Grid.leftIndex parentGrid.positive entry)
    (Quadrant.rotate quarter (⟨(tags.forEntry entry).re, (tags.forEntry entry).im⟩ : Point Rational))
    (Quadrant.rotate quarter (⟨point.re, point.im⟩ : Point Rational)) ?_ ?_ parentSector childOutside
  · change Grid.Contains (Grid.leftIndex parentGrid.positive entry)
      (Quadrant.unrotate quarter (Quadrant.rotate quarter
        (⟨(tags.forEntry entry).re, (tags.forEntry entry).im⟩ : Point Rational)))
    rw [Quadrant.unrotate_rotate]
    exact leftParent_inside_grid tagged entry _ (tags.forEntry_inside entry)
  · change Grid.Contains (Grid.leftIndex parentGrid.positive entry)
      (Quadrant.unrotate quarter (Quadrant.rotate quarter (⟨point.re, point.im⟩ : Point Rational)))
    rw [Quadrant.unrotate_rotate]
    exact leftParent_inside_grid tagged entry point (entry.refines_left.contains inside)

/-- The reverse parent-tag and child-point disagreement selects the same parent circle cache. -/
theorem child_parentTag_disagreement_circle {quarter : Quadrant} {depth parentDepth : Nat}
    (tagged : Tagged quarter depth) (parentGrid : Grid.BoundaryGrid (2 ^ parentDepth))
    (tags : ParentTags (Grid.productPartition (2 ^ parentDepth)))
    (entry : Entry (Grid.productPartition (2 ^ parentDepth)) tagged.reading.grid.productPartition)
    (point : Canonical) (inside : entry.box.Contains point)
    (childSector : Contains quarter (Quadrant.rotate quarter (⟨point.re, point.im⟩ : Point Rational)))
    (parentOutside : ¬ Contains quarter (Quadrant.rotate quarter
      (⟨(tags.forEntry entry).re, (tags.forEntry entry).im⟩ : Point Rational))) :
    Grid.leftIndex parentGrid.positive entry ∈ parentGrid.circleCells := by
  apply circle_of_sector_disagreement parentGrid quarter (Grid.leftIndex parentGrid.positive entry)
    (Quadrant.rotate quarter (⟨point.re, point.im⟩ : Point Rational))
    (Quadrant.rotate quarter (⟨(tags.forEntry entry).re, (tags.forEntry entry).im⟩ : Point Rational))
    ?_ ?_ childSector parentOutside
  · change Grid.Contains (Grid.leftIndex parentGrid.positive entry)
      (Quadrant.unrotate quarter (Quadrant.rotate quarter (⟨point.re, point.im⟩ : Point Rational)))
    rw [Quadrant.unrotate_rotate]
    exact leftParent_inside_grid tagged entry point (entry.refines_left.contains inside)
  · change Grid.Contains (Grid.leftIndex parentGrid.positive entry)
      (Quadrant.unrotate quarter (Quadrant.rotate quarter
        (⟨(tags.forEntry entry).re, (tags.forEntry entry).im⟩ : Point Rational)))
    rw [Quadrant.unrotate_rotate]
    exact leftParent_inside_grid tagged entry _ (tags.forEntry_inside entry)

/-- The actual masked parent and child readings use the retained parent boundary payment. -/
theorem parentTag_child_reading_paid {quarter : Quadrant} {depth parentDepth : Nat}
    (tagged : Tagged quarter depth) (parentGrid : Grid.BoundaryGrid (2 ^ parentDepth))
    (tags : ParentTags (Grid.productPartition (2 ^ parentDepth)))
    (entry : Entry (Grid.productPartition (2 ^ parentDepth)) tagged.reading.grid.productPartition)
    (point : Canonical) (inside : entry.box.Contains point) :
    -boundaryPayment parentGrid (Grid.leftIndex parentGrid.positive entry) ≤
        signedReading quarter (tags.forEntry entry) - signedReading quarter point ∧
      signedReading quarter (tags.forEntry entry) - signedReading quarter point ≤
        boundaryPayment parentGrid (Grid.leftIndex parentGrid.positive entry) := by
  let parent := Quadrant.rotate quarter
    (⟨(tags.forEntry entry).re, (tags.forEntry entry).im⟩ : Point Rational)
  let child := Quadrant.rotate quarter (⟨point.re, point.im⟩ : Point Rational)
  let index := Grid.leftIndex parentGrid.positive entry
  let _ : Decidable (index ∈ parentGrid.circleCells) := Membership.decideEq index parentGrid.circleCells
  have forward (first : decide (Contains quarter parent) = true)
      (last : decide (Contains quarter child) = false) : index ∈ parentGrid.circleCells :=
    parentTag_child_disagreement_circle tagged parentGrid tags entry point inside
      (of_decide_eq_true first) (of_decide_eq_false last)
  have reverse (first : decide (Contains quarter parent) = false)
      (last : decide (Contains quarter child) = true) : index ∈ parentGrid.circleCells :=
    child_parentTag_disagreement_circle tagged parentGrid tags entry point inside
      (of_decide_eq_true last) (of_decide_eq_false first)
  have paid := masked_density_paid (-density.eval (Point.environment parent))
    (-density.eval (Point.environment child)) (2000 * (1 / ((2 ^ parentDepth : Nat) : Rational)))
    (mesh_payment_nonneg parentGrid.positive) (negative_density_magnitude parent) (negative_density_magnitude child)
    (parentTag_child_density_paid tagged tags entry point inside) (decide (Contains quarter parent))
    (decide (Contains quarter child)) (index ∈ parentGrid.circleCells) forward reverse
  exact paid

/-- The original physical square owning a common child of an independent Cartesian partition. -/
@[expose] def gridIndex {quarter : Quadrant} {depth : Nat} (tagged : Tagged quarter depth)
    {partition : ProductPartition} (entry : Entry partition tagged.reading.grid.productPartition) :
    Grid.Index (2 ^ depth) :=
  (Grid.ownerIndex tagged.reading.grid.positive entry.horizontal.val.rightOwner,
    Grid.ownerIndex tagged.reading.grid.positive entry.vertical.val.rightOwner)

/-- An actual common child's point belongs to its original physical square. -/
theorem child_inside_grid {quarter : Quadrant} {depth : Nat} (tagged : Tagged quarter depth)
    {partition : ProductPartition} (entry : Entry partition tagged.reading.grid.productPartition)
    (point : Canonical) (inside : entry.box.Contains point) :
    Grid.Contains (gridIndex tagged entry) (⟨point.re, point.im⟩ : Point Rational) := by
  have parent := entry.refines_right.contains inside
  have x := Grid.owner_parent tagged.reading.grid.positive entry.horizontal.val.rightOwner
  have y := Grid.owner_parent tagged.reading.grid.positive entry.vertical.val.rightOwner
  change entry.rightParent.xLower ≤ point.re ∧ point.re ≤ entry.rightParent.xUpper ∧
    entry.rightParent.yLower ≤ point.im ∧ point.im ≤ entry.rightParent.yUpper at parent
  change Grid.lower (gridIndex tagged entry).1 ≤ point.re ∧
    point.re ≤ Grid.upper (gridIndex tagged entry).1 ∧
    Grid.lower (gridIndex tagged entry).2 ≤ point.im ∧
    point.im ≤ Grid.upper (gridIndex tagged entry).2
  change entry.horizontal.val.rightOwner.parent.start ≤ point.re ∧
    point.re ≤ entry.horizontal.val.rightOwner.parent.finish ∧
    entry.vertical.val.rightOwner.parent.start ≤ point.im ∧
    point.im ≤ entry.vertical.val.rightOwner.parent.finish at parent
  rw [x, y] at parent
  exact parent

/-- The child point and the original grid tag have the original same-square density bound. -/
theorem child_tag_density_square {quarter : Quadrant} {depth : Nat} (tagged : Tagged quarter depth)
    {partition : ProductPartition} (entry : Entry partition tagged.reading.grid.productPartition)
    (point : Canonical) (inside : entry.box.Contains point) :
    (-density.eval (Point.environment (Quadrant.rotate quarter (⟨point.re, point.im⟩ : Point Rational))) -
      -density.eval (Point.environment (tagged.point (gridIndex tagged entry)))) ^ 2 ≤
      1351680 * (2 * (1 / ((2 ^ depth : Nat) : Rational)) ^ 2) := by
  exact signed_density_square tagged.reading.grid.positive quarter (gridIndex tagged entry) point
    ⟨(tagged.tag (gridIndex tagged entry)).x, (tagged.tag (gridIndex tagged entry)).y⟩
    (child_inside_grid tagged entry point inside) (tagged.inside (gridIndex tagged entry))

/-- The signed-density change from a true child point to the physical tag is paid by the physical mesh. -/
theorem child_tag_density_paid {quarter : Quadrant} {depth : Nat} (tagged : Tagged quarter depth)
    {partition : ProductPartition} (entry : Entry partition tagged.reading.grid.productPartition)
    (point : Canonical) (inside : entry.box.Contains point) :
    let difference := -density.eval (Point.environment (Quadrant.rotate quarter
        (⟨point.re, point.im⟩ : Point Rational))) -
      -density.eval (Point.environment (tagged.point (gridIndex tagged entry)));
    -(2000 * (1 / ((2 ^ depth : Nat) : Rational))) ≤ difference ∧
      difference ≤ 2000 * (1 / ((2 ^ depth : Nat) : Rational)) :=
  density_square_paid tagged.reading.grid.positive _ (child_tag_density_square tagged entry point inside)

/-- A true common-child point pays the density change between both independent original tags.

The two mesh terms come from the actual left parent and physical square; the
parent tag is not assumed to belong to the child or the physical square. -/
theorem parentTag_gridTag_density_paid {quarter : Quadrant} {depth parentDepth : Nat}
    (tagged : Tagged quarter depth) (tags : ParentTags (Grid.productPartition (2 ^ parentDepth)))
    (entry : Entry (Grid.productPartition (2 ^ parentDepth)) tagged.reading.grid.productPartition)
    (point : Canonical) (inside : entry.box.Contains point) :
    let difference := -density.eval (Point.environment (Quadrant.rotate quarter
        (⟨(tags.forEntry entry).re, (tags.forEntry entry).im⟩ : Point Rational))) -
      -density.eval (Point.environment (tagged.point (gridIndex tagged entry)));
    let payment := 2000 * (1 / ((2 ^ parentDepth : Nat) : Rational)) +
      2000 * (1 / ((2 ^ depth : Nat) : Rational));
    -payment ≤ difference ∧ difference ≤ payment := by
  let first := -density.eval (Point.environment (Quadrant.rotate quarter
    (⟨(tags.forEntry entry).re, (tags.forEntry entry).im⟩ : Point Rational)))
  let middle := -density.eval (Point.environment (Quadrant.rotate quarter
    (⟨point.re, point.im⟩ : Point Rational)))
  let last := -density.eval (Point.environment (tagged.point (gridIndex tagged entry)))
  let parentPayment : Rational := 2000 * (1 / ((2 ^ parentDepth : Nat) : Rational))
  let gridPayment : Rational := 2000 * (1 / ((2 ^ depth : Nat) : Rational))
  have parentBound : -parentPayment ≤ first - middle ∧ first - middle ≤ parentPayment :=
    parentTag_child_density_paid tagged tags entry point inside
  have gridBound : -gridPayment ≤ middle - last ∧ middle - last ≤ gridPayment :=
    child_tag_density_paid tagged entry point inside
  have lower := Arithmetic.add_le_add_direct parentBound.1 gridBound.1
  have upper := Arithmetic.add_le_add_direct parentBound.2 gridBound.2
  have difference : first - middle + (middle - last) = first - last := by ring1
  have negative : -parentPayment + -gridPayment = -(parentPayment + gridPayment) := by ring1
  rw [negative, difference] at lower
  rw [difference] at upper
  exact ⟨lower, upper⟩

/-- A sector disagreement between a common-child point and its grid tag selects the original circle cache. -/
theorem child_tag_disagreement_circle {quarter : Quadrant} {depth : Nat} (tagged : Tagged quarter depth)
    {partition : ProductPartition} (entry : Entry partition tagged.reading.grid.productPartition)
    (point : Canonical) (inside : entry.box.Contains point)
    (childSector : Contains quarter (Quadrant.rotate quarter (⟨point.re, point.im⟩ : Point Rational)))
    (tagOutside : ¬ Contains quarter (tagged.point (gridIndex tagged entry))) :
    gridIndex tagged entry ∈ tagged.reading.grid.circleCells := by
  apply circle_of_sector_disagreement tagged.reading.grid quarter (gridIndex tagged entry)
    (Quadrant.rotate quarter (⟨point.re, point.im⟩ : Point Rational)) (tagged.point (gridIndex tagged entry))
    ?_ (tagged.cell_contains (gridIndex tagged entry)) childSector tagOutside
  change Grid.Contains (gridIndex tagged entry)
    (Quadrant.unrotate quarter (Quadrant.rotate quarter (⟨point.re, point.im⟩ : Point Rational)))
  rw [Quadrant.unrotate_rotate]
  exact child_inside_grid tagged entry point inside

/-- The reverse sector disagreement also selects the original physical circle cache. -/
theorem tag_child_disagreement_circle {quarter : Quadrant} {depth : Nat} (tagged : Tagged quarter depth)
    {partition : ProductPartition} (entry : Entry partition tagged.reading.grid.productPartition)
    (point : Canonical) (inside : entry.box.Contains point)
    (tagSector : Contains quarter (tagged.point (gridIndex tagged entry)))
    (childOutside : ¬ Contains quarter (Quadrant.rotate quarter (⟨point.re, point.im⟩ : Point Rational))) :
    gridIndex tagged entry ∈ tagged.reading.grid.circleCells := by
  apply circle_of_sector_disagreement tagged.reading.grid quarter (gridIndex tagged entry)
    (tagged.point (gridIndex tagged entry))
    (Quadrant.rotate quarter (⟨point.re, point.im⟩ : Point Rational))
    (tagged.cell_contains (gridIndex tagged entry)) ?_ tagSector childOutside
  change Grid.Contains (gridIndex tagged entry)
    (Quadrant.unrotate quarter (Quadrant.rotate quarter (⟨point.re, point.im⟩ : Point Rational)))
  rw [Quadrant.unrotate_rotate]
  exact child_inside_grid tagged entry point inside

/-- The actual masked child and physical-tag readings use the original physical boundary payment. -/
theorem child_gridTag_reading_paid {quarter : Quadrant} {depth : Nat} (tagged : Tagged quarter depth)
    {partition : ProductPartition} (entry : Entry partition tagged.reading.grid.productPartition)
    (point : Canonical) (inside : entry.box.Contains point) :
    -tagged.reading.childPayment (gridIndex tagged entry) ≤
        signedReading quarter point - tagged.contribution (gridIndex tagged entry) ∧
      signedReading quarter point - tagged.contribution (gridIndex tagged entry) ≤
        tagged.reading.childPayment (gridIndex tagged entry) := by
  let child := Quadrant.rotate quarter (⟨point.re, point.im⟩ : Point Rational)
  let last := tagged.point (gridIndex tagged entry)
  let index := gridIndex tagged entry
  let _ : Decidable (index ∈ tagged.reading.grid.circleCells) :=
    Membership.decideEq index tagged.reading.grid.circleCells
  have forward (first : decide (Contains quarter child) = true)
      (last : decide (Contains quarter last) = false) : index ∈ tagged.reading.grid.circleCells :=
    child_tag_disagreement_circle tagged entry point inside (of_decide_eq_true first) (of_decide_eq_false last)
  have reverse (first : decide (Contains quarter child) = false)
      (last : decide (Contains quarter last) = true) : index ∈ tagged.reading.grid.circleCells :=
    tag_child_disagreement_circle tagged entry point inside (of_decide_eq_true last) (of_decide_eq_false first)
  have paid := masked_density_paid (-density.eval (Point.environment child))
    (-density.eval (Point.environment last)) (2000 * (1 / ((2 ^ depth : Nat) : Rational)))
    (mesh_payment_nonneg tagged.reading.grid.positive) (negative_density_magnitude child)
    (negative_density_magnitude last) (child_tag_density_paid tagged entry point inside)
    (decide (Contains quarter child)) (decide (Contains quarter last))
    (index ∈ tagged.reading.grid.circleCells) forward reverse
  exact paid

/-- A true common-child point pays the masked reading difference between the two original tags.

The payment uses the original parent circle cache and the separate physical
grid's own retained child payment. -/
theorem parentTag_gridTag_reading_paid {quarter : Quadrant} {depth parentDepth : Nat}
    (tagged : Tagged quarter depth) (parentGrid : Grid.BoundaryGrid (2 ^ parentDepth))
    (tags : ParentTags (Grid.productPartition (2 ^ parentDepth)))
    (entry : Entry (Grid.productPartition (2 ^ parentDepth)) tagged.reading.grid.productPartition)
    (point : Canonical) (inside : entry.box.Contains point) :
    let difference := signedReading quarter (tags.forEntry entry) - tagged.contribution (gridIndex tagged entry);
    let payment := boundaryPayment parentGrid (Grid.leftIndex parentGrid.positive entry) +
      tagged.reading.childPayment (gridIndex tagged entry);
    -payment ≤ difference ∧ difference ≤ payment := by
  let first := signedReading quarter (tags.forEntry entry)
  let middle := signedReading quarter point
  let last := tagged.contribution (gridIndex tagged entry)
  let parentPayment := boundaryPayment parentGrid (Grid.leftIndex parentGrid.positive entry)
  let gridPayment := tagged.reading.childPayment (gridIndex tagged entry)
  have parentBound : -parentPayment ≤ first - middle ∧ first - middle ≤ parentPayment :=
    parentTag_child_reading_paid tagged parentGrid tags entry point inside
  have gridBound : -gridPayment ≤ middle - last ∧ middle - last ≤ gridPayment :=
    child_gridTag_reading_paid tagged entry point inside
  have lower := Arithmetic.add_le_add_direct parentBound.1 gridBound.1
  have upper := Arithmetic.add_le_add_direct parentBound.2 gridBound.2
  have difference : first - middle + (middle - last) = first - last := by ring1
  have negative : -parentPayment + -gridPayment = -(parentPayment + gridPayment) := by ring1
  rw [negative, difference] at lower
  rw [difference] at upper
  exact ⟨lower, upper⟩

/-- The actual nonnegative child content weights the same retained masked-reading payment. -/
theorem parentTag_gridTag_weighted_paid {quarter : Quadrant} {depth parentDepth : Nat}
    (tagged : Tagged quarter depth) (parentGrid : Grid.BoundaryGrid (2 ^ parentDepth))
    (tags : ParentTags (Grid.productPartition (2 ^ parentDepth)))
    (entry : Entry (Grid.productPartition (2 ^ parentDepth)) tagged.reading.grid.productPartition)
    (point : Canonical) (inside : entry.box.Contains point) :
    let content := Box.Content.boxContent entry.box;
    let difference := signedReading quarter (tags.forEntry entry) - tagged.contribution (gridIndex tagged entry);
    let payment := boundaryPayment parentGrid (Grid.leftIndex parentGrid.positive entry) +
      tagged.reading.childPayment (gridIndex tagged entry);
    -(content * payment) ≤ content * difference ∧ content * difference ≤ content * payment := by
  have bounds := parentTag_gridTag_reading_paid tagged parentGrid tags entry point inside
  have nonnegative := Box.Content.boxContent_nonneg entry.box
  have lower := Arithmetic.mul_le_mul_of_nonneg_left_direct bounds.1 nonnegative
  have upper := Arithmetic.mul_le_mul_of_nonneg_left_direct bounds.2 nonnegative
  have negative : Box.Content.boxContent entry.box *
      -(boundaryPayment parentGrid (Grid.leftIndex parentGrid.positive entry) +
        tagged.reading.childPayment (gridIndex tagged entry)) =
      -(Box.Content.boxContent entry.box *
        (boundaryPayment parentGrid (Grid.leftIndex parentGrid.positive entry) +
          tagged.reading.childPayment (gridIndex tagged entry))) := by ring1
  rw [negative] at lower
  exact ⟨lower, upper⟩

/-- The signed difference on one actual common child, weighted by that child's content. -/
@[expose] def childDifference {quarter : Quadrant} {depth parentDepth : Nat}
    (tagged : Tagged quarter depth) (tags : ParentTags (Grid.productPartition (2 ^ parentDepth)))
    (entry : Entry (Grid.productPartition (2 ^ parentDepth)) tagged.reading.grid.productPartition) : Rational :=
  Box.Content.boxContent entry.box *
    (signedReading quarter (tags.forEntry entry) - tagged.contribution (gridIndex tagged entry))

/-- The two original boundary payments weighted by the actual common-child content. -/
@[expose] def childBoundaryPayment {quarter : Quadrant} {depth parentDepth : Nat}
    (tagged : Tagged quarter depth) (parentGrid : Grid.BoundaryGrid (2 ^ parentDepth))
    (entry : Entry (Grid.productPartition (2 ^ parentDepth)) tagged.reading.grid.productPartition) : Rational :=
  Box.Content.boxContent entry.box *
    (boundaryPayment parentGrid (Grid.leftIndex parentGrid.positive entry) +
      tagged.reading.childPayment (gridIndex tagged entry))

/-- The actual children of one physical square pay its selected indexed value exactly once.

Each summand reads the original physical index retained by its common child.
Content conservation then recovers the square's own area and selected value. -/
theorem rightGridChildren_weighted {quarter : Quadrant} {depth : Nat}
    (tagged : Tagged quarter depth) (left : ProductPartition)
    (value : Grid.Index (2 ^ depth) → Rational) (index : Grid.Index (2 ^ depth)) :
    ((rightChildren left tagged.reading.grid.productPartition index.1.val index.2.val).map
      (fun entry => Box.Content.boxContent entry.box * value (gridIndex tagged entry))).sum =
        Grid.area (2 ^ depth) * value index := by
  have grouped : ∀ children : List (Entry left tagged.reading.grid.productPartition),
      (∀ entry ∈ children, entry.horizontal.val.rightOwner.index = index.1.val ∧
        entry.vertical.val.rightOwner.index = index.2.val) →
      (children.map (fun entry => Box.Content.boxContent entry.box * value (gridIndex tagged entry))).sum =
        (children.map (fun entry => Box.Content.boxContent entry.box)).sum * value index := by
    intro children
    induction children with
    | nil => intro _; change (0 : Rational) = 0 * _; ring1
    | cons head tail ih =>
        intro owners
        have headOwner := owners head (List.Mem.head tail)
        have indexEq : gridIndex tagged head = index :=
          Prod.ext (Fin.ext headOwner.1) (Fin.ext headOwner.2)
        have rest := ih (fun entry member => owners entry (List.Mem.tail head member))
        change Box.Content.boxContent head.box * value (gridIndex tagged head) +
          (tail.map (fun entry => Box.Content.boxContent entry.box * value (gridIndex tagged entry))).sum = _
        rw [indexEq, rest]
        change _ = (Box.Content.boxContent head.box +
          (tail.map (fun entry => Box.Content.boxContent entry.box)).sum) * _
        ring1
  have selected := grouped (rightChildren left tagged.reading.grid.productPartition index.1.val index.2.val)
    (fun _ member => (mem_rightChildren.mp member).2)
  have content : ((rightChildren left tagged.reading.grid.productPartition index.1.val index.2.val).map
      (fun entry => Box.Content.boxContent entry.box)).sum = Grid.area (2 ^ depth) :=
    rightGridChildren_content tagged.reading.grid.positive left index
  rw [content] at selected
  exact selected

/-- Summing ordered child groups sums their individual readings. -/
private theorem sum_flatMap {α β : Type} (groups : α → List β) (value : β → Rational) :
    ∀ indices : List α, ((indices.flatMap groups).map value).sum =
      (indices.map (fun index => ((groups index).map value).sum)).sum
  | [] => rfl
  | head :: tail => by
      rw [Flatten.flatMap_cons, Map.map_append,
        Fold.sum_append Fraction.Field.zero_add
          Fraction.Field.add_assoc, sum_flatMap groups value tail]
      rfl

/-- The original Cartesian grid reading uses each indexed parent tag and square area. -/
@[expose] def parentGridReading {depth : Nat} (tags : ParentTags (Grid.productPartition (2 ^ depth)))
    (source : Canonical → Rational) : Rational :=
  ((Grid.squares (2 ^ depth)).map (fun index =>
    Grid.area (2 ^ depth) * source (tags.tag index.1.val index.2.val))).sum

/-- Read each original Cartesian parent once, using its retained indices, content and tag. -/
@[expose] def cartesianParentReading {partition : ProductPartition} (tags : ParentTags partition)
    (source : Canonical → Rational) : Rational :=
  ((parentKeys partition).map fun key =>
    match Purelib.Data.List.getElem? partition.horizontal.intervals key.1,
      Purelib.Data.List.getElem? partition.vertical.intervals key.2 with
    | some x, some y => signedContent x y * source (tags.tag key.1 key.2)
    | _, _ => 0).sum

/-- The original indexed Cartesian reading splits over the actual common children.

The left-parent enumeration retains its original axis indices and tags. The
right partition is arbitrary, and every child keeps both original owners. -/
theorem cartesianParentReading_split {left right : ProductPartition}
    (tags : ParentTags left) (source : Canonical → Rational) :
    ((entries left right).map (tags.weighted source)).sum = cartesianParentReading tags source := by
  have keyBounds (key : Nat × Nat) (member : key ∈ parentKeys left) :
      key.1 < left.horizontal.intervals.length ∧ key.2 < left.vertical.intervals.length := by
    change key ∈ Cartesian.productList (List.range left.horizontal.intervals.length)
      (List.range left.vertical.intervals.length) at member
    have both := Cartesian.productList_mem.mp member
    exact ⟨Range.Basic.mem_range.mp both.1, Range.Basic.mem_range.mp both.2⟩
  have unique : (parentKeys left).Nodup := by
    change (Cartesian.productList (List.range left.horizontal.intervals.length)
      (List.range left.vertical.intervals.length)).Nodup
    exact Cartesian.productList_nodup _ _ (Range.Nodup.range_nodup _) (Range.Nodup.range_nodup _)
  have filtered : ((entries left right).filter fun entry =>
      decide ((entry.horizontal.val.leftOwner.index, entry.vertical.val.leftOwner.index) ∈ parentKeys left)) =
      entries left right := by
    apply filter_all
    intro entry _
    apply decide_eq_true
    change (entry.horizontal.val.leftOwner.index, entry.vertical.val.leftOwner.index) ∈
      Cartesian.productList (List.range left.horizontal.intervals.length) (List.range left.vertical.intervals.length)
    apply Cartesian.productList_mem.mpr
    exact ⟨Range.Basic.mem_range.mpr (index_lt_length_of_getElem? _ _ _ entry.horizontal.val.leftOwner.at_index),
      Range.Basic.mem_range.mpr (index_lt_length_of_getElem? _ _ _ entry.vertical.val.leftOwner.at_index)⟩
  have order := leftChildren_regroup left right (parentKeys left) unique
  rw [filtered] at order
  have grouped := sum_permutation (tags.weighted source) order
  rw [sum_flatMap] at grouped
  apply grouped.trans
  unfold cartesianParentReading
  apply congrArg List.sum
  apply Map.map_congr_left
  intro key member
  have bounds := keyBounds key member
  let x := left.horizontal.intervals[key.1]'bounds.1
  let y := left.vertical.intervals[key.2]'bounds.2
  have xRead : Purelib.Data.List.getElem? left.horizontal.intervals key.1 = some x :=
    getElem?_eq_getElem _ _ bounds.1
  have yRead : Purelib.Data.List.getElem? left.vertical.intervals key.2 = some y :=
    getElem?_eq_getElem _ _ bounds.2
  rw [xRead, yRead]
  exact tags.leftChildren_weighted source key.1 key.2 x y xRead yRead

/-- Splitting all actual parent squares into common children preserves the Cartesian reading. -/
theorem parentGridReading_split {quarter : Quadrant} {depth parentDepth : Nat}
    (tagged : Tagged quarter depth) (tags : ParentTags (Grid.productPartition (2 ^ parentDepth)))
    (source : Canonical → Rational) :
    ((entries (Grid.productPartition (2 ^ parentDepth)) tagged.reading.grid.productPartition).map
      (tags.weighted source)).sum = parentGridReading tags source := by
  have positive : 0 < 2 ^ parentDepth := Nat.pow_pos (by decide)
  have order := leftGridEntries_permutation (m := 2 ^ depth) positive
  have grouped := sum_permutation (tags.weighted source) order
  rw [sum_flatMap] at grouped
  apply grouped.trans
  unfold parentGridReading
  apply congrArg List.sum
  apply Map.map_congr_left
  intro index _
  exact (tags.leftChildren_weighted source index.1.val index.2.val
    (Grid.coordinateInterval index.1) (Grid.coordinateInterval index.2)
    (Grid.coordinatePartition_read positive index.1)
    (Grid.coordinatePartition_read positive index.2)).trans
      (congrArg (fun area => area * source (tags.tag index.1.val index.2.val))
        (grid_parent_content positive index))

/-- Splitting all actual physical squares into common children preserves their signed reading. -/
theorem physicalGridReading_split {quarter : Quadrant} {depth parentDepth : Nat}
    (tagged : Tagged quarter depth) :
    ((entries (Grid.productPartition (2 ^ parentDepth)) tagged.reading.grid.productPartition).map
      (fun entry => Box.Content.boxContent entry.box * tagged.contribution (gridIndex tagged entry))).sum =
      ((Grid.squares (2 ^ depth)).map (fun index =>
        Grid.area (2 ^ depth) * tagged.contribution index)).sum := by
  have order := rightGridEntries_permutation (m := 2 ^ parentDepth) tagged.reading.grid.positive
  have grouped := sum_permutation
    (fun entry => Box.Content.boxContent entry.box * tagged.contribution (gridIndex tagged entry)) order
  have regrouped := sum_flatMap
    (fun index : Grid.Index (2 ^ depth) =>
      rightChildren (Grid.productPartition (2 ^ parentDepth)) tagged.reading.grid.productPartition
        index.1.val index.2.val)
    (fun entry => Box.Content.boxContent entry.box * tagged.contribution (gridIndex tagged entry))
    (Grid.squares (2 ^ depth))
  apply (grouped.trans regrouped).trans
  apply congrArg List.sum
  apply Map.map_congr_left
  intro index _
  exact rightGridChildren_weighted tagged _ tagged.contribution index

/-- A finite coordinate sum is the corresponding list sum. -/
private theorem coordinateSum_eq_sum : ∀ values : List Rational, coordinateSum values = values.sum
  | [] => rfl
  | value :: rest => congrArg (value + ·) (coordinateSum_eq_sum rest)

/-- Distributing one square area through the retained index word preserves its sum. -/
private theorem sum_area {α : Type} (indices : List α) (area : Rational) (value : α → Rational) :
    (indices.map (fun index => area * value index)).sum = (indices.map value).sum * area := by
  induction indices with
  | nil => change (0 : Rational) = 0 * _; ring1
  | cons head tail ih =>
      change area * value head + (tail.map (fun index => area * value index)).sum =
        (value head + (tail.map value).sum) * area
      rw [ih]
      ring1

/-- The common-child physical contributions recover the actual tagged physical-grid value. -/
theorem physicalGridReading_value {quarter : Quadrant} {depth parentDepth : Nat}
    (tagged : Tagged quarter depth) :
    ((entries (Grid.productPartition (2 ^ parentDepth)) tagged.reading.grid.productPartition).map
      (fun entry => Box.Content.boxContent entry.box * tagged.contribution (gridIndex tagged entry))).sum =
      tagged.value := by
  rw [physicalGridReading_split tagged, sum_area]
  unfold Tagged.value
  rw [tagged.reading.grid.cells_eq, coordinateSum_eq_sum]

/-- Any indexed physical-square reading splits over the original common children. -/
private theorem cartesianPhysicalGridReading_split {quarter : Quadrant} {depth : Nat}
    (tagged : Tagged quarter depth) (left : ProductPartition) (value : Grid.Index (2 ^ depth) → Rational) :
    ((entries left tagged.reading.grid.productPartition).map
      (fun entry => Box.Content.boxContent entry.box * value (gridIndex tagged entry))).sum =
      ((Grid.squares (2 ^ depth)).map (fun index => Grid.area (2 ^ depth) * value index)).sum := by
  have order := rightGridEntries_cartesian_permutation tagged.reading.grid.positive left
  have grouped := sum_permutation
    (fun entry => Box.Content.boxContent entry.box * value (gridIndex tagged entry)) order
  have regrouped := sum_flatMap
    (fun index : Grid.Index (2 ^ depth) =>
      rightChildren left tagged.reading.grid.productPartition index.1.val index.2.val)
    (fun entry => Box.Content.boxContent entry.box * value (gridIndex tagged entry))
    (Grid.squares (2 ^ depth))
  apply (grouped.trans regrouped).trans
  apply congrArg List.sum
  apply Map.map_congr_left
  intro index _
  exact rightGridChildren_weighted tagged left value index

/-- Splitting an original physical reading over any Cartesian common refinement preserves its value.

The original right-square indices and tags are retained on each actual common
child, even when the independently supplied left partition is not a grid. -/
theorem cartesianPhysicalGridReading_value {quarter : Quadrant} {depth : Nat}
    (tagged : Tagged quarter depth) (left : ProductPartition) :
    ((entries left tagged.reading.grid.productPartition).map
      (fun entry => Box.Content.boxContent entry.box * tagged.contribution (gridIndex tagged entry))).sum =
      tagged.value := by
  rw [cartesianPhysicalGridReading_split, sum_area]
  unfold Tagged.value
  rw [tagged.reading.grid.cells_eq, coordinateSum_eq_sum]

/-- The actual physical child payments sum to their original cached circle and mesh bound. -/
theorem cartesianPhysicalGrid_payment_le {quarter : Quadrant} {depth : Nat}
    (tagged : Tagged quarter depth) (left : ProductPartition) :
    ((entries left tagged.reading.grid.productPartition).map
      (fun entry => Box.Content.boxContent entry.box *
        tagged.reading.childPayment (gridIndex tagged entry))).sum ≤
      2000 * (1 / ((2 ^ depth : Nat) : Rational)) + 4 * tagged.reading.grid.circleArea := by
  have bound := tagged.reading.childPayment_area_le
  rw [coordinateSum_eq_sum] at bound
  rw [cartesianPhysicalGridReading_split, sum_area]
  exact bound

/-- The actual common-child boxes of an arbitrary Cartesian partition have total content one. -/
theorem cartesianCommon_content {quarter : Quadrant} {depth : Nat}
    (tagged : Tagged quarter depth) (left : ProductPartition) :
    ((entries left tagged.reading.grid.productPartition).map
      (fun entry => Box.Content.boxContent entry.box)).sum = 1 := by
  have split := cartesianPhysicalGridReading_split tagged left (fun _ => 1)
  have leftEq : ((entries left tagged.reading.grid.productPartition).map
      (fun entry => Box.Content.boxContent entry.box * (1 : Rational))).sum =
      ((entries left tagged.reading.grid.productPartition).map
        (fun entry => Box.Content.boxContent entry.box)).sum := by
    apply sum_congr
    intro entry _
    ring1
  rw [leftEq, sum_area] at split
  have count := Purelib.Algebra.FiniteSum.Rational.Squares.coordinateSum_map_const
    (Grid.squares (2 ^ depth)) (1 : Rational)
  rw [coordinateSum_eq_sum, Grid.squares_length] at count
  have mass := grid_area_total tagged.reading.grid.positive
  have simplify : (((((2 ^ depth * 2 ^ depth : Nat) : Rational) * 1) * Grid.area (2 ^ depth))) = 1 := by
    calc
      _ = (((2 ^ depth * 2 ^ depth : Nat) : Rational) * Grid.area (2 ^ depth)) := by ring1
      _ = 1 := mass
  exact (split.trans (congrArg (fun value => value * Grid.area (2 ^ depth)) count)).trans simplify

/-- The signed difference of the original tags, weighted by one actual common child's content. -/
@[expose] def cartesianChildDifference {quarter : Quadrant} {depth : Nat}
    (tagged : Tagged quarter depth) {left : ProductPartition} (tags : ParentTags left)
    (entry : Entry left tagged.reading.grid.productPartition) : Rational :=
  Box.Content.boxContent entry.box *
    (signedReading quarter (tags.forEntry entry) - tagged.contribution (gridIndex tagged entry))

/-- Actual ordered child differences split into the two independent weighted readings. -/
private theorem cartesianChildDifference_sum {quarter : Quadrant} {depth : Nat}
    (tagged : Tagged quarter depth) {left : ProductPartition} (tags : ParentTags left) :
    ∀ children : List (Entry left tagged.reading.grid.productPartition),
      (children.map (cartesianChildDifference tagged tags)).sum =
        (children.map (tags.weighted (signedReading quarter))).sum -
          (children.map (fun entry => Box.Content.boxContent entry.box *
            tagged.contribution (gridIndex tagged entry))).sum
  | [] => by change (0 : Rational) = 0 - 0; ring1
  | head :: tail => by
      change Box.Content.boxContent head.box *
          (signedReading quarter (tags.forEntry head) - tagged.contribution (gridIndex tagged head)) +
            (tail.map (cartesianChildDifference tagged tags)).sum =
        (Box.Content.boxContent head.box * signedReading quarter (tags.forEntry head) +
          (tail.map (tags.weighted (signedReading quarter))).sum) -
        (Box.Content.boxContent head.box * tagged.contribution (gridIndex tagged head) +
          (tail.map (fun entry => Box.Content.boxContent entry.box *
            tagged.contribution (gridIndex tagged entry))).sum)
      rw [cartesianChildDifference_sum tagged tags tail]
      ring1

/-- The original common-child differences recover the two actual whole readings. -/
theorem cartesianCommon_entries_difference {quarter : Quadrant} {depth : Nat}
    (tagged : Tagged quarter depth) {left : ProductPartition} (tags : ParentTags left) :
    ((entries left tagged.reading.grid.productPartition).map (cartesianChildDifference tagged tags)).sum =
      cartesianParentReading tags (signedReading quarter) - tagged.value := by
  rw [cartesianChildDifference_sum, cartesianParentReading_split, cartesianPhysicalGridReading_value]

/-- The original parent pays its mesh oscillation or the selected boundary-cover charge. -/
@[expose] def cartesianParentPayment {left right : ProductPartition} (cover : List Box)
    (radius : Rational) (entry : Entry left right) : Rational :=
  if meetsCover entry.leftParent cover = true then 4 else 2000 * radius

/-- The original parent-cover payments are bounded by mesh and selected child content.

The filter keeps the actual common-child occurrence order and charges every
selected child once, even if its original parent meets multiple cover boxes. -/
theorem cartesianParentPayment_sum_le {quarter : Quadrant} {depth : Nat}
    (tagged : Tagged quarter depth) (left : ProductPartition) (cover : List Box)
    (radius : Rational) (nonnegative : 0 ≤ radius) :
    ((entries left tagged.reading.grid.productPartition).map (fun entry =>
      Box.Content.boxContent entry.box * cartesianParentPayment cover radius entry)).sum ≤
      2000 * radius + 4 * ((coveredLeftEntries left tagged.reading.grid.productPartition cover).map
        (fun entry => Box.Content.boxContent entry.box)).sum := by
  let children := entries left tagged.reading.grid.productPartition
  let content := fun entry : Entry left tagged.reading.grid.productPartition => Box.Content.boxContent entry.box
  let selected := fun entry : Entry left tagged.reading.grid.productPartition => meetsCover entry.leftParent cover
  let mesh : Rational := 2000 * radius
  have coefficient : (0 : Rational) ≤ 2000 := by
    rw [show (2000 : Rational) = Fraction.Cast.fromInt 2000 from Fraction.Cast.natCast_eq_fromInt 2000]
    decide
  have meshNonnegative : 0 ≤ mesh := Arithmetic.mul_nonneg_direct coefficient nonnegative
  have pointwise : ∀ entry : Entry left tagged.reading.grid.productPartition,
      content entry * cartesianParentPayment cover radius entry ≤
        content entry * mesh + (if selected entry then content entry * 4 else 0) := by
    intro entry
    have area := Box.Content.boxContent_nonneg entry.box
    cases hit : selected entry with
    | false =>
        have no : meetsCover entry.leftParent cover ≠ true := by
          change selected entry ≠ true
          rw [hit]
          decide
        unfold cartesianParentPayment
        rw [ite_eq_right no]
        change content entry * mesh ≤ content entry * mesh + 0
        exact (show content entry * mesh = content entry * mesh + 0 by ring1).le
    | true =>
        have yes : meetsCover entry.leftParent cover = true := hit
        have bound : (4 : Rational) ≤ mesh + 4 := by
          have add := Arithmetic.add_le_add_direct meshNonnegative (show (4 : Rational) ≤ 4 from le_rfl)
          have zero : (0 : Rational) + 4 = 4 := by ring1
          exact zero.symm.trans_le add
        have weighted := Arithmetic.mul_le_mul_of_nonneg_left_direct bound area
        unfold cartesianParentPayment
        rw [ite_eq_left yes]
        change content entry * 4 ≤ content entry * mesh + content entry * 4
        exact weighted.trans_eq (by ring1)
  have filtered : ∀ values : List (Entry left tagged.reading.grid.productPartition),
      (values.map (fun entry => if selected entry then content entry * 4 else 0)).sum =
        ((values.filter selected).map (fun entry => content entry * 4)).sum := by
    intro values
    induction values with
    | nil => rfl
    | cons head tail ih =>
        cases hit : selected head with
        | false =>
            rw [Filter.filter_cons_of_neg (by rw [hit]; intro impossible; nomatch impossible)]
            change (if selected head then content head * 4 else 0) +
              (tail.map (fun entry => if selected entry then content entry * 4 else 0)).sum = _
            rw [hit, ih]
            change (0 : Rational) + _ = _
            ring1
        | true =>
            rw [Filter.filter_cons_of_pos hit]
            change (if selected head then content head * 4 else 0) +
              (tail.map (fun entry => if selected entry then content entry * 4 else 0)).sum =
              content head * 4 + ((tail.filter selected).map (fun entry => content entry * 4)).sum
            rw [hit, ih]
            rfl
  have bound := sum_le (fun entry => content entry * cartesianParentPayment cover radius entry)
    (fun entry => content entry * mesh + (if selected entry then content entry * 4 else 0))
    children (fun entry _ => pointwise entry)
  rw [sum_add, sum_mul_right, filtered, sum_mul_right] at bound
  have all : (children.map content).sum = 1 := cartesianCommon_content tagged left
  change _ ≤ (children.map content).sum * mesh +
    (((coveredLeftEntries left tagged.reading.grid.productPartition cover).map content).sum * 4) at bound
  rw [all] at bound
  exact bound.trans_eq (by change 1 * (2000 * radius) + _ * 4 = _; ring1)

/-- A witnessed sector disagreement pays the actual original parent and physical child readings.

The selection hypotheses refer to the same parent tag and the supplied true
child point; a caller supplies them from its actual geometric cover. -/
theorem cartesianParent_gridTag_reading_paid {quarter : Quadrant} {depth : Nat}
    (tagged : Tagged quarter depth) {left : ProductPartition} (tags : ParentTags left)
    (entry : Entry left tagged.reading.grid.productPartition) (point : Canonical)
    (inside : entry.box.Contains point) (radius : Rational) (nonnegative : 0 ≤ radius)
    (horizontalFine : ∀ x ∈ left.horizontal.intervals, x.signedLength ≤ radius)
    (verticalFine : ∀ y ∈ left.vertical.intervals, y.signedLength ≤ radius) (cover : List Box)
    (forward : Contains quarter (Quadrant.rotate quarter
        (⟨(tags.forEntry entry).re, (tags.forEntry entry).im⟩ : Point Rational)) →
      ¬ Contains quarter (Quadrant.rotate quarter (⟨point.re, point.im⟩ : Point Rational)) →
      meetsCover entry.leftParent cover = true)
    (reverse : ¬ Contains quarter (Quadrant.rotate quarter
        (⟨(tags.forEntry entry).re, (tags.forEntry entry).im⟩ : Point Rational)) →
      Contains quarter (Quadrant.rotate quarter (⟨point.re, point.im⟩ : Point Rational)) →
      meetsCover entry.leftParent cover = true) :
    let difference := signedReading quarter (tags.forEntry entry) - tagged.contribution (gridIndex tagged entry);
    let payment := cartesianParentPayment cover radius entry + tagged.reading.childPayment (gridIndex tagged entry);
    -payment ≤ difference ∧ difference ≤ payment := by
  let parent := Quadrant.rotate quarter (⟨(tags.forEntry entry).re, (tags.forEntry entry).im⟩ : Point Rational)
  let child := Quadrant.rotate quarter (⟨point.re, point.im⟩ : Point Rational)
  have coefficient : (0 : Rational) ≤ 2000 := by
    rw [show (2000 : Rational) = Fraction.Cast.fromInt 2000 from Fraction.Cast.natCast_eq_fromInt 2000]
    decide
  have parentBound := masked_density_paid (-density.eval (Point.environment parent))
    (-density.eval (Point.environment child)) (2000 * radius) (Arithmetic.mul_nonneg_direct coefficient nonnegative)
    (negative_density_magnitude parent) (negative_density_magnitude child)
    (cartesianParent_child_density_paid tagged tags entry point inside radius nonnegative horizontalFine verticalFine)
    (decide (Contains quarter parent)) (decide (Contains quarter child))
    (meetsCover entry.leftParent cover = true)
    (fun first last => forward (of_decide_eq_true first) (of_decide_eq_false last))
    (fun first last => reverse (of_decide_eq_false first) (of_decide_eq_true last))
  have gridBound := child_gridTag_reading_paid tagged entry point inside
  have lower := Arithmetic.add_le_add_direct parentBound.1 gridBound.1
  have upper := Arithmetic.add_le_add_direct parentBound.2 gridBound.2
  change -cartesianParentPayment cover radius entry + -tagged.reading.childPayment (gridIndex tagged entry) ≤
    (signedReading quarter (tags.forEntry entry) - signedReading quarter point) +
      (signedReading quarter point - tagged.contribution (gridIndex tagged entry)) at lower
  change (signedReading quarter (tags.forEntry entry) - signedReading quarter point) +
      (signedReading quarter point - tagged.contribution (gridIndex tagged entry)) ≤
        cartesianParentPayment cover radius entry + tagged.reading.childPayment (gridIndex tagged entry) at upper
  have difference : (signedReading quarter (tags.forEntry entry) - signedReading quarter point) +
      (signedReading quarter point - tagged.contribution (gridIndex tagged entry)) =
        signedReading quarter (tags.forEntry entry) - tagged.contribution (gridIndex tagged entry) := by ring1
  have negative : -cartesianParentPayment cover radius entry + -tagged.reading.childPayment (gridIndex tagged entry) =
      -(cartesianParentPayment cover radius entry + tagged.reading.childPayment (gridIndex tagged entry)) := by ring1
  rw [negative, difference] at lower
  rw [difference] at upper
  exact ⟨lower, upper⟩

/-- The two actual parent and physical payments on a common child, weighted by its content. -/
@[expose] def cartesianChildPayment {quarter : Quadrant} {depth : Nat}
    (tagged : Tagged quarter depth) {left : ProductPartition} (cover : List Box) (radius : Rational)
    (entry : Entry left tagged.reading.grid.productPartition) : Rational :=
  Box.Content.boxContent entry.box *
    (cartesianParentPayment cover radius entry + tagged.reading.childPayment (gridIndex tagged entry))

/-- The actual common-child payments are bounded by original mesh and selected cover content. -/
theorem cartesianCommon_payment_le {quarter : Quadrant} {depth : Nat}
    (tagged : Tagged quarter depth) (left : ProductPartition) (cover : List Box)
    (radius : Rational) (nonnegative : 0 ≤ radius) :
    ((entries left tagged.reading.grid.productPartition).map (cartesianChildPayment tagged cover radius)).sum ≤
      (2000 * radius + 4 * ((coveredLeftEntries left tagged.reading.grid.productPartition cover).map
        (fun entry => Box.Content.boxContent entry.box)).sum) +
        (2000 * (1 / ((2 ^ depth : Nat) : Rational)) + 4 * tagged.reading.grid.circleArea) := by
  let children := entries left tagged.reading.grid.productPartition
  let parent := fun entry : Entry left tagged.reading.grid.productPartition =>
    Box.Content.boxContent entry.box * cartesianParentPayment cover radius entry
  let physical := fun entry : Entry left tagged.reading.grid.productPartition =>
    Box.Content.boxContent entry.box * tagged.reading.childPayment (gridIndex tagged entry)
  have split : (children.map (cartesianChildPayment tagged cover radius)).sum =
      (children.map parent).sum + (children.map physical).sum := by
    have terms : (children.map (cartesianChildPayment tagged cover radius)).sum =
        (children.map (fun entry => parent entry + physical entry)).sum := by
      apply sum_congr
      intro entry _
      change Box.Content.boxContent entry.box * (_ + _) = _
      ring1
    exact terms.trans (sum_add parent physical children)
  rw [split]
  exact Arithmetic.add_le_add_direct (cartesianParentPayment_sum_le tagged left cover radius nonnegative)
    (cartesianPhysicalGrid_payment_le tagged left)

/-- The two original signed readings satisfy the actual selected-cover and physical-grid bound.

The two selection hypotheses are geometric witnesses for opposite sector
decisions at the original parent tag and the actual common child's anchor.
The bound retains the selected child content, the original axis mesh and the
physical grid's cached circle area. -/
theorem cartesianParentReading_physicalGrid_bound {quarter : Quadrant} {depth : Nat}
    (tagged : Tagged quarter depth) {left : ProductPartition} (tags : ParentTags left)
    (cover : List Box) (radius : Rational) (nonnegative : 0 ≤ radius)
    (horizontalFine : ∀ x ∈ left.horizontal.intervals, x.signedLength ≤ radius)
    (verticalFine : ∀ y ∈ left.vertical.intervals, y.signedLength ≤ radius)
    (forward : ∀ entry ∈ entries left tagged.reading.grid.productPartition,
      Contains quarter (Quadrant.rotate quarter
        (⟨(tags.forEntry entry).re, (tags.forEntry entry).im⟩ : Point Rational)) →
      ¬ Contains quarter (Quadrant.rotate quarter
        (⟨entry.box.anchor.re, entry.box.anchor.im⟩ : Point Rational)) →
      meetsCover entry.leftParent cover = true)
    (reverse : ∀ entry ∈ entries left tagged.reading.grid.productPartition,
      ¬ Contains quarter (Quadrant.rotate quarter
        (⟨(tags.forEntry entry).re, (tags.forEntry entry).im⟩ : Point Rational)) →
      Contains quarter (Quadrant.rotate quarter
        (⟨entry.box.anchor.re, entry.box.anchor.im⟩ : Point Rational)) →
      meetsCover entry.leftParent cover = true) :
    let bound := (2000 * radius + 4 * ((coveredLeftEntries left tagged.reading.grid.productPartition cover).map
        (fun entry => Box.Content.boxContent entry.box)).sum) +
      (2000 * (1 / ((2 ^ depth : Nat) : Rational)) + 4 * tagged.reading.grid.circleArea);
    -bound ≤ cartesianParentReading tags (signedReading quarter) - tagged.value ∧
      cartesianParentReading tags (signedReading quarter) - tagged.value ≤ bound := by
  let children := entries left tagged.reading.grid.productPartition
  have paid : ∀ values : List (Entry left tagged.reading.grid.productPartition),
      (∀ entry ∈ values, entry ∈ children) →
      -((values.map (cartesianChildPayment tagged cover radius)).sum) ≤
          (values.map (cartesianChildDifference tagged tags)).sum ∧
        (values.map (cartesianChildDifference tagged tags)).sum ≤
          (values.map (cartesianChildPayment tagged cover radius)).sum := by
    intro values
    induction values with
    | nil =>
        intro _
        change -(0 : Rational) ≤ 0 ∧ 0 ≤ 0
        have zero : -(0 : Rational) = 0 := by ring1
        rw [zero]
        exact ⟨le_rfl, le_rfl⟩
    | cons head tail ih =>
        intro occurs
        have member := occurs head (List.Mem.head tail)
        have rest := ih (fun entry h => occurs entry (List.Mem.tail head h))
        have point := cartesianParent_gridTag_reading_paid tagged tags head head.box.anchor
          head.box.contains_anchor radius nonnegative horizontalFine verticalFine cover
          (forward head member) (reverse head member)
        have area := Box.Content.boxContent_nonneg head.box
        have lower := Arithmetic.mul_le_mul_of_nonneg_left_direct point.1 area
        have upper := Arithmetic.mul_le_mul_of_nonneg_left_direct point.2 area
        have negative : Box.Content.boxContent head.box *
            -(cartesianParentPayment cover radius head + tagged.reading.childPayment (gridIndex tagged head)) =
              -cartesianChildPayment tagged cover radius head := by
          unfold cartesianChildPayment
          ring1
        rw [negative] at lower
        change -cartesianChildPayment tagged cover radius head ≤ cartesianChildDifference tagged tags head at lower
        change cartesianChildDifference tagged tags head ≤ cartesianChildPayment tagged cover radius head at upper
        change -(cartesianChildPayment tagged cover radius head +
            (tail.map (cartesianChildPayment tagged cover radius)).sum) ≤
            cartesianChildDifference tagged tags head + (tail.map (cartesianChildDifference tagged tags)).sum ∧
          cartesianChildDifference tagged tags head + (tail.map (cartesianChildDifference tagged tags)).sum ≤
            cartesianChildPayment tagged cover radius head + (tail.map (cartesianChildPayment tagged cover radius)).sum
        constructor
        · have negSum : -(cartesianChildPayment tagged cover radius head +
              (tail.map (cartesianChildPayment tagged cover radius)).sum) =
              -cartesianChildPayment tagged cover radius head -
                (tail.map (cartesianChildPayment tagged cover radius)).sum := by ring1
          rw [negSum]
          exact Arithmetic.add_le_add_direct lower rest.1
        · exact Arithmetic.add_le_add_direct upper rest.2
  have actual := paid children (fun _ member => member)
  rw [cartesianCommon_entries_difference] at actual
  have payment := cartesianCommon_payment_le tagged left cover radius nonnegative
  exact ⟨(Arithmetic.neg_le_neg_direct payment).trans actual.1, actual.2.trans payment⟩

/-- A common-child signed difference splits into its two retained weighted readings. -/
private theorem childDifference_sum {quarter : Quadrant} {depth parentDepth : Nat}
    (tagged : Tagged quarter depth) (tags : ParentTags (Grid.productPartition (2 ^ parentDepth))) :
    ∀ children : List (Entry (Grid.productPartition (2 ^ parentDepth)) tagged.reading.grid.productPartition),
      (children.map (childDifference tagged tags)).sum =
        (children.map (tags.weighted (signedReading quarter))).sum -
          (children.map (fun entry => Box.Content.boxContent entry.box *
            tagged.contribution (gridIndex tagged entry))).sum
  | [] => by change (0 : Rational) = 0 - 0; ring1
  | head :: tail => by
      change Box.Content.boxContent head.box *
          (signedReading quarter (tags.forEntry head) - tagged.contribution (gridIndex tagged head)) +
            (tail.map (childDifference tagged tags)).sum =
        (Box.Content.boxContent head.box * signedReading quarter (tags.forEntry head) +
          (tail.map (tags.weighted (signedReading quarter))).sum) -
        (Box.Content.boxContent head.box * tagged.contribution (gridIndex tagged head) +
          (tail.map (fun entry => Box.Content.boxContent entry.box *
            tagged.contribution (gridIndex tagged entry))).sum)
      rw [childDifference_sum tagged tags tail]
      ring1

/-- The actual signed child differences recover the two original whole readings. -/
theorem common_entries_difference {quarter : Quadrant} {depth parentDepth : Nat}
    (tagged : Tagged quarter depth) (tags : ParentTags (Grid.productPartition (2 ^ parentDepth))) :
    ((entries (Grid.productPartition (2 ^ parentDepth)) tagged.reading.grid.productPartition).map
      (childDifference tagged tags)).sum = parentGridReading tags (signedReading quarter) - tagged.value := by
  rw [childDifference_sum, parentGridReading_split, physicalGridReading_value]

/-- The children of one Cartesian square preserve any reading of its actual index. -/
private theorem leftGridChildren_index_weighted {quarter : Quadrant} {depth parentDepth : Nat}
    (tagged : Tagged quarter depth) (value : Grid.Index (2 ^ parentDepth) → Rational)
    (index : Grid.Index (2 ^ parentDepth)) :
    ((leftChildren (Grid.productPartition (2 ^ parentDepth)) tagged.reading.grid.productPartition
      index.1.val index.2.val).map (fun entry => Box.Content.boxContent entry.box *
        value (Grid.leftIndex (Nat.pow_pos (by decide)) entry))).sum =
      Grid.area (2 ^ parentDepth) * value index := by
  have grouped : ∀ children : List (Entry (Grid.productPartition (2 ^ parentDepth))
      tagged.reading.grid.productPartition),
      (∀ entry ∈ children, entry.horizontal.val.leftOwner.index = index.1.val ∧
        entry.vertical.val.leftOwner.index = index.2.val) →
      (children.map (fun entry => Box.Content.boxContent entry.box *
        value (Grid.leftIndex (Nat.pow_pos (by decide)) entry))).sum =
        (children.map (fun entry => Box.Content.boxContent entry.box)).sum * value index := by
    intro children
    induction children with
    | nil => intro _; change (0 : Rational) = 0 * _; ring1
    | cons head tail ih =>
        intro owners
        have owner := owners head (List.Mem.head tail)
        have indexEq : Grid.leftIndex (Nat.pow_pos (by decide)) head = index :=
          Prod.ext (Fin.ext owner.1) (Fin.ext owner.2)
        have rest := ih (fun entry member => owners entry (List.Mem.tail head member))
        change Box.Content.boxContent head.box * value (Grid.leftIndex (Nat.pow_pos (by decide)) head) +
          (tail.map (fun entry => Box.Content.boxContent entry.box *
            value (Grid.leftIndex (Nat.pow_pos (by decide)) entry))).sum = _
        rw [indexEq, rest]
        change _ = (Box.Content.boxContent head.box +
          (tail.map (fun entry => Box.Content.boxContent entry.box)).sum) * _
        ring1
  have selected := grouped (leftChildren (Grid.productPartition (2 ^ parentDepth))
    tagged.reading.grid.productPartition index.1.val index.2.val)
    (fun _ member => (mem_leftChildren.mp member).2)
  rw [leftGridChildren_content (Nat.pow_pos (by decide))] at selected
  exact selected

/-- The original common word splits an indexed left-grid payment into its square payments. -/
theorem leftGridEntries_index_weighted {quarter : Quadrant} {depth parentDepth : Nat}
    (tagged : Tagged quarter depth) (value : Grid.Index (2 ^ parentDepth) → Rational) :
    ((entries (Grid.productPartition (2 ^ parentDepth)) tagged.reading.grid.productPartition).map
      (fun entry => Box.Content.boxContent entry.box *
        value (Grid.leftIndex (Nat.pow_pos (by decide)) entry))).sum =
      ((Grid.squares (2 ^ parentDepth)).map (fun index => Grid.area (2 ^ parentDepth) * value index)).sum := by
  have order := leftGridEntries_permutation (m := 2 ^ depth) (Nat.pow_pos (by decide) : 0 < 2 ^ parentDepth)
  have grouped := sum_permutation
    (fun entry => Box.Content.boxContent entry.box * value (Grid.leftIndex (Nat.pow_pos (by decide)) entry)) order
  rw [sum_flatMap] at grouped
  apply grouped.trans
  apply congrArg List.sum
  apply Map.map_congr_left
  intro index _
  exact leftGridChildren_index_weighted tagged value index

/-- The original common word splits an indexed physical-grid payment into its square payments. -/
theorem rightGridEntries_index_weighted {quarter : Quadrant} {depth parentDepth : Nat}
    (tagged : Tagged quarter depth) (value : Grid.Index (2 ^ depth) → Rational) :
    ((entries (Grid.productPartition (2 ^ parentDepth)) tagged.reading.grid.productPartition).map
      (fun entry => Box.Content.boxContent entry.box * value (gridIndex tagged entry))).sum =
      ((Grid.squares (2 ^ depth)).map (fun index => Grid.area (2 ^ depth) * value index)).sum := by
  have order := rightGridEntries_permutation (m := 2 ^ parentDepth) tagged.reading.grid.positive
  have grouped := sum_permutation
    (fun entry => Box.Content.boxContent entry.box * value (gridIndex tagged entry)) order
  have regrouped := sum_flatMap
    (fun index : Grid.Index (2 ^ depth) =>
      rightChildren (Grid.productPartition (2 ^ parentDepth)) tagged.reading.grid.productPartition
        index.1.val index.2.val)
    (fun entry => Box.Content.boxContent entry.box * value (gridIndex tagged entry))
    (Grid.squares (2 ^ depth))
  apply (grouped.trans regrouped).trans
  apply congrArg List.sum
  apply Map.map_congr_left
  intro index _
  exact rightGridChildren_weighted tagged _ value index

/-- A child's two payments sum separately over the same ordered occurrence word. -/
private theorem childBoundaryPayment_sum {quarter : Quadrant} {depth parentDepth : Nat}
    (tagged : Tagged quarter depth) (parentGrid : Grid.BoundaryGrid (2 ^ parentDepth)) :
    ∀ children : List (Entry (Grid.productPartition (2 ^ parentDepth)) tagged.reading.grid.productPartition),
      (children.map (childBoundaryPayment tagged parentGrid)).sum =
        (children.map (fun entry => Box.Content.boxContent entry.box *
          boundaryPayment parentGrid (Grid.leftIndex parentGrid.positive entry))).sum +
        (children.map (fun entry => Box.Content.boxContent entry.box *
          tagged.reading.childPayment (gridIndex tagged entry))).sum
  | [] => by change (0 : Rational) = 0 + 0; ring1
  | head :: tail => by
      change Box.Content.boxContent head.box *
          (boundaryPayment parentGrid (Grid.leftIndex parentGrid.positive head) +
            tagged.reading.childPayment (gridIndex tagged head)) +
          (tail.map (childBoundaryPayment tagged parentGrid)).sum =
        (Box.Content.boxContent head.box * boundaryPayment parentGrid (Grid.leftIndex parentGrid.positive head) +
          (tail.map (fun entry => Box.Content.boxContent entry.box *
            boundaryPayment parentGrid (Grid.leftIndex parentGrid.positive entry))).sum) +
        (Box.Content.boxContent head.box * tagged.reading.childPayment (gridIndex tagged head) +
          (tail.map (fun entry => Box.Content.boxContent entry.box *
            tagged.reading.childPayment (gridIndex tagged entry))).sum)
      rw [childBoundaryPayment_sum tagged parentGrid tail]
      ring1

/-- The actual common-child payment is bounded by both original mesh and circle-cache payments. -/
theorem common_entries_payment_le {quarter : Quadrant} {depth parentDepth : Nat}
    (tagged : Tagged quarter depth) (parentGrid : Grid.BoundaryGrid (2 ^ parentDepth)) :
    ((entries (Grid.productPartition (2 ^ parentDepth)) tagged.reading.grid.productPartition).map
      (childBoundaryPayment tagged parentGrid)).sum ≤
      (2000 * (1 / ((2 ^ parentDepth : Nat) : Rational)) + 4 * parentGrid.circleArea) +
        (2000 * (1 / ((2 ^ depth : Nat) : Rational)) + 4 * tagged.reading.grid.circleArea) := by
  let cells := parentGrid.cells.map (Cell.build quarter)
  let parentReading : Reading quarter parentDepth :=
    ⟨parentGrid, cells, rfl,
      cells.foldr (fun cell total => cell.contribution + total) 0 * Grid.area (2 ^ parentDepth), rfl⟩
  have parentBound := parentReading.childPayment_area_le
  have physicalBound := tagged.reading.childPayment_area_le
  change coordinateSum ((Grid.squares (2 ^ parentDepth)).map (boundaryPayment parentGrid)) *
    Grid.area (2 ^ parentDepth) ≤ _ at parentBound
  rw [coordinateSum_eq_sum] at parentBound physicalBound
  rw [childBoundaryPayment_sum, leftGridEntries_index_weighted, rightGridEntries_index_weighted,
    sum_area, sum_area]
  exact Arithmetic.add_le_add_direct parentBound physicalBound

/-- Every displayed ordered list of actual children is paid by its corresponding retained boundary payments.

Each occurrence uses the anchor of its own actual child as the intermediate
point. The list and any repeated occurrences remain in their supplied order. -/
theorem children_boundary_paid {quarter : Quadrant} {depth parentDepth : Nat}
    (tagged : Tagged quarter depth) (parentGrid : Grid.BoundaryGrid (2 ^ parentDepth))
    (tags : ParentTags (Grid.productPartition (2 ^ parentDepth)))
    (children : List (Entry (Grid.productPartition (2 ^ parentDepth)) tagged.reading.grid.productPartition)) :
    -((children.map (childBoundaryPayment tagged parentGrid)).sum) ≤
        (children.map (childDifference tagged tags)).sum ∧
      (children.map (childDifference tagged tags)).sum ≤
        (children.map (childBoundaryPayment tagged parentGrid)).sum := by
  induction children with
  | nil =>
      change -(0 : Rational) ≤ 0 ∧ 0 ≤ 0
      have zero : -(0 : Rational) = 0 := by ring1
      rw [zero]
      exact ⟨le_rfl, le_rfl⟩
  | cons head tail ih =>
      have headPaid : -childBoundaryPayment tagged parentGrid head ≤ childDifference tagged tags head ∧
          childDifference tagged tags head ≤ childBoundaryPayment tagged parentGrid head :=
        parentTag_gridTag_weighted_paid tagged parentGrid tags head head.box.anchor head.box.contains_anchor
      change -(childBoundaryPayment tagged parentGrid head +
          (tail.map (childBoundaryPayment tagged parentGrid)).sum) ≤
          childDifference tagged tags head + (tail.map (childDifference tagged tags)).sum ∧
        childDifference tagged tags head + (tail.map (childDifference tagged tags)).sum ≤
          childBoundaryPayment tagged parentGrid head + (tail.map (childBoundaryPayment tagged parentGrid)).sum
      constructor
      · have negative : -(childBoundaryPayment tagged parentGrid head +
            (tail.map (childBoundaryPayment tagged parentGrid)).sum) =
          -childBoundaryPayment tagged parentGrid head +
            -(tail.map (childBoundaryPayment tagged parentGrid)).sum := by ring1
        exact negative.trans_le (Arithmetic.add_le_add_direct headPaid.1 ih.1)
      · exact Arithmetic.add_le_add_direct headPaid.2 ih.2

/-- The original ordered common entries satisfy the sum of their actual boundary payments. -/
theorem common_entries_boundary_paid {quarter : Quadrant} {depth parentDepth : Nat}
    (tagged : Tagged quarter depth) (parentGrid : Grid.BoundaryGrid (2 ^ parentDepth))
    (tags : ParentTags (Grid.productPartition (2 ^ parentDepth))) :
    let children := entries (Grid.productPartition (2 ^ parentDepth)) tagged.reading.grid.productPartition;
    -((children.map (childBoundaryPayment tagged parentGrid)).sum) ≤
        (children.map (childDifference tagged tags)).sum ∧
      (children.map (childDifference tagged tags)).sum ≤
        (children.map (childBoundaryPayment tagged parentGrid)).sum :=
  children_boundary_paid tagged parentGrid tags _

/-- Compare the actual independently tagged Cartesian grid and physical-grid signed readings.

Both sides are split over their original common children. The bound uses each
original grid's mesh and retained circle cache; all tags lie in their original
unrotated unit squares, so sector disagreement is paid by the circle cache. -/
theorem parentGridReading_physicalGrid_bound {quarter : Quadrant} {depth parentDepth : Nat}
    (tagged : Tagged quarter depth) (parentGrid : Grid.BoundaryGrid (2 ^ parentDepth))
    (tags : ParentTags (Grid.productPartition (2 ^ parentDepth))) :
    let bound := (2000 * (1 / ((2 ^ parentDepth : Nat) : Rational)) + 4 * parentGrid.circleArea) +
      (2000 * (1 / ((2 ^ depth : Nat) : Rational)) + 4 * tagged.reading.grid.circleArea);
    -bound ≤ parentGridReading tags (signedReading quarter) - tagged.value ∧
      parentGridReading tags (signedReading quarter) - tagged.value ≤ bound := by
  have paid := common_entries_boundary_paid tagged parentGrid tags
  dsimp only at paid
  rw [common_entries_difference tagged tags] at paid
  have payment := common_entries_payment_le tagged parentGrid
  exact ⟨(Arithmetic.neg_le_neg_direct payment).trans paid.1, paid.2.trans payment⟩

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid

end
