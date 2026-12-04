module

public import Purelib.Integration.Box.Common.Grouping
public import Purelib.Integration.Partition.Exceptional.Region
public import Purelib.Geometry.Rational.Box.Separation
import Purelib.Data.List.Search
import Purelib.Data.List.Rat.Linear
import Purelib.Data.List.Cartesian
import Purelib.Data.List.Range.Nodup
import Purelib.Data.List.Range.Basic
import Purelib.Data.List.GetD
import Purelib.Data.List.Nodup
import Purelib.Data.List.Filter
import Purelib.Data.List.Map
import Purelib.Data.List.Flatten
import Purelib.Data.List.Fold
import Purelib.Tactic.Ring

/-! # Closed covers of original Cartesian parents

The selection retains actual common entries and tests their original left
parents against the supplied ordered cover, including boundary contact.
-/

public section

namespace Purelib.Integration.Box.Common

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.List
open Purelib.Integration.Partition
open Purelib.Integration.Partition.Unit
open Purelib.Data.List.Rat.Linear
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational

/-- Decide membership of original parent keys by structural scanning. -/
local instance (priority := 2000) coverKeyMembershipDecidable (key : Nat × Nat) (keys : List (Nat × Nat)) :
    Decidable (key ∈ keys) := Membership.decideEq key keys

/-- The horizontal closed interval of a rational box. -/
@[expose] def horizontalRegion (box : Box) : Interval := ⟨box.xLower, box.xUpper⟩

/-- The vertical closed interval of a rational box. -/
@[expose] def verticalRegion (box : Box) : Interval := ⟨box.yLower, box.yUpper⟩

/-- Test whether an original box meets any occurrence in the ordered cover. -/
@[expose] def meetsCover (box : Box) (cover : List Box) : Bool :=
  cover.any fun candidate => !(decide (box.Separated candidate))

/-- Select the actual common entries whose original left parent meets the cover.

Every common child is retained once in its original order, even if its parent
meets several cover occurrences. Its right input and both owner indices remain
those of the original common refinement. -/
@[expose] def coveredLeftEntries (left right : ProductPartition) (cover : List Box) : List (Entry left right) :=
  (entries left right).filter fun entry => meetsCover entry.leftParent cover

/-- The closed-cover test has an actual nonseparated cover occurrence. -/
theorem meetsCover_iff (box : Box) (cover : List Box) :
    meetsCover box cover = true ↔ ∃ candidate ∈ cover, ¬box.Separated candidate := by
  constructor
  · intro selected
    obtain ⟨candidate, member, accepted⟩ := (Purelib.Data.List.Search.any_iff _ cover).mp selected
    refine ⟨candidate, member, ?_⟩
    intro separated
    rw [decide_eq_true separated] at accepted
    nomatch accepted
  · rintro ⟨candidate, member, overlap⟩
    apply (Purelib.Data.List.Search.any_iff _ cover).mpr
    refine ⟨candidate, member, ?_⟩
    rw [decide_eq_false overlap]
    rfl

/-- Nonseparated closed boxes meet in both coordinate intervals.

The statement includes shared edges and boxes with zero width or height. -/
theorem intervals_intersect_of_not_separated {box candidate : Box} (overlap : ¬box.Separated candidate) :
    (horizontalRegion box).intersects (horizontalRegion candidate) = true ∧
      (verticalRegion box).intersects (verticalRegion candidate) = true := by
  have point := Box.contains_overlapPoint_of_not_separated overlap
  exact ⟨(Interval.intersects_iff _ _).mpr ⟨point.1.1.trans point.2.2.1, point.2.1.trans point.1.2.1⟩,
    (Interval.intersects_iff _ _).mpr ⟨point.1.2.2.1.trans point.2.2.2.2, point.2.2.2.1.trans point.1.2.2.2⟩⟩

/-- Reordering an occurrence list preserves its finite rational content. -/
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

/-- Contents of distinct original left-parent groups sum to their indexed parent contents.

The optional readings identify each key with the actual intervals in the left
input; the right partition is arbitrary and remains the same in every group. -/
theorem leftChildren_content_sum (left right : ProductPartition) (keys : List (Nat × Nat))
    (horizontal vertical : Nat × Nat → Interval)
    (xRead : ∀ k ∈ keys, Purelib.Data.List.getElem? left.horizontal.intervals k.1 = some (horizontal k))
    (yRead : ∀ k ∈ keys, Purelib.Data.List.getElem? left.vertical.intervals k.2 = some (vertical k)) :
    (((keys.flatMap fun k => leftChildren left right k.1 k.2).map
      fun e => Box.Content.boxContent e.box)).sum =
      (keys.map fun k => signedContent (horizontal k) (vertical k)).sum := by
  induction keys with
  | nil => rfl
  | cons head tail ih =>
      rw [Flatten.flatMap_cons, Map.map_append,
        Fold.sum_append Purelib.Data.Rat.Fraction.Field.zero_add Purelib.Data.Rat.Fraction.Field.add_assoc,
        leftChildren_parentContent left right head.1 head.2 (horizontal head) (vertical head)
          (xRead head (List.Mem.head tail)) (yRead head (List.Mem.head tail)),
        ih (fun k member => xRead k (List.Mem.tail head member))
          (fun k member => yRead k (List.Mem.tail head member))]
      rfl

/-- Regroup an indexed original-parent selection without changing child occurrences.

Distinct keys select actual common entries once; their content is exactly the
sum of the corresponding original parent rectangle contents. -/
theorem leftEntries_indexed_content (left right : ProductPartition) (keys : List (Nat × Nat))
    (unique : keys.Nodup) (horizontal vertical : Nat × Nat → Interval)
    (xRead : ∀ k ∈ keys, Purelib.Data.List.getElem? left.horizontal.intervals k.1 = some (horizontal k))
    (yRead : ∀ k ∈ keys, Purelib.Data.List.getElem? left.vertical.intervals k.2 = some (vertical k)) :
    (((entries left right).filter fun e =>
      decide ((e.horizontal.val.leftOwner.index, e.vertical.val.leftOwner.index) ∈ keys)).map
        fun e => Box.Content.boxContent e.box).sum =
      (keys.map fun k => signedContent (horizontal k) (vertical k)).sum := by
  have order := leftChildren_regroup left right keys unique
  have grouped := sum_permutation (fun e : Entry left right => Box.Content.boxContent e.box) order
  exact grouped.trans (leftChildren_content_sum left right keys horizontal vertical xRead yRead)

/-- Test whether two original interval cells meet both coordinates of a cover box. -/
@[expose] def pairMeets (horizontal vertical : Interval) (box : Box) : Bool :=
  horizontal.intersects (horizontalRegion box) && vertical.intersects (verticalRegion box)

/-- Sum each original Cartesian parent once if it meets any cover occurrence. -/
@[expose] def coveredParentContent (partition : ProductPartition) (cover : List Box) : Rational :=
  (partition.vertical.intervals.map fun y =>
    (partition.horizontal.intervals.map fun x =>
      if cover.any (pairMeets x y) then signedContent x y else 0).sum).sum

/-- Charge every supplied cover occurrence by the product of the original axis region lengths. -/
@[expose] def coverRegionContent (partition : ProductPartition) (cover : List Box) : Rational :=
  (cover.map fun box => partition.horizontal.regionLength (horizontalRegion box) *
    partition.vertical.regionLength (verticalRegion box)).sum

/-- The Cartesian closed-intersection test factors the two weighted axis tests. -/
private theorem indicator_product (x y : Interval) (box : Box) :
    (if pairMeets x y box then signedContent x y else 0) =
      (if x.intersects (horizontalRegion box) then x.signedLength else 0) *
        (if y.intersects (verticalRegion box) then y.signedLength else 0) := by
  unfold pairMeets signedContent
  cases hx : x.intersects (horizontalRegion box) with
  | false =>
      cases hy : y.intersects (verticalRegion box) with
      | false =>
          change (0 : Rational) = 0 * 0
          ring1
      | true =>
          change (0 : Rational) = 0 * y.signedLength
          ring1
  | true =>
      cases hy : y.intersects (verticalRegion box) with
      | false =>
          change (0 : Rational) = x.signedLength * 0
          ring1
      | true => rfl

/-- A fixed left rational factor distributes over the retained finite sum. -/
private theorem sum_mul_left {α : Type} (factor : Rational) (term : α → Rational) :
    ∀ items : List α, (items.map (fun item => factor * term item)).sum = factor * (items.map term).sum
  | [] => by change (0 : Rational) = factor * 0; ring1
  | head :: tail => by
      change factor * term head + (tail.map (fun item => factor * term item)).sum =
        factor * (term head + (tail.map term).sum)
      rw [sum_mul_left factor term tail]
      ring1

/-- The charge for a single cover box factors over the two original axis lists. -/
private theorem pairContent_factor (partition : ProductPartition) (box : Box) :
    (partition.vertical.intervals.map fun y =>
      (partition.horizontal.intervals.map fun x =>
        if pairMeets x y box then signedContent x y else 0).sum).sum =
      partition.horizontal.regionLength (horizontalRegion box) *
        partition.vertical.regionLength (verticalRegion box) := by
  let xTerm := fun x : Interval => if x.intersects (horizontalRegion box) then x.signedLength else 0
  let yTerm := fun y : Interval => if y.intersects (verticalRegion box) then y.signedLength else 0
  have rows : ∀ y ∈ partition.vertical.intervals,
      (partition.horizontal.intervals.map fun x =>
        if pairMeets x y box then signedContent x y else 0).sum =
        (partition.horizontal.intervals.map xTerm).sum * yTerm y := by
    intro y _
    exact (sum_congr _ _ partition.horizontal.intervals (fun x _ => indicator_product x y box)).trans
      (sum_mul_right xTerm (yTerm y) partition.horizontal.intervals)
  exact (sum_congr _ _ partition.vertical.intervals rows).trans
    (sum_mul_left (partition.horizontal.intervals.map xTerm).sum yTerm partition.vertical.intervals)

/-- The once-selected original Cartesian parents cost at most the cover occurrence charges.

All original horizontal and vertical cells occur in their retained order. The
cover sum preserves duplicates, closed boundary contact and degenerate boxes. -/
theorem coveredParentContent_le (partition : ProductPartition) (cover : List Box) :
    coveredParentContent partition cover ≤ coverRegionContent partition cover := by
  let term := fun (box : Box) (y x : Interval) =>
    if pairMeets x y box then signedContent x y else 0
  have each : ∀ y ∈ partition.vertical.intervals, ∀ x ∈ partition.horizontal.intervals,
      (if cover.any (pairMeets x y) then signedContent x y else 0) ≤
        (cover.map fun box => term box y x).sum := by
    intro y hy x hx
    apply any_indicator_le cover (pairMeets x y) (signedContent x y)
    exact Arithmetic.mul_nonneg_direct (Interval.signedLength_pos (partition.horizontal.valid x hx)).le
      (Interval.signedLength_pos (partition.vertical.valid y hy)).le
  have bound := sum_le _ _ partition.vertical.intervals (by
    intro y hy
    exact sum_le _ _ partition.horizontal.intervals (fun x hx => each y hy x hx))
  have innerSwap : ∀ y ∈ partition.vertical.intervals,
      (partition.horizontal.intervals.map fun x => (cover.map fun box => term box y x).sum).sum =
      (cover.map fun box => (partition.horizontal.intervals.map fun x => term box y x).sum).sum := by
    intro y _
    exact sum_swap (fun box x => term box y x) cover partition.horizontal.intervals
  have swapRows := sum_congr _ _ partition.vertical.intervals innerSwap
  have swapCover := sum_swap (fun box y =>
    (partition.horizontal.intervals.map fun x => term box y x).sum) cover partition.vertical.intervals
  have factor := sum_congr _ _ cover (fun box _ => pairContent_factor partition box)
  exact bound.trans_eq (swapRows.trans (swapCover.trans factor))

/-- Read an original horizontal interval at a natural index, with a harmless fallback outside its range. -/
@[expose] def horizontalAt (partition : ProductPartition) (index : Nat) : Interval :=
  Purelib.Data.List.getD partition.horizontal.intervals index ⟨0, 0⟩

/-- Read an original vertical interval at a natural index, with a harmless fallback outside its range. -/
@[expose] def verticalAt (partition : ProductPartition) (index : Nat) : Interval :=
  Purelib.Data.List.getD partition.vertical.intervals index ⟨0, 0⟩

/-- Enumerate all pairs of original horizontal and vertical parent indices. -/
@[expose] def parentKeys (partition : ProductPartition) : List (Nat × Nat) :=
  (List.range partition.horizontal.intervals.length).flatMap fun x =>
    (List.range partition.vertical.intervals.length).map fun y => (x, y)

/-- Select original parent indices whose coordinate intervals meet the ordered cover. -/
@[expose] def coveredParentKeys (partition : ProductPartition) (cover : List Box) : List (Nat × Nat) :=
  (parentKeys partition).filter fun key =>
    cover.any (pairMeets (horizontalAt partition key.1) (verticalAt partition key.2))

/-- Reading a bounded original coordinate with a fallback agrees with the optional reading. -/
private theorem getElem?_getD {α : Type} (fallback : α) : ∀ (items : List α) (index : Nat),
    index < items.length → Purelib.Data.List.getElem? items index = some (Purelib.Data.List.getD items index fallback)
  | [], _, bound => False.elim (Nat.not_lt_zero _ bound)
  | _ :: _, 0, _ => rfl
  | _ :: tail, index + 1, bound => getElem?_getD fallback tail index (Nat.lt_of_succ_lt_succ bound)

/-- Parent keys are the ordered product of the original bounded natural coordinates. -/
private theorem parentKeys_eq (partition : ProductPartition) :
    parentKeys partition = Cartesian.productList (List.range partition.horizontal.intervals.length)
      (List.range partition.vertical.intervals.length) := rfl

/-- The original Cartesian parent keys are duplicate-free. -/
private theorem parentKeys_nodup (partition : ProductPartition) : (parentKeys partition).Nodup := by
  rw [parentKeys_eq]
  exact Cartesian.productList_nodup _ _ (Range.Nodup.range_nodup _) (Range.Nodup.range_nodup _)

/-- An original parent key is present exactly when both coordinates are bounded. -/
private theorem mem_parentKeys (partition : ProductPartition) (key : Nat × Nat) :
    key ∈ parentKeys partition ↔
      key.1 < partition.horizontal.intervals.length ∧ key.2 < partition.vertical.intervals.length := by
  rw [parentKeys_eq]
  constructor
  · intro member
    have indices := Cartesian.productList_mem.mp member
    exact ⟨(Range.Basic.mem_range).mp indices.1, (Range.Basic.mem_range).mp indices.2⟩
  · intro bounds
    exact Cartesian.productList_mem.mpr
      ⟨(Range.Basic.mem_range).mpr bounds.1, (Range.Basic.mem_range).mpr bounds.2⟩

/-- Coordinate intersection of two closed boxes excludes every strict separating gap. -/
private theorem not_separated_of_intersections {parent box : Box}
    (x : (horizontalRegion parent).intersects (horizontalRegion box) = true)
    (y : (verticalRegion parent).intersects (verticalRegion box) = true) : ¬parent.Separated box := by
  have xb := (Interval.intersects_iff _ _).mp x
  have yb := (Interval.intersects_iff _ _).mp y
  intro gap
  rcases gap with left | right | below | above
  · exact lt_irrefl _ (left.trans_le xb.2)
  · exact lt_irrefl _ (right.trans_le xb.1)
  · exact lt_irrefl _ (below.trans_le yb.2)
  · exact lt_irrefl _ (above.trans_le yb.1)

/-- The coordinate test agrees with failure of strict separation for closed boxes. -/
private theorem pairMeets_box (parent box : Box) :
    pairMeets (horizontalRegion parent) (verticalRegion parent) box = !(decide (parent.Separated box)) := by
  cases hit : pairMeets (horizontalRegion parent) (verticalRegion parent) box with
  | false =>
      by_cases gap : parent.Separated box
      · rw [decide_eq_true gap]
        rfl
      · have axes := intervals_intersect_of_not_separated gap
        have actual : pairMeets (horizontalRegion parent) (verticalRegion parent) box = true := by
          unfold pairMeets
          rw [axes.1, axes.2]
          rfl
        rw [hit] at actual
        nomatch actual
  | true =>
      have tests : (horizontalRegion parent).intersects (horizontalRegion box) = true ∧
          (verticalRegion parent).intersects (verticalRegion box) = true := by
        change ((horizontalRegion parent).intersects (horizontalRegion box) &&
          (verticalRegion parent).intersects (verticalRegion box)) = true at hit
        cases hx : (horizontalRegion parent).intersects (horizontalRegion box) <;>
          cases hy : (verticalRegion parent).intersects (verticalRegion box)
        all_goals first | exact ⟨rfl, rfl⟩ | (rw [hx, hy] at hit; change false = true at hit; nomatch hit)
      have overlap := not_separated_of_intersections tests.1 tests.2
      rw [decide_eq_false overlap]
      rfl

/-- Coordinate tests and the original closed-box test agree on an ordered cover. -/
private theorem pairMeets_cover (parent : Box) : ∀ cover : List Box,
    cover.any (pairMeets (horizontalRegion parent) (verticalRegion parent)) = meetsCover parent cover
  | [] => rfl
  | box :: tail => by
      change (pairMeets (horizontalRegion parent) (verticalRegion parent) box ||
        tail.any (pairMeets (horizontalRegion parent) (verticalRegion parent))) =
        (!(decide (parent.Separated box)) || meetsCover parent tail)
      rw [pairMeets_box, pairMeets_cover parent tail]

/-- An actual common child selects exactly its original left-parent key. -/
private theorem owner_selected_iff {left right : ProductPartition} (entry : Entry left right) (cover : List Box) :
    (entry.horizontal.val.leftOwner.index, entry.vertical.val.leftOwner.index) ∈ coveredParentKeys left cover ↔
      meetsCover entry.leftParent cover = true := by
  let x := entry.horizontal.val.leftOwner
  let y := entry.vertical.val.leftOwner
  have xBound := index_lt_length_of_getElem? left.horizontal.intervals x.index x.parent x.at_index
  have yBound := index_lt_length_of_getElem? left.vertical.intervals y.index y.parent y.at_index
  have xEqual : x.parent = horizontalAt left x.index := Option.some.inj
    (x.at_index.symm.trans (getElem?_getD (⟨0, 0⟩ : Interval) _ _ xBound))
  have yEqual : y.parent = verticalAt left y.index := Option.some.inj
    (y.at_index.symm.trans (getElem?_getD (⟨0, 0⟩ : Interval) _ _ yBound))
  have keyMember : (x.index, y.index) ∈ parentKeys left :=
    (mem_parentKeys left (x.index, y.index)).mpr ⟨xBound, yBound⟩
  have tests : cover.any (pairMeets (horizontalAt left x.index) (verticalAt left y.index)) =
      meetsCover entry.leftParent cover := by
    rw [← xEqual, ← yEqual]
    exact pairMeets_cover entry.leftParent cover
  constructor
  · intro member
    have selected := (Filter.mem_filter.mp member).2
    exact tests ▸ selected
  · intro selected
    apply Filter.mem_filter.mpr
    exact ⟨keyMember, tests.symm ▸ selected⟩

/-- The original left-parent selection is the concrete filtered key enumeration. -/
private theorem coveredLeftEntries_eq_filter (left right : ProductPartition) (cover : List Box) :
    coveredLeftEntries left right cover = (entries left right).filter (fun entry =>
      decide ((entry.horizontal.val.leftOwner.index, entry.vertical.val.leftOwner.index) ∈
        coveredParentKeys left cover)) := by
  apply Filter.filter_congr
  intro entry
  cases selected : meetsCover entry.leftParent cover with
  | false =>
      have absent : (entry.horizontal.val.leftOwner.index, entry.vertical.val.leftOwner.index) ∉
          coveredParentKeys left cover := by
        intro member
        have impossible := (owner_selected_iff entry cover).mp member
        rw [selected] at impossible
        nomatch impossible
      rw [decide_eq_false absent]
  | true =>
      have member := (owner_selected_iff entry cover).mpr selected
      rw [decide_eq_true member]

/-- Selected actual common children conserve the content of their selected original parent keys. -/
theorem coveredLeftEntries_indexed_content (left right : ProductPartition) (cover : List Box) :
    ((coveredLeftEntries left right cover).map (fun entry => Box.Content.boxContent entry.box)).sum =
      ((coveredParentKeys left cover).map fun key =>
        signedContent (horizontalAt left key.1) (verticalAt left key.2)).sum := by
  rw [coveredLeftEntries_eq_filter]
  apply leftEntries_indexed_content left right (coveredParentKeys left cover)
  · exact Nodup.filter _ (parentKeys_nodup left)
  · intro key member
    have bound := (mem_parentKeys left key).mp (Filter.mem_filter.mp member).1
    exact getElem?_getD (⟨0, 0⟩ : Interval) _ _ bound.1
  · intro key member
    have bound := (mem_parentKeys left key).mp (Filter.mem_filter.mp member).1
    exact getElem?_getD (⟨0, 0⟩ : Interval) _ _ bound.2

/-- Enumerating natural indices and reading with a fallback recovers the original list. -/
private theorem range_getD {α : Type} (fallback : α) : ∀ items : List α,
    (List.range items.length).map (fun index => Purelib.Data.List.getD items index fallback) = items
  | [] => rfl
  | head :: tail => by
      change (List.range (tail.length + 1)).map (fun index =>
        Purelib.Data.List.getD (head :: tail) index fallback) = head :: tail
      rw [Range.Basic.range_succ_eq_map, List.map_cons, Map.map_map]
      change head :: (List.range tail.length).map
        (fun index => Purelib.Data.List.getD tail index fallback) = head :: tail
      rw [range_getD fallback tail]

/-- A finite sum over original bounded indices reads the original ordered values. -/
private theorem sum_range_getD {α : Type} (fallback : α) (items : List α) (value : α → Rational) :
    ((List.range items.length).map (fun index => value (Purelib.Data.List.getD items index fallback))).sum =
      (items.map value).sum := by
  change ((List.range items.length).map (value ∘ fun index =>
    Purelib.Data.List.getD items index fallback)).sum = _
  rw [← Map.map_map, range_getD fallback items]

/-- Summing a filtered occurrence list is the same as summing its zero-masked original list. -/
private theorem filtered_sum {α : Type} (test : α → Bool) (value : α → Rational) : ∀ items : List α,
    ((items.filter test).map value).sum = (items.map fun item => if test item then value item else 0).sum
  | [] => rfl
  | head :: tail => by
      cases selected : test head with
      | false =>
          rw [Filter.filter_cons_of_neg (by rw [selected]; intro impossible; nomatch impossible)]
          rw [List.map_cons, selected]
          change ((tail.filter test).map value).sum = 0 +
            (tail.map fun item => if test item then value item else 0).sum
          rw [filtered_sum test value tail]
          ring1
      | true =>
          rw [Filter.filter_cons_of_pos selected]
          change value head + ((tail.filter test).map value).sum =
            (if test head then value head else 0) +
              (tail.map fun item => if test item then value item else 0).sum
          rw [selected, filtered_sum test value tail]
          rfl

/-- The selected concrete parent-key sum is the original once-selected Cartesian parent sum. -/
theorem coveredParentKeys_content (partition : ProductPartition) (cover : List Box) :
    ((coveredParentKeys partition cover).map fun key =>
      signedContent (horizontalAt partition key.1) (verticalAt partition key.2)).sum =
      coveredParentContent partition cover := by
  let term := fun x y : Interval =>
    if cover.any (pairMeets x y) then signedContent x y else 0
  have rows : ∀ index ∈ List.range partition.horizontal.intervals.length,
      ((List.range partition.vertical.intervals.length).map fun j =>
        term (horizontalAt partition index) (verticalAt partition j)).sum =
      (partition.vertical.intervals.map fun y => term (horizontalAt partition index) y).sum := by
    intro index _
    exact sum_range_getD (⟨0, 0⟩ : Interval) partition.vertical.intervals
      (fun y => term (horizontalAt partition index) y)
  have rowSum := sum_congr _ _ (List.range partition.horizontal.intervals.length) rows
  have outer := sum_range_getD (⟨0, 0⟩ : Interval) partition.horizontal.intervals
    (fun x => (partition.vertical.intervals.map fun y => term x y).sum)
  have swap := sum_swap (fun y x => term x y) partition.vertical.intervals partition.horizontal.intervals
  unfold coveredParentKeys parentKeys
  rw [filtered_sum, flatMap_sum]
  have normalize : ∀ index ∈ List.range partition.horizontal.intervals.length,
      (((List.range partition.vertical.intervals.length).map fun j => (index, j)).map fun key =>
        if cover.any (pairMeets (horizontalAt partition key.1) (verticalAt partition key.2)) then
          signedContent (horizontalAt partition key.1) (verticalAt partition key.2) else 0).sum =
      ((List.range partition.vertical.intervals.length).map fun j =>
        term (horizontalAt partition index) (verticalAt partition j)).sum := by
    intro index _
    rw [Map.map_map]
    rfl
  have first := sum_congr _ _ (List.range partition.horizontal.intervals.length) normalize
  exact first.trans (rowSum.trans (outer.trans swap))

/-- The selected actual common children have exactly their once-selected original parent content. -/
theorem coveredLeftEntries_content (left right : ProductPartition) (cover : List Box) :
    ((coveredLeftEntries left right cover).map (fun entry => Box.Content.boxContent entry.box)).sum =
      coveredParentContent left cover :=
  (coveredLeftEntries_indexed_content left right cover).trans (coveredParentKeys_content left cover)

/-- The actual selected common-child content is bounded by the original cover occurrence charges. -/
theorem coveredLeftEntries_content_le (left right : ProductPartition) (cover : List Box) :
    ((coveredLeftEntries left right cover).map (fun entry => Box.Content.boxContent entry.box)).sum ≤
      coverRegionContent left cover :=
  (coveredLeftEntries_content left right cover).le.trans (coveredParentContent_le left cover)

/-- A retained region length is nonnegative, including for a degenerate region. -/
private theorem regionLength_nonnegative (partition : Normalized) (region : Interval) :
    0 ≤ partition.regionLength region := by
  apply sum_nonnegative _ partition.intervals
  intro interval member
  cases interval.intersects region with
  | false => exact le_rfl
  | true => exact (Interval.signedLength_pos (partition.valid interval member)).le

/-- Mesh fineness bounds the retained cover-region charges by expanded box widths.

Both fineness hypotheses concern the original left-coordinate signed lengths.
Every supplied box must have its endpoints in the unit square; zero-width boxes
and repeated cover occurrences remain valid. -/
theorem coverRegionContent_le_expanded (partition : ProductPartition) (cover : List Box) (radius : Rational)
    (positive : 0 < radius)
    (bounds : ∀ box ∈ cover, 0 ≤ box.xLower ∧ box.xUpper ≤ 1 ∧ 0 ≤ box.yLower ∧ box.yUpper ≤ 1)
    (horizontalFine : ∀ x ∈ partition.horizontal.intervals, x.signedLength < radius)
    (verticalFine : ∀ y ∈ partition.vertical.intervals, y.signedLength < radius) :
    coverRegionContent partition cover ≤ (cover.map fun box =>
      ((horizontalRegion box).signedLength + (radius + radius)) *
        ((verticalRegion box).signedLength + (radius + radius))).sum := by
  apply sum_le _ _ cover
  intro box member
  have unit := bounds box member
  have xBounds : 0 ≤ (horizontalRegion box).start ∧
      (horizontalRegion box).start ≤ (horizontalRegion box).finish ∧
      (horizontalRegion box).finish ≤ 1 := ⟨unit.1, box.x_valid, unit.2.1⟩
  have yBounds : 0 ≤ (verticalRegion box).start ∧
      (verticalRegion box).start ≤ (verticalRegion box).finish ∧
      (verticalRegion box).finish ≤ 1 := ⟨unit.2.2.1, box.y_valid, unit.2.2.2⟩
  have xBound := partition.horizontal.regionLength_le (horizontalRegion box) radius xBounds positive horizontalFine
  have yBound := partition.vertical.regionLength_le (verticalRegion box) radius yBounds positive verticalFine
  have xNonneg : 0 ≤ (horizontalRegion box).signedLength + (radius + radius) := by
    have width : 0 ≤ (horizontalRegion box).signedLength := Arithmetic.sub_nonneg_direct box.x_valid
    have two : 0 ≤ radius + radius := Arithmetic.add_le_add_direct positive.le positive.le
    exact Arithmetic.add_le_add_direct width two
  exact Arithmetic.mul_le_mul_direct xBound yBound (regionLength_nonnegative _ _) xNonneg

/-- The selected actual common children obey the original-coordinate mesh expansion bound.

The right partition remains arbitrary. Each cover occurrence is charged its
own expanded horizontal and vertical widths using the original left mesh. -/
theorem coveredLeftEntries_content_le_expanded (left right : ProductPartition) (cover : List Box)
    (radius : Rational) (positive : 0 < radius)
    (bounds : ∀ box ∈ cover, 0 ≤ box.xLower ∧ box.xUpper ≤ 1 ∧ 0 ≤ box.yLower ∧ box.yUpper ≤ 1)
    (horizontalFine : ∀ x ∈ left.horizontal.intervals, x.signedLength < radius)
    (verticalFine : ∀ y ∈ left.vertical.intervals, y.signedLength < radius) :
    ((coveredLeftEntries left right cover).map (fun entry => Box.Content.boxContent entry.box)).sum ≤
      (cover.map fun box => ((horizontalRegion box).signedLength + (radius + radius)) *
        ((verticalRegion box).signedLength + (radius + radius))).sum :=
  (coveredLeftEntries_content_le left right cover).trans
    (coverRegionContent_le_expanded left cover radius positive bounds horizontalFine verticalFine)

end Purelib.Integration.Box.Common

end
