module
import Purelib.Data.List.Attach
meta import Purelib.Elab.ConstructiveInjectivity
public import Purelib.Integration.Partition.Unit.Common
public import Purelib.Integration.Partition.Length
public import Purelib.Geometry.Rational.Box.Content
public import Purelib.Integration.Box.Refinement
import Purelib.Tactic.Ring
import Purelib.Data.List.Map
import Purelib.Data.List.Flatten
import Purelib.Data.List.Filter
import Purelib.Data.List.Nodup
import Purelib.Data.List.Fold

/-!
# Cartesian common refinement of unit partitions

Each axis retains the common interval refinement of its two original unit
partitions. Cartesian entries keep those interval occurrences and hence both
original indexed interval owners on each axis.
-/

public section

namespace Purelib.Integration.Box.Common

open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Integration.Partition
open Purelib.Integration.Partition.Unit
open Purelib.Geometry.Rational

set_option genInjectivity false in
/-- Two independently retained unit partitions define a Cartesian partition. -/
structure ProductPartition where
  /-- The original horizontal unit partition. -/ horizontal : Normalized
  /-- The original vertical unit partition. -/ vertical : Normalized

constructive_injectivity ProductPartition

/-- Both actual common interval refinements for two Cartesian partitions. -/
@[expose] def axes (left right : ProductPartition) :=
  (Unit.Common.commonRefinement left.horizontal right.horizontal,
   Unit.Common.commonRefinement left.vertical right.vertical)

/-- An actual common interval entry together with its occurrence in the common cache. -/
abbrev AxisEntry (left right : Normalized) :=
  {entry // entry ∈ (Unit.Common.commonRefinement left right).entries}

set_option genInjectivity false in
/-- A Cartesian common child retaining the original interval entries in both axes. -/
structure Entry (left right : ProductPartition) where
  /-- The horizontal child and both original indexed horizontal parents. -/
  horizontal : AxisEntry left.horizontal right.horizontal
  /-- The vertical child and both original indexed vertical parents. -/
  vertical : AxisEntry left.vertical right.vertical

constructive_injectivity Entry

/-- The cached child interval of a common entry is a valid unit interval. -/
theorem axis_valid {left right : Normalized} (entry : AxisEntry left right) :
    entry.val.child.Valid := by
  let common := Unit.Common.commonRefinement left right
  have member : entry.val.child ∈ common.partition.intervals := by
    rw [← common.children_eq]
    exact Map.mem_map.mpr ⟨entry.val, entry.property, rfl⟩
  exact common.partition.valid entry.val.child member

/-- The actual rational box of a retained Cartesian child.

Its endpoints are exactly the two original common child intervals; the
ordering certificates follow from the normalized interval caches. -/
@[expose] def Entry.box {left right : ProductPartition} (entry : Entry left right) : Box :=
  ⟨entry.horizontal.val.child.start, entry.horizontal.val.child.finish,
    entry.vertical.val.child.start, entry.vertical.val.child.finish,
    (axis_valid entry.horizontal).2.1.le, (axis_valid entry.vertical).2.1.le⟩

/-- The original parent retained by an indexed interval owner is valid. -/
theorem owner_valid {partition : Normalized} {child : Interval}
    (owner : Ownership.IntervalOwner partition.intervals child) : owner.parent.Valid :=
  partition.valid owner.parent (mem_of_getElem? _ owner.index owner.parent owner.at_index)

/-- The left input's actual indexed parent box for a common child. -/
@[expose] def Entry.leftParent {left right : ProductPartition} (entry : Entry left right) : Box :=
  ⟨entry.horizontal.val.leftOwner.parent.start, entry.horizontal.val.leftOwner.parent.finish,
    entry.vertical.val.leftOwner.parent.start, entry.vertical.val.leftOwner.parent.finish,
    (owner_valid entry.horizontal.val.leftOwner).2.1.le,
    (owner_valid entry.vertical.val.leftOwner).2.1.le⟩

/-- The right input's actual indexed parent box for a common child. -/
@[expose] def Entry.rightParent {left right : ProductPartition} (entry : Entry left right) : Box :=
  ⟨entry.horizontal.val.rightOwner.parent.start, entry.horizontal.val.rightOwner.parent.finish,
    entry.vertical.val.rightOwner.parent.start, entry.vertical.val.rightOwner.parent.finish,
    (owner_valid entry.horizontal.val.rightOwner).2.1.le,
    (owner_valid entry.vertical.val.rightOwner).2.1.le⟩

/-- Each common box is contained in its original left indexed parent box. -/
theorem Entry.refines_left {left right : ProductPartition} (entry : Entry left right) :
    entry.box.Refines entry.leftParent :=
  ⟨entry.horizontal.val.leftOwner.start_le, entry.horizontal.val.leftOwner.finish_le,
    entry.vertical.val.leftOwner.start_le, entry.vertical.val.leftOwner.finish_le⟩

/-- Each common box is contained in its original right indexed parent box. -/
theorem Entry.refines_right {left right : ProductPartition} (entry : Entry left right) :
    entry.box.Refines entry.rightParent :=
  ⟨entry.horizontal.val.rightOwner.start_le, entry.horizontal.val.rightOwner.finish_le,
    entry.vertical.val.rightOwner.start_le, entry.vertical.val.rightOwner.finish_le⟩

/-- The common intervals belonging to one original interval, in cut order.

The block uses the retained common cuts strictly inside the given original
interval, and retains its original endpoints even when no cuts occur. -/
@[expose] def intervalBlock (fine : Normalized) (parent : Interval) : List Interval :=
  Interval.intervalsBetween parent.start parent.finish
    (fine.cuts.filter (fun value => decide (parent.start < value ∧ value < parent.finish)))

/-- The common axis interval list is exactly the ordered blocks of its left input. -/
theorem left_blocks (left right : Normalized) :
    (Unit.Common.commonRefinement left right).partition.intervals =
      left.intervals.flatMap (intervalBlock (Unit.Common.commonRefinement left right).partition) :=
  left.refinement_blocks _ (fun _ member => Normalized.mem_common_left left right member)

/-- The common axis interval list is exactly the ordered blocks of its right input. -/
theorem right_blocks (left right : Normalized) :
    (Unit.Common.commonRefinement left right).partition.intervals =
      right.intervals.flatMap (intervalBlock (Unit.Common.commonRefinement left right).partition) :=
  right.refinement_blocks _ (fun _ member => Normalized.mem_common_right left right member)

/-- Each original interval's common block has its exact signed length. -/
theorem intervalBlock_length (fine : Normalized) (parent : Interval) :
    Interval.lengthSum (intervalBlock fine parent) = parent.signedLength :=
  (Interval.intervalsBetween_chain parent.start parent.finish _).lengthSum

/-- Select actual common axis entries belonging to one original left index, preserving their order. -/
@[expose] def leftAxisEntries (left right : Normalized) (index : Nat) :
    List (Unit.Common.CommonEntry left right) :=
  (Unit.Common.commonRefinement left right).entries.filter (fun entry => decide (entry.leftOwner.index = index))

/-- Select actual common axis entries belonging to one original right index, preserving their order. -/
@[expose] def rightAxisEntries (left right : Normalized) (index : Nat) :
    List (Unit.Common.CommonEntry left right) :=
  (Unit.Common.commonRefinement left right).entries.filter (fun entry => decide (entry.rightOwner.index = index))

/-- A selected index contributes its child's length; other original parents contribute zero. -/
private theorem selected_length {α : Type} (coarse : Normalized) (parent : Interval)
    (index : Nat) (read : Purelib.Data.List.getElem? coarse.intervals index = some parent)
    (child : α → Interval) (owner : (entry : α) → Ownership.IntervalOwner coarse.intervals (child entry)) :
    ∀ (values : List α), (∀ entry ∈ values, (child entry).Valid) →
      Interval.lengthSum ((values.filter (fun entry => decide ((owner entry).index = index))).map child) =
        (values.map (fun entry => parent.clampedLength (child entry))).sum
  | [], _ => rfl
  | head :: tail, valid => by
      have headValid := valid head (List.Mem.head _)
      have rest := selected_length coarse parent index read child owner tail
        (fun entry member => valid entry (List.Mem.tail head member))
      by_cases selected : (owner head).index = index
      · have equal : (owner head).parent = parent := Option.some.inj
          ((owner head).at_index.symm.trans
            ((congrArg (Purelib.Data.List.getElem? coarse.intervals) selected).trans read))
        have length := (owner head).clamp_child_length headValid
        rw [equal] at length
        change parent.clampedLength (child head) = (child head).signedLength at length
        rw [Filter.filter_cons_of_pos (predicate := fun entry => decide ((owner entry).index = index))
          (decide_eq_true selected)]
        change (child head).signedLength + Interval.lengthSum
          ((tail.filter (fun entry => decide ((owner entry).index = index))).map child) =
          parent.clampedLength (child head) + (tail.map (fun entry => parent.clampedLength (child entry))).sum
        rw [rest, length]
      · have distinct : (owner head).parent ≠ parent := by
          intro equal
          apply selected
          apply Nodup.getElem?_index_injective coarse.intervals_nodup
          · have ownerRead := (owner head).at_index
            rw [equal] at ownerRead
            exact ownerRead
          · exact read
        have zero := (owner head).other_clamped_length headValid parent
          (mem_of_getElem? _ index parent read) distinct
        change parent.clampedLength (child head) = 0 at zero
        rw [Filter.filter_cons_of_neg (predicate := fun entry => decide ((owner entry).index = index))
          (by intro accepted; exact selected (of_decide_eq_true accepted))]
        change Interval.lengthSum ((tail.filter (fun entry => decide ((owner entry).index = index))).map child) =
          parent.clampedLength (child head) + (tail.map (fun entry => parent.clampedLength (child entry))).sum
        rw [rest, zero]
        exact (Purelib.Data.Rat.Fraction.Field.zero_add _).symm

/-- The selected left-axis children have exactly the indexed original parent's signed length. -/
theorem leftAxisEntries_length (left right : Normalized) (index : Nat) (parent : Interval)
    (read : Purelib.Data.List.getElem? left.intervals index = some parent) :
    Interval.lengthSum ((leftAxisEntries left right index).map Unit.Common.CommonEntry.child) =
      parent.signedLength := by
  let common := Unit.Common.commonRefinement left right
  have valid : ∀ entry ∈ common.entries, entry.child.Valid := by
    intro entry member
    apply common.partition.valid
    rw [← common.children_eq]
    exact Map.mem_map.mpr ⟨entry, member, rfl⟩
  have sum := selected_length left parent index read Unit.Common.CommonEntry.child
    (fun entry => entry.leftOwner) common.entries valid
  change Interval.lengthSum ((leftAxisEntries left right index).map Unit.Common.CommonEntry.child) = _ at sum
  change Interval.lengthSum _ = (common.entries.map (parent.clampedLength ∘ Unit.Common.CommonEntry.child)).sum at sum
  rw [← Map.map_map, common.children_eq] at sum
  exact sum.trans (common.partition.clampedLength_sum_of_bounds parent
    (left.valid parent (mem_of_getElem? _ index parent read)).1
    (left.valid parent (mem_of_getElem? _ index parent read)).2.1.le
    (left.valid parent (mem_of_getElem? _ index parent read)).2.2)

/-- The selected right-axis children have exactly the indexed original parent's signed length. -/
theorem rightAxisEntries_length (left right : Normalized) (index : Nat) (parent : Interval)
    (read : Purelib.Data.List.getElem? right.intervals index = some parent) :
    Interval.lengthSum ((rightAxisEntries left right index).map Unit.Common.CommonEntry.child) =
      parent.signedLength := by
  let common := Unit.Common.commonRefinement left right
  have valid : ∀ entry ∈ common.entries, entry.child.Valid := by
    intro entry member
    apply common.partition.valid
    rw [← common.children_eq]
    exact Map.mem_map.mpr ⟨entry, member, rfl⟩
  have sum := selected_length right parent index read Unit.Common.CommonEntry.child
    (fun entry => entry.rightOwner) common.entries valid
  change Interval.lengthSum ((rightAxisEntries left right index).map Unit.Common.CommonEntry.child) = _ at sum
  change Interval.lengthSum _ = (common.entries.map (parent.clampedLength ∘ Unit.Common.CommonEntry.child)).sum at sum
  rw [← Map.map_map, common.children_eq] at sum
  exact sum.trans (common.partition.clampedLength_sum_of_bounds parent
    (right.valid parent (mem_of_getElem? _ index parent read)).1
    (right.valid parent (mem_of_getElem? _ index parent read)).2.1.le
    (right.valid parent (mem_of_getElem? _ index parent read)).2.2)

/-- The signed product of two displayed interval lengths. -/
@[expose] def signedContent (horizontal vertical : Interval) : Rational :=
  horizontal.signedLength * vertical.signedLength

/-- Sum signed products along one row of horizontal intervals. -/
@[expose] def signedRow (vertical : Interval) : List Interval → Rational
  | [] => 0
  | horizontal :: tail => signedContent horizontal vertical + signedRow vertical tail

/-- Sum signed products row by row, preserving both original interval orders. -/
@[expose] def signedGrid (horizontal : List Interval) : List Interval → Rational
  | [] => 0
  | vertical :: tail => signedRow vertical horizontal + signedGrid horizontal tail

/-- A row's signed content is its horizontal length sum times its vertical length. -/
theorem signedRow_eq (vertical : Interval) : ∀ horizontal,
    signedRow vertical horizontal = Interval.lengthSum horizontal * vertical.signedLength
  | [] => by
      change (0 : Rational) = 0 * vertical.signedLength
      ring1
  | head :: tail => by
      change head.signedLength * vertical.signedLength + signedRow vertical tail =
        (head.signedLength + Interval.lengthSum tail) * vertical.signedLength
      rw [signedRow_eq vertical tail]
      ring1

/-- Row-major signed content factors into the two original interval length sums. -/
theorem signedGrid_eq (horizontal : List Interval) : ∀ vertical,
    signedGrid horizontal vertical = Interval.lengthSum horizontal * Interval.lengthSum vertical
  | [] => by
      change (0 : Rational) = Interval.lengthSum horizontal * 0
      ring1
  | head :: tail => by
      change signedRow head horizontal + signedGrid horizontal tail =
        Interval.lengthSum horizontal * (head.signedLength + Interval.lengthSum tail)
      rw [signedRow_eq, signedGrid_eq horizontal tail]
      ring1

/-- The product of two actual common cut blocks conserves the original signed rectangle content. -/
theorem block_signedContent (horizontal vertical : Normalized) (x y : Interval) :
    signedGrid (intervalBlock horizontal x) (intervalBlock vertical y) = signedContent x y := by
  rw [signedGrid_eq, intervalBlock_length, intervalBlock_length]
  rfl

/-- The actual left-indexed axis groups have the exact signed content of their original box. -/
theorem leftIndexed_signedContent (left right : ProductPartition) (xIndex yIndex : Nat)
    (x y : Interval) (xRead : Purelib.Data.List.getElem? left.horizontal.intervals xIndex = some x)
    (yRead : Purelib.Data.List.getElem? left.vertical.intervals yIndex = some y) :
    signedGrid ((leftAxisEntries left.horizontal right.horizontal xIndex).map Unit.Common.CommonEntry.child)
      ((leftAxisEntries left.vertical right.vertical yIndex).map Unit.Common.CommonEntry.child) =
        signedContent x y := by
  rw [signedGrid_eq, leftAxisEntries_length _ _ _ _ xRead, leftAxisEntries_length _ _ _ _ yRead]
  rfl

/-- The actual right-indexed axis groups have the exact signed content of their original box. -/
theorem rightIndexed_signedContent (left right : ProductPartition) (xIndex yIndex : Nat)
    (x y : Interval) (xRead : Purelib.Data.List.getElem? right.horizontal.intervals xIndex = some x)
    (yRead : Purelib.Data.List.getElem? right.vertical.intervals yIndex = some y) :
    signedGrid ((rightAxisEntries left.horizontal right.horizontal xIndex).map Unit.Common.CommonEntry.child)
      ((rightAxisEntries left.vertical right.vertical yIndex).map Unit.Common.CommonEntry.child) =
        signedContent x y := by
  rw [signedGrid_eq, rightAxisEntries_length _ _ _ _ xRead, rightAxisEntries_length _ _ _ _ yRead]
  rfl

/-- Every retained child's nonnegative box content is its signed interval product. -/
theorem Entry.boxContent_eq {left right : ProductPartition} (entry : Entry left right) :
    Box.Content.boxContent entry.box = signedContent entry.horizontal.val.child entry.vertical.val.child :=
  (rfl)

/-- Enumerate common children in row-major order, with horizontal entries varying first. -/
@[expose] def entries (left right : ProductPartition) : List (Entry left right) :=
  (Unit.Common.commonRefinement left.vertical right.vertical).entries.attach.flatMap fun vertical =>
    (Unit.Common.commonRefinement left.horizontal right.horizontal).entries.attach.map fun horizontal =>
      ⟨horizontal, vertical⟩

/-- Select the row-major actual children of an indexed left parent box. -/
@[expose] def leftChildren (left right : ProductPartition) (xIndex yIndex : Nat) : List (Entry left right) :=
  (entries left right).filter fun entry =>
    decide (entry.horizontal.val.leftOwner.index = xIndex ∧ entry.vertical.val.leftOwner.index = yIndex)

/-- Select the row-major actual children of an indexed right parent box. -/
@[expose] def rightChildren (left right : ProductPartition) (xIndex yIndex : Nat) : List (Entry left right) :=
  (entries left right).filter fun entry =>
    decide (entry.horizontal.val.rightOwner.index = xIndex ∧ entry.vertical.val.rightOwner.index = yIndex)

/-- Filtering a mapped row factors its two independent Boolean selections. -/
private theorem filter_row {α β γ : Type} (make : α → β → γ) (test : γ → Bool)
    (horizontal : α → Bool) (vertical : β → Bool)
    (test_eq : ∀ x y, test (make x y) = (horizontal x && vertical y))
    (y : β) : ∀ xs : List α,
      ((xs.map fun x => make x y).filter test) =
        if vertical y then (xs.filter horizontal).map (fun x => make x y) else []
  | [] => by cases vertical y <;> rfl
  | head :: tail => by
      have rest := filter_row make test horizontal vertical test_eq y tail
      rw [List.map_cons, Filter.filter_cons, Filter.filter_cons, test_eq]
      cases hy : vertical y with
      | false =>
          rw [hy] at rest
          cases hx : horizontal head <;> exact rest
      | true =>
          rw [hy] at rest
          cases hx : horizontal head with
          | false => exact rest
          | true => exact congrArg (List.cons (make head y)) rest

/-- Filtering a row-major product preserves the selected axis order and multiplicity. -/
private theorem filter_product {α β γ : Type} (make : α → β → γ) (test : γ → Bool)
    (horizontal : α → Bool) (vertical : β → Bool)
    (test_eq : ∀ x y, test (make x y) = (horizontal x && vertical y))
    (xs : List α) : ∀ ys : List β,
      ((ys.flatMap fun y => xs.map fun x => make x y).filter test) =
        (ys.filter vertical).flatMap (fun y => (xs.filter horizontal).map (fun x => make x y))
  | [] => rfl
  | head :: tail => by
      rw [Flatten.flatMap_cons, Filter.filter_append, filter_row make test horizontal vertical test_eq,
        Filter.filter_cons, filter_product make test horizontal vertical test_eq xs tail]
      cases selected : vertical head <;> rfl

/-- Conjunction decisions factor into their two independently decided Boolean values. -/
private theorem decide_conjunction (p q : Prop) [Decidable p] [Decidable q] :
    decide (p ∧ q) = (decide p && decide q) := by
  by_cases hp : p
  · by_cases hq : q
    · rw [decide_eq_true ⟨hp, hq⟩, decide_eq_true hp, decide_eq_true hq]
      rfl
    · rw [decide_eq_false (fun both => hq both.2), decide_eq_true hp, decide_eq_false hq]
      rfl
  · by_cases hq : q
    · rw [decide_eq_false (fun both => hp both.1), decide_eq_false hp, decide_eq_true hq]
      rfl
    · rw [decide_eq_false (fun both => hp both.1), decide_eq_false hp, decide_eq_false hq]
      rfl

/-- The left-parent group is the row-major product of its two retained indexed axis groups. -/
theorem leftChildren_product (left right : ProductPartition) (xIndex yIndex : Nat) :
    leftChildren left right xIndex yIndex =
      (((Unit.Common.commonRefinement left.vertical right.vertical).entries.attach).filter
        (fun y => decide (y.val.leftOwner.index = yIndex))).flatMap (fun y =>
          (((Unit.Common.commonRefinement left.horizontal right.horizontal).entries.attach).filter
            (fun x => decide (x.val.leftOwner.index = xIndex))).map (fun x => ⟨x, y⟩)) := by
  apply filter_product (fun x y => ⟨x, y⟩)
    (fun entry : Entry left right =>
      decide (entry.horizontal.val.leftOwner.index = xIndex ∧ entry.vertical.val.leftOwner.index = yIndex))
    (fun x => decide (x.val.leftOwner.index = xIndex)) (fun y => decide (y.val.leftOwner.index = yIndex))
  intro x y
  exact decide_conjunction _ _

/-- The right-parent group is the row-major product of its two retained indexed axis groups. -/
theorem rightChildren_product (left right : ProductPartition) (xIndex yIndex : Nat) :
    rightChildren left right xIndex yIndex =
      (((Unit.Common.commonRefinement left.vertical right.vertical).entries.attach).filter
        (fun y => decide (y.val.rightOwner.index = yIndex))).flatMap (fun y =>
          (((Unit.Common.commonRefinement left.horizontal right.horizontal).entries.attach).filter
            (fun x => decide (x.val.rightOwner.index = xIndex))).map (fun x => ⟨x, y⟩)) := by
  apply filter_product (fun x y => ⟨x, y⟩)
    (fun entry : Entry left right =>
      decide (entry.horizontal.val.rightOwner.index = xIndex ∧ entry.vertical.val.rightOwner.index = yIndex))
    (fun x => decide (x.val.rightOwner.index = xIndex)) (fun y => decide (y.val.rightOwner.index = yIndex))
  intro x y
  exact decide_conjunction _ _

/-- Mapping commutes with a Boolean filter pulled back along the mapped function. -/
private theorem filter_map_direct {α β : Type} (f : α → β) (test : β → Bool) : ∀ values : List α,
    (values.map f).filter test = (values.filter (fun value => test (f value))).map f
  | [] => rfl
  | head :: tail => by
      have rest := filter_map_direct f test tail
      rw [List.map_cons, Filter.filter_cons, Filter.filter_cons]
      cases selected : test (f head) with
      | false => exact rest
      | true => exact congrArg (List.cons (f head)) rest

/-- Filtering an attachment and erasing membership proofs returns the original filtered list. -/
private theorem filter_attach_readback {α : Type} (values : List α) (test : α → Bool) :
    (values.attach.filter (fun value => test value.val)).map Subtype.val = values.filter test := by
  have retained := filter_map_direct Subtype.val test values.attach
  rw [Data.List.attach_map_subtype_val] at retained
  exact retained.symm

/-- Read the original child intervals from the selected attached axis entries. -/
private theorem selected_axis_readback {left right : Normalized}
    (values : List (Unit.Common.CommonEntry left right)) (test : Unit.Common.CommonEntry left right → Bool) :
    ((values.attach.filter (fun value => test value.val)).map (fun value => value.val.child)) =
      (values.filter test).map Unit.Common.CommonEntry.child := by
  change ((values.attach.filter (fun value => test value.val)).map
    (Unit.Common.CommonEntry.child ∘ Subtype.val)) = _
  rw [← Map.map_map, filter_attach_readback]

/-- A mapped Cartesian row sums to the signed row of its original interval readings. -/
private theorem product_row_sum {α β γ : Type} (make : α → β → γ) (read : γ → Rational)
    (xInterval : α → Interval) (yInterval : β → Interval)
    (read_eq : ∀ x y, read (make x y) = signedContent (xInterval x) (yInterval y))
    (y : β) : ∀ xs : List α,
      ((xs.map fun x => make x y).map read).sum = signedRow (yInterval y) (xs.map xInterval)
  | [] => rfl
  | head :: tail => by
      change read (make head y) + ((tail.map fun x => make x y).map read).sum =
        signedContent (xInterval head) (yInterval y) + signedRow (yInterval y) (tail.map xInterval)
      rw [read_eq, product_row_sum make read xInterval yInterval read_eq y tail]

/-- A mapped row-major product sums to the signed grid of its original interval readings. -/
private theorem product_sum {α β γ : Type} (make : α → β → γ) (read : γ → Rational)
    (xInterval : α → Interval) (yInterval : β → Interval)
    (read_eq : ∀ x y, read (make x y) = signedContent (xInterval x) (yInterval y))
    (xs : List α) : ∀ ys : List β,
      ((ys.flatMap fun y => xs.map fun x => make x y).map read).sum =
        signedGrid (xs.map xInterval) (ys.map yInterval)
  | [] => rfl
  | head :: tail => by
      change (((xs.map fun x => make x head) ++
        (tail.flatMap fun y => xs.map fun x => make x y)).map read).sum =
          signedRow (yInterval head) (xs.map xInterval) + signedGrid (xs.map xInterval) (tail.map yInterval)
      rw [Map.map_append, Fold.sum_append Purelib.Data.Rat.Fraction.Field.zero_add
        Purelib.Data.Rat.Fraction.Field.add_assoc,
        product_row_sum make read xInterval yInterval read_eq head xs,
        product_sum make read xInterval yInterval read_eq xs tail]

/-- The exact contents of actual left-group boxes sum to their indexed parent rectangle. -/
theorem leftChildren_content (left right : ProductPartition) (xIndex yIndex : Nat) (x y : Interval)
    (xRead : Purelib.Data.List.getElem? left.horizontal.intervals xIndex = some x)
    (yRead : Purelib.Data.List.getElem? left.vertical.intervals yIndex = some y) :
    ((leftChildren left right xIndex yIndex).map (fun entry => Box.Content.boxContent entry.box)).sum =
      signedContent x y := by
  let xs : List (AxisEntry left.horizontal right.horizontal) :=
    ((Unit.Common.commonRefinement left.horizontal right.horizontal).entries.attach).filter
      (fun entry => decide (entry.val.leftOwner.index = xIndex))
  let ys : List (AxisEntry left.vertical right.vertical) :=
    ((Unit.Common.commonRefinement left.vertical right.vertical).entries.attach).filter
      (fun entry => decide (entry.val.leftOwner.index = yIndex))
  have factor := product_sum
    (fun (a : AxisEntry left.horizontal right.horizontal) (b : AxisEntry left.vertical right.vertical) =>
      (⟨a, b⟩ : Entry left right))
    (fun entry : Entry left right => Box.Content.boxContent entry.box)
    (fun a => a.val.child) (fun b => b.val.child)
    (fun a b => Entry.boxContent_eq (⟨a, b⟩ : Entry left right)) xs ys
  have xChildren := selected_axis_readback
    (Unit.Common.commonRefinement left.horizontal right.horizontal).entries
    (fun entry => decide (entry.leftOwner.index = xIndex))
  have yChildren := selected_axis_readback
    (Unit.Common.commonRefinement left.vertical right.vertical).entries
    (fun entry => decide (entry.leftOwner.index = yIndex))
  change xs.map (fun entry => entry.val.child) =
    (leftAxisEntries left.horizontal right.horizontal xIndex).map Unit.Common.CommonEntry.child at xChildren
  change ys.map (fun entry => entry.val.child) =
    (leftAxisEntries left.vertical right.vertical yIndex).map Unit.Common.CommonEntry.child at yChildren
  rw [leftChildren_product]
  change ((ys.flatMap fun b => xs.map fun a => (⟨a, b⟩ : Entry left right)).map
    (fun entry => Box.Content.boxContent entry.box)).sum = _
  exact factor.trans ((congrArg₂ signedGrid xChildren yChildren).trans
    (leftIndexed_signedContent left right xIndex yIndex x y xRead yRead))

/-- The exact contents of actual right-group boxes sum to their indexed parent rectangle. -/
theorem rightChildren_content (left right : ProductPartition) (xIndex yIndex : Nat) (x y : Interval)
    (xRead : Purelib.Data.List.getElem? right.horizontal.intervals xIndex = some x)
    (yRead : Purelib.Data.List.getElem? right.vertical.intervals yIndex = some y) :
    ((rightChildren left right xIndex yIndex).map (fun entry => Box.Content.boxContent entry.box)).sum =
      signedContent x y := by
  let xs : List (AxisEntry left.horizontal right.horizontal) :=
    ((Unit.Common.commonRefinement left.horizontal right.horizontal).entries.attach).filter
      (fun entry => decide (entry.val.rightOwner.index = xIndex))
  let ys : List (AxisEntry left.vertical right.vertical) :=
    ((Unit.Common.commonRefinement left.vertical right.vertical).entries.attach).filter
      (fun entry => decide (entry.val.rightOwner.index = yIndex))
  have factor := product_sum
    (fun (a : AxisEntry left.horizontal right.horizontal) (b : AxisEntry left.vertical right.vertical) =>
      (⟨a, b⟩ : Entry left right))
    (fun entry : Entry left right => Box.Content.boxContent entry.box)
    (fun a => a.val.child) (fun b => b.val.child)
    (fun a b => Entry.boxContent_eq (⟨a, b⟩ : Entry left right)) xs ys
  have xChildren := selected_axis_readback
    (Unit.Common.commonRefinement left.horizontal right.horizontal).entries
    (fun entry => decide (entry.rightOwner.index = xIndex))
  have yChildren := selected_axis_readback
    (Unit.Common.commonRefinement left.vertical right.vertical).entries
    (fun entry => decide (entry.rightOwner.index = yIndex))
  change xs.map (fun entry => entry.val.child) =
    (rightAxisEntries left.horizontal right.horizontal xIndex).map Unit.Common.CommonEntry.child at xChildren
  change ys.map (fun entry => entry.val.child) =
    (rightAxisEntries left.vertical right.vertical yIndex).map Unit.Common.CommonEntry.child at yChildren
  rw [rightChildren_product]
  change ((ys.flatMap fun b => xs.map fun a => (⟨a, b⟩ : Entry left right)).map
    (fun entry => Box.Content.boxContent entry.box)).sum = _
  exact factor.trans ((congrArg₂ signedGrid xChildren yChildren).trans
    (rightIndexed_signedContent left right xIndex yIndex x y xRead yRead))

/-- Construct an original indexed parent box from its two retained interval readings. -/
@[expose] def parentBox (partition : ProductPartition) (xIndex yIndex : Nat) (x y : Interval)
    (xRead : Purelib.Data.List.getElem? partition.horizontal.intervals xIndex = some x)
    (yRead : Purelib.Data.List.getElem? partition.vertical.intervals yIndex = some y) : Box :=
  ⟨x.start, x.finish, y.start, y.finish,
    (partition.horizontal.valid x (mem_of_getElem? _ xIndex x xRead)).2.1.le,
    (partition.vertical.valid y (mem_of_getElem? _ yIndex y yRead)).2.1.le⟩

/-- The left group's box contents sum to the actual indexed parent box content. -/
theorem leftChildren_parentContent (left right : ProductPartition) (xIndex yIndex : Nat) (x y : Interval)
    (xRead : Purelib.Data.List.getElem? left.horizontal.intervals xIndex = some x)
    (yRead : Purelib.Data.List.getElem? left.vertical.intervals yIndex = some y) :
    ((leftChildren left right xIndex yIndex).map (fun entry => Box.Content.boxContent entry.box)).sum =
      Box.Content.boxContent (parentBox left xIndex yIndex x y xRead yRead) :=
  leftChildren_content left right xIndex yIndex x y xRead yRead

/-- The right group's box contents sum to the actual indexed parent box content. -/
theorem rightChildren_parentContent (left right : ProductPartition) (xIndex yIndex : Nat) (x y : Interval)
    (xRead : Purelib.Data.List.getElem? right.horizontal.intervals xIndex = some x)
    (yRead : Purelib.Data.List.getElem? right.vertical.intervals yIndex = some y) :
    ((rightChildren left right xIndex yIndex).map (fun entry => Box.Content.boxContent entry.box)).sum =
      Box.Content.boxContent (parentBox right xIndex yIndex x y xRead yRead) :=
  rightChildren_content left right xIndex yIndex x y xRead yRead

/-- The conserved total content of a left-indexed group is nonnegative. -/
theorem leftChildren_content_nonnegative (left right : ProductPartition) (xIndex yIndex : Nat) (x y : Interval)
    (xRead : Purelib.Data.List.getElem? left.horizontal.intervals xIndex = some x)
    (yRead : Purelib.Data.List.getElem? left.vertical.intervals yIndex = some y) :
    0 ≤ ((leftChildren left right xIndex yIndex).map (fun entry => Box.Content.boxContent entry.box)).sum := by
  rw [leftChildren_parentContent left right xIndex yIndex x y xRead yRead]
  exact Box.Content.boxContent_nonneg _

/-- The conserved total content of a right-indexed group is nonnegative. -/
theorem rightChildren_content_nonnegative (left right : ProductPartition) (xIndex yIndex : Nat) (x y : Interval)
    (xRead : Purelib.Data.List.getElem? right.horizontal.intervals xIndex = some x)
    (yRead : Purelib.Data.List.getElem? right.vertical.intervals yIndex = some y) :
    0 ≤ ((rightChildren left right xIndex yIndex).map (fun entry => Box.Content.boxContent entry.box)).sum := by
  rw [rightChildren_parentContent left right xIndex yIndex x y xRead yRead]
  exact Box.Content.boxContent_nonneg _

/-- Convert a left indexed common-box group into a same-range integration split.

The original integration cell must retain the same indexed parent box; its
value range is reused on every actual common child. -/
@[expose] def leftSameRangeSplit (left right : ProductPartition) (xIndex yIndex : Nat) (x y : Interval)
    (xRead : Purelib.Data.List.getElem? left.horizontal.intervals xIndex = some x)
    (yRead : Purelib.Data.List.getElem? left.vertical.intervals yIndex = some y)
    (parent : Box.Cell.BoxIntegrationCell)
    (parent_eq : parent.box = parentBox left xIndex yIndex x y xRead yRead) :
    Box.Refinement.BoxIntegrationSplit parent :=
  Box.Refinement.sameRangeSplit parent ((leftChildren left right xIndex yIndex).map Entry.box) (by
    rw [Map.map_map]
    exact (leftChildren_parentContent left right xIndex yIndex x y xRead yRead).trans
      (congrArg Box.Content.boxContent parent_eq.symm))

/-- Convert a right indexed common-box group into a same-range integration split. -/
@[expose] def rightSameRangeSplit (left right : ProductPartition) (xIndex yIndex : Nat) (x y : Interval)
    (xRead : Purelib.Data.List.getElem? right.horizontal.intervals xIndex = some x)
    (yRead : Purelib.Data.List.getElem? right.vertical.intervals yIndex = some y)
    (parent : Box.Cell.BoxIntegrationCell)
    (parent_eq : parent.box = parentBox right xIndex yIndex x y xRead yRead) :
    Box.Refinement.BoxIntegrationSplit parent :=
  Box.Refinement.sameRangeSplit parent ((rightChildren left right xIndex yIndex).map Entry.box) (by
    rw [Map.map_map]
    exact (rightChildren_parentContent left right xIndex yIndex x y xRead yRead).trans
      (congrArg Box.Content.boxContent parent_eq.symm))

/-- The left group contains precisely the original common entries with the two requested parent indices. -/
theorem mem_leftChildren {left right : ProductPartition} {xIndex yIndex : Nat} {entry : Entry left right} :
    entry ∈ leftChildren left right xIndex yIndex ↔
      entry ∈ entries left right ∧ entry.horizontal.val.leftOwner.index = xIndex ∧
        entry.vertical.val.leftOwner.index = yIndex := by
  constructor
  · intro member
    have facts := Filter.mem_filter.mp member
    exact ⟨facts.1, of_decide_eq_true facts.2⟩
  · rintro ⟨member, horizontal, vertical⟩
    exact Filter.mem_filter.mpr ⟨member, decide_eq_true ⟨horizontal, vertical⟩⟩

/-- The right group contains precisely the original common entries with the two requested parent indices. -/
theorem mem_rightChildren {left right : ProductPartition} {xIndex yIndex : Nat} {entry : Entry left right} :
    entry ∈ rightChildren left right xIndex yIndex ↔
      entry ∈ entries left right ∧ entry.horizontal.val.rightOwner.index = xIndex ∧
        entry.vertical.val.rightOwner.index = yIndex := by
  constructor
  · intro member
    have facts := Filter.mem_filter.mp member
    exact ⟨facts.1, of_decide_eq_true facts.2⟩
  · rintro ⟨member, horizontal, vertical⟩
    exact Filter.mem_filter.mpr ⟨member, decide_eq_true ⟨horizontal, vertical⟩⟩

/-- Every child selected for a left indexed box retains exactly that original parent box. -/
theorem leftChildren_parent (left right : ProductPartition) (xIndex yIndex : Nat) (x y : Interval)
    (xRead : Purelib.Data.List.getElem? left.horizontal.intervals xIndex = some x)
    (yRead : Purelib.Data.List.getElem? left.vertical.intervals yIndex = some y)
    (entry : Entry left right) (member : entry ∈ leftChildren left right xIndex yIndex) :
    entry.leftParent = parentBox left xIndex yIndex x y xRead yRead := by
  have indices := (mem_leftChildren.mp member).2
  have xParent : entry.horizontal.val.leftOwner.parent = x := Option.some.inj
    (entry.horizontal.val.leftOwner.at_index.symm.trans
      ((congrArg (Purelib.Data.List.getElem? left.horizontal.intervals) indices.1).trans xRead))
  have yParent : entry.vertical.val.leftOwner.parent = y := Option.some.inj
    (entry.vertical.val.leftOwner.at_index.symm.trans
      ((congrArg (Purelib.Data.List.getElem? left.vertical.intervals) indices.2).trans yRead))
  apply Box.ext
  · exact congrArg Interval.start xParent
  · exact congrArg Interval.finish xParent
  · exact congrArg Interval.start yParent
  · exact congrArg Interval.finish yParent

/-- Every child selected for a right indexed box retains exactly that original parent box. -/
theorem rightChildren_parent (left right : ProductPartition) (xIndex yIndex : Nat) (x y : Interval)
    (xRead : Purelib.Data.List.getElem? right.horizontal.intervals xIndex = some x)
    (yRead : Purelib.Data.List.getElem? right.vertical.intervals yIndex = some y)
    (entry : Entry left right) (member : entry ∈ rightChildren left right xIndex yIndex) :
    entry.rightParent = parentBox right xIndex yIndex x y xRead yRead := by
  have indices := (mem_rightChildren.mp member).2
  have xParent : entry.horizontal.val.rightOwner.parent = x := Option.some.inj
    (entry.horizontal.val.rightOwner.at_index.symm.trans
      ((congrArg (Purelib.Data.List.getElem? right.horizontal.intervals) indices.1).trans xRead))
  have yParent : entry.vertical.val.rightOwner.parent = y := Option.some.inj
    (entry.vertical.val.rightOwner.at_index.symm.trans
      ((congrArg (Purelib.Data.List.getElem? right.vertical.intervals) indices.2).trans yRead))
  apply Box.ext
  · exact congrArg Interval.start xParent
  · exact congrArg Interval.finish xParent
  · exact congrArg Interval.start yParent
  · exact congrArg Interval.finish yParent

/-- Read the actual rational boxes in the retained row-major order. -/
@[expose] def boxes (left right : ProductPartition) : List Box :=
  (entries left right).map Entry.box

end Purelib.Integration.Box.Common

end
