module

public import Purelib.Geometry.Space.Box.Partition
import Purelib.Data.List.Append
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.QuotientFreeOmega

/-! # Common refinement of stored spatial box partitions

Restrict the second cut tree to every original leaf of the first. Each output
leaf reads its actual bounded parent in each original ordered enumeration.
-/

namespace Purelib.Geometry.Space.Box.Partition

open Purelib.Data.List
open Purelib.Data.Rat.Fraction.Order

variable {box region coverBox : Box}

/-- Every actual output leaf reads a bounded enclosing original leaf in the supplied original partition. -/
public abbrev LeafParents (partition : region.Partition) (original : box.Partition) :=
  (leaf : Fin partition.leaves.length) →
    { index : Fin original.leaves.length // (partition.leaves.get leaf).Refines (original.leaves.get index) }

/-- Restrict the direct original parent map to the side of a split indexed by its lower child. -/
private def intoBelow {cut : Cut box} {below : cut.below.Partition} (above : cut.above.Partition)
    {partition : region.Partition} (parents : LeafParents partition below) :
    LeafParents partition (.split cut below above) := fun leaf => by
  let original := parents leaf
  have length : original.val.val < (below.leaves ++ above.leaves).length := by
    rw [Append.length_append]
    exact Nat.lt_of_lt_of_le original.val.isLt (Nat.le_add_right _ _)
  refine ⟨⟨original.val.val, length⟩, ?_⟩
  change (partition.leaves.get leaf).Refines ((below.leaves ++ above.leaves)[original.val.val]'length)
  rw [Append.getElem_append_left below.leaves above.leaves original.val.val original.val.isLt length]
  exact original.property

/-- Shift a retained upper-child original leaf into the actual enclosing original leaf bank. -/
private def intoAbove {cut : Cut box} (below : cut.below.Partition) {above : cut.above.Partition}
    {partition : region.Partition} (parents : LeafParents partition above) :
    LeafParents partition (.split cut below above) := fun leaf => by
  let original := parents leaf
  have length : below.leaves.length + original.val.val < (below.leaves ++ above.leaves).length := by
    rw [Append.length_append]
    exact Nat.add_lt_add_left original.val.isLt _
  refine ⟨⟨below.leaves.length + original.val.val, length⟩, ?_⟩
  change (partition.leaves.get leaf).Refines ((below.leaves ++ above.leaves)[below.leaves.length + original.val.val])
  rw [Append.getElem_append_right below.leaves above.leaves original.val.val original.val.isLt length]
  exact original.property

/-- Combine the actual parent readbacks of the two children of an output split. -/
private def joinParents {cut : Cut region} {below : cut.below.Partition} {above : cut.above.Partition}
    {original : box.Partition} (first : LeafParents below original) (last : LeafParents above original) :
    LeafParents (.split cut below above) original := fun index => by
  have bounded : index.val < (below.leaves ++ above.leaves).length := index.isLt
  if before : index.val < below.leaves.length then
    let original := first ⟨index.val, before⟩
    refine ⟨original.val, ?_⟩
    change ((below.leaves ++ above.leaves)[index.val]'bounded).Refines _
    rw [Append.getElem_append_left below.leaves above.leaves index.val before bounded]
    exact original.property
  else
    have after : index.val - below.leaves.length < above.leaves.length := by
      rw [Append.length_append] at bounded
      omega0
    let localIndex : Fin above.leaves.length := ⟨index.val - below.leaves.length, after⟩
    let original := last localIndex
    have offset : index.val = below.leaves.length + localIndex.val := by
      dsimp only [localIndex]
      omega0
    refine ⟨original.val, ?_⟩
    change ((below.leaves ++ above.leaves)[index.val]'bounded).Refines _
    have shifted : below.leaves.length + localIndex.val < (below.leaves ++ above.leaves).length := offset ▸ bounded
    have found : (below.leaves ++ above.leaves)[index.val]'bounded = above.leaves.get localIndex :=
      (getElem_congr rfl offset bounded).trans
        (Append.getElem_append_right below.leaves above.leaves localIndex.val localIndex.isLt shifted)
    rw [found]
    exact original.property

/-- Use the single original leaf when that leaf is the enclosing original box. -/
private def inLeaf (partition : region.Partition) (contained : region.Refines box) :
    LeafParents partition (.leaf box) := fun index =>
  ⟨⟨0, Nat.zero_lt_succ _⟩, (partition.leaf_refines (List.getElem_mem index.isLt)).trans contained⟩

/-- A subbox ending before the cut remains inside the same original lower child. -/
private theorem fitsBelow (contained : region.Refines box) (cut : Cut box)
    (before : (region.axis cut.direction).upper ≤ cut.value) : region.Refines cut.below := by
  intro axis
  change (cut.below.axis axis).lower ≤ (region.axis axis).lower ∧
    (region.axis axis).upper ≤ (cut.below.axis axis).upper
  rw [← cut.below.endpoint_lower axis, ← cut.below.endpoint_upper axis, cut.below_endpoint, cut.below_endpoint]
  have lowerUnchanged : ¬ (axis = cut.direction ∧ false = true) := fun changed => Bool.false_ne_true changed.2
  rw [ite_eq_right lowerUnchanged, box.endpoint_lower axis]
  by_cases same : axis = cut.direction
  · subst axis
    rw [ite_eq_left ⟨rfl, rfl⟩]
    exact ⟨(contained cut.direction).1, before⟩
  · rw [ite_eq_right (fun changed => same changed.1), box.endpoint_upper axis]
    exact contained axis

/-- A subbox starting after the cut remains inside the same original upper child. -/
private theorem fitsAbove (contained : region.Refines box) (cut : Cut box)
    (after : cut.value ≤ (region.axis cut.direction).lower) : region.Refines cut.above := by
  intro axis
  change (cut.above.axis axis).lower ≤ (region.axis axis).lower ∧
    (region.axis axis).upper ≤ (cut.above.axis axis).upper
  rw [← cut.above.endpoint_lower axis, ← cut.above.endpoint_upper axis, cut.above_endpoint, cut.above_endpoint]
  have upperUnchanged : ¬ (axis = cut.direction ∧ true = false) := fun changed => Bool.false_ne_true changed.2.symm
  rw [ite_eq_right upperUnchanged, box.endpoint_upper axis]
  by_cases same : axis = cut.direction
  · subst axis
    rw [ite_eq_left ⟨rfl, rfl⟩]
    exact ⟨after, (contained cut.direction).2⟩
  · rw [ite_eq_right (fun changed => same changed.1), box.endpoint_lower axis]
    exact contained axis

set_option genInjectivity false in
/-- A stored restriction of one original cut tree to a contained box. -/
public structure Restricted (original : box.Partition) (region : Box) where
  /-- The stored cut tree on exactly the requested subbox. -/
  partition : region.Partition
  /-- The enclosing actual original leaf of each retained restricted leaf. -/
  parents : LeafParents partition original

/-- Restrict a complete original cut tree to a contained rational box.

Cuts outside the subbox follow the single enclosing child. Interior cuts
reuse the exact original axis and coordinate. Each retained output leaf
keeps its enclosing bounded original occurrence, including repeated labels.
-/
public def restrict : {box : Box} → (original : box.Partition) → (region : Box) →
    region.Refines box → Restricted original region
  | _, .leaf original, region, contained => ⟨.leaf region, inLeaf (.leaf region) contained⟩
  | _, .split cut below above, region, contained =>
    if before : (region.axis cut.direction).upper ≤ cut.value then
      let result := restrict below region (fitsBelow contained cut before)
      ⟨result.partition, intoBelow above result.parents⟩
    else if after : cut.value ≤ (region.axis cut.direction).lower then
      let result := restrict above region (fitsAbove contained cut after)
      ⟨result.partition, intoAbove below result.parents⟩
    else
      let inside : Cut region := ⟨cut.direction, cut.value, lt_of_not_ge after, lt_of_not_ge before⟩
      have before : (inside.below.axis cut.direction).upper ≤ cut.value := inside.below_upper.le
      have after : cut.value ≤ (inside.above.axis cut.direction).lower := inside.above_lower.ge
      let first := restrict below inside.below (fitsBelow (inside.below_refines.trans contained) cut before)
      let last := restrict above inside.above (fitsAbove (inside.above_refines.trans contained) cut after)
      ⟨.split inside first.partition last.partition,
        joinParents (intoBelow above first.parents) (intoAbove below last.parents)⟩

set_option genInjectivity false in
/-- One rational cut tree with retained parent leaves in both original partitions. -/
public structure CommonRefinement (first : region.Partition) (last : coverBox.Partition) where
  /-- A complete partition of the actual first root box. -/
  partition : region.Partition
  /-- Original bounded enclosing leaves in the first retained partition. -/
  firstParents : LeafParents partition first
  /-- Original bounded enclosing leaves in the last retained partition. -/
  lastParents : LeafParents partition last

/-- Refine both original leaf systems on the first box by restricting the second tree to each first leaf. -/
private def commonWithin (last : coverBox.Partition) :
    {region : Box} → (first : region.Partition) → region.Refines coverBox → CommonRefinement first last
  | _, .leaf region, contained =>
    let restricted := restrict last region contained
    ⟨restricted.partition, inLeaf restricted.partition (fun _ => ⟨le_rfl, le_rfl⟩), restricted.parents⟩
  | _, .split cut below above, contained =>
    let left := commonWithin last below (cut.below_refines.trans contained)
    let right := commonWithin last above (cut.above_refines.trans contained)
    ⟨.split cut left.partition right.partition,
      joinParents (intoBelow above left.firstParents) (intoAbove below right.firstParents),
      joinParents left.lastParents right.lastParents⟩

/-- Construct a common rational cut refinement retaining both actual original bounded leaf owners.

Every first-tree cut stays in its original branch. The inserted cuts are
precisely the second-tree cuts met in the interior of a first-tree leaf.
Both enclosing parent incidences are read from the retained construction.
-/
public def common (first last : box.Partition) : CommonRefinement first last :=
  commonWithin last first (fun _ => ⟨le_rfl, le_rfl⟩)

end Purelib.Geometry.Space.Box.Partition
