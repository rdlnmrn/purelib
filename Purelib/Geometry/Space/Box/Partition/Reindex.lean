module

public import Purelib.Geometry.Space.Box.Partition
public import Purelib.Data.Fin.Bijection.Basic
-- Compare the exact lookup branches, including the original lower-side seam tie.
import Purelib.Data.List.Append

/-! # Reindex the existing spatial cut tree by a bijection of its axes -/

namespace Purelib.Geometry.Space.Box.Partition

open Purelib.Data.Fin (Bijection)
open Purelib.Data.List.Append (forall₂_append)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Interval (Bounds)

/-- The target coordinates read the original intervals in the specified order.

The bijection reads an original coordinate from a target slot. It leaves
both rational endpoints and the whole associated interval unchanged.
-/
public abbrev AxisRead (order : Bijection 3 3) (source target : Box) :=
  ∀ axis, target.axis axis = source.axis (order.forward axis)

namespace AxisRead

variable {order : Bijection 3 3} {source target : Box}
  {point moved : Fin 3 → Rational}

/-- The same physical point belongs to corresponding boxes in either coordinate order. -/
public theorem contains (axes : AxisRead order source target)
    (coordinates : ∀ axis, moved axis = point (order.forward axis)) :
    target.Contains moved ↔ source.Contains point := by
  constructor
  · intro inside axis
    have member := inside (order.backward axis)
    rw [axes, coordinates, order.forward_backward] at member
    exact member
  · intro inside axis
    rw [show target.axis axis = _ from axes axis, coordinates]
    exact inside _

/-- Strict ownership likewise reads the same original interior in either order. -/
public theorem strictContains (axes : AxisRead order source target)
    (coordinates : ∀ axis, moved axis = point (order.forward axis)) :
    target.StrictContains moved ↔ source.StrictContains point := by
  constructor
  · intro inside axis
    have member := inside (order.backward axis)
    change (target.axis (order.backward axis)).lower < moved (order.backward axis) ∧
      moved (order.backward axis) < (target.axis (order.backward axis)).upper at member
    rw [axes, coordinates, order.forward_backward] at member
    exact member
  · intro inside axis
    rw [axes, coordinates]
    exact inside _

end AxisRead

set_option genInjectivity false in
/-- Track the original ordered split tree through the same bijective assignment of axes. -/
public inductive ReindexedCuts (order : Bijection 3 3) :
    {source target : Box} → source.Partition → target.Partition → Prop where
  /-- Original and target leaves read the same intervals at their corresponding axes. -/
  | leaf {source target : Box} (axes : AxisRead order source target) : ReindexedCuts order (.leaf source) (.leaf target)
  /-- The same cut value, axis and ordered children occur in the reconstructed target tree. -/
  | split {source target : Box} {first : Cut source} {last : Cut target}
      {below : first.below.Partition} {above : first.above.Partition}
      {newBelow : last.below.Partition} {newAbove : last.above.Partition}
      (axis : last.direction = order.backward first.direction) (value : last.value = first.value)
      (left : ReindexedCuts order below newBelow) (right : ReindexedCuts order above newAbove) :
      ReindexedCuts order (.split first below above) (.split last newBelow newAbove)

set_option genInjectivity false in
/-- An actual target partition retaining its exact original cut correspondence. -/
public structure Reindexed (order : Bijection 3 3) {source : Box} (original : source.Partition) (target : Box) where
  /-- The actual target cut tree in the new coordinates. -/
  partition : target.Partition
  /-- The lower and upper child occurrences correspond to those of the original input. -/
  cuts : ReindexedCuts order original partition

variable {order : Bijection 3 3} {source target : Box}

/-- Coordinate bounds are identified by their two original endpoints. -/
private theorem bounds_eq {first last : Bounds}
    (lower : first.lower = last.lower) (upper : first.upper = last.upper) : first = last := by
  cases first
  cases last
  cases lower
  cases upper
  rfl

/-- The transported parent reads its endpoints at the corresponding original slot. -/
private theorem endpoint_read (axes : AxisRead order source target) (axis : Fin 3) (upper : Bool) :
    target.endpoint axis upper = source.endpoint (order.forward axis) upper := by
  cases upper
  · rw [Box.endpoint_lower, Box.endpoint_lower, axes]
  · rw [Box.endpoint_upper, Box.endpoint_upper, axes]

/-- The lower child retains its original intervals under the same slot assignment. -/
private theorem below_read {first : Cut source} {last : Cut target}
    (axes : AxisRead order source target)
    (direction : last.direction = order.backward first.direction) (value : last.value = first.value) :
    AxisRead order first.below last.below := by
  intro axis
  have forward : order.forward last.direction = first.direction := by rw [direction, order.forward_backward]
  have read (upper : Bool) : last.below.endpoint axis upper =
      first.below.endpoint (order.forward axis) upper := by
    rw [last.below_endpoint, first.below_endpoint]
    by_cases changed : axis = last.direction ∧ upper = true
    · have same : order.forward axis = first.direction := (congrArg order.forward changed.1).trans forward
      rw [ite_eq_left changed, ite_eq_left ⟨same, changed.2⟩, value]
    · have different : ¬ (order.forward axis = first.direction ∧ upper = true) :=
        fun same => changed ⟨order.forward_injective (same.1.trans forward.symm), same.2⟩
      rw [ite_eq_right changed, ite_eq_right different]
      exact endpoint_read axes axis upper
  have lower := read false
  have upper := read true
  rw [Box.endpoint_lower, Box.endpoint_lower] at lower
  rw [Box.endpoint_upper, Box.endpoint_upper] at upper
  exact bounds_eq lower upper

/-- The upper child retains its original intervals under the same slot assignment. -/
private theorem above_read {first : Cut source} {last : Cut target}
    (axes : AxisRead order source target)
    (direction : last.direction = order.backward first.direction) (value : last.value = first.value) :
    AxisRead order first.above last.above := by
  intro axis
  have forward : order.forward last.direction = first.direction := by rw [direction, order.forward_backward]
  have read (upper : Bool) : last.above.endpoint axis upper =
      first.above.endpoint (order.forward axis) upper := by
    rw [last.above_endpoint, first.above_endpoint]
    by_cases changed : axis = last.direction ∧ upper = false
    · have same : order.forward axis = first.direction := (congrArg order.forward changed.1).trans forward
      rw [ite_eq_left changed, ite_eq_left ⟨same, changed.2⟩, value]
    · have different : ¬ (order.forward axis = first.direction ∧ upper = false) :=
        fun same => changed ⟨order.forward_injective (same.1.trans forward.symm), same.2⟩
      rw [ite_eq_right changed, ite_eq_right different]
      exact endpoint_read axes axis upper
  have lower := read false
  have upper := read true
  rw [Box.endpoint_lower, Box.endpoint_lower] at lower
  rw [Box.endpoint_upper, Box.endpoint_upper] at upper
  exact bounds_eq lower upper

/-- Reconstruct the same original cut tree on the actual target box.

The original value is used at each split, and the recursion follows the
original lower and upper children without enumerating or rebuilding cuts
from the leaf list.
-/
public def reindex (order : Bijection 3 3) :
    {source : Box} → (partition : source.Partition) → (target : Box) →
    AxisRead order source target → Reindexed order partition target
  | _, .leaf _, target, axes => ⟨.leaf target, .leaf axes⟩
  | _, .split cut below above, target, axes => by
    have axis := axes (order.backward cut.direction)
    rw [order.forward_backward] at axis
    let moved : Cut target := ⟨order.backward cut.direction, cut.value,
      by rw [axis]; exact cut.lower, by rw [axis]; exact cut.upper⟩
    let left := reindex order below moved.below (below_read axes rfl rfl)
    let right := reindex order above moved.above (above_read axes rfl rfl)
    exact ⟨.split moved left.partition right.partition, .split rfl rfl left.cuts right.cuts⟩

/-- A related original and target leaf list has the same length. -/
private theorem equal_length {first last : List Box} (related : List.Forall₂ (AxisRead order) first last) :
    last.length = first.length := by
  induction related with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

namespace ReindexedCuts

variable {first : source.Partition} {last : target.Partition}

/-- Corresponding leaf occurrences are aligned in the original order. -/
public theorem leaves (paired : ReindexedCuts order first last) :
    List.Forall₂ (AxisRead order) first.leaves last.leaves := by
  induction paired with
  | leaf axes => exact .cons axes .nil
  | split _ _ _ _ left right => exact forall₂_append left right

/-- Exact leaf lookup follows the same original child and uses the same lower-side tie at cuts. -/
public theorem locate_index (paired : ReindexedCuts order first last) (point moved : Fin 3 → Rational)
    (coordinates : ∀ axis, moved axis = point (order.forward axis))
    (inside : source.Contains point) (transported : target.Contains moved) :
    (last.locate moved transported).val.val = (first.locate point inside).val.val := by
  induction paired with
  | leaf _ => rfl
  | @split _ _ cut other below above newBelow newAbove axis value left right belowIH aboveIH =>
    have forward : order.forward other.direction = cut.direction := by rw [axis, order.forward_backward]
    have same : moved other.direction = point cut.direction := (coordinates other.direction).trans
      (congrArg point forward)
    by_cases base : point cut.direction ≤ cut.value
    · have next : moved other.direction ≤ other.value := by rw [same, value]; exact base
      rw [Partition.locate, Partition.locate, dite_eq_left next, dite_eq_left base]
      exact belowIH _ _
    · have next : ¬ moved other.direction ≤ other.value := by rw [same, value]; exact base
      rw [Partition.locate, Partition.locate, dite_eq_right next, dite_eq_right base]
      exact congrArg₂ Nat.add (equal_length left.leaves) (aboveIH _ _)

end ReindexedCuts

namespace Reindexed

variable {partition : source.Partition}

/-- The reindexed leaf list has the original number of leaf occurrences. -/
public theorem length_eq (saved : Reindexed order partition target) :
    saved.partition.leaves.length = partition.leaves.length :=
  equal_length saved.cuts.leaves

/-- The target retains an original leaf's exact enumeration position. -/
public def leaf (saved : Reindexed order partition target) (index : Fin partition.leaves.length) :
    Fin saved.partition.leaves.length := ⟨index.val, saved.length_eq.symm ▸ index.isLt⟩

/-- Read an actual target leaf's original bounded position. -/
public def originalLeaf (saved : Reindexed order partition target) (index : Fin saved.partition.leaves.length) :
    Fin partition.leaves.length := ⟨index.val, saved.length_eq ▸ index.isLt⟩

/-- Following the original index into the target and back retains the exact original index. -/
public theorem originalLeaf_leaf (saved : Reindexed order partition target) (index : Fin partition.leaves.length) :
    saved.originalLeaf (saved.leaf index) = index := Fin.ext rfl

/-- Following a target index back into the original and forward retains the exact target index. -/
public theorem leaf_originalLeaf (saved : Reindexed order partition target)
    (index : Fin saved.partition.leaves.length) : saved.leaf (saved.originalLeaf index) = index :=
  Fin.ext rfl

/-- Read the same original leaf at the retained bounded position in either aligned list. -/
private theorem at_axis {first last : List Box} (aligned : List.Forall₂ (AxisRead order) first last)
    (position : Nat) (insideFirst : position < first.length) (insideLast : position < last.length) :
    AxisRead order first[position] last[position] := by
  induction aligned generalizing position with
  | nil => exact (Nat.not_lt_zero _ insideFirst).elim
  | cons axes _ remainder =>
    cases position with
    | zero => exact axes
    | succ position => exact remainder position (Nat.lt_of_succ_lt_succ insideFirst) (Nat.lt_of_succ_lt_succ insideLast)

/-- The actual target leaf reads every original interval at the same original leaf occurrence. -/
public theorem leaf_axes (saved : Reindexed order partition target) (index : Fin partition.leaves.length) :
    AxisRead order (partition.leaves.get index) (saved.partition.leaves.get (saved.leaf index)) :=
  at_axis saved.cuts.leaves index.val index.isLt (saved.leaf index).isLt

/-- Actual target lookup selects the original bounded leaf after transport. -/
public theorem locate (saved : Reindexed order partition target) (point moved : Fin 3 → Rational)
    (coordinates : ∀ axis, moved axis = point (order.forward axis)) (inside : source.Contains point)
    (transported : target.Contains moved) :
    (saved.partition.locate moved transported).val = saved.leaf (partition.locate point inside).val :=
  Fin.ext (saved.cuts.locate_index point moved coordinates inside transported)

end Reindexed

end Purelib.Geometry.Space.Box.Partition
