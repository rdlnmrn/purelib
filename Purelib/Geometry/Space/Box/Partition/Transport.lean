module

public import Purelib.Geometry.Space.Box.Partition
public import Mathlib.Data.List.Defs
import Purelib.Data.List.Append
import Purelib.Data.List.Membership

/-! # Coordinate transport of stored box cuts and their aligned leaves -/

namespace Purelib.Geometry.Space.Box.Partition

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.List.Append (forall₂_append)
open Purelib.Data.List.Membership (mem_append)

variable {box target : Box}

/-- The target box endpoints read the mapped original endpoints in each coordinate. -/
public abbrev EndpointMap (mapping : Fin 3 → Rational → Rational) (source target : Box) :=
  ∀ axis upper, target.endpoint axis upper = mapping axis (source.endpoint axis upper)

/-- Every original box endpoint is inherited by a stored leaf endpoint. -/
public theorem endpoint_leaf (source : box.Partition) (axis : Fin 3) (upper : Bool) :
    ∃ leaf ∈ source.leaves, leaf.endpoint axis upper = box.endpoint axis upper := by
  induction source with
  | leaf box =>
    exact ⟨box, .head _, rfl⟩
  | split cut below above belowIH aboveIH =>
    cases upper
    · obtain ⟨leaf, member, same⟩ := belowIH
      rw [cut.below_endpoint, ite_eq_right (fun impossible => Bool.false_ne_true impossible.2)] at same
      exact ⟨leaf, mem_append.mpr (Or.inl member), same⟩
    · obtain ⟨leaf, member, same⟩ := aboveIH
      rw [cut.above_endpoint, ite_eq_right (fun impossible => Bool.false_ne_true impossible.2.symm)] at same
      exact ⟨leaf, mem_append.mpr (Or.inr member), same⟩

/-- Every stored cut has its original axis, mapped value and corresponding original children. -/
public inductive CutMap (mapping : Fin 3 → Rational → Rational) :
    {source target : Box} → source.Partition → target.Partition → Prop where
  /-- Original and target leaves have their corresponding endpoint readings. -/
  | leaf {source target : Box} (matched : EndpointMap mapping source target) :
      CutMap mapping (.leaf source) (.leaf target)
  /-- A target split keeps its original axis and sends each original child to the corresponding target child. -/
  | split {source target : Box} {first : Cut source} {last : Cut target}
      {below : first.below.Partition} {above : first.above.Partition}
      {newBelow : last.below.Partition} {newAbove : last.above.Partition}
      (direction : last.direction = first.direction) (value : last.value = mapping first.direction first.value)
      (left : CutMap mapping below newBelow) (right : CutMap mapping above newAbove) :
      CutMap mapping (.split first below above) (.split last newBelow newAbove)

set_option genInjectivity false in
/-- An actual target partition with exact transport of its original stored cut tree. -/
public structure Transported (mapping : Fin 3 → Rational → Rational)
    (source : box.Partition) (target : Box) where
  /-- The reconstructed partition indexed by its actual target box. -/
  partition : target.Partition
  /-- The original cut and leaf correspondence of the actual target partition. -/
  cuts : CutMap mapping source partition

variable {mapping : Fin 3 → Rational → Rational}

/-- Map the lower child's endpoints using the transported parent and its exact cut value. -/
private theorem lower_child {source : Box} {first : Cut source} {last : Cut target}
    (matched : EndpointMap mapping source target) (axis : last.direction = first.direction)
    (value : last.value = mapping first.direction first.value) : EndpointMap mapping first.below last.below := by
  intro direction upper
  rw [last.below_endpoint, first.below_endpoint, axis]
  by_cases changed : direction = first.direction ∧ upper = true
  · rw [ite_eq_left changed, ite_eq_left changed, value, changed.1]
  · rw [ite_eq_right changed, ite_eq_right changed]
    exact matched direction upper

/-- Map the upper child's endpoints using the transported parent and its exact cut value. -/
private theorem upper_child {source : Box} {first : Cut source} {last : Cut target}
    (matched : EndpointMap mapping source target) (axis : last.direction = first.direction)
    (value : last.value = mapping first.direction first.value) : EndpointMap mapping first.above last.above := by
  intro direction upper
  rw [last.above_endpoint, first.above_endpoint, axis]
  by_cases changed : direction = first.direction ∧ upper = false
  · rw [ite_eq_left changed, ite_eq_left changed, value, changed.1]
  · rw [ite_eq_right changed, ite_eq_right changed]
    exact matched direction upper

/-- Rebuild every original cut on the actual target box and align the original leaf occurrences.

Only the finite original knot coordinates need the strict-order property.
Every cut value is inherited by a leaf of its lower child, so the supplied
leaf endpoint condition covers all transported internal cuts.
-/
public def transport {allowed : Fin 3 → Rational → Prop}
    (mapping : Fin 3 → Rational → Rational)
    (ordered : ∀ axis first last, allowed axis first → allowed axis last → first < last →
      mapping axis first < mapping axis last) :
    {box : Box} → (source : box.Partition) → (target : Box) → EndpointMap mapping box target →
    (∀ leaf ∈ source.leaves, ∀ axis upper, allowed axis (leaf.endpoint axis upper)) →
    Transported mapping source target
  | _, .leaf _, target, matched, _ => ⟨.leaf target, .leaf matched⟩
  | box, .split cut below above, target, matched, endpoints => by
    have lower (leaf) (member : leaf ∈ below.leaves) := endpoints leaf (mem_append.mpr (Or.inl member))
    have upper (leaf) (member : leaf ∈ above.leaves) := endpoints leaf (mem_append.mpr (Or.inr member))
    have original (top : Bool) : allowed cut.direction (box.endpoint cut.direction top) := by
      obtain ⟨leaf, member, same⟩ := (Partition.split cut below above).endpoint_leaf cut.direction top
      exact same ▸ endpoints leaf member cut.direction top
    have picked : allowed cut.direction cut.value := by
      obtain ⟨leaf, member, same⟩ := below.endpoint_leaf cut.direction true
      have cap := lower leaf member cut.direction true
      rw [same, Box.endpoint_upper, cut.below_upper] at cap
      exact cap
    let axis := cut.direction
    let moved : Cut target := ⟨axis, mapping axis cut.value, by
      have forward : box.endpoint axis false < cut.value := (box.endpoint_lower axis).symm ▸ cut.lower
      have grows := ordered axis _ _ (original false) picked forward
      exact ((matched axis false).symm.trans (target.endpoint_lower axis)) ▸ grows, by
      have forward : cut.value < box.endpoint axis true := (box.endpoint_upper axis).symm ▸ cut.upper
      have grows := ordered axis _ _ picked (original true) forward
      exact ((matched axis true).symm.trans (target.endpoint_upper axis)) ▸ grows⟩
    let first := transport mapping ordered below moved.below (lower_child matched rfl rfl) lower
    let last := transport mapping ordered above moved.above (upper_child matched rfl rfl) upper
    exact ⟨.split moved first.partition last.partition, .split rfl rfl first.cuts last.cuts⟩

/-- The exact cut correspondence aligns original and target leaf occurrences in order. -/
public theorem CutMap.leaves {source : box.Partition} {new : target.Partition}
    (paired : CutMap mapping source new) :
    List.Forall₂ (EndpointMap mapping) source.leaves new.leaves := by
  induction paired with
  | leaf matched => exact .cons matched .nil
  | split _ _ _ _ left right => exact forall₂_append left right

namespace Transported

variable {source : box.Partition}

/-- Aligned lists have the same length. -/
private theorem aligned_length {first last : List Box} (paired : List.Forall₂ (EndpointMap mapping) first last) :
    last.length = first.length := by
  induction paired with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

/-- Aligned original and transported leaf lists have the same length. -/
public theorem length_eq (moved : Transported mapping source target) :
    moved.partition.leaves.length = source.leaves.length :=
  aligned_length moved.cuts.leaves

/-- Transport an original leaf to its unchanged position in the actual new partition. -/
public def leaf (moved : Transported mapping source target) (index : Fin source.leaves.length) :
    Fin moved.partition.leaves.length := ⟨index.val, moved.length_eq.symm ▸ index.isLt⟩

/-- Recover the original index at the same position as a transported leaf. -/
public def originalLeaf (moved : Transported mapping source target)
    (index : Fin moved.partition.leaves.length) : Fin source.leaves.length :=
  ⟨index.val, moved.length_eq ▸ index.isLt⟩

/-- Recovering and transporting a leaf gives the same actual target index. -/
public theorem leaf_originalLeaf (moved : Transported mapping source target)
    (index : Fin moved.partition.leaves.length) : moved.leaf (moved.originalLeaf index) = index :=
  Fin.ext rfl

/-- Transporting and recovering a leaf gives the same actual original index. -/
public theorem originalLeaf_leaf (moved : Transported mapping source target)
    (index : Fin source.leaves.length) : moved.originalLeaf (moved.leaf index) = index :=
  Fin.ext rfl

/-- Every pair of aligned leaf endpoints reads the same originally transported axis coordinate. -/
private theorem aligned_get {source target : List Box} (paired : List.Forall₂ (EndpointMap mapping) source target)
    (position : Nat) (first : position < source.length) (last : position < target.length) :
    EndpointMap mapping source[position] target[position] := by
  induction paired generalizing position with
  | nil => exact (Nat.not_lt_zero _ first).elim
  | cons head _ ih =>
    cases position with
    | zero => exact head
    | succ position => exact ih position (Nat.lt_of_succ_lt_succ first) (Nat.lt_of_succ_lt_succ last)

/-- Read the actual target leaf against the exact original leaf at the same index. -/
public theorem leaf_endpoints (moved : Transported mapping source target) (index : Fin source.leaves.length) :
    EndpointMap mapping (source.leaves.get index) (moved.partition.leaves.get (moved.leaf index)) :=
  aligned_get moved.cuts.leaves index.val index.isLt (moved.leaf index).isLt

end Transported
end Purelib.Geometry.Space.Box.Partition
