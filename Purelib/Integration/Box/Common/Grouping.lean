module

public import Purelib.Integration.Box.Common
public import Purelib.Data.List.Membership
import Purelib.Data.List.Filter
import Purelib.Data.List.Permutation
import Purelib.Data.List.Flatten

/-! # Regrouping original Cartesian common children -/

public section

namespace Purelib.Integration.Box.Common

open Purelib.Data.List

/-- Decide original parent-key membership by structural equality scanning. -/
local instance (priority := 2000) keyMembershipDecidable (key : Nat × Nat) (keys : List (Nat × Nat)) :
    Decidable (key ∈ keys) := Membership.decideEq key keys

/-- Two disjoint tests split the selected occurrences without changing either order. -/
private theorem split_filter {α : Type} (p q : α → Bool)
    (disjoint : ∀ x, p x = true → q x = false) : ∀ xs : List α,
    List.Perm (xs.filter (fun x => p x || q x)) (xs.filter p ++ xs.filter q)
  | [] => .nil
  | x :: xs => by
      have rest := split_filter p q disjoint xs
      rw [Filter.filter_cons, Filter.filter_cons, Filter.filter_cons]
      cases hp : p x <;> cases hq : q x
      · exact rest
      · exact (List.Perm.cons x rest).trans (Permutation.move_head x (xs.filter p) (xs.filter q))
      · exact List.Perm.cons x rest
      · have impossible := disjoint x hp
        rw [hq] at impossible
        nomatch impossible

/-- Distinct keys group the original filtered occurrences by their key. -/
private theorem group_filter {α : Type} (key : α → Nat × Nat) (xs : List α) :
    ∀ keys : List (Nat × Nat), keys.Nodup →
    List.Perm (xs.filter (fun x => decide (key x ∈ keys)))
      (keys.flatMap (fun k => xs.filter (fun x => decide (key x = k))))
  | [], _ => by
      have empty : xs.filter (fun x => decide (key x ∈ ([] : List (Nat × Nat)))) = [] := by
        induction xs with
        | nil => rfl
        | cons x xs ih =>
            rw [Filter.filter_cons_of_neg (by
              intro h
              have impossible : key x ∈ ([] : List (Nat × Nat)) := of_decide_eq_true h
              nomatch impossible)]
            exact ih
      rw [empty]
      exact .nil
  | k :: ks, unique => by
      have fresh := (List.pairwise_cons.mp unique).1
      have rest := group_filter key xs ks (List.pairwise_cons.mp unique).2
      have tests : xs.filter (fun x => decide (key x ∈ k :: ks)) =
          xs.filter (fun x => decide (key x = k) || decide (key x ∈ ks)) := by
        apply Filter.filter_congr
        intro x
        by_cases same : key x = k
        · have member : key x ∈ k :: ks := by rw [same]; exact List.Mem.head _
          rw [decide_eq_true member, decide_eq_true same]
          rfl
        · by_cases member : key x ∈ ks
          · have selected : key x ∈ k :: ks := List.Mem.tail k member
            rw [decide_eq_true selected, decide_eq_false same, decide_eq_true member]
            rfl
          · have absent : key x ∉ k :: ks := by
              intro h
              cases h with
              | head => exact same rfl
              | tail _ h => exact member h
            rw [decide_eq_false absent, decide_eq_false same, decide_eq_false member]
            rfl
      rw [tests, Flatten.flatMap_cons]
      apply (split_filter _ _ (by
        intro x equal
        have same : key x = k := of_decide_eq_true equal
        apply decide_eq_false
        intro member
        exact fresh (key x) member same.symm) xs).trans
      exact Permutation.append_left _ rest

/-- A pair of retained indices has exactly the two coordinate equalities. -/
private theorem pair_test (a b c d : Nat) :
    decide ((a, b) = (c, d)) = decide (a = c ∧ b = d) := by
  by_cases same : a = c ∧ b = d
  · have pair : (a, b) = (c, d) := Prod.ext same.1 same.2
    rw [decide_eq_true pair, decide_eq_true same]
  · have pair : (a, b) ≠ (c, d) := by
      intro equal
      exact same ⟨congrArg Prod.fst equal, congrArg Prod.snd equal⟩
    rw [decide_eq_false pair, decide_eq_false same]

/-- Original common entries selected by distinct left parent keys regroup into their stable child lists.

Every group is the original `leftChildren` filter; no original occurrence is
replaced or dropped, and the order inside each group is unchanged. -/
theorem leftChildren_regroup (left right : ProductPartition) (keys : List (Nat × Nat))
    (unique : keys.Nodup) :
    List.Perm ((entries left right).filter (fun e =>
      decide ((e.horizontal.val.leftOwner.index, e.vertical.val.leftOwner.index) ∈ keys)))
      (keys.flatMap (fun k => leftChildren left right k.1 k.2)) := by
  have result := group_filter (fun e : Entry left right =>
    (e.horizontal.val.leftOwner.index, e.vertical.val.leftOwner.index)) (entries left right) keys unique
  have groups := Flatten.flatMap_congr_direct
    (fun k => (entries left right).filter (fun e =>
      decide ((e.horizontal.val.leftOwner.index, e.vertical.val.leftOwner.index) = k)))
    (fun k => leftChildren left right k.1 k.2) keys (by
      intro k _
      apply Filter.filter_congr
      intro e
      exact pair_test _ _ _ _)
  rw [groups] at result
  exact result

/-- Original common entries selected by distinct right parent keys regroup into their stable child lists.

Every group is the original `rightChildren` filter; no original occurrence is
replaced or dropped, and the order inside each group is unchanged. -/
theorem rightChildren_regroup (left right : ProductPartition) (keys : List (Nat × Nat))
    (unique : keys.Nodup) :
    List.Perm ((entries left right).filter (fun e =>
      decide ((e.horizontal.val.rightOwner.index, e.vertical.val.rightOwner.index) ∈ keys)))
      (keys.flatMap (fun k => rightChildren left right k.1 k.2)) := by
  have result := group_filter (fun e : Entry left right =>
    (e.horizontal.val.rightOwner.index, e.vertical.val.rightOwner.index)) (entries left right) keys unique
  have groups := Flatten.flatMap_congr_direct
    (fun k => (entries left right).filter (fun e =>
      decide ((e.horizontal.val.rightOwner.index, e.vertical.val.rightOwner.index) = k)))
    (fun k => rightChildren left right k.1 k.2) keys (by
      intro k _
      apply Filter.filter_congr
      intro e
      exact pair_test _ _ _ _)
  rw [groups] at result
  exact result

end Purelib.Integration.Box.Common

end
