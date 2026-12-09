module

import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Membership
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.List.OfFn.Pairwise
import Purelib.Data.List.Nodup
import Purelib.Data.List.Filter
import Purelib.Data.List.Map

/-! Canonically ordered column sets, label lookups, and finite enumeration by Pascal's recurrence. -/

public section

namespace Purelib.LinearAlgebra.LinearProgramming

open Purelib.Data.List

/-- A basis key records its column indices in their original increasing order.
The subsequence law fixes the order independently of the rows that hold those columns. -/
abbrev Basis (m n : Nat) :=
  {cols : List (Fin n) // cols.Sublist (List.ofFn (fun j : Fin n => j)) ∧ cols.length = m}

/-- The displayed columns of a basis key are strictly increasing. -/
theorem Basis.increasing {m n : Nat} (b : Basis m n) : b.val.Pairwise (· < ·) :=
  List.Pairwise.sublist b.property.1
    (OfFn.Pairwise.pairwise_ofFn_direct (fun j : Fin n => j) (fun _ _ h => h))

private abbrev listed {n : Nat} (j : Fin n) (xs : List (Fin n)) : Bool :=
  @decide (j ∈ xs) (@Membership.decidableMem (Fin n)
    (@instBEqOfDecidableEq (Fin n) (instDecidableEqFin n))
    (@instLawfulBEq (Fin n) (instDecidableEqFin n)) j xs)

private theorem filter_sublist {α : Type} (test : α → Bool) :
    ∀ xs : List α, (xs.filter test).Sublist xs
  | [] => .slnil
  | x :: xs => by
      cases choice : test x with
      | true =>
        rw [Filter.filter_cons_of_pos choice]
        exact .cons_cons _ (filter_sublist test xs)
      | false =>
        rw [Filter.filter_cons_of_neg (by intro h; exact Bool.noConfusion (choice.symm.trans h))]
        exact .cons _ (filter_sublist test xs)

/-- The sublist selected by membership in an injective list of row labels has exactly one
entry for each row. Output order follows the original columns even after row exchanges. -/
def Basis.ofRows {m n : Nat} (labels : Fin m → Fin n) (inj : Function.Injective labels) : Basis m n := by
  let rows := List.ofFn labels
  let stock := List.ofFn (fun j : Fin n => j)
  let test (j : Fin n) := listed j rows
  let cols := stock.filter test
  have inCols (j : Fin n) : j ∈ cols ↔ j ∈ rows := by
    constructor
    · intro h
      exact of_decide_eq_true (Filter.mem_filter.mp h).2
    · intro h
      exact Filter.mem_filter.mpr ⟨OfFn.Basic.mem_ofFn.mpr ⟨j, rfl⟩, decide_eq_true h⟩
  have nr : rows.Nodup := OfFn.Nodup.nodup_ofFn_of_injective inj
  have nc : cols.Nodup := Filter.pairwise_filter test
    (OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ h => h))
  have count : cols.length = rows.length := Nat.le_antisymm
    (Nodup.nodup_length_le_of_mem nc nr (fun j h => (inCols j).mp h))
    (Nodup.nodup_length_le_of_mem nr nc (fun j h => (inCols j).mpr h))
  exact ⟨cols, filter_sublist test stock, count.trans OfFn.Basic.length_ofFn⟩

/-- A column is in the canonical key precisely when some row carries its label. -/
theorem Basis.mem_ofRows {m n : Nat} (labels : Fin m → Fin n) (inj : Function.Injective labels) (j : Fin n) :
    j ∈ (Basis.ofRows labels inj).val ↔ ∃ i, labels i = j := by
  change j ∈ (List.ofFn (fun index : Fin n => index)).filter (fun index => listed index (List.ofFn labels)) ↔ _
  constructor
  · intro h
    exact OfFn.Basic.mem_ofFn.mp (of_decide_eq_true (Filter.mem_filter.mp h).2)
  · intro h
    exact Filter.mem_filter.mpr ⟨OfFn.Basic.mem_ofFn.mpr ⟨j, rfl⟩, decide_eq_true (OfFn.Basic.mem_ofFn.mpr h)⟩

private abbrev Selection {α : Type} (xs : List α) (k : Nat) :=
  {ys : List α // ys.Sublist xs ∧ ys.length = k}

private def empty {α : Type} (xs : List α) : Selection xs 0 :=
  ⟨[], List.nil_sublist _, rfl⟩

private def take {α : Type} {xs : List α} {k : Nat} (x : α) (s : Selection xs k) :
    Selection (x :: xs) (k + 1) :=
  ⟨x :: s.val, .cons_cons x s.property.1, congrArg Nat.succ s.property.2⟩

private def skip {α : Type} {xs : List α} {k : Nat} (x : α) (s : Selection xs k) :
    Selection (x :: xs) k :=
  ⟨s.val, .cons x s.property.1, s.property.2⟩

private def selections {α : Type} : (xs : List α) → (k : Nat) → List (Selection xs k)
  | [], 0 => [empty []]
  | [], _ + 1 => []
  | x :: xs, 0 => [empty (x :: xs)]
  | x :: xs, k + 1 => (selections xs k).map (take x) ++ (selections xs (k+1)).map (skip x)

private theorem selections_zero {α : Type} (xs : List α) : selections xs 0 = [empty xs] := by
  cases xs <;> rfl

private theorem selected_mem {α : Type} (xs : List α) (k : Nat) (s : Selection xs k) :
    s ∈ selections xs k := by
  induction xs generalizing k with
  | nil =>
    obtain ⟨ys, h, len⟩ := s
    cases h
    subst k
    exact List.mem_cons_self
  | cons x xs ih =>
    cases k with
    | zero =>
      rw [selections_zero]
      have eq : s = empty _ := Subtype.ext (List.eq_nil_of_length_eq_zero s.property.2)
      rw [eq]
      exact List.mem_cons_self
    | succ k =>
      obtain ⟨ys, h, len⟩ := s
      cases h with
      | cons _ sub =>
        let tail : Selection xs (k + 1) := ⟨ys, sub, len⟩
        exact List.mem_append_right _ (Map.mem_map_of_mem (f := skip x) (ih _ tail))
      | cons_cons _ sub =>
        let tail : Selection xs k := ⟨_, sub, Nat.succ.inj len⟩
        exact List.mem_append_left _ (Map.mem_map_of_mem (f := take x) (ih _ tail))

private theorem selections_nodup {α : Type} (xs : List α) (distinct : xs.Nodup) (k : Nat) :
    (selections xs k).Nodup := by
  induction xs generalizing k with
  | nil =>
    cases k with
    | zero => exact Nodup.nodup_singleton _
    | succ => exact List.Pairwise.nil
  | cons x xs ih =>
    cases k with
    | zero => exact Nodup.nodup_singleton _
    | succ k =>
      obtain ⟨fresh, rest⟩ := List.pairwise_cons.mp distinct
      apply Nodup.nodup_append
        (Nodup.nodup_map_of_injective (function := take x)
          (fun _ _ eq => Subtype.ext (congrArg (fun s => s.val.tail) eq)) (ih rest k))
        (Nodup.nodup_map_of_injective (function := skip x)
          (fun u v eq => Subtype.ext (congrArg (a₁ := skip x u) (a₂ := skip x v) Subtype.val eq)) (ih rest (k+1)))
      intro a ma b mb same
      obtain ⟨u, _, rfl⟩ := Map.mem_map.mp ma
      obtain ⟨v, _, rfl⟩ := Map.mem_map.mp mb
      have eq : x :: u.val = v.val := congrArg Subtype.val same
      have mem : x ∈ v.val := eq ▸ List.mem_cons_self
      exact fresh x (v.property.1.subset mem) rfl

/-- Enumerate every size-`m` column basis of an `n`-column matrix.
At each column the first block includes it and the second block omits it. -/
def allBases (m n : Nat) : List (Basis m n) := selections (List.ofFn (fun j : Fin n => j)) m

/-- Every basis key occurs in the Pascal enumeration. -/
theorem mem_allBases {m n : Nat} (b : Basis m n) : b ∈ allBases m n := selected_mem _ _ b

/-- The Pascal enumeration contains each column basis exactly once. -/
theorem allBases_nodup (m n : Nat) : (allBases m n).Nodup :=
  selections_nodup _ (OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ h => h)) m

namespace Basis

variable {m n : Nat} (B : Basis m n)

/-- Read the label at a bounded position of the sorted basis. -/
@[expose] def label (i : Fin m) : Fin n := B.val[i.val]'(B.property.2.symm ▸ i.isLt)

/-- Every label read from the sorted basis occurs in its list. -/
theorem contains_label (i : Fin m) : B.label i ∈ B.val := List.getElem_mem (B.property.2.symm ▸ i.isLt)

/-- The sorted basis contains no duplicate labels. -/
theorem distinct : B.val.Nodup :=
  List.Pairwise.sublist B.property.1 (OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ h => h))

/-- Distinct positions in the sorted basis have distinct variable labels. -/
theorem label_injective : Function.Injective B.label := fun i j h => Fin.ext
  (Nodup.getElem_index_injective B.distinct (B.property.2.symm ▸ i.isLt) (B.property.2.symm ▸ j.isLt) h)

/-- Read the position of a supplied label by a finite scan of the original basis list. -/
def position (j : Fin n) (member : j ∈ B.val) : Fin m :=
  let k := Membership.indexOf j B.val member
  ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_of_eq B.property.2)⟩

/-- The position found by the finite scan reads back the requested label. -/
theorem label_position {j : Fin n} (member : j ∈ B.val) : B.label (B.position j member) = j :=
  Membership.indexOf_getElem j B.val member

private theorem sorted_unique {xs ys : List (Fin n)} (sx : xs.Pairwise (· < ·)) (sy : ys.Pairwise (· < ·))
    (members : ∀ j, j ∈ xs ↔ j ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b bs => exact nomatch (members b).mpr (.head _)
  | cons a as ih =>
    cases ys with
    | nil => exact nomatch (members a).mp (.head _)
    | cons b bs =>
      have ltA := (List.pairwise_cons.mp sx).1
      have ltB := (List.pairwise_cons.mp sy).1
      have head : a = b := by
        by_cases same : a = b
        · exact same
        · have inB := (Membership.mem_cons.mp ((members a).mp (.head _))).resolve_left same
          have inA := (Membership.mem_cons.mp ((members b).mpr (.head _))).resolve_left (Ne.symm same)
          exact (Nat.lt_asymm (ltA b inA) (ltB a inB)).elim
      subst b
      apply congrArg (List.cons a)
      apply ih (List.pairwise_cons.mp sx).2 (List.pairwise_cons.mp sy).2
      intro j
      constructor
      · intro hj
        exact (Membership.mem_cons.mp ((members j).mp (.tail _ hj))).resolve_left
          (fun eq => Nat.lt_irrefl _ (eq ▸ ltA j hj))
      · intro hj
        exact (Membership.mem_cons.mp ((members j).mpr (.tail _ hj))).resolve_left
          (fun eq => Nat.lt_irrefl _ (eq ▸ ltB j hj))

/-- Membership in each variable label determines a canonical basis key uniquely. -/
theorem eq_of_members {C : Basis m n} (members : ∀ j, j ∈ B.val ↔ j ∈ C.val) : B = C :=
  Subtype.ext (sorted_unique B.increasing C.increasing members)

end Basis

end Purelib.LinearAlgebra.LinearProgramming
