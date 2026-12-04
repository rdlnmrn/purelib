module

import Purelib.Tactic.QuotientFreeOmega

/-!
# Strict lexicographic total order on `List Nat`

Provides the executable strict lexicographic comparator `listNatLt : List Nat → List Nat → Bool`
together with its irreflexivity, transitivity, asymmetry, and trichotomy theorems.
-/

namespace Purelib.Data.List.Nat.Order

public section

/-- Strict lexicographic ordering on `List Nat`. -/
@[expose] def listNatLt : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: xs, b :: ys =>
      if a < b then true
      else if a = b then listNatLt xs ys
      else false

/-- `listNatLt` is irreflexive. -/
theorem listNatLt_irrefl : ∀ (xs : List Nat), listNatLt xs xs = false
  | [] => rfl
  | a :: xs => by
      rw [listNatLt.eq_4]
      have hNotLt : ¬(a < a) := Nat.lt_irrefl a
      rw [ite_eq_right hNotLt, ite_eq_left rfl]
      exact listNatLt_irrefl xs

/-- `listNatLt` is transitive. -/
theorem listNatLt_trans :
    ∀ {xs ys zs : List Nat},
      listNatLt xs ys = true → listNatLt ys zs = true → listNatLt xs zs = true
  | [], [], _, h, _ => by cases h
  | [], _ :: _, [], _, h => by cases h
  | [], _ :: _, _ :: _, _, _ => rfl
  | _ :: _, [], _, h, _ => by cases h
  | _ :: _, _ :: _, [], _, h => by cases h
  | a :: xs, b :: ys, c :: zs, h1, h2 => by
      rw [listNatLt.eq_4] at h1 h2 ⊢
      by_cases hab : a < b
      · rw [ite_eq_left hab] at h1
        by_cases hbc : b < c
        · have hac : a < c := Nat.lt_trans hab hbc
          rw [ite_eq_left hac]
        · rw [ite_eq_right hbc] at h2
          by_cases hEq : b = c
          · have hac : a < c := by rw [← hEq]; exact hab
            rw [ite_eq_left hac]
          · rw [ite_eq_right hEq] at h2; cases h2
      · rw [ite_eq_right hab] at h1
        by_cases hEq1 : a = b
        · rw [ite_eq_left hEq1] at h1
          by_cases hbc : b < c
          · have hac : a < c := by rw [hEq1]; exact hbc
            rw [ite_eq_left hac]
          · rw [ite_eq_right hbc] at h2
            by_cases hEq2 : b = c
            · rw [ite_eq_left hEq2] at h2
              have hNotLt : ¬(a < c) := by rw [hEq1, hEq2]; exact Nat.lt_irrefl c
              have hEqAC : a = c := hEq1.trans hEq2
              rw [ite_eq_right hNotLt, ite_eq_left hEqAC]
              exact listNatLt_trans h1 h2
            · rw [ite_eq_right hEq2] at h2; cases h2
        · rw [ite_eq_right hEq1] at h1; cases h1

/-- `listNatLt` is asymmetric. -/
theorem listNatLt_asymm {xs ys : List Nat} (h : listNatLt xs ys = true) :
    listNatLt ys xs = false := by
  cases h2 : listNatLt ys xs with
  | false => rfl
  | true =>
      have hSelf := listNatLt_trans h h2
      rw [listNatLt_irrefl] at hSelf
      cases hSelf

/-- `listNatLt` is trichotomous. -/
theorem listNatLt_trichotomy :
    ∀ (xs ys : List Nat), listNatLt xs ys = true ∨ xs = ys ∨ listNatLt ys xs = true
  | [], [] => Or.inr (Or.inl rfl)
  | [], _ :: _ => Or.inl rfl
  | _ :: _, [] => Or.inr (Or.inr rfl)
  | a :: xs, b :: ys => by
      by_cases hab : a < b
      · refine Or.inl ?_
        rw [listNatLt.eq_4, ite_eq_left hab]
      · by_cases hba : b < a
        · refine Or.inr (Or.inr ?_)
          rw [listNatLt.eq_4, ite_eq_left hba]
        · have hEq : a = b := by omega0
          subst hEq
          rcases listNatLt_trichotomy xs ys with hLt | hTail | hGt
          · refine Or.inl ?_
            rw [listNatLt.eq_4, ite_eq_right (Nat.lt_irrefl a), ite_eq_left rfl]
            exact hLt
          · exact Or.inr (Or.inl (by rw [hTail]))
          · refine Or.inr (Or.inr ?_)
            rw [listNatLt.eq_4, ite_eq_right (Nat.lt_irrefl a), ite_eq_left rfl]
            exact hGt


end

end Purelib.Data.List.Nat.Order
