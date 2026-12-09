module

public import Purelib.LinearAlgebra.SpectralFlow.Branches.SpectralCuts
public import Purelib.RootIsolation.Sturm.Cut.Order
import Purelib.LinearAlgebra.SpectralFlow.Branches.InertiaShift
import Purelib.Data.List.Append
import Purelib.Data.List.Replicate
import Purelib.Tactic.QuotientFreeOmega

/-! Multiplicity-expanded ordered eigenvalue cuts of a finite Hermitian matrix and
rational-threshold comparison principles via shifted inertia counts. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Branches

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List.Append (getElem_append_left getElem_append_right)
open Purelib.Data.List.Replicate (length_replicate)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.RootIsolation.Sturm.Cut

/-! ## 1. Structural multiplicity expansion of ordered singleton cuts -/

private theorem replicate_getElem (k : Nat) (c : SingletonCut) (i : Nat) (hi : i < (List.replicate k c).length) :
    (List.replicate k c)[i]'hi = c := by
  induction k generalizing i with
  | zero => exact (Nat.not_lt_zero i hi).elim
  | succ k ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih j (Nat.lt_of_succ_lt_succ hi)

private def expandCuts : List SingletonCut → List SingletonCut
  | [] => []
  | c :: cs => List.replicate c.multiplicity c ++ expandCuts cs

private theorem expandCuts_length (cs : List SingletonCut) :
    (expandCuts cs).length = (cs.map SingletonCut.multiplicity).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [expandCuts, List.length_append, length_replicate, ih, List.map_cons, List.sum_cons]

private theorem expandCuts_cons_left (c : SingletonCut) (cs : List SingletonCut)
    (i : Nat) (hlt : i < c.multiplicity) (hi : i < (expandCuts (c :: cs)).length) :
    (expandCuts (c :: cs))[i]'hi = c := by
  have hLtRep : i < (List.replicate c.multiplicity c).length := by rw [length_replicate]; exact hlt
  exact (getElem_append_left _ _ i hLtRep hi).trans (replicate_getElem c.multiplicity c i hLtRep)

private theorem expandCuts_cons_right (c : SingletonCut) (cs : List SingletonCut)
    (i : Nat) (hge : c.multiplicity ≤ i) (hi : i < (expandCuts (c :: cs)).length) :
    (expandCuts (c :: cs))[i]'hi =
      (expandCuts cs)[i - c.multiplicity]'(by
        change i < (List.replicate c.multiplicity c ++ expandCuts cs).length at hi
        rw [List.length_append, length_replicate] at hi; omega0) := by
  have hShift : (List.replicate c.multiplicity c).length + (i - c.multiplicity) = i := by
    rw [length_replicate]; omega0
  have hBound : i - c.multiplicity < (expandCuts cs).length := by
    change i < (List.replicate c.multiplicity c ++ expandCuts cs).length at hi
    rw [List.length_append, length_replicate] at hi; omega0
  have hComb : (List.replicate c.multiplicity c).length + (i - c.multiplicity) <
      (List.replicate c.multiplicity c ++ expandCuts cs).length := hShift.symm ▸ hi
  exact (getElem_congr rfl hShift.symm hi).trans
    (getElem_append_right (List.replicate c.multiplicity c) (expandCuts cs) (i - c.multiplicity) hBound hComb)

private theorem expandCuts_getElem_mem (cs : List SingletonCut) (i : Nat) (hi : i < (expandCuts cs).length) :
    (expandCuts cs)[i]'hi ∈ cs := by
  induction cs generalizing i with
  | nil => exact (Nat.not_lt_zero i hi).elim
  | cons c cs ih =>
    by_cases hlt : i < c.multiplicity
    · rw [expandCuts_cons_left c cs i hlt hi]; exact .head _
    · rw [expandCuts_cons_right c cs i (by omega0) hi]
      exact .tail _ (ih (i - c.multiplicity) _)

private theorem sum_zero_of_all_false (P : SingletonCut → Bool) (cs : List SingletonCut)
    (hFalse : ∀ c ∈ cs, P c = false) :
    (cs.map fun c => if P c then c.multiplicity else 0).sum = 0 := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons, List.sum_cons, hFalse c (.head _), ite_eq_right (by decide), Nat.zero_add]
    exact ih fun d md => hFalse d (.tail _ md)

private theorem expandCuts_getElem_pred_iff (P : SingletonCut → Bool)
    (hDown : ∀ {a b : SingletonCut}, CutLt a b → P a = false → P b = false)
    (cs : List SingletonCut) (ord : cs.Pairwise CutLt)
    (i : Nat) (hi : i < (expandCuts cs).length) :
    P ((expandCuts cs)[i]'hi) = true ↔
      i < (cs.map fun c => if P c then c.multiplicity else 0).sum := by
  induction cs generalizing i with
  | nil => exact (Nat.not_lt_zero i hi).elim
  | cons c cs ih =>
    cases ord with
    | cons hHead hTail =>
      rw [List.map_cons, List.sum_cons]
      by_cases hlt : i < c.multiplicity
      · rw [expandCuts_cons_left c cs i hlt hi]
        cases hc : P c with
        | true =>
          rw [ite_eq_left rfl]
          exact ⟨fun _ => by omega0, fun _ => rfl⟩
        | false =>
          rw [ite_eq_right (by decide),
            sum_zero_of_all_false P cs (fun d md => hDown (hHead d md) hc), Nat.add_zero]
          exact ⟨(fun h => by cases h), fun h => (Nat.not_lt_zero i h).elim⟩
      · have hge : c.multiplicity ≤ i := by omega0
        have hiSub : i - c.multiplicity < (expandCuts cs).length := by
          change i < (List.replicate c.multiplicity c ++ expandCuts cs).length at hi
          rw [List.length_append, length_replicate] at hi; omega0
        rw [expandCuts_cons_right c cs i hge hi]
        cases hc : P c with
        | true =>
          rw [ite_eq_left rfl]
          have hNat : i - c.multiplicity < (cs.map fun c => if P c then c.multiplicity else 0).sum ↔
              i < c.multiplicity + (cs.map fun c => if P c then c.multiplicity else 0).sum :=
            ⟨fun h => by omega0, fun h => by omega0⟩
          exact (ih hTail (i - c.multiplicity) hiSub).trans hNat
        | false =>
          have hAllFalse : ∀ d ∈ cs, P d = false := fun d md => hDown (hHead d md) hc
          rw [ite_eq_right (by decide), sum_zero_of_all_false P cs hAllFalse, Nat.add_zero,
            hAllFalse _ (expandCuts_getElem_mem cs (i - c.multiplicity) hiSub)]
          exact ⟨(fun h => by cases h), fun h => (Nat.not_lt_zero i h).elim⟩

private theorem sum_decide_lt_eq (cs : List SingletonCut) (t : Rational) :
    (cs.map fun c => if decide (c.compareRat t = .lt) = true then c.multiplicity else 0).sum =
      (cs.map fun c => if c.compareRat t = .lt then c.multiplicity else 0).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih]
    by_cases h : c.compareRat t = .lt
    · rw [decide_eq_true h, ite_eq_left rfl, ite_eq_left h]
    · rw [decide_eq_false h, ite_eq_right (by decide), ite_eq_right h]

private theorem sum_ne_gt_eq_lt_add_eq (cs : List SingletonCut) (t : Rational) :
    (cs.map fun c => if decide (c.compareRat t ≠ .gt) then c.multiplicity else 0).sum =
      (cs.map fun c => if c.compareRat t = .lt then c.multiplicity else 0).sum +
      (cs.map fun c => if c.compareRat t = .eq then c.multiplicity else 0).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, List.sum_cons, ih]
    cases h : c.compareRat t with
    | lt =>
      rw [decide_eq_true (by decide), ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (by decide)]
      omega0
    | eq =>
      rw [decide_eq_true (by decide), ite_eq_left rfl, ite_eq_right (by decide), ite_eq_left rfl]
      omega0
    | gt =>
      rw [decide_eq_false (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
      omega0

private theorem expandCuts_getElem_mono (cs : List SingletonCut) (ord : cs.Pairwise CutLt)
    {i j : Nat} (hij : i ≤ j) (hi : i < (expandCuts cs).length) (hj : j < (expandCuts cs).length) :
    CutLe ((expandCuts cs)[i]'hi) ((expandCuts cs)[j]'hj) := by
  induction cs generalizing i j with
  | nil => exact (Nat.not_lt_zero i hi).elim
  | cons c cs ih =>
    cases ord with
    | cons hHead hTail =>
      by_cases hiLt : i < c.multiplicity
      · rw [expandCuts_cons_left c cs i hiLt hi]
        by_cases hjLt : j < c.multiplicity
        · rw [expandCuts_cons_left c cs j hjLt hj]
          exact cutLe_refl c
        · rw [expandCuts_cons_right c cs j (by omega0) hj]
          exact .inl (hHead _ (expandCuts_getElem_mem cs (j - c.multiplicity) _))
      · rw [expandCuts_cons_right c cs i (by omega0) hi, expandCuts_cons_right c cs j (by omega0) hj]
        exact ih hTail (by omega0) _ _

private theorem expandCuts_getElem_strict_mono (cs : List SingletonCut) (ord : cs.Pairwise CutLt)
    (simple : ∀ c ∈ cs, c.multiplicity = 1)
    {i j : Nat} (hij : i < j) (hi : i < (expandCuts cs).length) (hj : j < (expandCuts cs).length) :
    CutLt ((expandCuts cs)[i]'hi) ((expandCuts cs)[j]'hj) := by
  induction cs generalizing i j with
  | nil => exact (Nat.not_lt_zero i hi).elim
  | cons c cs ih =>
    cases ord with
    | cons hHead hTail =>
      have hc1 : c.multiplicity = 1 := simple c (.head _)
      cases i with
      | zero =>
        rw [expandCuts_cons_left c cs 0 (by omega0) hi,
          expandCuts_cons_right c cs j (by omega0) hj]
        exact hHead _ (expandCuts_getElem_mem cs (j - c.multiplicity) _)
      | succ i' =>
        rw [expandCuts_cons_right c cs (i' + 1) (by omega0) hi,
          expandCuts_cons_right c cs j (by omega0) hj]
        exact ih hTail (fun d md => simple d (.tail _ md)) (by omega0) _ _

private theorem expandCuts_exists_adj_of_mult_ge_two (cs : List SingletonCut)
    {c : SingletonCut} (hMem : c ∈ cs) (hMult : 2 ≤ c.multiplicity) :
    ∃ i : Nat, ∃ hi1 : i + 1 < (expandCuts cs).length,
      (expandCuts cs)[i]'(Nat.lt_of_succ_lt hi1) = c ∧ (expandCuts cs)[i + 1]'hi1 = c := by
  induction cs with
  | nil => cases hMem
  | cons d ds ih =>
    cases hMem with
    | head =>
      have hLen : 1 < (expandCuts (c :: ds)).length := by
        rw [expandCuts_length, List.map_cons, List.sum_cons]; omega0
      exact ⟨0, hLen,
        expandCuts_cons_left c ds 0 (by omega0) _,
        expandCuts_cons_left c ds 1 (by omega0) _⟩
    | tail _ hTail =>
      obtain ⟨j, hj1, h0, h1⟩ := ih hTail
      have hLen : d.multiplicity + j + 1 < (expandCuts (d :: ds)).length := by
        change d.multiplicity + j + 1 < (List.replicate d.multiplicity d ++ expandCuts ds).length
        rw [List.length_append, length_replicate]; omega0
      refine ⟨d.multiplicity + j, hLen, ?_, ?_⟩
      · rw [expandCuts_cons_right d ds (d.multiplicity + j) (by omega0) _]
        exact (getElem_congr rfl (by omega0) _).trans h0
      · rw [expandCuts_cons_right d ds (d.multiplicity + j + 1) (by omega0) _]
        exact (getElem_congr rfl (by omega0) _).trans h1

/-! ## 2. Multiplicity-expanded ordered Hermitian eigenvalue cuts -/

/-- The `n` eigenvalues of an `n × n` rational Hermitian matrix, listed in nondecreasing order
with each distinct characteristic root repeated according to its exact algebraic multiplicity. -/
def eigenvalueList {n : Nat} (H : SquareMatrix Canonical n) (h : IsHermitian H) : List SingletonCut :=
  expandCuts (spectralCuts.cuts H h)

/-- The multiplicity-expanded eigenvalue list has exact length `n`. -/
theorem eigenvalueList_length {n : Nat} (H : SquareMatrix Canonical n) (h : IsHermitian H) :
    (eigenvalueList H h).length = n :=
  (expandCuts_length (spectralCuts.cuts H h)).trans (spectralCuts.sum_eq H h)

/-- The `k`-th eigenvalue of an `n × n` Hermitian matrix `H` in nondecreasing order (`0`-indexed,
counted with algebraic multiplicity) as an exact algebraic `SingletonCut`. -/
def eigenvalueCuts {n : Nat} (H : SquareMatrix Canonical n) (h : IsHermitian H) (k : Fin n) : SingletonCut :=
  (eigenvalueList H h)[k.val]'(by rw [eigenvalueList_length]; exact k.isLt)

/-- Every indexed eigenvalue belongs to the distinct spectral cut list `spectralCuts.cuts H h`. -/
theorem eigenvalueCuts_mem_cuts {n : Nat} (H : SquareMatrix Canonical n) (h : IsHermitian H) (k : Fin n) :
    eigenvalueCuts H h k ∈ spectralCuts.cuts H h :=
  expandCuts_getElem_mem (spectralCuts.cuts H h) k.val _

/-- The indexed eigenvalues are nondecreasing: `i ≤ j → CutLe (λ_i H) (λ_j H)`. -/
theorem eigenvalueCuts_mono {n : Nat} (H : SquareMatrix Canonical n) (h : IsHermitian H)
    {i j : Fin n} (hij : i ≤ j) :
    CutLe (eigenvalueCuts H h i) (eigenvalueCuts H h j) :=
  expandCuts_getElem_mono (spectralCuts.cuts H h) (spectralCuts.ordered H h) hij _ _

/-- When every distinct eigenvalue cut has multiplicity `1`, the indexed eigenvalues are strictly increasing. -/
theorem eigenvalueCuts_strict_mono_of_simple {n : Nat} (H : SquareMatrix Canonical n) (h : IsHermitian H)
    (simple : ∀ c ∈ spectralCuts.cuts H h, c.multiplicity = 1) {i j : Fin n} (hij : i < j) :
    CutLt (eigenvalueCuts H h i) (eigenvalueCuts H h j) :=
  expandCuts_getElem_strict_mono (spectralCuts.cuts H h) (spectralCuts.ordered H h) simple hij _ _

/-- If a distinct spectral cut `c` has algebraic multiplicity at least `2`, then two adjacent
indexed eigenvalues both equal `c`. -/
theorem exists_adj_eq_of_multiplicity_ge_two {n : Nat}
    (H : SquareMatrix Canonical n) (h : IsHermitian H)
    {c : SingletonCut} (hMem : c ∈ spectralCuts.cuts H h) (hMult : 2 ≤ c.multiplicity) :
    ∃ i : Fin (n - 1),
      eigenvalueCuts H h ⟨i.val, by have := i.isLt; omega0⟩ = c ∧
      eigenvalueCuts H h ⟨i.val + 1, by have := i.isLt; omega0⟩ = c := by
  obtain ⟨i, hi1, h0, h1⟩ := expandCuts_exists_adj_of_mult_ge_two (spectralCuts.cuts H h) hMem hMult
  have hiLen : i + 1 < n := by rw [← eigenvalueList_length H h]; exact hi1
  exact ⟨⟨i, by omega0⟩, h0, h1⟩

/-- Strict upper rational bound: `λ_k(H) < t` iff `k < negInertiaAt H h t`. -/
theorem eigenvalueCuts_lt_rat_iff {n : Nat} (H : SquareMatrix Canonical n) (h : IsHermitian H)
    (k : Fin n) (t : Rational) :
    (eigenvalueCuts H h k).compareRat t = .lt ↔ k.val < negInertiaAt H h t := by
  have hDown : ∀ {a b : SingletonCut}, CutLt a b →
      decide (a.compareRat t = .lt) = false → decide (b.compareRat t = .lt) = false := by
    intro a b ab ha
    rw [CutLt.compareRat_gt_of_not_lt ab (of_decide_eq_false ha)]; decide
  have h1 := expandCuts_getElem_pred_iff (fun c => decide (c.compareRat t = .lt)) hDown
    (spectralCuts.cuts H h) (spectralCuts.ordered H h) k.val
    (by rw [expandCuts_length, spectralCuts.sum_eq]; exact k.isLt)
  have hSum : ((spectralCuts.cuts H h).map fun c =>
        if decide (c.compareRat t = .lt) = true then c.multiplicity else 0).sum =
      negInertiaAt H h t := by
    rw [sum_decide_lt_eq, ← spectralCuts.below_eq_cuts_sum H h t, spectralCuts.below_eq H h t]
  rw [hSum] at h1
  exact ⟨fun hl => h1.mp (decide_eq_true hl), fun hk => of_decide_eq_true (h1.mpr hk)⟩

/-- Non-strict upper rational bound: `λ_k(H) ≤ t` iff `k < negInertiaAt H h t + zeroInertiaAt H h t`. -/
theorem eigenvalueCuts_le_rat_iff {n : Nat} (H : SquareMatrix Canonical n) (h : IsHermitian H)
    (k : Fin n) (t : Rational) :
    (eigenvalueCuts H h k).compareRat t ≠ .gt ↔ k.val < negInertiaAt H h t + zeroInertiaAt H h t := by
  have hDown : ∀ {a b : SingletonCut}, CutLt a b →
      decide (a.compareRat t ≠ .gt) = false → decide (b.compareRat t ≠ .gt) = false := by
    intro a b ab ha
    have hGt : a.compareRat t = .gt := by
      cases hCmp : a.compareRat t with
      | gt => rfl
      | lt => rw [hCmp] at ha; cases ha
      | eq => rw [hCmp] at ha; cases ha
    rw [CutLt.compareRat_gt_of_not_lt ab (by rw [hGt]; decide)]; decide
  have h1 := expandCuts_getElem_pred_iff (fun c => decide (c.compareRat t ≠ .gt)) hDown
    (spectralCuts.cuts H h) (spectralCuts.ordered H h) k.val
    (by rw [expandCuts_length, spectralCuts.sum_eq]; exact k.isLt)
  rw [sum_ne_gt_eq_lt_add_eq, ← spectralCuts.below_eq_cuts_sum H h t,
    ← spectralCuts.atThreshold_eq_cuts_sum H h t,
    spectralCuts.below_eq H h t, spectralCuts.atThreshold_eq H h t] at h1
  exact ⟨fun hl => h1.mp (decide_eq_true hl), fun hk => of_decide_eq_true (h1.mpr hk)⟩

/-- Strict lower rational bound: `λ_k(H) > t` iff `negInertiaAt H h t + zeroInertiaAt H h t ≤ k`. -/
theorem eigenvalueCuts_gt_rat_iff {n : Nat} (H : SquareMatrix Canonical n) (h : IsHermitian H)
    (k : Fin n) (t : Rational) :
    (eigenvalueCuts H h k).compareRat t = .gt ↔ negInertiaAt H h t + zeroInertiaAt H h t ≤ k.val := by
  have hLe := eigenvalueCuts_le_rat_iff H h k t
  constructor
  · intro hGt
    by_cases hLt : k.val < negInertiaAt H h t + zeroInertiaAt H h t
    · exact ((hLe.mpr hLt) hGt).elim
    · omega0
  · intro hGe
    cases hCmp : (eigenvalueCuts H h k).compareRat t with
    | gt => rfl
    | lt => exact (Nat.not_lt.mpr hGe (hLe.mp (by rw [hCmp]; decide))).elim
    | eq => exact (Nat.not_lt.mpr hGe (hLe.mp (by rw [hCmp]; decide))).elim

/-- Non-strict lower rational bound: `λ_k(H) ≥ t` iff `negInertiaAt H h t ≤ k`. -/
theorem eigenvalueCuts_ge_rat_iff {n : Nat} (H : SquareMatrix Canonical n) (h : IsHermitian H)
    (k : Fin n) (t : Rational) :
    (eigenvalueCuts H h k).compareRat t ≠ .lt ↔ negInertiaAt H h t ≤ k.val := by
  have hLt := eigenvalueCuts_lt_rat_iff H h k t
  constructor
  · intro hNotLt
    by_cases hK : k.val < negInertiaAt H h t
    · exact (hNotLt (hLt.mpr hK)).elim
    · omega0
  · intro hGe hC
    exact (Nat.not_lt.mpr hGe (hLt.mp hC)).elim

/-- Exact rational equality: `λ_k(H) = t` iff `negInertiaAt H h t ≤ k < negInertiaAt H h t + zeroInertiaAt H h t`. -/
theorem eigenvalueCuts_eq_rat_iff {n : Nat} (H : SquareMatrix Canonical n) (h : IsHermitian H)
    (k : Fin n) (t : Rational) :
    (eigenvalueCuts H h k).compareRat t = .eq ↔
      negInertiaAt H h t ≤ k.val ∧ k.val < negInertiaAt H h t + zeroInertiaAt H h t := by
  have hGe := eigenvalueCuts_ge_rat_iff H h k t
  have hLe := eigenvalueCuts_le_rat_iff H h k t
  constructor
  · intro hEq
    exact ⟨hGe.mp (by rw [hEq]; decide), hLe.mp (by rw [hEq]; decide)⟩
  · rintro ⟨h1, h2⟩
    cases hCmp : (eigenvalueCuts H h k).compareRat t with
    | eq => rfl
    | lt => exact ((hGe.mpr h1) hCmp).elim
    | gt => exact ((hLe.mpr h2) hCmp).elim

/-! ## 3. Universal inertia-to-eigenvalue comparison, shift, and negation laws -/

private theorem ordering_eq_of_lt_gt_iff {a b : Ordering}
    (hLt : a = .lt ↔ b = .lt) (hGt : a = .gt ↔ b = .gt) : a = b := by
  cases a <;> cases b
  · rfl
  · exact (by cases hLt.mp rfl)
  · exact (by cases hLt.mp rfl)
  · exact (by cases hLt.mpr rfl)
  · rfl
  · exact (by cases hGt.mpr rfl)
  · exact (by cases hGt.mp rfl)
  · exact (by cases hGt.mp rfl)
  · rfl

/-- **Rational shift law for eigenvalues:** `(λ_k(H - c I)).compareRat t = (λ_k(H)).compareRat (t + c)`. -/
theorem eigenvalueCuts_shift_compareRat {n : Nat} (H : SquareMatrix Canonical n) (h : IsHermitian H)
    (c : Rational) (k : Fin n) (t : Rational) :
    (eigenvalueCuts (shiftHermitian H c) (isHermitian_shiftHermitian h c) k).compareRat t =
      (eigenvalueCuts H h k).compareRat (t + c) := by
  apply ordering_eq_of_lt_gt_iff
  · exact (eigenvalueCuts_lt_rat_iff _ _ k t).trans
      (by rw [negInertiaAt_shiftHermitian H h c t]; exact (eigenvalueCuts_lt_rat_iff H h k (t + c)).symm)
  · exact (eigenvalueCuts_gt_rat_iff _ _ k t).trans
      (by rw [negInertiaAt_shiftHermitian H h c t, zeroInertiaAt_shiftHermitian H h c t]
          exact (eigenvalueCuts_gt_rat_iff H h k (t + c)).symm)

/-- Negating a Hermitian matrix reverses and negates its eigenvalue cuts. -/
theorem eigenvalueCuts_neg_compareRat {n : Nat} (H : SquareMatrix Canonical n) (h : IsHermitian H)
    (k : Fin n) (t : Rational) :
    (eigenvalueCuts (SquareMatrix.Arithmetic.neg H) (isHermitian_neg h) k).compareRat t =
      ((eigenvalueCuts H h k.rev).compareRat (-t)).swap := by
  have hTot := inertiaAt_total H h (-t)
  have hRev : k.rev.val = n - (k.val + 1) := rfl
  have hkLt := k.isLt
  have hSwapLt (o : Ordering) : o.swap = .lt ↔ o = .gt := by cases o <;> decide
  have hSwapGt (o : Ordering) : o.swap = .gt ↔ o = .lt := by cases o <;> decide
  apply ordering_eq_of_lt_gt_iff
  · refine (eigenvalueCuts_lt_rat_iff _ _ k t).trans ?_
    rw [negInertiaAt_neg H h t]
    exact ⟨fun hK => (hSwapLt _).mpr ((eigenvalueCuts_gt_rat_iff H h k.rev (-t)).mpr (by omega0)),
      fun hS => by have hK := (eigenvalueCuts_gt_rat_iff H h k.rev (-t)).mp ((hSwapLt _).mp hS); omega0⟩
  · refine (eigenvalueCuts_gt_rat_iff _ _ k t).trans ?_
    rw [negInertiaAt_neg H h t, zeroInertiaAt_neg H h t]
    exact ⟨fun hK => (hSwapGt _).mpr ((eigenvalueCuts_lt_rat_iff H h k.rev (-t)).mpr (by omega0)),
      fun hS => by have hK := (eigenvalueCuts_lt_rat_iff H h k.rev (-t)).mp ((hSwapGt _).mp hS); omega0⟩

/-- Universal eigenvalue comparison from shifted negative inertia:
if every rational threshold `t` with `j < negInertiaAt B t` also satisfies `i < negInertiaAt A t`,
then `CutLe (λ_i A) (λ_j B)`. -/
theorem eigenvalueCuts_le_of_negInertia_imp {n m : Nat}
    {A : SquareMatrix Canonical n} (hA : IsHermitian A)
    {B : SquareMatrix Canonical m} (hB : IsHermitian B)
    (i : Fin n) (j : Fin m)
    (hImp : ∀ t : Rational, j.val < negInertiaAt B hB t → i.val < negInertiaAt A hA t) :
    CutLe (eigenvalueCuts A hA i) (eigenvalueCuts B hB j) :=
  cutLe_of_compareRat_lt_imp fun t hBt =>
    (eigenvalueCuts_lt_rat_iff A hA i t).mpr (hImp t ((eigenvalueCuts_lt_rat_iff B hB j t).mp hBt))

/-- Universal eigenvalue equality: if two Hermitian matrices have identical shifted negative inertia
at every rational threshold, then all corresponding eigenvalues coincide as singleton cuts. -/
theorem eigenvalueCuts_same_of_negInertia_eq {n : Nat}
    {A B : SquareMatrix Canonical n} (hA : IsHermitian A) (hB : IsHermitian B)
    (hEq : ∀ t : Rational, negInertiaAt A hA t = negInertiaAt B hB t) (k : Fin n) :
    SameCut (eigenvalueCuts A hA k) (eigenvalueCuts B hB k) :=
  cutLe_antisymm
    (eigenvalueCuts_le_of_negInertia_imp hA hB k k (fun t h => by rwa [hEq t]))
    (eigenvalueCuts_le_of_negInertia_imp hB hA k k (fun t h => by rwa [← hEq t]))

/-- Equal Hermitian matrices have coinciding eigenvalue cuts at every index. -/
theorem eigenvalueCuts_congr {n : Nat}
    {A B : SquareMatrix Canonical n} (hA : IsHermitian A) (hB : IsHermitian B)
    (hEq : A = B) (k : Fin n) :
    SameCut (eigenvalueCuts A hA k) (eigenvalueCuts B hB k) :=
  eigenvalueCuts_same_of_negInertia_eq hA hB (fun t => negInertiaAt_congr hA hB hEq t) k

end Purelib.LinearAlgebra.SpectralFlow.Branches

end
