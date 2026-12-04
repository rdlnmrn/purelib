module

public import Purelib.LinearAlgebra.SpectralFlow.Branches.Rellich
public import Purelib.LinearAlgebra.SpectralFlow.Computation
public import Purelib.LinearAlgebra.SpectralFlow.Crossings.HigherOrder
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.LinearAlgebra.Matrix.Multiplication
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Branch-level spectral flow bridge

Constructs zero-separated spectral partitions (`ZeroSeparatedPartition`), counts
strictly negative eigenvalue branches both window-wise (`negBranchCount`) and
ordinal-wise (`ordinalBelowZero`), proves exact local correspondence between
certified crossing events (`InteriorCrossing`, `IsolatedCrossing`, `RellichSplit`)
and individual branch zero-crossings, and proves `signedFlow_eq_branch_crossings`
for both `PathInventory` and `IsolatedPathInventory`.
-/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Branches

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix.Multiplication (scaleIdentity scaleIdentity_apply)
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.SpectralFlow
open Purelib.LinearAlgebra.SpectralFlow.Algebra
open Purelib.LinearAlgebra.SpectralFlow.Crossings

/-! ## 1. Zero-shift identification and zero-separated spectral partitions -/

/-- Shifting a Hermitian matrix by `0` leaves it identically unchanged: `shiftHermitian A 0 = A`. -/
theorem shiftHermitian_zero {n : Nat} (A : SquareMatrix Canonical n) :
    shiftHermitian A 0 = A := by
  apply SquareMatrix.matrix_ext
  intro r c
  unfold shiftHermitian
  rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply, scaleIdentity_apply]
  by_cases h : r = c
  · rw [ite_eq_left h]
    apply Gaussian.Basic.ext
    · change (A r c).re + -(0 : Rational) = (A r c).re; ring1
    · change (A r c).im + -(0 : Rational) = (A r c).im; ring1
  · rw [ite_eq_right h]
    apply Gaussian.Basic.ext
    · change (A r c).re + -(0 : Rational) = (A r c).re; ring1
    · change (A r c).im + -(0 : Rational) = (A r c).im; ring1

/-- `negInertiaAt A hA 0` equals `(Diagonalization.build A hA).signCounts.negative`. -/
theorem negInertiaAt_zero_eq {n : Nat} (A : SquareMatrix Canonical n) (hA : IsHermitian A) :
    negInertiaAt A hA 0 = (Diagonalization.build A hA).signCounts.negative :=
  congrArg SignCounts.negative
    (signCounts_eq_of_matrix_eq (shiftHermitian_zero A) (isHermitian_shiftHermitian hA 0) hA)

/-- `zeroInertiaAt A hA 0` equals `(Diagonalization.build A hA).signCounts.zero`. -/
theorem zeroInertiaAt_zero_eq {n : Nat} (A : SquareMatrix Canonical n) (hA : IsHermitian A) :
    zeroInertiaAt A hA 0 = (Diagonalization.build A hA).signCounts.zero :=
  congrArg SignCounts.zero
    (signCounts_eq_of_matrix_eq (shiftHermitian_zero A) (isHermitian_shiftHermitian hA 0) hA)

set_option genInjectivity false in
/-- A `SpectralPartition A hA` in which every window lies cleanly on one side of `0`
(`upper ≤ 0` or `0 ≤ lower`), guaranteeing `zeroInertiaAt A hA 0 = 0` and exact branch-level
sign classification. -/
structure ZeroSeparatedPartition {n : Nat} (A : SquareMatrix Canonical n) (hA : IsHermitian A) : Type where
  /-- Underlying complete ordered spectral partition of `A`. -/
  partition : SpectralPartition A hA
  /-- Every window lies completely below `0` or completely above `0`. -/
  avoidsZero : ∀ i : Fin partition.windows.length,
    (partition.windows[i.val]).candidate.upper ≤ 0 ∨ 0 ≤ (partition.windows[i.val]).candidate.lower

constructive_injectivity ZeroSeparatedPartition

namespace ZeroSeparatedPartition

/-- Zero is never an eigenvalue of a matrix admitting a `ZeroSeparatedPartition`: derived
directly from `partition` and `avoidsZero`. -/
theorem zeroClear {n : Nat} {A : SquareMatrix Canonical n} {hA : IsHermitian A}
    (zp : ZeroSeparatedPartition A hA) :
    zeroInertiaAt A hA 0 = 0 := by
  let k := negInertiaAt A hA 0
  have hTot := inertiaAt_total A hA 0
  by_cases hk : k < n
  · let sel := zp.partition.selectOrdinal ⟨k, hk⟩
    let w := zp.partition.windows[sel.label.val]'sel.label.isLt
    have hLo : negInertiaAt A hA w.candidate.lower ≤ k := sel.aligned.lower_le
    have hHi : k < negInertiaAt A hA w.candidate.upper := sel.aligned.lt_upper
    cases zp.avoidsZero sel.label with
    | inl hUppLe =>
        have hUppLe' : w.candidate.upper ≤ 0 := hUppLe
        have hMono := negInertiaAt_mono A hA hUppLe'
        omega0
    | inr hZeroLe =>
        have hZeroLe' : 0 ≤ w.candidate.lower := hZeroLe
        by_cases hEq0 : (0 : Rational) = w.candidate.lower
        · rw [hEq0]
          exact w.witness.lowerClear
        · have hLt0 : (0 : Rational) < w.candidate.lower :=
            ⟨hZeroLe', fun hGe => hEq0 (Basic.le_antisymm _ _ hZeroLe' hGe)⟩
          have hStep := negInertiaAt_add_zero_le A hA hLt0
          omega0
  · omega0

/-- Total multiplicity of all windows strictly below `0` (`upper ≤ 0`). -/
@[expose] def negBranchCount {n : Nat} {A : SquareMatrix Canonical n} {hA : IsHermitian A}
    (zp : ZeroSeparatedPartition A hA) : Nat :=
  sumFinNat fun i : Fin zp.partition.windows.length =>
    if (zp.partition.windows[i.val]).candidate.upper ≤ 0 then
      (zp.partition.windows[i.val]).candidate.multiplicity
    else 0

/-- Per-ordinal indicator (`1` if `λ_k(A) < 0`, `0` if `λ_k(A) > 0`), read directly from
the `AlignedSelection` of `zp.partition.selectOrdinal k`. -/
@[expose] def ordinalBelowZero {n : Nat} {A : SquareMatrix Canonical n} {hA : IsHermitian A}
    (zp : ZeroSeparatedPartition A hA) (k : Fin n) : Nat :=
  let sel := zp.partition.selectOrdinal k
  if (zp.partition.windows[sel.label.val]'sel.label.isLt).candidate.upper ≤ 0 then 1 else 0

/-- For every ordinal `k : Fin n`, `ordinalBelowZero zp k = 1` iff `k < negInertiaAt A hA 0`. -/
theorem ordinalBelowZero_eq_ite {n : Nat} {A : SquareMatrix Canonical n} {hA : IsHermitian A}
    (zp : ZeroSeparatedPartition A hA) (k : Fin n) :
    zp.ordinalBelowZero k = if k.val < negInertiaAt A hA 0 then 1 else 0 := by
  unfold ordinalBelowZero
  dsimp only
  let sel := zp.partition.selectOrdinal k
  let w := zp.partition.windows[sel.label.val]'sel.label.isLt
  have hLo : negInertiaAt A hA w.candidate.lower ≤ k.val := sel.aligned.lower_le
  have hHi : k.val < negInertiaAt A hA w.candidate.upper := sel.aligned.lt_upper
  change (if w.candidate.upper ≤ 0 then 1 else 0) = if k.val < negInertiaAt A hA 0 then 1 else 0
  cases zp.avoidsZero sel.label with
  | inl hUppLe =>
      have hUppLe' : w.candidate.upper ≤ 0 := hUppLe
      have hMono := negInertiaAt_mono A hA hUppLe'
      have hLt : k.val < negInertiaAt A hA 0 := Nat.lt_of_lt_of_le hHi hMono
      rw [ite_eq_left hUppLe', ite_eq_left hLt]
  | inr hZeroLe =>
      have hZeroLe' : 0 ≤ w.candidate.lower := hZeroLe
      have hMono := negInertiaAt_mono A hA hZeroLe'
      have hNotLt : ¬ k.val < negInertiaAt A hA 0 := Nat.not_lt.mpr (Nat.le_trans hMono hLo)
      have hNotUpp : ¬ w.candidate.upper ≤ 0 := fun hUpp =>
        not_lt_of_ge (hUpp.trans hZeroLe') w.witness.ordered
      rw [ite_eq_right hNotUpp, ite_eq_right hNotLt]

/-- Counting strictly negative ordinals over `Fin n` equals `negInertiaAt A hA 0`. -/
theorem sum_ordinalBelowZero_eq_negInertia {n : Nat} {A : SquareMatrix Canonical n} {hA : IsHermitian A}
    (zp : ZeroSeparatedPartition A hA) :
    sumFinNat (zp.ordinalBelowZero) = negInertiaAt A hA 0 := by
  have hBound : negInertiaAt A hA 0 ≤ n := by
    have hTot := inertiaAt_total A hA 0
    omega0
  have hCongr : sumFinNat zp.ordinalBelowZero =
      sumFinNat (fun k : Fin n => if k.val < negInertiaAt A hA 0 then 1 else 0) :=
    sumFinNat_congr fun k => zp.ordinalBelowZero_eq_ite k
  rw [hCongr]
  exact sumFinNat_count_lt n (negInertiaAt A hA 0) hBound

/-- Window-level negative branch count `negBranchCount` equals `negInertiaAt A hA 0`. -/
theorem negBranchCount_eq_negInertia {n : Nat} {A : SquareMatrix Canonical n} {hA : IsHermitian A}
    (zp : ZeroSeparatedPartition A hA) :
    zp.negBranchCount = negInertiaAt A hA 0 := by
  have hAux : ∀ (ws : List (CertifiedWindow A hA)) (lo hi : Rational),
      OrderedInBounds lo hi ws →
      (∀ i : Fin ws.length, (ws[i.val]).candidate.upper ≤ 0 ∨ 0 ≤ (ws[i.val]).candidate.lower) →
      (∀ i : Fin ws.length,
        negInertiaAt A hA (ws[i.val]).candidate.lower =
          negInertiaAt A hA lo + prefixMultiplicity ws i.val) →
      negInertiaAt A hA hi - negInertiaAt A hA lo = windowListMultiplicity ws →
      lo ≤ 0 → 0 ≤ hi →
      sumFinNat (fun i : Fin ws.length =>
        if (ws[i.val]).candidate.upper ≤ 0 then (ws[i.val]).candidate.multiplicity else 0) =
        negInertiaAt A hA 0 - negInertiaAt A hA lo := by
    intro ws
    induction ws with
    | nil =>
        intro lo hi _ _ _ hTot hLo0 h0Hi
        have hM1 := negInertiaAt_mono A hA hLo0
        have hM2 := negInertiaAt_mono A hA h0Hi
        change 0 = negInertiaAt A hA 0 - negInertiaAt A hA lo
        change negInertiaAt A hA hi - negInertiaAt A hA lo = 0 at hTot
        omega0
    | cons w rest ih =>
        intro lo hi hOrd hAvoid hGap hTot hLo0 h0Hi
        have hWLo : lo ≤ w.candidate.lower := hOrd.1
        have hRestOrd : OrderedInBounds w.candidate.upper hi rest := hOrd.2
        have hGap0 : negInertiaAt A hA w.candidate.lower = negInertiaAt A hA lo := by
          have h0 := hGap ⟨0, Nat.succ_pos _⟩
          have hPref0 : prefixMultiplicity (w :: rest) 0 = 0 := by
            unfold prefixMultiplicity
            exact (sumFinNat_congr fun j => ite_eq_right (Nat.not_lt_zero _)).trans sumFinNat_zero
          change negInertiaAt A hA w.candidate.lower = negInertiaAt A hA lo + prefixMultiplicity (w :: rest) 0 at h0
          rw [hPref0, Nat.add_zero] at h0
          exact h0
        have hUppEq : negInertiaAt A hA w.candidate.upper =
            negInertiaAt A hA lo + w.candidate.multiplicity := by
          have hCnt := w.witness.count_eq
          have hM := negInertiaAt_mono A hA w.witness.ordered.le
          omega0
        cases hAvoid ⟨0, Nat.succ_pos _⟩ with
        | inl hUppLe0 =>
            have hUppLe0' : w.candidate.upper ≤ 0 := hUppLe0
            change (if w.candidate.upper ≤ 0 then w.candidate.multiplicity else 0) +
                sumFinNat (fun j : Fin rest.length =>
                  if (rest[j.val]).candidate.upper ≤ 0 then (rest[j.val]).candidate.multiplicity else 0) = _
            rw [ite_eq_left hUppLe0']
            have hRestGap : ∀ j : Fin rest.length,
                negInertiaAt A hA (rest[j.val]).candidate.lower =
                  negInertiaAt A hA w.candidate.upper + prefixMultiplicity rest j.val := by
              intro j
              have hj := hGap ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
              have hPrefS : prefixMultiplicity (w :: rest) (j.val + 1) =
                  w.candidate.multiplicity + prefixMultiplicity rest j.val := by
                unfold prefixMultiplicity
                change (if 0 < j.val + 1 then w.candidate.multiplicity else 0) +
                    sumFinNat (fun r : Fin rest.length =>
                      if r.succ.val < j.val + 1 then (rest[r.val]).candidate.multiplicity else 0) =
                  w.candidate.multiplicity +
                    sumFinNat (fun r : Fin rest.length =>
                      if r.val < j.val then (rest[r.val]).candidate.multiplicity else 0)
                rw [ite_eq_left (Nat.succ_pos _)]
                congr 1
                apply sumFinNat_congr; intro r
                match Nat.lt_or_ge r.val j.val with
                | Or.inl hlt => rw [ite_eq_left (by change r.val + 1 < j.val + 1; omega0), ite_eq_left hlt]
                | Or.inr hge => rw [ite_eq_right (by change ¬ r.val + 1 < j.val + 1; omega0),
                    ite_eq_right (Nat.not_lt.mpr hge)]
              change negInertiaAt A hA (rest[j.val]).candidate.lower =
                negInertiaAt A hA lo + prefixMultiplicity (w :: rest) (j.val + 1) at hj
              rw [hPrefS] at hj
              omega0
            have hRestTot : negInertiaAt A hA hi - negInertiaAt A hA w.candidate.upper =
                windowListMultiplicity rest := by
              change negInertiaAt A hA hi - negInertiaAt A hA lo =
                w.candidate.multiplicity + windowListMultiplicity rest at hTot
              have hM := negInertiaAt_mono A hA (hUppLe0.trans h0Hi)
              omega0
            have hIH := ih w.candidate.upper hi hRestOrd
              (fun j => hAvoid ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) hRestGap hRestTot hUppLe0' h0Hi
            rw [hIH]
            have hM1 := negInertiaAt_mono A hA hUppLe0'
            have hM2 := negInertiaAt_mono A hA (hWLo.trans w.witness.ordered.le)
            omega0
        | inr hZeroLeLo =>
            have hZeroLeLo' : 0 ≤ w.candidate.lower := hZeroLeLo
            have hNotUpp : ¬ w.candidate.upper ≤ 0 := fun hU =>
              not_lt_of_ge (hU.trans hZeroLeLo') w.witness.ordered
            change (if w.candidate.upper ≤ 0 then w.candidate.multiplicity else 0) +
                sumFinNat (fun j : Fin rest.length =>
                  if (rest[j.val]).candidate.upper ≤ 0 then (rest[j.val]).candidate.multiplicity else 0) = _
            rw [ite_eq_right hNotUpp, Nat.zero_add]
            have hAllPos : ∀ j : Fin rest.length, ¬ (rest[j.val]).candidate.upper ≤ 0 := by
              intro j hU
              have hLt := orderedInBounds_get_lt hOrd (i := ⟨0, Nat.succ_pos _⟩)
                (j := ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) (Nat.succ_pos _)
              have hOrdW : (rest[j.val]).candidate.lower < (rest[j.val]).candidate.upper :=
                (rest[j.val]).witness.ordered
              have hLe0 : w.candidate.lower < (rest[j.val]).candidate.upper :=
                lt_trans (lt_of_lt_of_le w.witness.ordered hLt) hOrdW
              exact not_lt_of_ge (hU.trans hZeroLeLo') hLe0
            have hSum0 : sumFinNat (fun j : Fin rest.length =>
                if (rest[j.val]).candidate.upper ≤ 0 then (rest[j.val]).candidate.multiplicity else 0) = 0 :=
              (sumFinNat_congr fun j => ite_eq_right (hAllPos j)).trans sumFinNat_zero
            rw [hSum0]
            have hM1 := negInertiaAt_mono A hA hLo0
            have hM2 := negInertiaAt_mono A hA hZeroLeLo'
            omega0
  by_cases hEmpty : zp.partition.windows = []
  · have hn0 : n = 0 := by
      have hT := zp.partition.totalMultiplicity
      rw [hEmpty] at hT
      exact hT.symm
    have hNeg0 : negInertiaAt A hA 0 = 0 := by
      have hTot := inertiaAt_total A hA 0
      omega0
    unfold negBranchCount
    rw [hNeg0]
    have hLen0 : zp.partition.windows.length = 0 := by rw [hEmpty]; rfl
    have hCast : ∀ {m : Nat}, m = 0 → ∀ (f : Fin m → Nat), sumFinNat f = 0 := by
      intro m hm; subst hm; intro _; rfl
    exact hCast hLen0 _
  · let R := strictSpectralRadius A
    have hRPos := strictSpectralRadius_pos A
    have hNegR := inertiaAt_neg_strictRadius A hA
    have hPosR := inertiaAt_pos_strictRadius A hA
    have hNegRLt0 : -R ≤ 0 := by
      have h := neg_lt_neg_direct hRPos; rw [neg_zero] at h; exact h.le
    have hLoOuter : min zp.partition.outerLower (-R) ≤ 0 :=
      (Basic.min_le_right _ _).trans hNegRLt0
    have hHiOuter : 0 ≤ max zp.partition.outerUpper R :=
      hRPos.le.trans (Basic.le_max_right _ _)
    have hOrdW : OrderedInBounds (min zp.partition.outerLower (-R)) (max zp.partition.outerUpper R)
        zp.partition.windows :=
      orderedInBounds_widen (Basic.min_le_left _ _) (Basic.le_max_left _ _) zp.partition.ordered
    have hNegMin : negInertiaAt A hA (min zp.partition.outerLower (-R)) = 0 := by
      have hM := negInertiaAt_mono A hA (Basic.min_le_right zp.partition.outerLower (-R))
      have h0 : negInertiaAt A hA (-R) = 0 := hNegR.1
      omega0
    have hNegMax : negInertiaAt A hA (max zp.partition.outerUpper R) = n := by
      have hM := negInertiaAt_mono A hA (Basic.le_max_right zp.partition.outerUpper R)
      have hT := inertiaAt_total A hA (max zp.partition.outerUpper R)
      have hn : negInertiaAt A hA R = n := hPosR.1
      omega0
    have hRes := hAux zp.partition.windows (min zp.partition.outerLower (-R))
      (max zp.partition.outerUpper R) hOrdW zp.avoidsZero
      (fun i => by rw [hNegMin, Nat.zero_add]; exact zp.partition.gapFree i)
      (by rw [hNegMin, hNegMax, Nat.sub_zero, zp.partition.totalMultiplicity])
      hLoOuter hHiOuter
    rw [hNegMin, Nat.sub_zero] at hRes
    exact hRes

/-- Window-level `negBranchCount` equals `(Diagonalization.build A hA).signCounts.negative`. -/
theorem negBranchCount_eq_diag_negative {n : Nat} {A : SquareMatrix Canonical n} {hA : IsHermitian A}
    (zp : ZeroSeparatedPartition A hA) :
    zp.negBranchCount = (Diagonalization.build A hA).signCounts.negative :=
  zp.negBranchCount_eq_negInertia.trans (negInertiaAt_zero_eq A hA)

/-- Every window in an `OrderedInBounds lo hi ws` list lies inside `[lo, hi]`. -/
private theorem orderedInBounds_get_bounds {n : Nat} {A : SquareMatrix Canonical n}
    {hA : IsHermitian A} {lo hi : Rational} {ws : List (CertifiedWindow A hA)}
    (hOrd : OrderedInBounds lo hi ws) (i : Fin ws.length) :
    lo ≤ (ws[i.val]).candidate.lower ∧ (ws[i.val]).candidate.upper ≤ hi := by
  induction ws generalizing lo with
  | nil => exact Fin.elim0 i
  | cons w rest ih =>
      rcases i with ⟨iv, hiv⟩
      cases iv with
      | zero =>
          have hUp : w.candidate.upper ≤ hi := by
            have hAux : ∀ {a b : Rational} (xs : List (CertifiedWindow A hA)),
                OrderedInBounds a b xs → a ≤ b := by
              intro a b xs
              induction xs generalizing a with
              | nil => intro h; exact h
              | cons y ys ihy =>
                  intro h
                  exact h.1.trans (y.witness.ordered.le.trans (ihy h.2))
            exact hAux rest hOrd.2
          exact ⟨hOrd.1, hUp⟩
      | succ k =>
          have hSub := ih hOrd.2 ⟨k, Nat.lt_of_succ_lt_succ hiv⟩
          exact ⟨hOrd.1.trans (w.witness.ordered.le.trans hSub.1), hSub.2⟩

/-- Executable builder for a `ZeroSeparatedPartition A hA` at bisection depth `depth`,
splitting `[-R, R]` at `0` first so every window avoids `0`. -/
@[expose] def prepare {n : Nat} (A : SquareMatrix Canonical n) (hA : IsHermitian A)
    (hZeroClear : zeroInertiaAt A hA 0 = 0) (depth : Nat) :
    ZeroSeparatedPartition A hA :=
  let R := strictSpectralRadius A
  have hRPos := strictSpectralRadius_pos A
  have hNegR := inertiaAt_neg_strictRadius A hA
  have hPosR := inertiaAt_pos_strictRadius A hA
  have hNegLt0 : -R < 0 := by
    have h := neg_lt_neg_direct hRPos; rw [neg_zero] at h; exact h
  let negCnt := negInertiaAt A hA 0
  let posCnt := n - negCnt
  have hNegLeN : negCnt ≤ n := by have hT := inertiaAt_total A hA 0; omega0
  let leftWins : List (CertifiedWindow A hA) :=
    if hL : 0 < negCnt then
      bisectWindow A hA depth ⟨⟨-R, 0, negCnt⟩,
        ⟨hNegLt0, hL, hNegR.2, hZeroClear, by rw [hNegR.1, Nat.sub_zero]⟩⟩
    else []
  let rightWins : List (CertifiedWindow A hA) :=
    if hR : 0 < posCnt then
      bisectWindow A hA depth ⟨⟨0, R, posCnt⟩,
        ⟨hRPos, hR, hZeroClear, hPosR.2, by rw [hPosR.1]⟩⟩
    else []
  have hOrdL : OrderedInBounds (-R) 0 leftWins := by
    dsimp only [leftWins]
    by_cases hL : 0 < negCnt
    · rw [dite_eq_left hL]
      exact bisectWindow_ordered A hA depth ⟨⟨-R, 0, negCnt⟩,
        ⟨hNegLt0, hL, hNegR.2, hZeroClear, by rw [hNegR.1, Nat.sub_zero]⟩⟩
    · rw [dite_eq_right hL]; exact hNegLt0.le
  have hOrdR : OrderedInBounds 0 R rightWins := by
    dsimp only [rightWins]
    by_cases hR : 0 < posCnt
    · rw [dite_eq_left hR]
      exact bisectWindow_ordered A hA depth ⟨⟨0, R, posCnt⟩,
        ⟨hRPos, hR, hZeroClear, hPosR.2, by rw [hPosR.1]⟩⟩
    · rw [dite_eq_right hR]; exact hRPos.le
  have hMultL : windowListMultiplicity leftWins = negCnt := by
    dsimp only [leftWins]
    by_cases hL : 0 < negCnt
    · rw [dite_eq_left hL]; exact bisectWindow_multiplicity A hA depth _
    · rw [dite_eq_right hL]; change 0 = negCnt; omega0
  have hMultR : windowListMultiplicity rightWins = posCnt := by
    dsimp only [rightWins]
    by_cases hR : 0 < posCnt
    · rw [dite_eq_left hR]; exact bisectWindow_multiplicity A hA depth _
    · rw [dite_eq_right hR]; change 0 = posCnt; omega0
  have hGapL : ∀ i : Fin leftWins.length,
      negInertiaAt A hA (leftWins[i.val]).candidate.lower = prefixMultiplicity leftWins i.val := by
    intro i
    by_cases hL : 0 < negCnt
    · let wL : CertifiedWindow A hA := ⟨⟨-R, 0, negCnt⟩,
        ⟨hNegLt0, hL, hNegR.2, hZeroClear, by rw [hNegR.1, Nat.sub_zero]⟩⟩
      have hDef : leftWins = bisectWindow A hA depth wL := by
        dsimp only [leftWins]; rw [dite_eq_left hL]
      have hLenEq : leftWins.length = (bisectWindow A hA depth wL).length :=
        congrArg List.length hDef
      have hG := bisectWindow_gapFree A hA depth wL ⟨i.val, hLenEq ▸ i.isLt⟩
      change negInertiaAt A hA _ = negInertiaAt A hA (-R) + _ at hG
      rw [hNegR.1, Nat.zero_add] at hG
      have hTrans : ∀ (xs ys : List (CertifiedWindow A hA)) (eq : xs = ys) (j : Fin xs.length),
          negInertiaAt A hA (ys[j.val]'(congrArg List.length eq ▸ j.isLt)).candidate.lower =
            prefixMultiplicity ys j.val →
          negInertiaAt A hA (xs[j.val]).candidate.lower = prefixMultiplicity xs j.val := by
        intro xs ys eq; subst eq; intro _ h; exact h
      exact hTrans leftWins (bisectWindow A hA depth wL) hDef i hG
    · have hNil : leftWins = [] := by dsimp only [leftWins]; rw [dite_eq_right hL]
      have hLen0 : leftWins.length = 0 := by rw [hNil]; rfl
      exact False.elim (Nat.not_lt_zero i.val (hLen0 ▸ i.isLt))
  have hGapR : ∀ i : Fin rightWins.length,
      negInertiaAt A hA (rightWins[i.val]).candidate.lower =
        negCnt + prefixMultiplicity rightWins i.val := by
    intro i
    by_cases hR : 0 < posCnt
    · let wR : CertifiedWindow A hA := ⟨⟨0, R, posCnt⟩,
        ⟨hRPos, hR, hZeroClear, hPosR.2, by rw [hPosR.1]⟩⟩
      have hDef : rightWins = bisectWindow A hA depth wR := by
        dsimp only [rightWins]; rw [dite_eq_left hR]
      have hLenEq : rightWins.length = (bisectWindow A hA depth wR).length :=
        congrArg List.length hDef
      have hG := bisectWindow_gapFree A hA depth wR ⟨i.val, hLenEq ▸ i.isLt⟩
      have hTrans : ∀ (xs ys : List (CertifiedWindow A hA)) (eq : xs = ys) (j : Fin xs.length),
          negInertiaAt A hA (ys[j.val]'(congrArg List.length eq ▸ j.isLt)).candidate.lower =
            negCnt + prefixMultiplicity ys j.val →
          negInertiaAt A hA (xs[j.val]).candidate.lower = negCnt + prefixMultiplicity xs j.val := by
        intro xs ys eq; subst eq; intro _ h; exact h
      exact hTrans rightWins (bisectWindow A hA depth wR) hDef i hG
    · have hNil : rightWins = [] := by dsimp only [rightWins]; rw [dite_eq_right hR]
      have hLen0 : rightWins.length = 0 := by rw [hNil]; rfl
      exact False.elim (Nat.not_lt_zero i.val (hLen0 ▸ i.isLt))
  { partition :=
      { outerLower := -R
        outerUpper := R
        windows := leftWins ++ rightWins
        ordered := orderedInBounds_append hOrdL hOrdR
        totalMultiplicity := by
          rw [windowListMultiplicity_append, hMultL, hMultR]
          omega0
        gapFree := fun i => by
          by_cases hLeft : i.val < leftWins.length
          · rw [listGetElem_append_left leftWins rightWins hLeft i.isLt,
              prefixMultiplicity_append_left leftWins rightWins hLeft]
            exact hGapL ⟨i.val, hLeft⟩
          · have hGe : leftWins.length ≤ i.val := Nat.le_of_not_lt hLeft
            have hk : i.val - leftWins.length < rightWins.length := by
              have hLen : i.val < leftWins.length + rightWins.length := List.length_append ▸ i.isLt
              omega0
            rw [listGetElem_append_right leftWins rightWins hGe i.isLt hk]
            have hIdx : i.val = leftWins.length + (i.val - leftWins.length) := by omega0
            conv_rhs => rw [hIdx]
            rw [prefixMultiplicity_append_right leftWins rightWins (i.val - leftWins.length), hMultL]
            exact hGapR ⟨i.val - leftWins.length, hk⟩ }
    avoidsZero := fun i => by
      by_cases hLeft : i.val < leftWins.length
      · left
        rw [listGetElem_append_left leftWins rightWins hLeft i.isLt]
        exact (orderedInBounds_get_bounds hOrdL ⟨i.val, hLeft⟩).2
      · right
        have hGe : leftWins.length ≤ i.val := Nat.le_of_not_lt hLeft
        have hk : i.val - leftWins.length < rightWins.length := by
          have hLen : i.val < leftWins.length + rightWins.length := List.length_append ▸ i.isLt
          omega0
        rw [listGetElem_append_right leftWins rightWins hGe i.isLt hk]
        exact (orderedInBounds_get_bounds hOrdR ⟨i.val - leftWins.length, hk⟩).1 }

end ZeroSeparatedPartition

/-! ## 2. Per-branch net zero-crossing count and main SpectralFlow bridge theorems -/

/-- Net zero-crossing contribution of the `k`-th ordered eigenvalue branch between two clear
endpoint partitions `zpStart` and `zpEnd`: `+1` if it moves from `< 0` to `> 0`, `-1` if from
`> 0` to `< 0`, and `0` if it stays on the same side of `0`. -/
@[expose] def orderedBranchNetCrossing {n : Nat} {A B : SquareMatrix Canonical n}
    {hA : IsHermitian A} {hB : IsHermitian B}
    (zpStart : ZeroSeparatedPartition A hA) (zpEnd : ZeroSeparatedPartition B hB)
    (k : Fin n) : Int :=
  (zpStart.ordinalBelowZero k : Int) - (zpEnd.ordinalBelowZero k : Int)

/-- Sum of `orderedBranchNetCrossing` over all `n` branches equals `zpStart.negBranchCount - zpEnd.negBranchCount`. -/
theorem sum_orderedBranchNetCrossing_eq_negBranchDiff {n : Nat} {A B : SquareMatrix Canonical n}
    {hA : IsHermitian A} {hB : IsHermitian B}
    (zpStart : ZeroSeparatedPartition A hA) (zpEnd : ZeroSeparatedPartition B hB) :
    sumFinInt (orderedBranchNetCrossing zpStart zpEnd) =
      (zpStart.negBranchCount : Int) - (zpEnd.negBranchCount : Int) := by
  unfold orderedBranchNetCrossing
  rw [sumFinInt_natSub, zpStart.sum_ordinalBelowZero_eq_negInertia,
    zpEnd.sum_ordinalBelowZero_eq_negInertia,
    ← zpStart.negBranchCount_eq_negInertia, ← zpEnd.negBranchCount_eq_negInertia]

/-- Main branch-level spectral flow theorem for `PathInventory`:
`inv.signedFlow` equals BOTH the sum over all `n` ordered eigenvalue branches of their
individual net zero-crossing counts AND the net change in strictly negative branches between
the start and end partitions. -/
theorem signedFlow_eq_branch_crossings {n : Nat}
    {piece : RawPiece n} {tail : List (RawPiece n)} {chain : Chain (piece :: tail)}
    (inv : PathInventory chain)
    (zpStart : ZeroSeparatedPartition (piece.eval piece.start)
      (piece.eval_hermitian chain.headHermitian piece.start))
    (zpEnd : ZeroSeparatedPartition (chain.lastPiece.eval chain.lastPiece.stop)
      (chain.lastPiece.eval_hermitian chain.lastHermitian chain.lastPiece.stop)) :
    inv.signedFlow = sumFinInt (orderedBranchNetCrossing zpStart zpEnd) ∧
      inv.signedFlow = (zpStart.negBranchCount : Int) - (zpEnd.negBranchCount : Int) := by
  have hDiff : inv.signedFlow = (zpStart.negBranchCount : Int) - (zpEnd.negBranchCount : Int) := by
    rw [inv.signedFlow_eq_inertia_diff, ← zpStart.negBranchCount_eq_diag_negative,
      ← zpEnd.negBranchCount_eq_diag_negative]
  exact ⟨hDiff.trans (sum_orderedBranchNetCrossing_eq_negBranchDiff zpStart zpEnd).symm, hDiff⟩

/-- Main branch-level spectral flow theorem for `IsolatedPathInventory` (covering arbitrary
higher-order crossings and even tangencies): `inv.signedFlow` equals BOTH the sum over all `n`
ordered branches of their net zero-crossings AND the net change in strictly negative branches. -/
theorem isolated_signedFlow_eq_branch_crossings {n : Nat}
    {piece : RawPiece n} {tail : List (RawPiece n)} {chain : Chain (piece :: tail)}
    (inv : IsolatedPathInventory chain)
    (zpStart : ZeroSeparatedPartition (piece.eval piece.start)
      (piece.eval_hermitian chain.headHermitian piece.start))
    (zpEnd : ZeroSeparatedPartition (chain.lastPiece.eval chain.lastPiece.stop)
      (chain.lastPiece.eval_hermitian chain.lastHermitian chain.lastPiece.stop)) :
    inv.signedFlow = sumFinInt (orderedBranchNetCrossing zpStart zpEnd) ∧
      inv.signedFlow = (zpStart.negBranchCount : Int) - (zpEnd.negBranchCount : Int) := by
  have hDiff : inv.signedFlow = (zpStart.negBranchCount : Int) - (zpEnd.negBranchCount : Int) := by
    rw [inv.signedFlow_eq_inertia_diff, ← zpStart.negBranchCount_eq_diag_negative,
      ← zpEnd.negBranchCount_eq_diag_negative]
  exact ⟨hDiff.trans (sum_orderedBranchNetCrossing_eq_negBranchDiff zpStart zpEnd).symm, hDiff⟩

/-- Local cell correspondence for any certified transverse `InteriorCrossing`:
its `signedJump = upward - downward` equals the net zero-crossing sum of all `n` ordered
eigenvalue branches across `[event.lower, event.upper]`. -/
theorem interiorCrossing_eq_branch_crossings {n : Nat}
    {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    (event : InteriorCrossing piece hermitian)
    (zpLeft : ZeroSeparatedPartition (piece.eval event.lower)
      (piece.eval_hermitian hermitian event.lower))
    (zpRight : ZeroSeparatedPartition (piece.eval event.upper)
      (piece.eval_hermitian hermitian event.upper)) :
    event.model.signedJump = sumFinInt (orderedBranchNetCrossing zpLeft zpRight) ∧
      event.model.signedJump = (zpLeft.negBranchCount : Int) - (zpRight.negBranchCount : Int) := by
  have hDiff : event.model.signedJump = (zpLeft.negBranchCount : Int) - (zpRight.negBranchCount : Int) := by
    rw [← event.model.local_jump, ← zpLeft.negBranchCount_eq_diag_negative,
      ← zpRight.negBranchCount_eq_diag_negative]
  exact ⟨hDiff.trans (sum_orderedBranchNetCrossing_eq_negBranchDiff zpLeft zpRight).symm, hDiff⟩

/-- Local cell correspondence for any certified higher-order `HigherOrderModel` at `λ = 0`:
its `signedJump = upward - downward` (`0` for even tangencies) equals the net zero-crossing
sum of all `n` ordered eigenvalue branches across `[lower, upper]`. -/
theorem higherOrder_eq_branch_crossings {n : Nat}
    {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {lower upper : Rational} {ordered : lower ≤ upper}
    (model : HigherOrderModel piece hermitian lower upper ordered)
    (zpLeft : ZeroSeparatedPartition (piece.eval lower) (piece.eval_hermitian hermitian lower))
    (zpRight : ZeroSeparatedPartition (piece.eval upper) (piece.eval_hermitian hermitian upper)) :
    model.signedJump = sumFinInt (orderedBranchNetCrossing zpLeft zpRight) ∧
      model.signedJump = (zpLeft.negBranchCount : Int) - (zpRight.negBranchCount : Int) := by
  have hDiff : model.signedJump = (zpLeft.negBranchCount : Int) - (zpRight.negBranchCount : Int) := by
    rw [← model.local_jump, ← zpLeft.negBranchCount_eq_diag_negative,
      ← zpRight.negBranchCount_eq_diag_negative]
  exact ⟨hDiff.trans (sum_orderedBranchNetCrossing_eq_negBranchDiff zpLeft zpRight).symm, hDiff⟩

/-- Local cell correspondence for any `RellichSplit` centered at `λ_* = 0`:
the sum of its Rellich analytic-branch jumps equals the global ordered-branch zero-crossing sum,
equals `split.crossingModel.signedJump`, equals `zpLeft.negBranchCount - zpRight.negBranchCount`,
and every ordered branch outside the collision cluster `[belowCount, belowCount + clusterMult)`
has zero net crossing. -/
theorem rellichSplit_zero_eq_branch_crossings {n : Nat}
    {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {tLeft tColl tRight : Rational}
    (split : RellichSplit piece hermitian tLeft tColl tRight)
    (hZero : split.cluster.lam = 0)
    (zpLeft : ZeroSeparatedPartition (piece.eval tLeft) (piece.eval_hermitian hermitian tLeft))
    (zpRight : ZeroSeparatedPartition (piece.eval tRight) (piece.eval_hermitian hermitian tRight)) :
    sumFinInt (fun j => (split.branches j).signedJump) =
        sumFinInt (orderedBranchNetCrossing zpLeft zpRight) ∧
      sumFinInt (fun j => (split.branches j).signedJump) = split.crossingModel.signedJump ∧
      sumFinInt (fun j => (split.branches j).signedJump) =
        (zpLeft.negBranchCount : Int) - (zpRight.negBranchCount : Int) ∧
      ∀ k : Fin n,
        k.val < split.cluster.belowCount ∨ split.cluster.belowCount + split.cluster.clusterMult ≤ k.val →
        orderedBranchNetCrossing zpLeft zpRight k = 0 := by
  have hModel := split.sum_branchJump_eq_signedJump
  have hJump := split.crossingModel.local_jump
  have hL := signCounts_eq_of_matrix_eq (shiftScalarPiece_eval piece split.cluster.lam tLeft)
    ((shiftScalarPiece piece split.cluster.lam).eval_hermitian
      (shiftScalarPiece_hermitian hermitian split.cluster.lam) tLeft)
    (isHermitian_shiftHermitian (piece.eval_hermitian hermitian tLeft) split.cluster.lam)
  have hR := signCounts_eq_of_matrix_eq (shiftScalarPiece_eval piece split.cluster.lam tRight)
    ((shiftScalarPiece piece split.cluster.lam).eval_hermitian
      (shiftScalarPiece_hermitian hermitian split.cluster.lam) tRight)
    (isHermitian_shiftHermitian (piece.eval_hermitian hermitian tRight) split.cluster.lam)
  rw [congrArg SignCounts.negative hL, congrArg SignCounts.negative hR] at hJump
  have hDiff : sumFinInt (fun j => (split.branches j).signedJump) =
      (zpLeft.negBranchCount : Int) - (zpRight.negBranchCount : Int) := by
    rw [hModel, zpLeft.negBranchCount_eq_negInertia, zpRight.negBranchCount_eq_negInertia, ← hJump, hZero]
    rfl
  refine ⟨hDiff.trans (sum_orderedBranchNetCrossing_eq_negBranchDiff zpLeft zpRight).symm,
    hModel, hDiff, ?_⟩
  intro k hkOut
  have hLoLt : split.cluster.lamLo < 0 := hZero ▸ split.cluster.lo_lt_lam
  have hLtHi : 0 < split.cluster.lamHi := hZero ▸ split.cluster.lam_lt_hi
  have hLeftLo : split.cluster.belowCount ≤
      negInertiaAt (piece.eval tLeft) (piece.eval_hermitian hermitian tLeft) 0 :=
    negInertiaAt_mono (piece.eval tLeft) (piece.eval_hermitian hermitian tLeft) hLoLt.le
  have hLeftHi : negInertiaAt (piece.eval tLeft) (piece.eval_hermitian hermitian tLeft) 0 ≤
      split.cluster.belowCount + split.cluster.clusterMult := by
    have hMono := negInertiaAt_mono (piece.eval tLeft) (piece.eval_hermitian hermitian tLeft) hLtHi.le
    have hM := split.cluster.clusterMult_eq
    have hLoHi := negInertiaAt_mono (piece.eval tLeft) (piece.eval_hermitian hermitian tLeft)
      (split.cluster.lo_lt_lam.trans split.cluster.lam_lt_hi).le
    unfold CollisionCluster.belowCount
    omega0
  have hRightLoEq := negInertiaAt_const_of_clearance (hermitian := hermitian)
    split.cluster.lowerClear tRight ⟨split.cluster.ordered, _root_.le_refl tRight⟩
  have hRightHiEq := negInertiaAt_const_of_clearance (hermitian := hermitian)
    split.cluster.upperClear tRight ⟨split.cluster.ordered, _root_.le_refl tRight⟩
  have hRightLo : split.cluster.belowCount ≤
      negInertiaAt (piece.eval tRight) (piece.eval_hermitian hermitian tRight) 0 := by
    have hMono := negInertiaAt_mono (piece.eval tRight) (piece.eval_hermitian hermitian tRight) hLoLt.le
    unfold CollisionCluster.belowCount
    omega0
  have hRightHi : negInertiaAt (piece.eval tRight) (piece.eval_hermitian hermitian tRight) 0 ≤
      split.cluster.belowCount + split.cluster.clusterMult := by
    have hMono := negInertiaAt_mono (piece.eval tRight) (piece.eval_hermitian hermitian tRight) hLtHi.le
    have hM := split.cluster.clusterMult_eq
    have hLoHi := negInertiaAt_mono (piece.eval tLeft) (piece.eval_hermitian hermitian tLeft)
      (split.cluster.lo_lt_lam.trans split.cluster.lam_lt_hi).le
    unfold CollisionCluster.belowCount
    omega0
  unfold orderedBranchNetCrossing
  rw [zpLeft.ordinalBelowZero_eq_ite, zpRight.ordinalBelowZero_eq_ite]
  rcases hkOut with hBelow | hAbove
  · have hL1 : k.val < negInertiaAt (piece.eval tLeft) (piece.eval_hermitian hermitian tLeft) 0 := by omega0
    have hR1 : k.val < negInertiaAt (piece.eval tRight) (piece.eval_hermitian hermitian tRight) 0 := by omega0
    rw [ite_eq_left hL1, ite_eq_left hR1]
    rfl
  · have hL0 : ¬ k.val < negInertiaAt (piece.eval tLeft) (piece.eval_hermitian hermitian tLeft) 0 := by omega0
    have hR0 : ¬ k.val < negInertiaAt (piece.eval tRight) (piece.eval_hermitian hermitian tRight) 0 := by omega0
    rw [ite_eq_right hL0, ite_eq_right hR0]
    rfl

/-- Gap-cleared vanishing at the branch level: along any interval carrying `IntervalClearance` at
`λ = 0`, `negBranchCount` is strictly conserved, every individual ordered branch has zero net
crossing (`orderedBranchNetCrossing k = 0`), and the total branch crossing sum is `0`. -/
theorem clear_interval_branch_crossings_zero {n : Nat}
    {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {lower upper : Rational} {ordered : lower ≤ upper}
    (cert : IntervalClearance piece hermitian lower upper ordered)
    (zpLeft : ZeroSeparatedPartition (piece.eval lower) (piece.eval_hermitian hermitian lower))
    (zpRight : ZeroSeparatedPartition (piece.eval upper) (piece.eval_hermitian hermitian upper)) :
    zpLeft.negBranchCount = zpRight.negBranchCount ∧
      (∀ k : Fin n, orderedBranchNetCrossing zpLeft zpRight k = 0) ∧
      sumFinInt (orderedBranchNetCrossing zpLeft zpRight) = 0 := by
  have hEqDiag := cert.signCounts_endpoints
  have hEqNeg : negInertiaAt (piece.eval lower) (piece.eval_hermitian hermitian lower) 0 =
      negInertiaAt (piece.eval upper) (piece.eval_hermitian hermitian upper) 0 := by
    rw [negInertiaAt_zero_eq, negInertiaAt_zero_eq, hEqDiag]
  have hCountEq : zpLeft.negBranchCount = zpRight.negBranchCount := by
    rw [zpLeft.negBranchCount_eq_negInertia, zpRight.negBranchCount_eq_negInertia, hEqNeg]
  refine ⟨hCountEq, ?_, ?_⟩
  · intro k
    unfold orderedBranchNetCrossing
    rw [zpLeft.ordinalBelowZero_eq_ite, zpRight.ordinalBelowZero_eq_ite, hEqNeg]
    omega0
  · rw [sum_orderedBranchNetCrossing_eq_negBranchDiff, hCountEq]
    omega0

end Purelib.LinearAlgebra.SpectralFlow.Branches
