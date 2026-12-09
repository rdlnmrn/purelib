module

public import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia.Stability
import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia.Positive
import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia.Comparison
import Purelib.LinearAlgebra.Matrix.Hermitian.QuadraticForm.Diagonal
import Purelib.LinearAlgebra.Matrix.NormalForm.Kernel
import Purelib.LinearAlgebra.Matrix.Pivot
import Purelib.LinearAlgebra.SpectralFlow.Crossings.Clearance
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-! Loewner comparison of finite Hermitian forms and inertia counts in rational spectral windows. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Algebra

open Purelib.Data
open Rat.Fraction (Rational)
open Rat.Fraction.Order Rat.Fraction.Order.Arithmetic
open Gaussian.Basic (Canonical conj)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply vector_ext)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix
open Multiplication (mul matrixVector matrixVector_apply matrixVector_mul scaleIdentity scaleIdentity_apply)
open Hermitian

/-- `isHermitian` for entrywise difference `B - A` of two Hermitian matrices. -/
theorem isHermitian_sub {n : Nat} {A B : SquareMatrix Canonical n}
    (hB : IsHermitian B) (hA : IsHermitian A) :
    IsHermitian (SquareMatrix.Arithmetic.add B (SquareMatrix.Arithmetic.neg A)) := by
  intro r c
  rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.add_apply,
    SquareMatrix.Arithmetic.neg_apply, SquareMatrix.Arithmetic.neg_apply,
    Gaussian.Basic.conj_add, show conj (-A c r) = -conj (A c r) from rfl, hB r c, hA r c]

/-- `isHermitian` for `A - λ I` when `A` is Hermitian and `λ` is rational. -/
theorem isHermitian_shiftScalar {n : Nat} {A : SquareMatrix Canonical n}
    (hA : IsHermitian A) (lam : Rational) :
    IsHermitian (SquareMatrix.Arithmetic.add A
      (SquareMatrix.Arithmetic.neg (scaleIdentity (n := n) ⟨lam, 0⟩))) := by
  apply isHermitian_sub hA
  intro r c
  rw [scaleIdentity_apply, scaleIdentity_apply]
  by_cases h : r = c
  · subst h; rw [ite_eq_left rfl, Crossings.conj_real]
  · have hSym : c ≠ r := fun eq => h eq.symm
    rw [ite_eq_right h, ite_eq_right hSym, Gaussian.Basic.conj_zero]

/-- Rational `¬ x < 0 → 0 ≤ x`. -/
private theorem nonneg_of_not_lt_zero {x : Rational} (h : ¬ x < 0) : 0 ≤ x := by
  cases Basic.le_total 0 x with
  | inl hLe => exact hLe
  | inr hLe =>
      by_cases hGe : 0 ≤ x
      · exact hGe
      · exact (h ⟨hLe, hGe⟩).elim

/-- Constructive Hermitian Loewner order `A ⪯ B`: the quadratic form of `B - A` has nonnegative real part
on every finite Gaussian vector. -/
@[expose] def LoewnerLe {n : Nat} (A B : SquareMatrix Canonical n) : Prop :=
  ∀ v : Data.Vector Canonical n,
    (0 : Rational) ≤ (quadraticForm (SquareMatrix.Arithmetic.add B (SquareMatrix.Arithmetic.neg A)) v).re

/-- Quadratic form distributes over entrywise addition of matrices. -/
theorem quadraticForm_add {n : Nat} (A B : SquareMatrix Canonical n) (v : Data.Vector Canonical n) :
    quadraticForm (SquareMatrix.Arithmetic.add A B) v = quadraticForm A v + quadraticForm B v :=
  quadraticForm_add_arith A B v

/-- Quadratic form commutes with entrywise negation of matrices. -/
theorem quadraticForm_neg {n : Nat} (A : SquareMatrix Canonical n) (v : Data.Vector Canonical n) :
    quadraticForm (SquareMatrix.Arithmetic.neg A) v = -(quadraticForm A v) :=
  quadraticForm_neg_mat A v

/-- `LoewnerLe A B` is equivalent to `∀ v, (quadraticForm A v).re ≤ (quadraticForm B v).re`. -/
theorem loewnerLe_iff_quadraticForm_le {n : Nat} (A B : SquareMatrix Canonical n) :
    LoewnerLe A B ↔ ∀ v : Data.Vector Canonical n, (quadraticForm A v).re ≤ (quadraticForm B v).re := by
  constructor
  · intro h v
    have hv := h v
    rw [quadraticForm_add, quadraticForm_neg] at hv
    have hEq : (quadraticForm B v + -(quadraticForm A v)).re =
        (quadraticForm B v).re - (quadraticForm A v).re := by
      rw [Gaussian.Basic.add_re, Gaussian.Basic.neg_re]; ring1
    rw [hEq] at hv
    exact le_of_sub_nonneg_direct hv
  · intro h v
    rw [quadraticForm_add, quadraticForm_neg]
    have hEq : (quadraticForm B v + -(quadraticForm A v)).re =
        (quadraticForm B v).re - (quadraticForm A v).re := by
      rw [Gaussian.Basic.add_re, Gaussian.Basic.neg_re]; ring1
    rw [hEq]
    exact sub_nonneg_direct (h v)

/-- Helper: if `(SignCounts.ofFamily f).negative = 0`, then every entry `f i` is nonnegative. -/
private theorem ofFamily_nonneg_of_negative_zero {n : Nat} (f : Fin n → Rational)
    (hZero : (SignCounts.ofFamily f).negative = 0) (i : Fin n) : 0 ≤ f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ k ih =>
      refine Fin.cases_induction ?_ (fun i' => ?_) i
      · by_cases hNeg : f 0 < 0
        · change (if f 0 < 0 then _ else if 0 < f 0 then _ else _ : SignCounts).negative = 0 at hZero
          rw [ite_eq_left hNeg] at hZero
          exact (Nat.succ_ne_zero _ hZero).elim
        · exact nonneg_of_not_lt_zero hNeg
      · apply ih (fun j => f j.succ) _ i'
        change (if f 0 < 0 then _ else if 0 < f 0 then _ else _ : SignCounts).negative = 0 at hZero
        by_cases hNeg : f 0 < 0
        · rw [ite_eq_left hNeg] at hZero; exact (Nat.succ_ne_zero _ hZero).elim
        · rw [ite_eq_right hNeg] at hZero
          by_cases hPos : 0 < f 0
          · rw [ite_eq_left hPos] at hZero; exact hZero
          · rw [ite_eq_right hPos] at hZero; exact hZero

/-- Constructive equivalence: `LoewnerLe A B` holds if and only if the Hermitian diagonalization of `B - A`
has zero negative inertia. -/
theorem loewnerLe_iff_negInertia_zero {n : Nat} {A B : SquareMatrix Canonical n}
    (hA : IsHermitian A) (hB : IsHermitian B) :
    LoewnerLe A B ↔
      (Diagonalization.build (SquareMatrix.Arithmetic.add B (SquareMatrix.Arithmetic.neg A))
        (isHermitian_sub hB hA)).signCounts.negative = 0 := by
  let D := SquareMatrix.Arithmetic.add B (SquareMatrix.Arithmetic.neg A)
  let hD := isHermitian_sub hB hA
  let diag := Diagonalization.build D hD
  constructor
  · intro hLe
    by_cases hNeg0 : diag.signCounts.negative = 0
    · exact hNeg0
    · let negIdx : Fin n → Nat := fun i => if (diag.diagonal i i).re < 0 then 1 else 0
      cases Matrix.Pivot.scanRow negIdx with
      | zero allZero =>
          have allNonneg : ∀ i : Fin n, 0 ≤ (diag.diagonal i i).re := by
            intro i
            by_cases hLt : (diag.diagonal i i).re < 0
            · have hz := allZero i
              change (if (diag.diagonal i i).re < 0 then (1 : Nat) else 0) = 0 at hz
              rw [ite_eq_left hLt] at hz
              exact Nat.noConfusion hz
            · exact nonneg_of_not_lt_zero hLt
          have auxZero : ∀ {k : Nat} (f : Fin k → Rational),
              (∀ j, 0 ≤ f j) → (SignCounts.ofFamily f).negative = 0 := by
            intro k f hNon
            induction k with
            | zero => rfl
            | succ k ih =>
                change (if f 0 < 0 then _ else if 0 < f 0 then _ else _ : SignCounts).negative = 0
                have hNotNeg : ¬ f 0 < 0 := not_lt_of_ge (hNon 0)
                rw [ite_eq_right hNotNeg]
                by_cases hPos : 0 < f 0
                · rw [ite_eq_left hPos]; exact ih (fun j => f j.succ) (fun j => hNon j.succ)
                · rw [ite_eq_right hPos]; exact ih (fun j => f j.succ) (fun j => hNon j.succ)
          exact (hNeg0 (auxZero (fun i => (diag.diagonal i i).re) allNonneg)).elim
      | found idx hNz =>
          have hLt : (diag.diagonal idx idx).re < 0 := by
            by_cases h : (diag.diagonal idx idx).re < 0
            · exact h
            · exact (hNz (by
                change (if (diag.diagonal idx idx).re < 0 then (1 : Nat) else 0) = 0
                rw [ite_eq_right h])).elim
          let e : Data.Vector Canonical n := vectorOfFn fun j => if j = idx then 1 else 0
          let v : Data.Vector Canonical n := matrixVector diag.basis e
          have hQuad : quadraticForm D v = quadraticForm diag.diagonal e := by
            dsimp only [v]
            rw [← quadraticForm_congruence, diag.congruence]
          have hSupp : ∀ j, (diag.diagonal j j).re ≤ 0 ∨ e j = 0 := by
            intro j
            by_cases h : j = idx
            · subst h; exact Or.inl hLt.le
            · right; dsimp only [e]; rw [vectorOfFn_apply, ite_eq_right h]
          have hEnz : e idx ≠ 0 := by
            dsimp only [e]; rw [vectorOfFn_apply, ite_eq_left rfl]; decide
          have hNegQ : (quadraticForm D v).re < 0 := by
            rw [hQuad]
            exact quadraticForm_diagonal_neg_support diag.diagonal_valid (diag.diagonal_entry_im_zero hD) e
              hSupp idx hLt hEnz
          exact (not_lt_of_ge (hLe v) hNegQ).elim
  · intro hZero v
    have hNonneg : ∀ i : Fin n, 0 ≤ (diag.diagonal i i).re :=
      ofFamily_nonneg_of_negative_zero (fun i => (diag.diagonal i i).re) hZero
    let u := matrixVector diag.basisInverse.inverse v
    have hQuad : quadraticForm D v = quadraticForm diag.diagonal u := by
      have hInv := diag.inverse_congruence
      conv_lhs => rw [← hInv]
      exact quadraticForm_congruence diag.diagonal diag.basisInverse.inverse v
    rw [hQuad]
    exact quadraticForm_diagonal_nonneg diag.diagonal_valid (diag.diagonal_entry_im_zero hD) hNonneg u

/-- Weyl positive-inertia monotonicity under the Hermitian Loewner order:
if `A ⪯ B`, then `posInertia A ≤ posInertia B`. -/
theorem posInertia_mono_of_loewnerLe {n : Nat} {A B : SquareMatrix Canonical n}
    (hA : IsHermitian A) (hB : IsHermitian B) (hLe : LoewnerLe A B) :
    (Diagonalization.build A hA).signCounts.positive ≤
      (Diagonalization.build B hB).signCounts.positive := by
  let dA := Diagonalization.build A hA
  let dB := Diagonalization.build B hB
  let fA : Fin n → Rational := fun i => (dA.diagonal i i).re
  let fB : Fin n → Rational := fun i => (dB.diagonal i i).re
  by_cases hBound : dA.signCounts.positive ≤ dB.signCounts.positive
  · exact hBound
  · have hWide : dB.signCounts.positive < dA.signCounts.positive := Nat.lt_of_not_ge hBound
    let embA : Rectangular Canonical n dA.signCounts.positive := SignCounts.positiveEmbedding fA
    let projB : Rectangular Canonical dB.signCounts.positive n := SignCounts.positiveProjection fB
    let basis := mul dB.basisInverse.inverse dA.basis
    let composite := Rectangular.mul projB (Rectangular.mul basis embA)
    let coords := NormalForm.computeWideKernel composite hWide
    have coordsNz : coords ≠ vectorOfFn (fun _ => 0) :=
      NormalForm.computeWideKernel_ne_zero composite hWide (by decide +kernel)
    let u := Rectangular.apply embA coords
    have uNz : u ≠ vectorOfFn (fun _ => 0) := by
      intro h0
      apply coordsNz
      apply SignCounts.positiveEmbedding_injective fA
      exact h0.trans (Rectangular.apply_zero embA).symm
    let v := matrixVector dA.basis u
    let w := matrixVector dB.basisInverse.inverse v
    have wEq : w = matrixVector basis u := by
      dsimp only [w, v, basis]
      rw [matrixVector_mul]
    have hKer := NormalForm.matrix_computeWideKernel composite hWide
    change Rectangular.apply (Rectangular.mul projB (Rectangular.mul basis embA)) coords = _ at hKer
    rw [Rectangular.apply_mul, Rectangular.apply_mul, ← matrixVector_eq_rectangular] at hKer
    change Rectangular.apply projB (matrixVector basis u) = _ at hKer
    rw [← wEq] at hKer
    have wSupp := SignCounts.positiveProjection_kernel_support fB w hKer
    have hQuadB : (quadraticForm B v).re ≤ 0 := by
      have hInvB := dB.inverse_congruence
      have hEqB : quadraticForm B v = quadraticForm dB.diagonal w := by
        conv_lhs => rw [← hInvB]
        exact quadraticForm_congruence dB.diagonal dB.basisInverse.inverse v
      rw [hEqB]
      exact quadraticForm_diagonal_nonpos_support dB.diagonal_valid (dB.diagonal_entry_im_zero hB) w wSupp
    cases Matrix.Pivot.scanRow (fun i => u i) with
    | zero allZero =>
        exact (uNz (vector_ext fun i => by rw [vectorOfFn_apply]; exact allZero i)).elim
    | found idx hIdxNz =>
        have hPosIdx : 0 < (dA.diagonal idx idx).re := by
          cases SignCounts.positiveEmbedding_support fA coords idx with
          | inl hp => exact hp
          | inr hz => exact (hIdxNz hz).elim
        have uSupp : ∀ i, 0 ≤ (dA.diagonal i i).re ∨ u i = 0 := by
          intro i
          cases SignCounts.positiveEmbedding_support fA coords i with
          | inl hp => exact Or.inl hp.le
          | inr hz => exact Or.inr hz
        have hQuadA : 0 < (quadraticForm A v).re := by
          have hEqA : quadraticForm A v = quadraticForm dA.diagonal u := by
            dsimp only [v]
            rw [← quadraticForm_congruence, dA.congruence]
          rw [hEqA]
          exact quadraticForm_diagonal_pos_support dA.diagonal_valid (dA.diagonal_entry_im_zero hA) u uSupp
            idx hPosIdx hIdxNz
        have hOrder := (loewnerLe_iff_quadraticForm_le A B).mp hLe v
        exact (not_lt_of_ge (hOrder.trans hQuadB) hQuadA).elim

/-- Weyl negative-inertia antitonicity under the Hermitian Loewner order:
if `A ⪯ B`, then `negInertia B ≤ negInertia A`. -/
theorem negInertia_anti_of_loewnerLe {n : Nat} {A B : SquareMatrix Canonical n}
    (hA : IsHermitian A) (hB : IsHermitian B) (hLe : LoewnerLe A B) :
    (Diagonalization.build B hB).signCounts.negative ≤
      (Diagonalization.build A hA).signCounts.negative := by
  let negA := SquareMatrix.Arithmetic.scale (⟨-1, 0⟩ : Canonical) A
  let negB := SquareMatrix.Arithmetic.scale (⟨-1, 0⟩ : Canonical) B
  have hNegA := isHermitian_scale_real hA (-1)
  have hNegB := isHermitian_scale_real hB (-1)
  have hScaleNeg (M : SquareMatrix Canonical n) :
      SquareMatrix.Arithmetic.scale (⟨-1, 0⟩ : Canonical) M = SquareMatrix.Arithmetic.neg M := by
    apply SquareMatrix.matrix_ext
    intro r c
    rw [SquareMatrix.Arithmetic.scale_apply, SquareMatrix.Arithmetic.neg_apply]
    have hM1 : (⟨-1, 0⟩ : Canonical) = -1 := by decide +kernel
    rw [hM1]; ring1
  have hNegLe : LoewnerLe negB negA :=
    (loewnerLe_iff_quadraticForm_le negB negA).mpr fun v => by
      dsimp only [negA, negB]
      rw [hScaleNeg A, hScaleNeg B, quadraticForm_neg, quadraticForm_neg,
        Gaussian.Basic.neg_re, Gaussian.Basic.neg_re]
      exact neg_le_neg_direct ((loewnerLe_iff_quadraticForm_le A B).mp hLe v)
  have hPosMono := posInertia_mono_of_loewnerLe hNegB hNegA hNegLe
  have hCntB := Diagonalization.signCounts_scale_neg hB (by decide : (-1 : Rational) < 0)
    (Diagonalization.build B hB) (Diagonalization.build negB hNegB)
  have hCntA := Diagonalization.signCounts_scale_neg hA (by decide : (-1 : Rational) < 0)
    (Diagonalization.build A hA) (Diagonalization.build negA hNegA)
  rw [congrArg SignCounts.positive hCntB, congrArg SignCounts.positive hCntA] at hPosMono
  exact hPosMono

/-- Exact spectral-window count of eigenvalues of a Hermitian matrix `A` in `(α, β)` (or `[α, β)`):
`negInertia(A - β I) - negInertia(A - α I)`. -/
@[expose] def windowCount {n : Nat} (A : SquareMatrix Canonical n) (hA : IsHermitian A)
    (alpha beta : Rational) : Int :=
  ((Diagonalization.build
      (SquareMatrix.Arithmetic.add A (SquareMatrix.Arithmetic.neg (scaleIdentity (n := n) ⟨beta, 0⟩)))
      (isHermitian_shiftScalar hA beta)).signCounts.negative : Int) -
  ((Diagonalization.build
      (SquareMatrix.Arithmetic.add A (SquareMatrix.Arithmetic.neg (scaleIdentity (n := n) ⟨alpha, 0⟩)))
      (isHermitian_shiftScalar hA alpha)).signCounts.negative : Int)

/-- Monotonicity: for `α ≤ β`, `windowCount A hA α β ≥ 0` (via Loewner order `A - β I ⪯ A - α I`). -/
theorem windowCount_nonneg {n : Nat} (A : SquareMatrix Canonical n) (hA : IsHermitian A)
    {alpha beta : Rational} (le : alpha ≤ beta) :
    0 ≤ windowCount A hA alpha beta := by
  unfold windowCount
  let Abeta := SquareMatrix.Arithmetic.add A (SquareMatrix.Arithmetic.neg (scaleIdentity (n := n) ⟨beta, 0⟩))
  let Aalpha := SquareMatrix.Arithmetic.add A (SquareMatrix.Arithmetic.neg (scaleIdentity (n := n) ⟨alpha, 0⟩))
  have hLe : LoewnerLe Abeta Aalpha := by
    intro v
    have hDiff : SquareMatrix.Arithmetic.add Aalpha (SquareMatrix.Arithmetic.neg Abeta) =
        scaleIdentity (n := n) ⟨beta - alpha, 0⟩ := by
      apply SquareMatrix.matrix_ext
      intro r c
      simp only [Aalpha, Abeta, SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply,
        scaleIdentity_apply]
      by_cases h : r = c
      · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
        apply Gaussian.Basic.ext
        · change (A r c).re + -alpha + -((A r c).re + -beta) = beta - alpha; ring1
        · change (A r c).im + -0 + -((A r c).im + -0) = 0; ring1
      · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]
        apply Gaussian.Basic.ext
        · change (A r c).re + -0 + -((A r c).re + -0) = 0; ring1
        · change (A r c).im + -0 + -((A r c).im + -0) = 0; ring1
    rw [hDiff]
    have hDiag : IsDiagonal (scaleIdentity (n := n) (⟨beta - alpha, 0⟩ : Canonical)) := fun r c hNe => by
      rw [scaleIdentity_apply, ite_eq_right hNe]
    have hReal : ∀ i : Fin n, (scaleIdentity (n := n) (⟨beta - alpha, 0⟩ : Canonical) i i).im = 0 := fun i => by
      rw [scaleIdentity_apply, ite_eq_left rfl]
    have hNonneg : ∀ i : Fin n, 0 ≤ (scaleIdentity (n := n) (⟨beta - alpha, 0⟩ : Canonical) i i).re := fun i => by
      rw [scaleIdentity_apply, ite_eq_left rfl]
      exact sub_nonneg_direct le
    exact quadraticForm_diagonal_nonneg hDiag hReal hNonneg v
  have hAnti := negInertia_anti_of_loewnerLe (isHermitian_shiftScalar hA beta)
    (isHermitian_shiftScalar hA alpha) hLe
  omega0

end Purelib.LinearAlgebra.SpectralFlow.Algebra

end
