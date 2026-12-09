module

public import Purelib.LinearAlgebra.SpectralFlow.Algebra.Loewner
import Purelib.LinearAlgebra.SpectralFlow.Crossings.Clearance
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.LinearAlgebra.Gaussian.Norm
import Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization.Shift
import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia.Congruence
import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia.Negative
import Purelib.LinearAlgebra.Matrix.Hermitian.QuadraticForm.Diagonal
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-! Rational Hermitian shifts, monotone inertia counts, and outer spectral bounds. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Branches

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical conj)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Rat.Fraction.Order.Basic (le_antisymm)
open Purelib.Data.Rat.Fraction.Order.Field
open Purelib.Data.Rat.Fraction.Cast.Order
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Algebra.FiniteSum.Rational.Order
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix (matrixOfFn matrixOfFn_apply)
open Purelib.LinearAlgebra.Gaussian
open Purelib.LinearAlgebra.Matrix.Multiplication
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.SpectralFlow.Algebra
open Purelib.LinearAlgebra.SpectralFlow.Crossings

/-! ## 1. Rational Hermitian shifts, inertia counts, and strict monotonicity -/

/-- Sum of two Hermitian matrices is Hermitian. -/
theorem isHermitian_add {n : Nat} {A B : SquareMatrix Canonical n}
    (hA : IsHermitian A) (hB : IsHermitian B) :
    IsHermitian (SquareMatrix.Arithmetic.add A B) := by
  intro r c
  rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.add_apply,
    Gaussian.Basic.conj_add, hA r c, hB r c]

/-- Negation of a Hermitian matrix is Hermitian. -/
theorem isHermitian_neg {n : Nat} {A : SquareMatrix Canonical n} (hA : IsHermitian A) :
    IsHermitian (SquareMatrix.Arithmetic.neg A) := by
  intro r c
  rw [SquareMatrix.Arithmetic.neg_apply, SquareMatrix.Arithmetic.neg_apply,
    show conj (-A c r) = -conj (A c r) from rfl, hA r c]

/-- Rational scalar shift `A - μ I` of a finite Gaussian matrix. -/
@[expose] def shiftHermitian {n : Nat} (A : SquareMatrix Canonical n) (μ : Rational) :
    SquareMatrix Canonical n :=
  SquareMatrix.Arithmetic.add A (SquareMatrix.Arithmetic.neg (scaleIdentity (n := n) ⟨μ, 0⟩))

/-- Rational scalar shifts preserve Hermiticity. -/
theorem isHermitian_shiftHermitian {n : Nat} {A : SquareMatrix Canonical n}
    (hA : IsHermitian A) (μ : Rational) :
    IsHermitian (shiftHermitian A μ) :=
  isHermitian_shiftScalar hA μ

/-- Negative inertia `negInertia(A - μ I)` counting eigenvalues strictly below `μ`. -/
@[expose] def negInertiaAt {n : Nat} (A : SquareMatrix Canonical n) (hA : IsHermitian A)
    (μ : Rational) : Nat :=
  (Diagonalization.build (shiftHermitian A μ) (isHermitian_shiftHermitian hA μ)).signCounts.negative

/-- Positive inertia `posInertia(A - μ I)` counting eigenvalues strictly above `μ`. -/
@[expose] def posInertiaAt {n : Nat} (A : SquareMatrix Canonical n) (hA : IsHermitian A)
    (μ : Rational) : Nat :=
  (Diagonalization.build (shiftHermitian A μ) (isHermitian_shiftHermitian hA μ)).signCounts.positive

/-- Nullity `zeroInertia(A - μ I)` counting the multiplicity of `μ` as an eigenvalue. -/
@[expose] def zeroInertiaAt {n : Nat} (A : SquareMatrix Canonical n) (hA : IsHermitian A)
    (μ : Rational) : Nat :=
  (Diagonalization.build (shiftHermitian A μ) (isHermitian_shiftHermitian hA μ)).signCounts.zero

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

/-- `posInertiaAt A hA 0` equals `(Diagonalization.build A hA).signCounts.positive`. -/
theorem posInertiaAt_zero_eq {n : Nat} (A : SquareMatrix Canonical n) (hA : IsHermitian A) :
    posInertiaAt A hA 0 = (Diagonalization.build A hA).signCounts.positive :=
  congrArg SignCounts.positive
    (signCounts_eq_of_matrix_eq (shiftHermitian_zero A) (isHermitian_shiftHermitian hA 0) hA)

/-- Iterated rational shift: `(H - c I) - t I = H - (t + c) I`. -/
theorem shiftHermitian_shiftHermitian {n : Nat} (H : SquareMatrix Canonical n) (c t : Rational) :
    shiftHermitian (shiftHermitian H c) t = shiftHermitian H (t + c) := by
  apply SquareMatrix.matrix_ext
  intro r col
  unfold shiftHermitian
  rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply,
    SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply,
    SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply,
    scaleIdentity_apply, scaleIdentity_apply, scaleIdentity_apply]
  by_cases eq : r = col
  · rw [ite_eq_left eq, ite_eq_left eq, ite_eq_left eq]
    apply Gaussian.Basic.ext
    · change ((H r col).re + -c) + -t = (H r col).re + -(t + c); ring1
    · change ((H r col).im + -(0 : Rational)) + -(0 : Rational) = (H r col).im + -(0 : Rational); ring1
  · rw [ite_eq_right eq, ite_eq_right eq, ite_eq_right eq]
    apply Gaussian.Basic.ext
    · change ((H r col).re + -(0 : Rational)) + -(0 : Rational) = (H r col).re + -(0 : Rational); ring1
    · change ((H r col).im + -(0 : Rational)) + -(0 : Rational) = (H r col).im + -(0 : Rational); ring1

/-- Quadratic form of `scaleIdentity ⟨c, 0⟩` has real part `c * Norm.vector v`. -/
theorem quadraticForm_scaleIdentity_re {n : Nat} (c : Rational) (v : Data.Vector Canonical n) :
    (quadraticForm (scaleIdentity (n := n) ⟨c, 0⟩) v).re = c * Norm.vector v := by
  have hDiag : IsDiagonal (scaleIdentity (n := n) (⟨c, 0⟩ : Canonical)) := fun r j hNe => by
    rw [scaleIdentity_apply, ite_eq_right hNe]
  have hReal : ∀ i : Fin n, (scaleIdentity (n := n) (⟨c, 0⟩ : Canonical) i i).im = 0 := fun i => by
    rw [scaleIdentity_apply, ite_eq_left rfl]
  rw [quadraticForm_diagonal_re hDiag hReal v]
  unfold Norm.vector
  rw [← sumFin_mul_left]
  apply sumFin_congr
  intro i
  rw [scaleIdentity_apply, ite_eq_left rfl]
  unfold Canonical.normSq Gaussian.Norm.Basic.normSq
  dsimp only
  ring1

/-- Real part of the quadratic form of a shifted Hermitian matrix:
`Re ⟨v, (H - t I) v⟩ = Re ⟨v, H v⟩ - t ‖v‖²`. -/
theorem quadraticForm_shiftHermitian_re {n : Nat} (H : SquareMatrix Canonical n) (t : Rational)
    (v : Data.Vector Canonical n) :
    (quadraticForm (shiftHermitian H t) v).re = (quadraticForm H v).re - t * Norm.vector v := by
  unfold shiftHermitian
  rw [quadraticForm_add, quadraticForm_neg, Gaussian.Basic.add_re, Gaussian.Basic.neg_re,
    quadraticForm_scaleIdentity_re]
  ring1

/-- Loewner order is preserved by simultaneous rational scalar shifts. -/
theorem loewnerLe_shiftHermitian {n : Nat} {A B : SquareMatrix Canonical n}
    (hLe : LoewnerLe A B) (t : Rational) :
    LoewnerLe (shiftHermitian A t) (shiftHermitian B t) :=
  (loewnerLe_iff_quadraticForm_le _ _).mpr fun v => by
    have h := (loewnerLe_iff_quadraticForm_le A B).mp hLe v
    rw [quadraticForm_shiftHermitian_re, quadraticForm_shiftHermitian_re]
    have hAdd := add_le_add_direct h (_root_.le_refl (-(t * Norm.vector v)))
    have hA : (quadraticForm A v).re + -(t * Norm.vector v) =
        (quadraticForm A v).re - t * Norm.vector v := by ring1
    have hB : (quadraticForm B v).re + -(t * Norm.vector v) =
        (quadraticForm B v).re - t * Norm.vector v := by ring1
    rwa [hA, hB] at hAdd

/-- Negative inertia of a shifted matrix `H - c I` at `t` equals that of `H` at `t + c`. -/
theorem negInertiaAt_shiftHermitian {n : Nat} (H : SquareMatrix Canonical n) (h : IsHermitian H)
    (c t : Rational) :
    negInertiaAt (shiftHermitian H c) (isHermitian_shiftHermitian h c) t = negInertiaAt H h (t + c) :=
  congrArg SignCounts.negative
    (signCounts_eq_of_matrix_eq (shiftHermitian_shiftHermitian H c t) _ _)

/-- Zero inertia of a shifted matrix `H - c I` at `t` equals that of `H` at `t + c`. -/
theorem zeroInertiaAt_shiftHermitian {n : Nat} (H : SquareMatrix Canonical n) (h : IsHermitian H)
    (c t : Rational) :
    zeroInertiaAt (shiftHermitian H c) (isHermitian_shiftHermitian h c) t = zeroInertiaAt H h (t + c) :=
  congrArg SignCounts.zero
    (signCounts_eq_of_matrix_eq (shiftHermitian_shiftHermitian H c t) _ _)

/-- Positive inertia of a shifted matrix `H - c I` at `t` equals that of `H` at `t + c`. -/
theorem posInertiaAt_shiftHermitian {n : Nat} (H : SquareMatrix Canonical n) (h : IsHermitian H)
    (c t : Rational) :
    posInertiaAt (shiftHermitian H c) (isHermitian_shiftHermitian h c) t = posInertiaAt H h (t + c) :=
  congrArg SignCounts.positive
    (signCounts_eq_of_matrix_eq (shiftHermitian_shiftHermitian H c t) _ _)

/-- The three inertia counts of `A - μ I` sum to the matrix dimension `n`. -/
theorem inertiaAt_total {n : Nat} (A : SquareMatrix Canonical n) (hA : IsHermitian A)
    (μ : Rational) :
    posInertiaAt A hA μ + negInertiaAt A hA μ + zeroInertiaAt A hA μ = n :=
  (Diagonalization.build (shiftHermitian A μ) (isHermitian_shiftHermitian hA μ)).signCounts_total

/-- `negInertiaAt` is invariant under matrix equality. -/
theorem negInertiaAt_congr {n : Nat} {A B : SquareMatrix Canonical n}
    (hA : IsHermitian A) (hB : IsHermitian B) (hEq : A = B) (μ : Rational) :
    negInertiaAt A hA μ = negInertiaAt B hB μ := by
  subst hEq
  exact congrArg SignCounts.negative
    (Diagonalization.signCounts_eq (isHermitian_shiftHermitian hA μ) _ _)

/-- `zeroInertiaAt` is invariant under matrix equality. -/
theorem zeroInertiaAt_congr {n : Nat} {A B : SquareMatrix Canonical n}
    (hA : IsHermitian A) (hB : IsHermitian B) (hEq : A = B) (μ : Rational) :
    zeroInertiaAt A hA μ = zeroInertiaAt B hB μ := by
  subst hEq
  exact congrArg SignCounts.zero
    (Diagonalization.signCounts_eq (isHermitian_shiftHermitian hA μ) _ _)

/-- `windowCount A hA α β` equals the integer difference `negInertiaAt β - negInertiaAt α`. -/
theorem windowCount_eq_negInertiaAt_sub {n : Nat} (A : SquareMatrix Canonical n) (hA : IsHermitian A)
    (α β : Rational) :
    windowCount A hA α β = (negInertiaAt A hA β : Int) - (negInertiaAt A hA α : Int) := rfl

/-- Monotonicity: for `α ≤ β`, `negInertiaAt A hA α ≤ negInertiaAt A hA β`. -/
theorem negInertiaAt_mono {n : Nat} (A : SquareMatrix Canonical n) (hA : IsHermitian A)
    {α β : Rational} (hLe : α ≤ β) :
    negInertiaAt A hA α ≤ negInertiaAt A hA β := by
  have hNonneg := windowCount_nonneg A hA hLe
  rw [windowCount_eq_negInertiaAt_sub] at hNonneg
  omega0

/-- Helper: adding two nonnegative rationals is nonnegative. -/
private theorem rat_add_nonneg {a b : Rational} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := add_le_add_direct ha hb
  rw [add_zero] at h
  exact h

/-- Helper: adding a constant on the left preserves `≤`. -/
private theorem rat_add_le_add_left {a b : Rational} (h : a ≤ b) (c : Rational) : c + a ≤ c + b :=
  add_le_add_direct (_root_.le_refl c) h

/-- Helper: left cancellation of a positive rational factor in `≤`. -/
private theorem rat_le_of_mul_le_mul_left {a b c : Rational} (h : c * a ≤ c * b) (hc : 0 < c) :
    a ≤ b := by
  have h' : a * c ≤ b * c := by
    have h1 : a * c = c * a := by ring1
    have h2 : b * c = c * b := by ring1
    rw [h1, h2]; exact h
  exact le_of_mul_le_mul_right_direct h' hc

/-- Negative inertia of a shifted real diagonal family increases by at least its zero count. -/
private theorem ofFamily_sub_pos_neg_ge {n : Nat} (f : Fin n → Rational) {η : Rational} (hPos : 0 < η) :
    (SignCounts.ofFamily f).negative + (SignCounts.ofFamily f).zero ≤
      (SignCounts.ofFamily fun i => f i - η).negative := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
      have hTail := ih (fun j => f j.succ)
      let c0 := SignCounts.ofFamily f
      let c1 := SignCounts.ofFamily (fun i => f i - η)
      change c0.negative + c0.zero ≤ c1.negative
      by_cases hNeg : f 0 < 0
      · have hSubNeg : f 0 - η < 0 := by
          have hNegEta : -η < 0 := by
            have h := neg_lt_neg_direct hPos
            rw [neg_zero] at h
            exact h
          have h1 := add_lt_add_left_direct hNegEta (f 0)
          have hL : f 0 + -η = f 0 - η := by ring1
          have hR : f 0 + 0 = f 0 := by ring1
          rw [hL, hR] at h1
          exact lt_trans h1 hNeg
        have hc0 : c0 = ⟨(SignCounts.ofFamily fun j => f j.succ).positive,
            (SignCounts.ofFamily fun j => f j.succ).negative + 1,
            (SignCounts.ofFamily fun j => f j.succ).zero⟩ := by
          dsimp only [c0, SignCounts.ofFamily]; rw [ite_eq_left hNeg]
        have hc1 : c1 = ⟨(SignCounts.ofFamily fun j => f j.succ - η).positive,
            (SignCounts.ofFamily fun j => f j.succ - η).negative + 1,
            (SignCounts.ofFamily fun j => f j.succ - η).zero⟩ := by
          dsimp only [c1, SignCounts.ofFamily]; rw [ite_eq_left hSubNeg]
        rw [hc0, hc1]; dsimp only; omega0
      · by_cases hPos0 : 0 < f 0
        · have hc0 : c0 = ⟨(SignCounts.ofFamily fun j => f j.succ).positive + 1,
              (SignCounts.ofFamily fun j => f j.succ).negative,
              (SignCounts.ofFamily fun j => f j.succ).zero⟩ := by
            dsimp only [c0, SignCounts.ofFamily]; rw [ite_eq_right hNeg, ite_eq_left hPos0]
          rw [hc0]; dsimp only
          by_cases hSubNeg : f 0 - η < 0
          · have hc1 : c1 = ⟨(SignCounts.ofFamily fun j => f j.succ - η).positive,
                (SignCounts.ofFamily fun j => f j.succ - η).negative + 1,
                (SignCounts.ofFamily fun j => f j.succ - η).zero⟩ := by
              dsimp only [c1, SignCounts.ofFamily]; rw [ite_eq_left hSubNeg]
            rw [hc1]; dsimp only; omega0
          · by_cases hSubPos : 0 < f 0 - η
            · have hc1 : c1 = ⟨(SignCounts.ofFamily fun j => f j.succ - η).positive + 1,
                  (SignCounts.ofFamily fun j => f j.succ - η).negative,
                  (SignCounts.ofFamily fun j => f j.succ - η).zero⟩ := by
                dsimp only [c1, SignCounts.ofFamily]; rw [ite_eq_right hSubNeg, ite_eq_left hSubPos]
              rw [hc1]; dsimp only; exact hTail
            · have hc1 : c1 = ⟨(SignCounts.ofFamily fun j => f j.succ - η).positive,
                  (SignCounts.ofFamily fun j => f j.succ - η).negative,
                  (SignCounts.ofFamily fun j => f j.succ - η).zero + 1⟩ := by
                dsimp only [c1, SignCounts.ofFamily]; rw [ite_eq_right hSubNeg, ite_eq_right hSubPos]
              rw [hc1]; dsimp only; exact hTail
        · have hEq0 : f 0 = 0 := SignCounts.eq_zero_of_neither (f 0) hNeg hPos0
          have hSubNeg : f 0 - η < 0 := by
            rw [hEq0]
            have h0 : (0 : Rational) - η = -η := by ring1
            rw [h0]
            have hNegEta := neg_lt_neg_direct hPos
            rw [neg_zero] at hNegEta
            exact hNegEta
          have hc0 : c0 = ⟨(SignCounts.ofFamily fun j => f j.succ).positive,
              (SignCounts.ofFamily fun j => f j.succ).negative,
              (SignCounts.ofFamily fun j => f j.succ).zero + 1⟩ := by
            dsimp only [c0, SignCounts.ofFamily]; rw [ite_eq_right hNeg, ite_eq_right hPos0]
          have hc1 : c1 = ⟨(SignCounts.ofFamily fun j => f j.succ - η).positive,
              (SignCounts.ofFamily fun j => f j.succ - η).negative + 1,
              (SignCounts.ofFamily fun j => f j.succ - η).zero⟩ := by
            dsimp only [c1, SignCounts.ofFamily]; rw [ite_eq_left hSubNeg]
          rw [hc0, hc1]; dsimp only; omega0

/-- Strict monotonicity of negative inertia across any strictly increasing pair `α < β`:
`negInertiaAt A hA α + zeroInertiaAt A hA α ≤ negInertiaAt A hA β`. -/
theorem negInertiaAt_add_zero_le {n : Nat} (A : SquareMatrix Canonical n) (hA : IsHermitian A)
    {α β : Rational} (hLt : α < β) :
    negInertiaAt A hA α + zeroInertiaAt A hA α ≤ negInertiaAt A hA β := by
  let Aα := shiftHermitian A α
  let Aβ := shiftHermitian A β
  have hAα := isHermitian_shiftHermitian hA α
  have hAβ := isHermitian_shiftHermitian hA β
  let dA := Diagonalization.build Aα hAα
  let Binv := dA.basisInverse.inverse
  have hDimNonneg : (0 : Rational) ≤ (n : Rational) := natCast_le_direct (Nat.zero_le n)
  let C : Rational := 1 + (n : Rational) * Norm.matrix Binv
  have hCPos : 0 < C :=
    add_pos_of_pos_of_nonneg_direct (by decide +kernel)
      (mul_nonneg_direct hDimNonneg (Norm.matrix_nonnegative Binv))
  have hDiffPos : 0 < β - α := sub_pos_direct hLt
  let η : Rational := (β - α) / C
  have hηPos : 0 < η := div_pos_direct hDiffPos hCPos
  let Dshift : SquareMatrix Canonical n :=
    SquareMatrix.Arithmetic.add dA.diagonal (SquareMatrix.Arithmetic.neg (scaleIdentity (n := n) ⟨η, 0⟩))
  have hDshiftDiag : IsDiagonal Dshift := by
    intro r c hNe
    dsimp only [Dshift]
    rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply,
      dA.diagonal_valid r c hNe, scaleIdentity_apply, ite_eq_right hNe]
    ring1
  have hDshiftReal : ∀ i : Fin n, (Dshift i i).im = 0 := by
    intro i
    dsimp only [Dshift]
    rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply,
      scaleIdentity_apply, ite_eq_left rfl, Gaussian.Basic.add_im, Gaussian.Basic.neg_im,
      dA.diagonal_entry_im_zero hAα i]
    change (0 : Rational) + -(0 : Rational) = 0
    ring1
  have hDshiftHerm : IsHermitian Dshift := by
    intro r c
    by_cases hEq : r = c
    · subst hEq
      have hIm := hDshiftReal r
      apply Gaussian.Basic.ext
      · rfl
      · change (Dshift r r).im = -(Dshift r r).im
        rw [hIm, neg_zero]
    · have hNe : c ≠ r := fun h => hEq h.symm
      rw [hDshiftDiag r c hEq, hDshiftDiag c r hNe]
      rfl
  let M : SquareMatrix Canonical n := mul (mul (adjoint Binv) Dshift) Binv
  have hMHerm : IsHermitian M := by
    have hAdjD : adjoint Dshift = Dshift := by
      apply SquareMatrix.matrix_ext
      intro r c
      rw [adjoint_apply]
      exact (hDshiftHerm r c).symm
    have hAdjM : adjoint M = M := by
      dsimp only [M]
      rw [adjoint_mul, adjoint_mul, adjoint_adjoint, hAdjD, Matrix.Multiplication.mul_assoc]
    intro r c
    have hEntry := congrArg (fun X : SquareMatrix Canonical n => X r c) hAdjM
    rw [adjoint_apply] at hEntry
    exact hEntry.symm
  have hLoewner : LoewnerLe Aβ M := by
    apply (loewnerLe_iff_quadraticForm_le Aβ M).mpr
    intro v
    have hQuadM : quadraticForm M v = quadraticForm Dshift (matrixVector Binv v) :=
      quadraticForm_congruence Dshift Binv v
    have hQuadDshift : (quadraticForm Dshift (matrixVector Binv v)).re =
        (quadraticForm Aα v).re - η * Norm.vector (matrixVector Binv v) := by
      dsimp only [Dshift]
      rw [quadraticForm_add, quadraticForm_neg, Gaussian.Basic.add_re, Gaussian.Basic.neg_re,
        quadraticForm_scaleIdentity_re]
      have hCong : quadraticForm Aα v = quadraticForm dA.diagonal (matrixVector Binv v) := by
        have hInv := dA.inverse_congruence
        conv_lhs => rw [← hInv]
        exact quadraticForm_congruence dA.diagonal Binv v
      rw [← hCong]
      ring1
    have hQuadAβ : (quadraticForm Aβ v).re = (quadraticForm Aα v).re - (β - α) * Norm.vector v := by
      have hDiff : Aβ = SquareMatrix.Arithmetic.add Aα
          (SquareMatrix.Arithmetic.neg (scaleIdentity (n := n) ⟨β - α, 0⟩)) := by
        apply SquareMatrix.matrix_ext
        intro r c
        dsimp only [Aα, Aβ, shiftHermitian]
        rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply,
          SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply,
          SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply,
          scaleIdentity_apply, scaleIdentity_apply, scaleIdentity_apply]
        by_cases hEq : r = c
        · rw [ite_eq_left hEq, ite_eq_left hEq, ite_eq_left hEq]
          apply Gaussian.Basic.ext
          · change (A r c).re + -β = (A r c).re + -α + -(β - α); ring1
          · change (A r c).im + -0 = (A r c).im + -0 + -0; ring1
        · rw [ite_eq_right hEq, ite_eq_right hEq, ite_eq_right hEq]
          apply Gaussian.Basic.ext
          · change (A r c).re + -0 = (A r c).re + -0 + -0; ring1
          · change (A r c).im + -0 = (A r c).im + -0 + -0; ring1
      rw [hDiff, quadraticForm_add, quadraticForm_neg, Gaussian.Basic.add_re, Gaussian.Basic.neg_re,
        quadraticForm_scaleIdentity_re]
      ring1
    rw [hQuadM, hQuadDshift, hQuadAβ]
    have hNormBound := Norm.matrixVector_le Binv v
    have hBound : η * Norm.vector (matrixVector Binv v) ≤ (β - α) * Norm.vector v := by
      have h1 : η * Norm.vector (matrixVector Binv v) ≤
          η * ((n : Rational) * Norm.matrix Binv * Norm.vector v) :=
        mul_le_mul_of_nonneg_left_direct hNormBound hηPos.le
      have hCLe : (n : Rational) * Norm.matrix Binv ≤ C := by
        dsimp only [C]
        have h01 : (0 : Rational) ≤ 1 := by decide +kernel
        have h := add_le_add_right_direct h01 ((n : Rational) * Norm.matrix Binv)
        rw [zero_add] at h
        exact h
      have hηC : η * C = β - α := Rat.Fraction.Field.div_mul_cancel_of_ne (β - α) C (ne_of_gt hCPos)
      have h2 : η * ((n : Rational) * Norm.matrix Binv * Norm.vector v) ≤ (β - α) * Norm.vector v := by
        have hEq : η * ((n : Rational) * Norm.matrix Binv * Norm.vector v) =
            (η * ((n : Rational) * Norm.matrix Binv)) * Norm.vector v := by ring1
        rw [hEq]
        apply mul_le_mul_of_nonneg_right_direct _ (Norm.vector_nonnegative v)
        calc
          η * ((n : Rational) * Norm.matrix Binv) ≤ η * C := mul_le_mul_of_nonneg_left_direct hCLe hηPos.le
          _ = β - α := hηC
      exact h1.trans h2
    have hNeg := neg_le_neg_direct hBound
    have hAdd := rat_add_le_add_left hNeg (quadraticForm Aα v).re
    have hL : (quadraticForm Aα v).re + -((β - α) * Norm.vector v) =
        (quadraticForm Aα v).re - (β - α) * Norm.vector v := by ring1
    have hR : (quadraticForm Aα v).re + -(η * Norm.vector (matrixVector Binv v)) =
        (quadraticForm Aα v).re - η * Norm.vector (matrixVector Binv v) := by ring1
    rw [hL, hR] at hAdd
    exact hAdd
  have hAnti := negInertia_anti_of_loewnerLe hAβ hMHerm hLoewner
  have hCong := Diagonalization.signCounts_congruence hDshiftHerm
    (dA.basisInverse.symm dA.basisInverse_scalar) rfl
    (Diagonalization.build Dshift hDshiftHerm) (Diagonalization.build M hMHerm)
  have hDshiftDiagBound :
      (SignCounts.ofFamily fun i => (Dshift i i).re).negative ≤
        (Diagonalization.build Dshift hDshiftHerm).signCounts.negative := by
    let dD := Diagonalization.build Dshift hDshiftHerm
    exact SignCounts.negative_congruence_le Dshift dD.diagonal dD.basisInverse.inverse
      hDshiftDiag dD.diagonal_valid hDshiftReal (dD.diagonal_entry_im_zero hDshiftHerm)
      dD.inverse_congruence
  have hFamEq : SignCounts.ofFamily (fun i => (Dshift i i).re) =
      SignCounts.ofFamily (fun i => (dA.diagonal i i).re - η) := by
    apply SignCounts.ofFamily_congr
    intro i
    dsimp only [Dshift]
    rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply,
      scaleIdentity_apply, ite_eq_left rfl, Gaussian.Basic.add_re, Gaussian.Basic.neg_re]
    change (dA.diagonal i i).re + -η = (dA.diagonal i i).re - η
    ring1
  have hStep := ofFamily_sub_pos_neg_ge (fun i => (dA.diagonal i i).re) hηPos
  rw [← hFamEq] at hStep
  have hNegEq : (Diagonalization.build Dshift hDshiftHerm).signCounts.negative =
      (Diagonalization.build M hMHerm).signCounts.negative := congrArg SignCounts.negative hCong
  exact hStep.trans (hDshiftDiagBound.trans (hNegEq ▸ hAnti))

/-! ## 2. Young / Cauchy–Schwarz Loewner perturbation bound and spectral radius -/

/-- Scalar Young inequality: `2 * s * (conj a * b).re ≤ s ^ 2 * normSq a + normSq b`. -/
theorem two_mul_conj_re_le (s : Rational) (a b : Canonical) :
    2 * s * (conj a * b).re ≤ s ^ 2 * Gaussian.Norm.Basic.normSq a + Gaussian.Norm.Basic.normSq b := by
  have hNonneg : 0 ≤ (s * a.re - b.re) ^ 2 + (s * a.im - b.im) ^ 2 :=
    rat_add_nonneg (sq_nonneg_direct _) (sq_nonneg_direct _)
  have hId : (s ^ 2 * Gaussian.Norm.Basic.normSq a + Gaussian.Norm.Basic.normSq b) -
      2 * s * (conj a * b).re = (s * a.re - b.re) ^ 2 + (s * a.im - b.im) ^ 2 := by
    rw [Gaussian.Norm.Basic.normSq, Gaussian.Norm.Basic.normSq, Gaussian.Basic.mul_re]
    change s ^ 2 * (a.re ^ 2 + a.im ^ 2) + (b.re ^ 2 + b.im ^ 2) -
        2 * s * (a.re * b.re - (-a.im) * b.im) = (s * a.re - b.re) ^ 2 + (s * a.im - b.im) ^ 2
    ring1
  exact le_of_sub_nonneg_direct (hId ▸ hNonneg)

/-- If a nonnegative `Fin m`-indexed rational family sums to `0`, every entry is `0`. -/
theorem sumFin_eq_zero_of_nonneg {m : Nat} {f : Fin m → Rational}
    (hNonneg : ∀ i, 0 ≤ f i) (hZero : sumFin f = 0) : ∀ i, f i = 0 := by
  induction m with
  | zero => intro i; exact Fin.elim0 i
  | succ k ih =>
      rw [sumFin_succ] at hZero
      have hTailNonneg : 0 ≤ sumFin (fun j : Fin k => f j.succ) :=
        weight_sum_nonnegative _ (fun j => hNonneg j.succ)
      have h0Le : f 0 ≤ 0 := by
        have h1 := rat_add_le_add_left hTailNonneg (f 0)
        rw [add_zero, hZero] at h1
        exact h1
      have h0Eq : f 0 = 0 := le_antisymm _ _ h0Le (hNonneg 0)
      have hTailEq : sumFin (fun j : Fin k => f j.succ) = 0 := by
        rw [h0Eq, zero_add] at hZero
        exact hZero
      intro i
      rcases i with ⟨iv, hiv⟩
      cases iv with
      | zero => exact h0Eq
      | succ j => exact ih (fun l => hNonneg l.succ) hTailEq ⟨j, Nat.lt_of_succ_lt_succ hiv⟩

/-- A Gaussian rational with zero squared norm is zero. -/
theorem gaussian_eq_zero_of_normSq_eq_zero {z : Canonical}
    (h : Gaussian.Norm.Basic.normSq z = 0) : z = 0 := by
  have hReLe : z.re ^ 2 ≤ 0 := by
    have h1 := add_le_add_direct (_root_.le_refl (z.re ^ 2)) (sq_nonneg_direct z.im)
    rw [add_zero] at h1
    exact h1.trans_eq h
  have hImLe : z.im ^ 2 ≤ 0 := by
    have h1 := add_le_add_direct (sq_nonneg_direct z.re) (_root_.le_refl (z.im ^ 2))
    rw [zero_add] at h1
    exact h1.trans_eq h
  exact Gaussian.Basic.ext
    ((sq_eq_zero_direct z.re).mp (le_antisymm _ _ hReLe (sq_nonneg_direct _)))
    ((sq_eq_zero_direct z.im).mp (le_antisymm _ _ hImLe (sq_nonneg_direct _)))

/-- Real part of a finite Gaussian sum equals the sum of real parts. -/
theorem sumFin_re {m : Nat} (f : Fin m → Canonical) :
    (sumFin f).re = sumFin (fun i => (f i).re) := by
  induction m with
  | zero => rfl
  | succ k ih =>
      rw [sumFin_succ, sumFin_succ, Gaussian.Basic.add_re, ih]

/-- Helper: `conj a * (e * b) = conj (a * conj b) * e` for Gaussian rationals. -/
private theorem conj_mul_entry_eq (a b e : Canonical) :
    conj a * (e * b) = conj (a * conj b) * e := by
  apply Gaussian.Basic.ext
  · change a.re * (e.re * b.re - e.im * b.im) - (-a.im) * (e.re * b.im + e.im * b.re) =
      (a.re * b.re - a.im * (-b.im)) * e.re - (-(a.re * (-b.im) + a.im * b.re)) * e.im
    ring1
  · change a.re * (e.re * b.im + e.im * b.re) + (-a.im) * (e.re * b.re - e.im * b.im) =
      (a.re * b.re - a.im * (-b.im)) * e.im + (-(a.re * (-b.im) + a.im * b.re)) * e.re
    ring1

/-- Helper: `normSq (a * conj b) = normSq a * normSq b`. -/
private theorem normSq_mul_conj (a b : Canonical) :
    Gaussian.Norm.Basic.normSq (a * conj b) =
      Gaussian.Norm.Basic.normSq a * Gaussian.Norm.Basic.normSq b := by
  change (a.re * b.re - a.im * (-b.im)) ^ 2 + (a.re * (-b.im) + a.im * b.re) ^ 2 =
    (a.re ^ 2 + a.im ^ 2) * (b.re ^ 2 + b.im ^ 2)
  ring1

/-- Helper: `normSq (⟨c, 0⟩ * w) = c ^ 2 * normSq w`. -/
private theorem normSq_real_mul (c : Rational) (w : Canonical) :
    Gaussian.Norm.Basic.normSq ((⟨c, 0⟩ : Canonical) * w) = c ^ 2 * Gaussian.Norm.Basic.normSq w := by
  change (c * w.re - 0 * w.im) ^ 2 + (c * w.im + 0 * w.re) ^ 2 = c ^ 2 * (w.re ^ 2 + w.im ^ 2)
  ring1

/-- Helper: `(a * (⟨c, 0⟩ * b)).re = c * (a * b).re`. -/
private theorem real_mul_re_right (c : Rational) (a b : Canonical) :
    (a * ((⟨c, 0⟩ : Canonical) * b)).re = c * (a * b).re := by
  change a.re * (c * b.re - 0 * b.im) - a.im * (c * b.im + 0 * b.re) =
    c * (a.re * b.re - a.im * b.im)
  ring1

/-- Sharp Frobenius quadratic-form bound (no dimension factor, `0 ≤ δ`):
`|(quadraticForm E v).re| ≤ δ * Norm.vector v` whenever `0 ≤ δ` and `Norm.matrix E ≤ δ ^ 2`. -/
theorem quadraticForm_re_abs_le_of_matrixNorm {n : Nat} (E : SquareMatrix Canonical n)
    {δ : Rational} (hδNonneg : 0 ≤ δ)
    (hBound : Norm.matrix E ≤ δ ^ 2) (v : Data.Vector Canonical n) :
    -(δ * Norm.vector v) ≤ (quadraticForm E v).re ∧ (quadraticForm E v).re ≤ δ * Norm.vector v := by
  have hQuadDouble : (quadraticForm E v).re =
      sumFin (fun i : Fin n => sumFin fun j : Fin n => (conj (v i * conj (v j)) * E i j).re) := by
    unfold quadraticForm Vector.Dot.dot
    rw [sumFin_re]
    apply sumFin_congr
    intro i
    rw [conjugateVector_apply, matrixVector_apply, ← sumFin_mul_left, sumFin_re]
    apply sumFin_congr
    intro j
    rw [conj_mul_entry_eq]
  by_cases hVZero : Norm.vector v = 0
  · have hEntries : ∀ i : Fin n, v i = 0 := fun i =>
      gaussian_eq_zero_of_normSq_eq_zero
        (sumFin_eq_zero_of_nonneg (fun k => Gaussian.Norm.Basic.normSq_nonneg (v k)) hVZero i)
    have hQZero : (quadraticForm E v).re = 0 := by
      rw [hQuadDouble]
      exact (sumFin_congr fun i =>
        (sumFin_congr fun j => by
          rw [hEntries i, zero_mul, show conj (0 : Canonical) = 0 from rfl, zero_mul]; rfl).trans
          sumFin_zero).trans sumFin_zero
    rw [hQZero, hVZero, mul_zero, neg_zero]
    exact ⟨_root_.le_refl 0, _root_.le_refl 0⟩
  · by_cases hδZero : δ = 0
    · subst hδZero
      have hEZeroNorm : Norm.matrix E = 0 := by
        have h0 : (0 : Rational) ^ 2 = 0 := by ring1
        rw [h0] at hBound
        exact le_antisymm _ _ hBound (Norm.matrix_nonnegative E)
      have hRows : ∀ i : Fin n, Norm.vector (E i) = 0 :=
        sumFin_eq_zero_of_nonneg (fun i => Norm.vector_nonnegative (E i)) hEZeroNorm
      have hEntries : ∀ i j : Fin n, E i j = 0 := fun i j =>
        gaussian_eq_zero_of_normSq_eq_zero
          (sumFin_eq_zero_of_nonneg (fun k => Gaussian.Norm.Basic.normSq_nonneg (E i k)) (hRows i) j)
      have hQZero : (quadraticForm E v).re = 0 := by
        rw [hQuadDouble]
        exact (sumFin_congr fun i =>
          (sumFin_congr fun j => by rw [hEntries i j, mul_zero]; rfl).trans sumFin_zero).trans sumFin_zero
      rw [hQZero, zero_mul, neg_zero]
      exact ⟨_root_.le_refl 0, _root_.le_refl 0⟩
    · have hVPos : 0 < Norm.vector v :=
        ⟨Norm.vector_nonnegative v,
          fun hGe => hVZero (le_antisymm _ _ hGe (Norm.vector_nonnegative v))⟩
      have hδPos : 0 < δ :=
        ⟨hδNonneg, fun hGe => hδZero (le_antisymm _ _ hGe hδNonneg)⟩
      have hScalePos : 0 < 2 * δ * Norm.vector v :=
        mul_pos_direct (mul_pos_direct (by decide +kernel) hδPos) hVPos
      have hSumProd : sumFin (fun i : Fin n => sumFin fun j : Fin n =>
          Gaussian.Norm.Basic.normSq (v i * conj (v j))) = Norm.vector v * Norm.vector v := by
        unfold Norm.vector
        rw [← sumFin_mul_right]
        apply sumFin_congr
        intro i
        rw [← sumFin_mul_left]
        exact sumFin_congr fun j => normSq_mul_conj (v i) (v j)
      have hDoubleYoung : ∀ (sign : Rational), sign ^ 2 = 1 →
          2 * δ * Norm.vector v * (sign * (quadraticForm E v).re) ≤
            (2 * δ * Norm.vector v) * (δ * Norm.vector v) := by
        intro sign hSignSq
        let sc : Canonical := ⟨sign * Norm.vector v, 0⟩
        have hInner : sumFin (fun i : Fin n => sumFin fun j : Fin n =>
            2 * δ * (conj (v i * conj (v j)) * (sc * E i j)).re) ≤
          sumFin (fun i : Fin n => sumFin fun j : Fin n =>
            δ ^ 2 * Gaussian.Norm.Basic.normSq (v i * conj (v j)) +
              Gaussian.Norm.Basic.normSq (sc * E i j)) := by
          apply sumFin_le; intro i; apply sumFin_le; intro j
          exact two_mul_conj_re_le δ (v i * conj (v j)) (sc * E i j)
        have hLHS : sumFin (fun i : Fin n => sumFin fun j : Fin n =>
            2 * δ * (conj (v i * conj (v j)) * (sc * E i j)).re) =
          2 * δ * Norm.vector v * (sign * (quadraticForm E v).re) := by
          let c := 2 * δ * Norm.vector v * sign
          have hAssocC : 2 * δ * Norm.vector v * (sign * (quadraticForm E v).re) =
              c * (quadraticForm E v).re := by dsimp only [c]; ring1
          rw [hAssocC, hQuadDouble, ← sumFin_mul_left]
          apply sumFin_congr
          intro i
          rw [← sumFin_mul_left]
          apply sumFin_congr
          intro j
          dsimp only [sc]
          rw [real_mul_re_right]
          dsimp only [c]; ring1
        have hRHS : sumFin (fun i : Fin n => sumFin fun j : Fin n =>
            δ ^ 2 * Gaussian.Norm.Basic.normSq (v i * conj (v j)) +
              Gaussian.Norm.Basic.normSq (sc * E i j)) =
          δ ^ 2 * (Norm.vector v * Norm.vector v) + (Norm.vector v) ^ 2 * Norm.matrix E := by
          have hSplit : ∀ i : Fin n,
              sumFin (fun j : Fin n =>
                δ ^ 2 * Gaussian.Norm.Basic.normSq (v i * conj (v j)) +
                  Gaussian.Norm.Basic.normSq (sc * E i j)) =
              δ ^ 2 * sumFin (fun j : Fin n => Gaussian.Norm.Basic.normSq (v i * conj (v j))) +
                (Norm.vector v) ^ 2 * Norm.vector (E i) := fun i => by
            rw [sumFin_add, sumFin_mul_left]
            congr 1
            change sumFin (fun j : Fin n => Gaussian.Norm.Basic.normSq (sc * E i j)) =
              (Norm.vector v) ^ 2 * sumFin (fun j : Fin n => Gaussian.Norm.Basic.normSq (E i j))
            rw [← sumFin_mul_left]
            apply sumFin_congr
            intro j
            dsimp only [sc]
            rw [normSq_real_mul]
            have hSq : (sign * Norm.vector v) ^ 2 = sign ^ 2 * (Norm.vector v) ^ 2 := by ring1
            rw [hSq, hSignSq, one_mul]
          rw [sumFin_congr hSplit, sumFin_add, sumFin_mul_left, hSumProd]
          congr 1
          change sumFin (fun i : Fin n => (Norm.vector v) ^ 2 * Norm.vector (E i)) =
            (Norm.vector v) ^ 2 * sumFin (fun i : Fin n => Norm.vector (E i))
          exact sumFin_mul_left _ _
        rw [hLHS, hRHS] at hInner
        have hStep : δ ^ 2 * (Norm.vector v * Norm.vector v) + (Norm.vector v) ^ 2 * Norm.matrix E ≤
            (2 * δ * Norm.vector v) * (δ * Norm.vector v) := by
          have hMulE := mul_le_mul_of_nonneg_left_direct hBound (sq_nonneg_direct (Norm.vector v))
          have hAdd := rat_add_le_add_left hMulE (δ ^ 2 * (Norm.vector v * Norm.vector v))
          have hEq : δ ^ 2 * (Norm.vector v * Norm.vector v) + (Norm.vector v) ^ 2 * δ ^ 2 =
              (2 * δ * Norm.vector v) * (δ * Norm.vector v) := by ring1
          rw [hEq] at hAdd
          exact hAdd
        exact hInner.trans hStep
      constructor
      · have hNeg := rat_le_of_mul_le_mul_left (hDoubleYoung (-1) (by ring1)) hScalePos
        have hNeg' : -(quadraticForm E v).re ≤ δ * Norm.vector v := by
          have hEq : (-1 : Rational) * (quadraticForm E v).re = -(quadraticForm E v).re := by ring1
          rw [hEq] at hNeg
          exact hNeg
        have hFlip := neg_le_neg_direct hNeg'
        have hDouble : -(-(quadraticForm E v).re) = (quadraticForm E v).re := by ring1
        rw [hDouble] at hFlip
        exact hFlip
      · have hPos := rat_le_of_mul_le_mul_left (hDoubleYoung 1 (by ring1)) hScalePos
        rw [one_mul] at hPos
        exact hPos

/-- Constructive Frobenius-to-Loewner perturbation theorem (no dimension factor, `0 ≤ δ`):
if `0 ≤ δ` and `Norm.matrix (B - A) ≤ δ ^ 2`, then `A - δ I ⪯ B ⪯ A + δ I`. -/
theorem loewnerLe_of_matrixNorm {n : Nat} (A B : SquareMatrix Canonical n)
    {δ : Rational} (hδNonneg : 0 ≤ δ)
    (hBound : Norm.matrix (SquareMatrix.Arithmetic.add B (SquareMatrix.Arithmetic.neg A)) ≤ δ ^ 2) :
    LoewnerLe (shiftHermitian A δ) B ∧ LoewnerLe B (shiftHermitian A (-δ)) := by
  let E := SquareMatrix.Arithmetic.add B (SquareMatrix.Arithmetic.neg A)
  constructor
  · apply (loewnerLe_iff_quadraticForm_le _ _).mpr
    intro v
    have hE := (quadraticForm_re_abs_le_of_matrixNorm E hδNonneg hBound v).1
    have hEqE : (quadraticForm E v).re = (quadraticForm B v).re - (quadraticForm A v).re := by
      dsimp only [E]
      rw [quadraticForm_add, quadraticForm_neg, Gaussian.Basic.add_re, Gaussian.Basic.neg_re]
      ring1
    have hEqShift : (quadraticForm (shiftHermitian A δ) v).re = (quadraticForm A v).re - δ * Norm.vector v := by
      dsimp only [shiftHermitian]
      rw [quadraticForm_add, quadraticForm_neg, Gaussian.Basic.add_re, Gaussian.Basic.neg_re,
        quadraticForm_scaleIdentity_re]
      ring1
    rw [hEqE] at hE
    rw [hEqShift]
    have hAdd := rat_add_le_add_left hE (quadraticForm A v).re
    have hL : (quadraticForm A v).re + -(δ * Norm.vector v) = (quadraticForm A v).re - δ * Norm.vector v := by ring1
    have hR : (quadraticForm A v).re + ((quadraticForm B v).re - (quadraticForm A v).re) =
        (quadraticForm B v).re := by ring1
    rw [hL, hR] at hAdd
    exact hAdd
  · apply (loewnerLe_iff_quadraticForm_le _ _).mpr
    intro v
    have hE := (quadraticForm_re_abs_le_of_matrixNorm E hδNonneg hBound v).2
    have hEqE : (quadraticForm E v).re = (quadraticForm B v).re - (quadraticForm A v).re := by
      dsimp only [E]
      rw [quadraticForm_add, quadraticForm_neg, Gaussian.Basic.add_re, Gaussian.Basic.neg_re]
      ring1
    have hEqShift : (quadraticForm (shiftHermitian A (-δ)) v).re = (quadraticForm A v).re + δ * Norm.vector v := by
      dsimp only [shiftHermitian]
      rw [quadraticForm_add, quadraticForm_neg, Gaussian.Basic.add_re, Gaussian.Basic.neg_re,
        quadraticForm_scaleIdentity_re]
      ring1
    rw [hEqE] at hE
    rw [hEqShift]
    have hAdd := rat_add_le_add_left hE (quadraticForm A v).re
    have hL : (quadraticForm A v).re + ((quadraticForm B v).re - (quadraticForm A v).re) =
        (quadraticForm B v).re := by ring1
    rw [hL] at hAdd
    exact hAdd

/-- Dimension-free rational spectral radius bound `R₀(A) = (1 + Norm.matrix A) / 2`. -/
@[expose] def spectralRadiusBound {n : Nat} (A : SquareMatrix Canonical n) : Rational :=
  (1 + Norm.matrix A) / 2

/-- The computed spectral radius bound is strictly positive (in fact `≥ 1/2`). -/
theorem spectralRadiusBound_pos {n : Nat} (A : SquareMatrix Canonical n) :
    0 < spectralRadiusBound A :=
  div_pos_direct (add_pos_of_pos_of_nonneg_direct (by decide +kernel) (Norm.matrix_nonnegative A))
    (by decide +kernel)

/-- `Norm.matrix A ≤ (spectralRadiusBound A) ^ 2` holds unconditionally via
`((1 + x) / 2) ^ 2 - x = ((1 - x) / 2) ^ 2 ≥ 0`. -/
theorem norm_matrix_le_spectralRadiusBound_sq {n : Nat} (A : SquareMatrix Canonical n) :
    Norm.matrix A ≤ (spectralRadiusBound A) ^ 2 := by
  unfold spectralRadiusBound
  have h4Pos : (0 : Rational) < 4 := by decide +kernel
  have h2Ne : (2 : Rational) ≠ 0 := by decide +kernel
  have hDiv2 (a : Rational) : (a / 2) * 2 = a := Rat.Fraction.Field.div_mul_cancel_of_ne a 2 h2Ne
  have hNonneg : 0 ≤ (1 - Norm.matrix A) ^ 2 := sq_nonneg_direct _
  have h4Le : 4 * Norm.matrix A ≤ (1 + Norm.matrix A) ^ 2 := by
    have hId : (1 + Norm.matrix A) ^ 2 - 4 * Norm.matrix A = (1 - Norm.matrix A) ^ 2 := by ring1
    exact le_of_sub_nonneg_direct (hId ▸ hNonneg)
  have hSq4 : 4 * ((1 + Norm.matrix A) / 2) ^ 2 = (1 + Norm.matrix A) ^ 2 := by
    calc
      4 * ((1 + Norm.matrix A) / 2) ^ 2 =
          (((1 + Norm.matrix A) / 2) * 2) * (((1 + Norm.matrix A) / 2) * 2) := by ring1
      _ = (1 + Norm.matrix A) * (1 + Norm.matrix A) := by rw [hDiv2]
      _ = (1 + Norm.matrix A) ^ 2 := by ring1
  exact rat_le_of_mul_le_mul_left (hSq4.symm ▸ h4Le) h4Pos

/-- Strict rational spectral radius `R(A) = 1 + Norm.matrix A = 2 * spectralRadiusBound A`,
strictly enclosing all eigenvalues of `A` with clear endpoints `±R(A)`. -/
@[expose] def strictSpectralRadius {n : Nat} (A : SquareMatrix Canonical n) : Rational :=
  1 + Norm.matrix A

/-- `strictSpectralRadius A` equals `spectralRadiusBound A + spectralRadiusBound A`. -/
theorem strictSpectralRadius_eq_add {n : Nat} (A : SquareMatrix Canonical n) :
    strictSpectralRadius A = spectralRadiusBound A + spectralRadiusBound A := by
  unfold strictSpectralRadius spectralRadiusBound
  have h2Ne : (2 : Rational) ≠ 0 := by decide +kernel
  have hDiv2 : ((1 + Norm.matrix A) / 2) * 2 = 1 + Norm.matrix A :=
    Rat.Fraction.Field.div_mul_cancel_of_ne _ 2 h2Ne
  calc
    1 + Norm.matrix A = ((1 + Norm.matrix A) / 2) * 2 := hDiv2.symm
    _ = (1 + Norm.matrix A) / 2 + (1 + Norm.matrix A) / 2 := by ring1

/-- `spectralRadiusBound A < strictSpectralRadius A`. -/
theorem spectralRadiusBound_lt_strictSpectralRadius {n : Nat} (A : SquareMatrix Canonical n) :
    spectralRadiusBound A < strictSpectralRadius A := by
  rw [strictSpectralRadius_eq_add]
  have h := add_lt_add_left_direct (spectralRadiusBound_pos A) (spectralRadiusBound A)
  rw [add_zero] at h
  exact h

/-- The strict spectral radius is strictly positive. -/
theorem strictSpectralRadius_pos {n : Nat} (A : SquareMatrix Canonical n) :
    0 < strictSpectralRadius A :=
  add_pos_of_pos_of_nonneg_direct (by decide +kernel) (Norm.matrix_nonnegative A)

/-- Below `-strictSpectralRadius A`, negative inertia and nullity are both zero. -/
theorem inertiaAt_neg_strictRadius {n : Nat} (A : SquareMatrix Canonical n) (hA : IsHermitian A) :
    negInertiaAt A hA (-strictSpectralRadius A) = 0 ∧ zeroInertiaAt A hA (-strictSpectralRadius A) = 0 := by
  let R0 := spectralRadiusBound A
  have hR0Pos := spectralRadiusBound_pos A
  have hNormSq : Norm.matrix A ≤ R0 ^ 2 := norm_matrix_le_spectralRadiusBound_sq A
  let Z : SquareMatrix Canonical n := matrixOfFn fun _ _ => (0 : Canonical)
  have hSubZ : SquareMatrix.Arithmetic.add A (SquareMatrix.Arithmetic.neg Z) = A := by
    apply SquareMatrix.matrix_ext
    intro r c
    dsimp only [Z]
    rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply, matrixOfFn_apply]
    ring1
  have hLoewner := (loewnerLe_of_matrixNorm Z A hR0Pos.le (by rw [hSubZ]; exact hNormSq)).1
  have hShiftZ : LoewnerLe (scaleIdentity (n := n) ⟨0, 0⟩) (shiftHermitian A (-R0)) := by
    apply (loewnerLe_iff_quadraticForm_le _ _).mpr
    intro v
    have hL := (loewnerLe_iff_quadraticForm_le _ _).mp hLoewner v
    have hZ0 : (quadraticForm (shiftHermitian Z R0) v).re = -(R0 * Norm.vector v) := by
      dsimp only [shiftHermitian]
      rw [quadraticForm_add, quadraticForm_neg, Gaussian.Basic.add_re, Gaussian.Basic.neg_re,
        quadraticForm_scaleIdentity_re]
      have hQZ : quadraticForm Z v = 0 := by
        unfold quadraticForm Vector.Dot.dot
        have hZmv : ∀ i : Fin n, matrixVector Z v i = 0 := fun i => by
          rw [matrixVector_apply]
          exact (sumFin_congr fun j => by dsimp only [Z]; rw [matrixOfFn_apply]; ring1).trans sumFin_zero
        exact (sumFin_congr fun i => by rw [hZmv i]; ring1).trans sumFin_zero
      rw [hQZ]
      change (0 : Rational) + -(R0 * Norm.vector v) = -(R0 * Norm.vector v)
      ring1
    rw [hZ0] at hL
    have hLHS : (quadraticForm (scaleIdentity (n := n) ⟨0, 0⟩) v).re = 0 := by
      rw [quadraticForm_scaleIdentity_re]; ring1
    have hRHS : (quadraticForm (shiftHermitian A (-R0)) v).re = (quadraticForm A v).re + R0 * Norm.vector v := by
      dsimp only [shiftHermitian]
      rw [quadraticForm_add, quadraticForm_neg, Gaussian.Basic.add_re, Gaussian.Basic.neg_re,
        quadraticForm_scaleIdentity_re]
      ring1
    rw [hLHS, hRHS]
    have hAdd := add_le_add_right_direct hL (R0 * Norm.vector v)
    have hZero : -(R0 * Norm.vector v) + R0 * Norm.vector v = 0 := by ring1
    rw [hZero] at hAdd
    exact hAdd
  have hZeroNegR0 : negInertiaAt A hA (-R0) = 0 := by
    have hZeroMat : SquareMatrix.Arithmetic.add (shiftHermitian A (-R0))
        (SquareMatrix.Arithmetic.neg (scaleIdentity (n := n) ⟨0, 0⟩)) = shiftHermitian A (-R0) := by
      apply SquareMatrix.matrix_ext
      intro r c
      rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply, scaleIdentity_apply]
      by_cases h : r = c
      · rw [ite_eq_left h]; change _ + -0 = _; ring1
      · rw [ite_eq_right h]; ring1
    have hIff := (loewnerLe_iff_negInertia_zero (Diagonalization.realScalarIdentity_hermitian 0)
      (isHermitian_shiftHermitian hA (-R0))).mp hShiftZ
    have hEq := signCounts_eq_of_matrix_eq hZeroMat
      (isHermitian_sub (isHermitian_shiftHermitian hA (-R0)) (Diagonalization.realScalarIdentity_hermitian 0))
      (isHermitian_shiftHermitian hA (-R0))
    exact (congrArg SignCounts.negative hEq).symm.trans hIff
  have hLt : -strictSpectralRadius A < -R0 :=
    neg_lt_neg_direct (spectralRadiusBound_lt_strictSpectralRadius A)
  have hStep := negInertiaAt_add_zero_le A hA hLt
  rw [hZeroNegR0] at hStep
  constructor <;> omega0

/-- Above `strictSpectralRadius A`, negative inertia equals `n` and nullity is zero. -/
theorem inertiaAt_pos_strictRadius {n : Nat} (A : SquareMatrix Canonical n) (hA : IsHermitian A) :
    negInertiaAt A hA (strictSpectralRadius A) = n ∧ zeroInertiaAt A hA (strictSpectralRadius A) = 0 := by
  let R0 := spectralRadiusBound A
  have hR0Pos := spectralRadiusBound_pos A
  have hNormSq : Norm.matrix A ≤ R0 ^ 2 := norm_matrix_le_spectralRadiusBound_sq A
  let Z : SquareMatrix Canonical n := matrixOfFn fun _ _ => (0 : Canonical)
  have hSubZ : SquareMatrix.Arithmetic.add A (SquareMatrix.Arithmetic.neg Z) = A := by
    apply SquareMatrix.matrix_ext
    intro r c
    dsimp only [Z]
    rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply, matrixOfFn_apply]
    ring1
  have hLoewner := (loewnerLe_of_matrixNorm Z A hR0Pos.le (by rw [hSubZ]; exact hNormSq)).2
  have hShiftZ : LoewnerLe (shiftHermitian A R0) (scaleIdentity (n := n) ⟨0, 0⟩) := by
    apply (loewnerLe_iff_quadraticForm_le _ _).mpr
    intro v
    have hL := (loewnerLe_iff_quadraticForm_le _ _).mp hLoewner v
    have hZ0 : (quadraticForm (shiftHermitian Z (-R0)) v).re = R0 * Norm.vector v := by
      dsimp only [shiftHermitian]
      rw [quadraticForm_add, quadraticForm_neg, Gaussian.Basic.add_re, Gaussian.Basic.neg_re,
        quadraticForm_scaleIdentity_re]
      have hQZ : quadraticForm Z v = 0 := by
        unfold quadraticForm Vector.Dot.dot
        have hZmv : ∀ i : Fin n, matrixVector Z v i = 0 := fun i => by
          rw [matrixVector_apply]
          exact (sumFin_congr fun j => by dsimp only [Z]; rw [matrixOfFn_apply]; ring1).trans sumFin_zero
        exact (sumFin_congr fun i => by rw [hZmv i]; ring1).trans sumFin_zero
      rw [hQZ]
      change (0 : Rational) + -(-R0 * Norm.vector v) = R0 * Norm.vector v
      ring1
    rw [hZ0] at hL
    have hRHS : (quadraticForm (scaleIdentity (n := n) ⟨0, 0⟩) v).re = 0 := by
      rw [quadraticForm_scaleIdentity_re]; ring1
    have hLHS : (quadraticForm (shiftHermitian A R0) v).re = (quadraticForm A v).re - R0 * Norm.vector v := by
      dsimp only [shiftHermitian]
      rw [quadraticForm_add, quadraticForm_neg, Gaussian.Basic.add_re, Gaussian.Basic.neg_re,
        quadraticForm_scaleIdentity_re]
      ring1
    rw [hLHS, hRHS]
    have hSub := add_le_add_right_direct hL (-(R0 * Norm.vector v))
    have hZero : R0 * Norm.vector v + -(R0 * Norm.vector v) = 0 := by ring1
    have hSubL : (quadraticForm A v).re + -(R0 * Norm.vector v) =
        (quadraticForm A v).re - R0 * Norm.vector v := by ring1
    rw [hZero, hSubL] at hSub
    exact hSub
  have hPosR0 : posInertiaAt A hA R0 = 0 := by
    have hMono := posInertia_mono_of_loewnerLe (isHermitian_shiftHermitian hA R0)
      (Diagonalization.realScalarIdentity_hermitian 0) hShiftZ
    have hZeroPos : (Diagonalization.build (scaleIdentity (n := n) ⟨0, 0⟩)
        (Diagonalization.realScalarIdentity_hermitian 0)).signCounts.positive = 0 := by
      have hDiag : IsDiagonal (scaleIdentity (n := n) (⟨0, 0⟩ : Canonical)) := fun r c hNe => by
        rw [scaleIdentity_apply, ite_eq_right hNe]
      have hReal : ∀ i : Fin n, (scaleIdentity (n := n) (⟨0, 0⟩ : Canonical) i i).im = 0 := fun i => by
        rw [scaleIdentity_apply, ite_eq_left rfl]
      let d0 := Diagonalization.build (scaleIdentity (n := n) ⟨0, 0⟩)
        (Diagonalization.realScalarIdentity_hermitian 0)
      have hLe := SignCounts.positive_congruence_le d0.diagonal (scaleIdentity (n := n) ⟨0, 0⟩) d0.basis
        d0.diagonal_valid hDiag (d0.diagonal_entry_im_zero (Diagonalization.realScalarIdentity_hermitian 0)) hReal
        d0.congruence
      have hZeroFam : (SignCounts.ofFamily fun i : Fin n =>
          (scaleIdentity (n := n) (⟨0, 0⟩ : Canonical) i i).re).positive = 0 := by
        have hAux : ∀ {m : Nat} (f : Fin m → Rational), (∀ i, f i = 0) → (SignCounts.ofFamily f).positive = 0 := by
          intro m f hf
          induction m with
          | zero => rfl
          | succ k ih =>
              change (if f 0 < 0 then _ else if 0 < f 0 then _ else _ : SignCounts).positive = 0
              rw [hf 0, ite_eq_right (by decide : ¬ (0 : Rational) < 0),
                ite_eq_right (by decide : ¬ (0 : Rational) < 0)]
              exact ih (fun j => f j.succ) (fun j => hf j.succ)
        exact hAux _ fun i => by rw [scaleIdentity_apply, ite_eq_left rfl]
      rw [hZeroFam] at hLe
      exact Nat.eq_zero_of_le_zero hLe
    rw [hZeroPos] at hMono
    exact Nat.eq_zero_of_le_zero hMono
  have hTotR0 := inertiaAt_total A hA R0
  have hLt : R0 < strictSpectralRadius A :=
    spectralRadiusBound_lt_strictSpectralRadius A
  have hStep := negInertiaAt_add_zero_le A hA hLt
  have hTotR := inertiaAt_total A hA (strictSpectralRadius A)
  constructor <;> omega0

end Purelib.LinearAlgebra.SpectralFlow.Branches

end
