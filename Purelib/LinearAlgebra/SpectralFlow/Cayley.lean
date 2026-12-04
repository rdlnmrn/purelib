module

public import Purelib.LinearAlgebra.SpectralFlow.Suspension
public import Purelib.LinearAlgebra.Matrix.Inverse.ExactPivotInverse
public import Purelib.LinearAlgebra.Matrix.Inverse.Scaled.Normalize
public import Purelib.LinearAlgebra.Matrix.Determinant.Inverse
public import Purelib.LinearAlgebra.Matrix.Determinant.Gaussian
import Purelib.Algebra.FiniteSum.Gaussian
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Basic
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Affine
import Purelib.Polynomial.Dense.Rational.Substitution.Affine
import Purelib.Tactic.Ring

/-! Exact rational unitary Cayley transform `U_H = (H - i I)(H + i I)^{-1}` over `ℚ(i)` and
its 1D unit-circle determinant winding equivalence with `suspensionWinding` and `signedFlow`. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Cayley

open Purelib.Data
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Rat.Fraction.Order.Arithmetic
open Rat.Fraction.Order.Field
open Gaussian.Basic (Canonical conj)
open Gaussian.Norm.Basic (normSq)
open Purelib.Algebra.Field (ExplicitField)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr)
open Purelib.Algebra.FiniteSum.Gaussian (conj_sumFin)
open Purelib.Algebra.FiniteSum.Rational.Order (weight_le_sum)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix (matrixOfFn matrixOfFn_apply)
open Purelib.LinearAlgebra.Matrix.Multiplication (identity mul matrixVector matrixVector_apply
  vectorMatrix vectorMatrix_apply scaleIdentity scaleIdentity_apply mul_unit unit_mul)
open Purelib.LinearAlgebra.Matrix.Determinant.Laplace
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization (EndpointClear)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.Matrix.Inverse.PivotedScaledInverse (LeftKernelTrivial ScaledInverse)
open Purelib.LinearAlgebra.Matrix.Inverse.ExactPivotInverse (invert)
open Purelib.LinearAlgebra.Gaussian
open Purelib.LinearAlgebra.PolynomialMatrix
open Purelib.LinearAlgebra.SpectralFlow.Suspension
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Components (realPart imagPart eval_realPart eval_imagPart)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Pair.Product (eval_productReal eval_productImag)
open Purelib.Polynomial.Dense.Rational.CauchyIndex.Basic (cauchyIndex2_eq_of_eval_eq
  cauchyIndex2_neg_denominator cauchyIndex2_add cauchyIndex2_reverse cauchyIndex2_constants)
open Purelib.Polynomial.Dense.Rational.CauchyIndex.Basic.Sturm (cauchyIndex2)
open Purelib.Polynomial.Dense.Rational.CauchyIndex.Affine (cauchyIndex2_affine)
open Purelib.Polynomial.Dense.Rational.Substitution.Affine (subst subst_eval)
open Purelib.Polynomial.Winding.Path

/-! ## Hermitian shift algebra and exact invertibility of `H + i s I` -/

/-- `scaleIdentity 1` equals the matrix `identity`. -/
private theorem scaleIdentity_one_eq_identity {n : Nat} :
    (scaleIdentity (1 : Canonical) : SquareMatrix Canonical n) = identity := by
  apply SquareMatrix.matrix_ext
  intro r c
  rw [scaleIdentity_apply]
  unfold identity
  rw [matrixOfFn_apply]

/-- Right multiplication by `identity` preserves a square matrix. -/
private theorem mul_identity {n : Nat} (M : SquareMatrix Canonical n) :
    mul M identity = M := by
  rw [← scaleIdentity_one_eq_identity]
  exact mul_unit M

/-- Left multiplication by `identity` preserves a square matrix. -/
private theorem identity_mul {n : Nat} (M : SquareMatrix Canonical n) :
    mul identity M = M := by
  rw [← scaleIdentity_one_eq_identity]
  exact unit_mul M

/-- The adjoint of `shifted H ⟨0, -s⟩` (`H + i s I`) is `shifted H ⟨0, s⟩` (`H - i s I`). -/
theorem adjoint_shifted_imag {n : Nat} {H : SquareMatrix Canonical n}
    (hH : IsHermitian H) (s : Rational) :
    adjoint (shifted H ⟨0, -s⟩) = shifted H ⟨0, s⟩ := by
  apply SquareMatrix.matrix_ext
  intro r c
  rw [adjoint_apply]
  unfold shifted
  rw [SquareMatrix.add_apply, SquareMatrix.add_apply, scaleIdentity_apply, scaleIdentity_apply,
    Gaussian.Basic.conj_add, ← hH r c]
  by_cases h : c = r
  · rw [ite_eq_left h, ite_eq_left h.symm]
    apply congrArg (H r c + ·)
    apply Gaussian.Basic.ext
    · change -0 = -0; rfl
    · change -(-(-s)) = -s; ring1
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), Gaussian.Basic.conj_zero]

/-- `SquareMatrix.add` equals `SquareMatrix.Arithmetic.add`. -/
private theorem matrixAdd_eq_arithAdd {n : Nat} (A B : SquareMatrix Canonical n) :
    SquareMatrix.add A B = SquareMatrix.Arithmetic.add A B := by
  apply SquareMatrix.matrix_ext
  intro r c
  rw [SquareMatrix.add_apply, SquareMatrix.Arithmetic.add_apply]

/-- `shifted H ⟨0, s⟩` and `shifted H ⟨0, -s⟩` commute for every matrix `H`. -/
theorem shifted_imag_comm {n : Nat} (H : SquareMatrix Canonical n) (s : Rational) :
    mul (shifted H ⟨0, s⟩) (shifted H ⟨0, -s⟩) = mul (shifted H ⟨0, -s⟩) (shifted H ⟨0, s⟩) := by
  have scaleComm (a : Canonical) :
      mul H (scaleIdentity a) = mul (scaleIdentity a) H := by
    apply SquareMatrix.matrix_ext
    intro r c
    rw [SquareMatrix.Multiplication.mul_apply, SquareMatrix.Multiplication.mul_apply]
    have hL : sumFin (fun k => H r k * scaleIdentity a k c) = H r c * a := by
      have eq1 : sumFin (fun k => H r k * scaleIdentity a k c) =
          sumFin (fun k => if k = c then H r c * a else 0) := by
        apply sumFin_congr
        intro k
        rw [scaleIdentity_apply]
        by_cases h : k = c
        · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
        · rw [ite_eq_right h, ite_eq_right h, mul_zero]
      rw [eq1, Purelib.Algebra.FiniteSum.Fin.sumFin_ite_eq]
    have hR : sumFin (fun k => scaleIdentity a r k * H k c) = a * H r c := by
      have eq1 : sumFin (fun k => scaleIdentity a r k * H k c) =
          sumFin (fun k => if k = r then a * H r c else 0) := by
        apply sumFin_congr
        intro k
        rw [scaleIdentity_apply]
        by_cases h : k = r
        · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
        · rw [ite_eq_right (Ne.symm h), ite_eq_right h, zero_mul]
      rw [eq1, Purelib.Algebra.FiniteSum.Fin.sumFin_ite_eq]
    rw [hL, hR, mul_comm]
  have scaleMul (a b : Canonical) :
      mul (scaleIdentity a : SquareMatrix Canonical n) (scaleIdentity b) = scaleIdentity (a * b) := by
    apply SquareMatrix.matrix_ext
    intro r c
    rw [SquareMatrix.Multiplication.mul_apply, scaleIdentity_apply]
    have eq1 : sumFin (fun k => scaleIdentity a r k * scaleIdentity b k c) =
        sumFin (fun k => if k = r then a * scaleIdentity b r c else 0) := by
      apply sumFin_congr
      intro k
      rw [scaleIdentity_apply]
      by_cases h : k = r
      · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right (Ne.symm h), ite_eq_right h, zero_mul]
    rw [eq1, Purelib.Algebra.FiniteSum.Fin.sumFin_ite_eq, scaleIdentity_apply]
    by_cases h : r = c
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  unfold shifted
  rw [matrixAdd_eq_arithAdd, matrixAdd_eq_arithAdd,
    SquareMatrix.Arithmetic.mul_add, SquareMatrix.Arithmetic.mul_add,
    SquareMatrix.Arithmetic.add_mul, SquareMatrix.Arithmetic.add_mul,
    SquareMatrix.Arithmetic.add_mul, SquareMatrix.Arithmetic.add_mul,
    scaleComm, scaleComm, scaleMul, scaleMul, mul_comm (-(⟨0, s⟩ : Canonical))]
  apply SquareMatrix.matrix_ext
  intro r c
  simp only [SquareMatrix.Arithmetic.add_apply]
  ring1

/-- Conjugating `vectorMatrix v (shifted H ⟨0, -s⟩)` produces `matrixVector (shifted H ⟨0, s⟩) (conjugateVector v)`. -/
private theorem conj_vectorMatrix_shifted {n : Nat} {H : SquareMatrix Canonical n}
    (hH : IsHermitian H) (s : Rational) (v : Data.Vector Canonical n) (c : Fin n) :
    conj (vectorMatrix v (shifted H ⟨0, -s⟩) c) =
      matrixVector (shifted H ⟨0, s⟩) (conjugateVector v) c := by
  rw [vectorMatrix_apply, matrixVector_apply, conj_sumFin]
  apply sumFin_congr
  intro r
  rw [Gaussian.Basic.conj_mul, mul_comm]
  have hAdj := congrArg (fun M => M c r) (adjoint_shifted_imag hH s)
  rw [adjoint_apply] at hAdj
  rw [hAdj]
  unfold conjugateVector
  rw [Data.Vector.Basic.vectorOfFn_apply]

/-- If `Norm.vector v = 0`, every entry of `v` vanishes. -/
private theorem vector_eq_zero_of_norm_eq_zero {n : Nat} {v : Data.Vector Canonical n}
    (hZero : Norm.vector v = 0) (r : Fin n) : v r = 0 := by
  have entryLe : normSq (v r) ≤ Norm.vector v :=
    weight_le_sum (fun i => normSq (v i)) (fun i => Gaussian.Norm.Basic.normSq_nonneg (v i)) r
  rw [hZero] at entryLe
  exact Gaussian.Norm.Basic.normSq_eq_zero.mp
    (Basic.le_antisymm _ _ entryLe (Gaussian.Norm.Basic.normSq_nonneg (v r)))

/-- For any Hermitian `H` and nonzero real `s`, `H + i s I` has trivial left kernel. -/
theorem leftKernelTrivial_shifted_imag_ne_zero {n : Nat} {H : SquareMatrix Canonical n}
    (hH : IsHermitian H) {s : Rational} (sNe : s ≠ 0) :
    LeftKernelTrivial (shifted H ⟨0, -s⟩) := by
  intro v hVanish
  let w := conjugateVector v
  have hActionZero : ∀ c, matrixVector (shifted H ⟨0, s⟩) w c = 0 := by
    intro c
    rw [← conj_vectorMatrix_shifted hH s v c, hVanish c, Gaussian.Basic.conj_zero]
  have hNormZero : Norm.vector (matrixVector (shifted H ⟨0, s⟩) w) = 0 := by
    unfold Norm.vector
    have hEq : sumFin (fun c => normSq (matrixVector (shifted H ⟨0, s⟩) w c)) =
        sumFin (fun _ : Fin n => (0 : Rational)) :=
      sumFin_congr (fun c => by rw [hActionZero c, Gaussian.Norm.Basic.normSq_zero])
    rw [hEq, sumFin_const_rat, mul_zero]
  have sameVec : Norm.vector (matrixVector (shifted H ⟨0, s⟩) w) =
      Norm.vector (Data.Vector.Basic.vectorOfFn fun idx =>
        matrixVector H w idx - (⟨0, s⟩ : Canonical) * w idx) := by
    apply Norm.vector_congr
    intro idx
    rw [shifted_matrixVector_apply, Data.Vector.Basic.vectorOfFn_apply]
  have pyth : Norm.vector (matrixVector (shifted H ⟨0, s⟩) w) =
      Norm.vector (matrixVector H w) + s ^ 2 * Norm.vector w := by
    rw [sameVec]
    exact vector_norm_sub_imaginary w (matrixVector H w) (quadraticForm_im_zero hH w) s
  have sSqPos : 0 < s ^ 2 := exact_rational_sq_pos sNe
  have termLe : s ^ 2 * Norm.vector w ≤ 0 := by
    have h1 := add_le_add_direct (Norm.vector_nonnegative (matrixVector H w))
      (Basic.le_refl (s ^ 2 * Norm.vector w))
    rw [zero_add, ← pyth, hNormZero] at h1
    exact h1
  have wNormNonpos : Norm.vector w ≤ 0 := by
    have h := mul_le_mul_of_nonneg_left_direct termLe (inv_pos_direct sSqPos).le
    rw [mul_zero, ← _root_.mul_assoc, Rat.Fraction.Field.inv_mul_cancel _ sSqPos.ne.symm, one_mul] at h
    exact h
  have wNormZero : Norm.vector w = 0 :=
    Basic.le_antisymm _ _ wNormNonpos (Norm.vector_nonnegative w)
  intro r
  have wrZero : conj (v r) = 0 := by
    have h := vector_eq_zero_of_norm_eq_zero wNormZero r
    dsimp only [w] at h
    unfold conjugateVector at h
    rwa [Data.Vector.Basic.vectorOfFn_apply] at h
  have := congrArg conj wrZero
  rwa [Gaussian.Basic.conj_conj, Gaussian.Basic.conj_zero] at this

/-- For any Hermitian `H` with positive action gap `g > 0`, `H + i s I` has trivial left kernel for ALL real `s`. -/
theorem leftKernelTrivial_shifted_imag_of_gap {n : Nat} {H : SquareMatrix Canonical n}
    (hH : IsHermitian H) {g : Rational} (gPos : 0 < g)
    (gap : ∀ v, g * Norm.vector v ≤ Norm.vector (matrixVector H v)) (s : Rational) :
    LeftKernelTrivial (shifted H ⟨0, -s⟩) := by
  intro v hVanish
  let w := conjugateVector v
  have hActionZero : ∀ c, matrixVector (shifted H ⟨0, s⟩) w c = 0 := by
    intro c
    rw [← conj_vectorMatrix_shifted hH s v c, hVanish c, Gaussian.Basic.conj_zero]
  have hNormZero : Norm.vector (matrixVector (shifted H ⟨0, s⟩) w) = 0 := by
    unfold Norm.vector
    have hEq : sumFin (fun c => normSq (matrixVector (shifted H ⟨0, s⟩) w c)) =
        sumFin (fun _ : Fin n => (0 : Rational)) :=
      sumFin_congr (fun c => by rw [hActionZero c, Gaussian.Norm.Basic.normSq_zero])
    rw [hEq, sumFin_const_rat, mul_zero]
  have sameVec : Norm.vector (matrixVector (shifted H ⟨0, s⟩) w) =
      Norm.vector (Data.Vector.Basic.vectorOfFn fun idx =>
        matrixVector H w idx - (⟨0, s⟩ : Canonical) * w idx) := by
    apply Norm.vector_congr
    intro idx
    rw [shifted_matrixVector_apply, Data.Vector.Basic.vectorOfFn_apply]
  have pyth : Norm.vector (matrixVector (shifted H ⟨0, s⟩) w) =
      Norm.vector (matrixVector H w) + s ^ 2 * Norm.vector w := by
    rw [sameVec]
    exact vector_norm_sub_imaginary w (matrixVector H w) (quadraticForm_im_zero hH w) s
  have termLe : g * Norm.vector w ≤ 0 := by
    have h1 := add_le_add_direct (gap w)
      (mul_nonneg_direct (sq_nonneg_direct s) (Norm.vector_nonnegative w))
    rw [add_zero, ← pyth, hNormZero] at h1
    exact h1
  have wNormNonpos : Norm.vector w ≤ 0 := by
    have h := mul_le_mul_of_nonneg_left_direct termLe (inv_pos_direct gPos).le
    rw [mul_zero, ← _root_.mul_assoc, Rat.Fraction.Field.inv_mul_cancel _ gPos.ne.symm, one_mul] at h
    exact h
  have wNormZero : Norm.vector w = 0 :=
    Basic.le_antisymm _ _ wNormNonpos (Norm.vector_nonnegative w)
  intro r
  have wrZero : conj (v r) = 0 := by
    have h := vector_eq_zero_of_norm_eq_zero wNormZero r
    dsimp only [w] at h
    unfold conjugateVector at h
    rwa [Data.Vector.Basic.vectorOfFn_apply] at h
  have := congrArg conj wrZero
  rwa [Gaussian.Basic.conj_conj, Gaussian.Basic.conj_zero] at this

/-! ## Exact rational unitary Cayley transform `U_H = (H - i I)(H + i I)^{-1}` -/

/-- Exact normalized two-sided inverse of `H + i s I` constructed from any left-kernel triviality witness. -/
def shiftedImagInverse {n : Nat} (H : SquareMatrix Canonical n) (s : Rational)
    (triv : LeftKernelTrivial (shifted H ⟨0, -s⟩)) : ScaledInverse (shifted H ⟨0, -s⟩) :=
  let raw := invert (shifted H ⟨0, -s⟩) triv
  raw.inverse.normalize raw.scalar_nonzero

/-- The normalized inverse of `H + i s I` has unit scalar `1`. -/
theorem shiftedImagInverse_scalar {n : Nat} (H : SquareMatrix Canonical n) (s : Rational)
    (triv : LeftKernelTrivial (shifted H ⟨0, -s⟩)) :
    (shiftedImagInverse H s triv).scalar = 1 := by
  unfold shiftedImagInverse
  rfl

/-- Scaled rational Cayley transform `U_{H, s} = (H - i s I)(H + i s I)^{-1}` over `ℚ(i)`. -/
def cayleyMatrixOfTriv {n : Nat} (H : SquareMatrix Canonical n) (s : Rational)
    (triv : LeftKernelTrivial (shifted H ⟨0, -s⟩)) : SquareMatrix Canonical n :=
  mul (shifted H ⟨0, s⟩) (shiftedImagInverse H s triv).inverse

/-- Exact rational unitary Cayley transform `U_H = (H - i I)(H + i I)^{-1}` of any Hermitian matrix `H`. -/
def cayleyMatrix {n : Nat} (H : SquareMatrix Canonical n) (hH : IsHermitian H) : SquareMatrix Canonical n :=
  cayleyMatrixOfTriv H 1 (leftKernelTrivial_shifted_imag_ne_zero hH (by decide : (1 : Rational) ≠ 0))

/-- Exact scaled Cayley transform `U_{H, s} = (H - i s I)(H + i s I)^{-1}` for any gapped Hermitian matrix `H`. -/
def cayleyMatrixGapped {n : Nat} (H : SquareMatrix Canonical n) (hH : IsHermitian H)
    {g : Rational} (gPos : 0 < g)
    (gap : ∀ v, g * Norm.vector v ≤ Norm.vector (matrixVector H v)) (s : Rational) :
    SquareMatrix Canonical n :=
  cayleyMatrixOfTriv H s (leftKernelTrivial_shifted_imag_of_gap hH gPos gap s)

/-- `cayleyMatrixOfTriv` also equals `(H + i s I)^{-1} (H - i s I)` by commutativity of shifts. -/
theorem cayleyMatrixOfTriv_comm {n : Nat} (H : SquareMatrix Canonical n) (s : Rational)
    (triv : LeftKernelTrivial (shifted H ⟨0, -s⟩)) :
    cayleyMatrixOfTriv H s triv = mul (shiftedImagInverse H s triv).inverse (shifted H ⟨0, s⟩) := by
  let inv := (shiftedImagInverse H s triv).inverse
  have hL : mul inv (shifted H ⟨0, -s⟩) = identity := by
    have h := (shiftedImagInverse H s triv).left_identity
    rw [shiftedImagInverse_scalar, scaleIdentity_one_eq_identity] at h
    exact h
  have hR : mul (shifted H ⟨0, -s⟩) inv = identity := by
    have h := (shiftedImagInverse H s triv).right_identity
    rw [shiftedImagInverse_scalar, scaleIdentity_one_eq_identity] at h
    exact h
  unfold cayleyMatrixOfTriv
  calc
    mul (shifted H ⟨0, s⟩) inv
        = mul identity (mul (shifted H ⟨0, s⟩) inv) := (identity_mul _).symm
    _ = mul (mul inv (shifted H ⟨0, -s⟩)) (mul (shifted H ⟨0, s⟩) inv) := by rw [hL]
    _ = mul inv (mul (mul (shifted H ⟨0, -s⟩) (shifted H ⟨0, s⟩)) inv) := by
          rw [SquareMatrix.Multiplication.mul_assoc, SquareMatrix.Multiplication.mul_assoc]
    _ = mul inv (mul (mul (shifted H ⟨0, s⟩) (shifted H ⟨0, -s⟩)) inv) := by
          rw [shifted_imag_comm]
    _ = mul inv (mul (shifted H ⟨0, s⟩) (mul (shifted H ⟨0, -s⟩) inv)) := by
          rw [SquareMatrix.Multiplication.mul_assoc (shifted H ⟨0, s⟩)]
    _ = mul inv (mul (shifted H ⟨0, s⟩) identity) := by rw [hR]
    _ = mul inv (shifted H ⟨0, s⟩) := by rw [mul_identity]

/-- Unitarity (`U* U = I`) of `cayleyMatrixOfTriv` for every Hermitian matrix `H` and real `s`. -/
theorem cayleyMatrixOfTriv_unitary_left {n : Nat} {H : SquareMatrix Canonical n}
    (hH : IsHermitian H) (s : Rational) (triv : LeftKernelTrivial (shifted H ⟨0, -s⟩)) :
    mul (adjoint (cayleyMatrixOfTriv H s triv)) (cayleyMatrixOfTriv H s triv) = identity := by
  let inv := (shiftedImagInverse H s triv).inverse
  have hR : mul (shifted H ⟨0, -s⟩) inv = identity := by
    have h := (shiftedImagInverse H s triv).right_identity
    rw [shiftedImagInverse_scalar, scaleIdentity_one_eq_identity] at h
    exact h
  have hAdjR : mul (adjoint inv) (shifted H ⟨0, s⟩) = identity := by
    have h := congrArg adjoint hR
    rw [adjoint_mul, adjoint_shifted_imag hH s] at h
    have hId : adjoint (identity : SquareMatrix Canonical n) = identity := by
      apply SquareMatrix.matrix_ext
      intro r c
      rw [adjoint_apply]
      unfold identity
      rw [matrixOfFn_apply, matrixOfFn_apply]
      by_cases eq : c = r
      · rw [ite_eq_left eq, ite_eq_left eq.symm]; exact (by decide +kernel : conj (1 : Canonical) = 1)
      · rw [ite_eq_right eq, ite_eq_right (Ne.symm eq), Gaussian.Basic.conj_zero]
    rwa [hId] at h
  have hAdjS : adjoint (shifted H ⟨0, s⟩) = shifted H ⟨0, -s⟩ := by
    have h := congrArg adjoint (adjoint_shifted_imag hH s)
    rw [adjoint_adjoint] at h
    exact h.symm
  conv_lhs => arg 2; rw [cayleyMatrixOfTriv_comm H s triv]
  unfold cayleyMatrixOfTriv
  rw [adjoint_mul, hAdjS]
  calc
    mul (mul (adjoint inv) (shifted H ⟨0, -s⟩)) (mul inv (shifted H ⟨0, s⟩))
        = mul (adjoint inv) (mul (mul (shifted H ⟨0, -s⟩) inv) (shifted H ⟨0, s⟩)) := by
            rw [SquareMatrix.Multiplication.mul_assoc, ← SquareMatrix.Multiplication.mul_assoc (shifted H ⟨0, -s⟩)]
    _ = mul (adjoint inv) (mul identity (shifted H ⟨0, s⟩)) := by rw [hR]
    _ = mul (adjoint inv) (shifted H ⟨0, s⟩) := by rw [identity_mul]
    _ = identity := hAdjR

/-- Unitarity (`U U* = I`) of `cayleyMatrixOfTriv` for every Hermitian matrix `H` and real `s`. -/
theorem cayleyMatrixOfTriv_unitary_right {n : Nat} {H : SquareMatrix Canonical n}
    (hH : IsHermitian H) (s : Rational) (triv : LeftKernelTrivial (shifted H ⟨0, -s⟩)) :
    mul (cayleyMatrixOfTriv H s triv) (adjoint (cayleyMatrixOfTriv H s triv)) = identity := by
  let inv := (shiftedImagInverse H s triv).inverse
  have hL : mul inv (shifted H ⟨0, -s⟩) = identity := by
    have h := (shiftedImagInverse H s triv).left_identity
    rw [shiftedImagInverse_scalar, scaleIdentity_one_eq_identity] at h
    exact h
  have hAdjL : mul (shifted H ⟨0, s⟩) (adjoint inv) = identity := by
    have h := congrArg adjoint hL
    rw [adjoint_mul, adjoint_shifted_imag hH s] at h
    have hId : adjoint (identity : SquareMatrix Canonical n) = identity := by
      apply SquareMatrix.matrix_ext
      intro r c
      rw [adjoint_apply]
      unfold identity
      rw [matrixOfFn_apply, matrixOfFn_apply]
      by_cases eq : c = r
      · rw [ite_eq_left eq, ite_eq_left eq.symm]; exact (by decide +kernel : conj (1 : Canonical) = 1)
      · rw [ite_eq_right eq, ite_eq_right (Ne.symm eq), Gaussian.Basic.conj_zero]
    rwa [hId] at h
  have hAdjS : adjoint (shifted H ⟨0, s⟩) = shifted H ⟨0, -s⟩ := by
    have h := congrArg adjoint (adjoint_shifted_imag hH s)
    rw [adjoint_adjoint] at h
    exact h.symm
  conv_lhs => arg 2; rw [cayleyMatrixOfTriv_comm H s triv]
  unfold cayleyMatrixOfTriv
  rw [adjoint_mul, hAdjS]
  calc
    mul (mul (shifted H ⟨0, s⟩) inv) (mul (shifted H ⟨0, -s⟩) (adjoint inv))
        = mul (shifted H ⟨0, s⟩) (mul (mul inv (shifted H ⟨0, -s⟩)) (adjoint inv)) := by
            rw [SquareMatrix.Multiplication.mul_assoc, ← SquareMatrix.Multiplication.mul_assoc inv]
    _ = mul (shifted H ⟨0, s⟩) (mul identity (adjoint inv)) := by rw [hL]
    _ = mul (shifted H ⟨0, s⟩) (adjoint inv) := by rw [identity_mul]
    _ = identity := hAdjL

/-- Unitarity (`U_H* U_H = I`) of the rational Cayley transform `U_H = (H - i I)(H + i I)^{-1}`. -/
theorem cayley_unitary {n : Nat} {H : SquareMatrix Canonical n} (hH : IsHermitian H) :
    mul (adjoint (cayleyMatrix H hH)) (cayleyMatrix H hH) = identity :=
  cayleyMatrixOfTriv_unitary_left hH 1 _

/-- Right unitarity (`U_H U_H* = I`) of the rational Cayley transform `U_H`. -/
theorem cayley_unitary_right {n : Nat} {H : SquareMatrix Canonical n} (hH : IsHermitian H) :
    mul (cayleyMatrix H hH) (adjoint (cayleyMatrix H hH)) = identity :=
  cayleyMatrixOfTriv_unitary_right hH 1 _

/-- At `s = 0`, the scaled Cayley transform of a gapped Hermitian matrix reduces to the identity `I`. -/
theorem cayleyMatrixGapped_zero {n : Nat} {H : SquareMatrix Canonical n} (hH : IsHermitian H)
    {g : Rational} (gPos : 0 < g)
    (gap : ∀ v, g * Norm.vector v ≤ Norm.vector (matrixVector H v)) :
    cayleyMatrixGapped H hH gPos gap 0 = identity := by
  unfold cayleyMatrixGapped cayleyMatrixOfTriv
  have hShift : shifted H ⟨0, 0⟩ = shifted H ⟨0, -0⟩ := by
    apply congrArg (shifted H)
    apply Gaussian.Basic.ext <;> [rfl; exact neg_zero.symm]
  rw [hShift]
  have h := (shiftedImagInverse H 0 (leftKernelTrivial_shifted_imag_of_gap hH gPos gap 0)).right_identity
  rw [shiftedImagInverse_scalar, scaleIdentity_one_eq_identity] at h
  exact h

/-- Determinant of `cayleyMatrixOfTriv` equals `det(H - i s I) * (det(H + i s I))⁻¹`. -/
theorem cayleyMatrixOfTriv_det {n : Nat} (H : SquareMatrix Canonical n) (s : Rational)
    (triv : LeftKernelTrivial (shifted H ⟨0, -s⟩)) :
    scalarDeterminant n (cayleyMatrixOfTriv H s triv) =
      scalarDeterminant n (shifted H ⟨0, s⟩) * (scalarDeterminant n (shifted H ⟨0, -s⟩))⁻¹ := by
  unfold cayleyMatrixOfTriv shiftedImagInverse
  rw [scalarDeterminant_mul]
  let raw := invert (shifted H ⟨0, -s⟩) triv
  rw [scalarDeterminant_normalized_inverse raw.inverse raw.scalar_nonzero]

/-- Determinant of `cayleyMatrixOfTriv` equals `conj(det(H + i s I)) * (det(H + i s I))⁻¹`. -/
theorem cayleyMatrixOfTriv_det_conj {n : Nat} {H : SquareMatrix Canonical n}
    (hH : IsHermitian H) (s : Rational) (triv : LeftKernelTrivial (shifted H ⟨0, -s⟩)) :
    scalarDeterminant n (cayleyMatrixOfTriv H s triv) =
      conj (scalarDeterminant n (shifted H ⟨0, -s⟩)) * (scalarDeterminant n (shifted H ⟨0, -s⟩))⁻¹ := by
  rw [cayleyMatrixOfTriv_det, ← adjoint_shifted_imag hH s, scalarDeterminant_adjoint]

/-- Determinant of `U_H` equals `det(H - i I) / det(H + i I)`. -/
theorem cayley_det_eq_div {n : Nat} {H : SquareMatrix Canonical n} (hH : IsHermitian H) :
    scalarDeterminant n (cayleyMatrix H hH) =
      scalarDeterminant n (shifted H ⟨0, 1⟩) * (scalarDeterminant n (shifted H ⟨0, -1⟩))⁻¹ :=
  cayleyMatrixOfTriv_det H 1 _

/-- Determinant of `U_H` equals `conj(det(H + i I)) / det(H + i I)`. -/
theorem cayley_det_eq_conj_div {n : Nat} {H : SquareMatrix Canonical n} (hH : IsHermitian H) :
    scalarDeterminant n (cayleyMatrix H hH) =
      conj (scalarDeterminant n (shifted H ⟨0, -1⟩)) * (scalarDeterminant n (shifted H ⟨0, -1⟩))⁻¹ :=
  cayleyMatrixOfTriv_det_conj hH 1 _

/-- Unit-circle law: `normSq (det U_{H, s}) = 1` for every Hermitian `H` and left-kernel trivial shift. -/
theorem cayleyMatrixOfTriv_det_unit_circle {n : Nat} {H : SquareMatrix Canonical n}
    (hH : IsHermitian H) (s : Rational) (triv : LeftKernelTrivial (shifted H ⟨0, -s⟩)) :
    normSq (scalarDeterminant n (cayleyMatrixOfTriv H s triv)) = 1 := by
  let d := scalarDeterminant n (shifted H ⟨0, -s⟩)
  have hDetNe : d ≠ 0 := by
    let raw := invert (shifted H ⟨0, -s⟩) triv
    exact scalarDeterminant_ne_zero_of_scaledInverse raw.inverse raw.scalar_nonzero
  have hNormNe : normSq d ≠ 0 :=
    fun h0 => hDetNe (Gaussian.Norm.Basic.normSq_eq_zero.mp h0)
  rw [cayleyMatrixOfTriv_det_conj hH s triv, Gaussian.Norm.Basic.normSq_mul]
  have hConjNorm : normSq (conj d) = normSq d := by
    rw [Gaussian.Norm.Basic.normSq_eq_canonical, Gaussian.Norm.Basic.normSq_eq_canonical]
    change d.re * d.re + (-d.im) * (-d.im) = d.re * d.re + d.im * d.im
    ring1
  have hInvNorm : normSq d⁻¹ = (normSq d)⁻¹ := by
    have hMul := Gaussian.Norm.Basic.normSq_mul d d⁻¹
    rw [ExplicitField.mul_inv_cancel d hDetNe, Gaussian.Norm.Basic.normSq_one] at hMul
    apply Rat.Fraction.Field.mul_right_cancel_of_ne hNormNe
    rw [mul_comm (normSq d⁻¹), ← hMul, Rat.Fraction.Field.inv_mul_cancel _ hNormNe]
  rw [hConjNorm, hInvNorm, Rat.Fraction.Field.mul_inv_cancel _ hNormNe]

/-- Unit-circle law: `normSq (det U_H) = 1` for every Hermitian matrix `H`. -/
theorem cayley_det_unit_circle {n : Nat} {H : SquareMatrix Canonical n} (hH : IsHermitian H) :
    normSq (scalarDeterminant n (cayleyMatrix H hH)) = 1 :=
  cayleyMatrixOfTriv_det_unit_circle hH 1 _

/-- Exact ray identity: `(det (H - i s I))^2 = normSq (det (H + i s I)) * det U_{H, s}`.

Because `normSq (det (H + i s I)) > 0` is strictly positive real, the polynomial curve
`det(H - i s I)^2` has the exact same complex ray and Cauchy index as the unit-circle
determinant `det U_{H, s}`. -/
theorem cayleyRay_eq_normSq_mul_det {n : Nat} {H : SquareMatrix Canonical n}
    (hH : IsHermitian H) (s : Rational) (triv : LeftKernelTrivial (shifted H ⟨0, -s⟩)) :
    scalarDeterminant n (shifted H ⟨0, s⟩) * scalarDeterminant n (shifted H ⟨0, s⟩) =
      (⟨normSq (scalarDeterminant n (shifted H ⟨0, -s⟩)), 0⟩ : Canonical) *
        scalarDeterminant n (cayleyMatrixOfTriv H s triv) := by
  let d := scalarDeterminant n (shifted H ⟨0, -s⟩)
  have hDetNe : d ≠ 0 := by
    let raw := invert (shifted H ⟨0, -s⟩) triv
    exact scalarDeterminant_ne_zero_of_scaledInverse raw.inverse raw.scalar_nonzero
  have hConjEq : scalarDeterminant n (shifted H ⟨0, s⟩) = conj d := by
    rw [← adjoint_shifted_imag hH s, scalarDeterminant_adjoint]
  have hNormMul : (⟨normSq d, 0⟩ : Canonical) = conj d * d := by
    apply Gaussian.Basic.ext
    · rw [Gaussian.Norm.Basic.normSq_eq_canonical]
      change d.re * d.re + d.im * d.im = d.re * d.re - (-d.im) * d.im
      ring1
    · change (0 : Rational) = d.re * d.im + (-d.im) * d.re
      ring1
  rw [cayleyMatrixOfTriv_det_conj hH s triv, hConjEq, hNormMul]
  calc
    conj d * conj d = conj d * (1 * conj d) := by rw [one_mul]
    _ = conj d * ((d * d⁻¹) * conj d) := by rw [ExplicitField.mul_inv_cancel d hDetNe]
    _ = (conj d * d) * (conj d * d⁻¹) := by ring1

/-- Exact matrix identity `U_H + I = (2 H)(H + i I)^{-1}`. -/
theorem cayley_add_identity {n : Nat} {H : SquareMatrix Canonical n} (hH : IsHermitian H) :
    SquareMatrix.add (cayleyMatrix H hH) identity =
      mul (SquareMatrix.Arithmetic.scale (2 : Canonical) H)
        (shiftedImagInverse H 1 (leftKernelTrivial_shifted_imag_ne_zero hH (by decide))).inverse := by
  let inv := (shiftedImagInverse H 1 (leftKernelTrivial_shifted_imag_ne_zero hH (by decide))).inverse
  have hR : mul (shifted H ⟨0, -1⟩) inv = identity := by
    have h := (shiftedImagInverse H 1 (leftKernelTrivial_shifted_imag_ne_zero hH (by decide))).right_identity
    rw [shiftedImagInverse_scalar, scaleIdentity_one_eq_identity] at h
    exact h
  have hSum : SquareMatrix.Arithmetic.add (shifted H ⟨0, 1⟩) (shifted H ⟨0, -1⟩) =
      SquareMatrix.Arithmetic.scale (2 : Canonical) H := by
    apply SquareMatrix.matrix_ext
    intro r c
    unfold shifted
    rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.add_apply, SquareMatrix.add_apply,
      scaleIdentity_apply, scaleIdentity_apply, SquareMatrix.Arithmetic.scale_apply]
    by_cases h : r = c
    · rw [ite_eq_left h, ite_eq_left h]
      apply Gaussian.Basic.ext
      · change ((H r c).re + -0) + ((H r c).re + -0) = 2 * (H r c).re - 0 * (H r c).im; ring1
      · change ((H r c).im + -1) + ((H r c).im + -(-1)) = 2 * (H r c).im + 0 * (H r c).re; ring1
    · rw [ite_eq_right h, ite_eq_right h, add_zero]
      apply Gaussian.Basic.ext
      · change (H r c).re + (H r c).re = 2 * (H r c).re - 0 * (H r c).im; ring1
      · change (H r c).im + (H r c).im = 2 * (H r c).im + 0 * (H r c).re; ring1
  unfold cayleyMatrix cayleyMatrixOfTriv
  rw [matrixAdd_eq_arithAdd]
  calc
    SquareMatrix.Arithmetic.add (mul (shifted H ⟨0, 1⟩) inv) identity
        = SquareMatrix.Arithmetic.add (mul (shifted H ⟨0, 1⟩) inv) (mul (shifted H ⟨0, -1⟩) inv) := by rw [hR]
    _ = mul (SquareMatrix.Arithmetic.add (shifted H ⟨0, 1⟩) (shifted H ⟨0, -1⟩)) inv :=
          (SquareMatrix.Arithmetic.add_mul _ _ _).symm
    _ = mul (SquareMatrix.Arithmetic.scale (2 : Canonical) H) inv := by rw [hSum]

/-- Eigenvalue `-1` characterization: `det(U_H + I) = 0 ↔ det(H) = 0`.

Zero crossings of the Hermitian matrix `H` correspond identically to eigenvalues of the
unitary Cayley transform `U_H` crossing `-1` on the unit circle. -/
theorem cayley_eigenvalue_neg_one_iff {n : Nat} {H : SquareMatrix Canonical n} (hH : IsHermitian H) :
    scalarDeterminant n (SquareMatrix.add (cayleyMatrix H hH) identity) = 0 ↔ scalarDeterminant n H = 0 := by
  let raw := invert (shifted H ⟨0, -1⟩)
    (leftKernelTrivial_shifted_imag_ne_zero hH (by decide))
  have hDetInvEq : scalarDeterminant n (raw.inverse.normalize raw.scalar_nonzero).inverse =
      (scalarDeterminant n (shifted H ⟨0, -1⟩))⁻¹ :=
    scalarDeterminant_normalized_inverse raw.inverse raw.scalar_nonzero
  have hDetNe : scalarDeterminant n (shifted H ⟨0, -1⟩) ≠ 0 :=
    scalarDeterminant_ne_zero_of_scaledInverse raw.inverse raw.scalar_nonzero
  have hInvNe : (scalarDeterminant n (shifted H ⟨0, -1⟩))⁻¹ ≠ 0 := by
    intro h0
    have hMul := ExplicitField.mul_inv_cancel _ hDetNe
    rw [h0, mul_zero] at hMul
    exact (by decide : (1 : Canonical) ≠ 0) hMul.symm
  have hTwoPowNe : ∀ k : Nat, (2 : Canonical) ^ k ≠ 0 := by
    intro k
    induction k with
    | zero => exact (by decide : (1 : Canonical) ≠ 0)
    | succ m ih =>
        rw [pow_succ]
        exact Gaussian.Field.mul_ne_zero_direct ih (by decide : (2 : Canonical) ≠ 0)
  have hScaleDet : scalarDeterminant n (SquareMatrix.Arithmetic.scale (2 : Canonical) H) =
      (2 : Canonical) ^ n * scalarDeterminant n H := by
    have eqMul : SquareMatrix.Arithmetic.scale (2 : Canonical) H = mul (scaleIdentity (2 : Canonical)) H := by
      apply SquareMatrix.matrix_ext
      intro r c
      rw [SquareMatrix.Arithmetic.scale_apply, SquareMatrix.Multiplication.mul_apply]
      have eq1 : sumFin (fun k => scaleIdentity (2 : Canonical) r k * H k c) =
          sumFin (fun k => if k = r then (2 : Canonical) * H r c else 0) := by
        apply sumFin_congr
        intro k
        rw [scaleIdentity_apply]
        by_cases h : k = r
        · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
        · rw [ite_eq_right (Ne.symm h), ite_eq_right h, zero_mul]
      rw [eq1, Purelib.Algebra.FiniteSum.Fin.sumFin_ite_eq]
    rw [eqMul, scalarDeterminant_mul, scalarDeterminant_scaleIdentity]
  have hDet : scalarDeterminant n (SquareMatrix.add (cayleyMatrix H hH) identity) =
      (2 : Canonical) ^ n * scalarDeterminant n H * (scalarDeterminant n (shifted H ⟨0, -1⟩))⁻¹ := by
    rw [cayley_add_identity hH, scalarDeterminant_mul, hScaleDet]
    exact congrArg (((2 : Canonical) ^ n * scalarDeterminant n H) * ·) hDetInvEq
  rw [hDet]
  constructor
  · intro hZero
    by_cases hH0 : scalarDeterminant n H = 0
    · exact hH0
    · have h1 := Gaussian.Field.mul_ne_zero_direct (hTwoPowNe n) hH0
      have h2 := Gaussian.Field.mul_ne_zero_direct h1 hInvNe
      exact (h2 hZero).elim
  · intro hH0
    rw [hH0, mul_zero, zero_mul]

/-! ## Polynomial piece Cayley determinant and numerator/denominator polynomials -/

/-- Polynomial numerator `t ↦ det(P(t) - i I)` of the Cayley determinant along a Hermitian piece. -/
@[expose] def cayleyNumerPoly {n : Nat} (piece : RawPiece n) : DensePolynomial Canonical :=
  Determinant.determinant n (shiftPolyMatrix piece.entries ⟨0, -1⟩)

/-- Polynomial denominator `t ↦ det(P(t) + i I)` of the Cayley determinant along a Hermitian piece. -/
@[expose] def cayleyDenomPoly {n : Nat} (piece : RawPiece n) : DensePolynomial Canonical :=
  Determinant.determinant n (shiftPolyMatrix piece.entries ⟨0, 1⟩)

/-- Along any coefficientwise Hermitian piece, `normSq (cayleyDenomPoly.eval t) ≥ 1` for every real `t`. -/
theorem cayleyDenomPoly_normSq_ge_one {n : Nat} (piece : RawPiece n)
    (hHerm : CoefficientHermitian piece) (t : Rational) :
    (1 : Rational) ≤ normSq ((cayleyDenomPoly piece).eval ⟨t, 0⟩) := by
  unfold cayleyDenomPoly
  rw [Determinant.eval_determinant]
  change (1 : Rational) ≤
    normSq (scalarDeterminant n (Evaluation.evalMatrix ⟨t, 0⟩ (shiftPolyMatrix piece.entries ⟨0, 1⟩)))
  rw [eval_shiftPolyMatrix]
  have h := horizontal_det_lower (piece.eval_hermitian hHerm t) 1
  have h1 : ((1 : Rational) ^ 2) ^ n = 1 := by
    rw [show (1 : Rational) ^ 2 = 1 by decide, one_pow]
  rwa [h1] at h

/-- Along any coefficientwise Hermitian piece, `cayleyDenomPoly` never vanishes at any real `t`. -/
theorem cayleyDenomPoly_ne_zero {n : Nat} (piece : RawPiece n)
    (hHerm : CoefficientHermitian piece) (t : Rational) :
    (cayleyDenomPoly piece).eval ⟨t, 0⟩ ≠ 0 := by
  intro h0
  have hGe := cayleyDenomPoly_normSq_ge_one piece hHerm t
  rw [h0, Gaussian.Norm.Basic.normSq_zero] at hGe
  exact (by decide : ¬(1 : Rational) ≤ 0) hGe

/-- Pointwise unitary Cayley matrix `U_{P(t)}` along a Hermitian polynomial piece. -/
def cayleyPiece {n : Nat} (piece : RawPiece n) (hHerm : CoefficientHermitian piece) (t : Rational) :
    SquareMatrix Canonical n :=
  cayleyMatrix (piece.eval t) (piece.eval_hermitian hHerm t)

/-- Determinant of `cayleyPiece` equals `cayleyNumerPoly(t) * (cayleyDenomPoly(t))⁻¹`. -/
theorem cayleyPiece_det_eq_div {n : Nat} (piece : RawPiece n)
    (hHerm : CoefficientHermitian piece) (t : Rational) :
    scalarDeterminant n (cayleyPiece piece hHerm t) =
      (cayleyNumerPoly piece).eval ⟨t, 0⟩ * ((cayleyDenomPoly piece).eval ⟨t, 0⟩)⁻¹ := by
  unfold cayleyPiece cayleyNumerPoly cayleyDenomPoly
  rw [cayley_det_eq_div, Determinant.eval_determinant, Determinant.eval_determinant]
  change _ = scalarDeterminant n (Evaluation.evalMatrix ⟨t, 0⟩ (shiftPolyMatrix piece.entries ⟨0, -1⟩)) *
    (scalarDeterminant n (Evaluation.evalMatrix ⟨t, 0⟩ (shiftPolyMatrix piece.entries ⟨0, 1⟩)))⁻¹
  rw [eval_shiftPolyMatrix, eval_shiftPolyMatrix]
  have hNeg : (-(-1 : Rational)) = 1 := by decide
  rw [hNeg]
  rfl

/-! ## Closed 1D Cayley determinant winding loop and equivalence with `suspensionWinding` -/

/-- Synchronize any open clear chain with itself for pointwise squaring. -/
private def syncSelf : {a b : Canonical} → (ch : ClearChain a b) → SyncChains ch ch
  | _, _, .nil p => .nil p p
  | _, _, .cons _ _ rest => .cons rfl rfl rfl (syncSelf rest)

/-- Squared open clear chain `t ↦ γ(t)^2` with raw index `2 * ch.rawIndex - corr(a, a) + corr(b, b)`. -/
private def squareChain {a b : Canonical} (ch : ClearChain a b) : ClearChain (a * a) (b * b) :=
  (syncSelf ch).product

/-- Raw index of a squared open clear chain. -/
private theorem squareChain_rawIndex {a b : Canonical} (ch : ClearChain a b) :
    (squareChain ch).rawIndex =
      ch.rawIndex + ch.rawIndex -
        ClearEdge.productVertexCorrection a a + ClearEdge.productVertexCorrection b b :=
  (syncSelf ch).product_rawIndex

/-- Product vertex correction at any real Gaussian point `⟨r, 0⟩` equals the constant `signJump 1 0`. -/
private theorem productVertexCorrection_real (r : Rational) :
    ClearEdge.productVertexCorrection ⟨r, 0⟩ ⟨r, 0⟩ = (Data.Rat.Sign.Jump.signJump 1 0 : Int) := by
  unfold ClearEdge.productVertexCorrection
  change (Data.Rat.Sign.Jump.signJump 1 ((r * 0 + 0 * r) * (0 * 0)) : Int) = _
  have h0 : (r * 0 + 0 * r) * (0 * 0) = 0 := by ring1
  rw [h0]

/-- Half vertical cap edge `s ↦ det(H + i s I)` on `[-1, 0]` cleared by the action gap `g > 0`. -/
private def lowerHalfCapEdge {n : Nat} (H : SquareMatrix Canonical n) (hHerm : IsHermitian H)
    (g : Rational) (gPos : 0 < g)
    (gap : ∀ v : Data.Vector Canonical n, g * Norm.vector v ≤ Norm.vector (matrixVector H v))
    (fwd : Bool) : ClearEdge :=
  detClearEdge (verticalPolyMatrix H) (-1) 0 (by decide) fwd (g ^ n) (pow_pos_direct gPos n)
    (fun s _ => by
      rw [eval_verticalPolyMatrix]
      exact verticalCap_det_lower hHerm gPos gap s)

/-- Evaluation of `lowerHalfCapEdge` at `s` equals `det (shifted H ⟨0, -s⟩)`. -/
private theorem lowerHalfCapEdge_evalAt {n : Nat} (H : SquareMatrix Canonical n) (hHerm : IsHermitian H)
    (g : Rational) (gPos : 0 < g)
    (gap : ∀ v : Data.Vector Canonical n, g * Norm.vector v ≤ Norm.vector (matrixVector H v))
    (fwd : Bool) (s : Rational) :
    (lowerHalfCapEdge H hHerm g gPos gap fwd).evalAt s = scalarDeterminant n (shifted H ⟨0, -s⟩) := by
  unfold lowerHalfCapEdge
  rw [detClearEdge_evalAt, eval_verticalPolyMatrix]

/-- Start value of a squared edge equals the square of its original start value. -/
private theorem mul_self_startVal (e : ClearEdge) :
    (e.mul e rfl rfl rfl).startVal = e.startVal * e.startVal := by
  unfold ClearEdge.mul ClearEdge.startVal ClearEdge.evalAt ClearEdge.startParam
  dsimp only
  apply Gaussian.Basic.ext
  · exact eval_productReal _ _ _ _ _
  · exact eval_productImag _ _ _ _ _

/-- Stop value of a squared edge equals the square of its original stop value. -/
private theorem mul_self_stopVal (e : ClearEdge) :
    (e.mul e rfl rfl rfl).stopVal = e.stopVal * e.stopVal := by
  unfold ClearEdge.mul ClearEdge.stopVal ClearEdge.evalAt ClearEdge.stopParam
  dsimp only
  apply Gaussian.Basic.ext
  · exact eval_productReal _ _ _ _ _
  · exact eval_productImag _ _ _ _ _

/-- Start value of `lowerHalfCapEdge` in forward orientation (`s = -1`). -/
private theorem lowerHalfCapEdge_startVal_true {n : Nat} (H : SquareMatrix Canonical n) (hHerm : IsHermitian H)
    (g : Rational) (gPos : 0 < g)
    (gap : ∀ v : Data.Vector Canonical n, g * Norm.vector v ≤ Norm.vector (matrixVector H v)) :
    (lowerHalfCapEdge H hHerm g gPos gap true).startVal = scalarDeterminant n (shifted H ⟨0, -(-1)⟩) := by
  unfold ClearEdge.startVal ClearEdge.startParam
  have hF : (lowerHalfCapEdge H hHerm g gPos gap true).forward = true := detClearEdge_forward _ _ _ _ _ _ _ _
  have hL : (lowerHalfCapEdge H hHerm g gPos gap true).lower = -1 := detClearEdge_lower _ _ _ _ _ _ _ _
  rw [hF, ite_eq_left rfl, hL]
  exact lowerHalfCapEdge_evalAt H hHerm g gPos gap true (-1)

/-- Stop value of `lowerHalfCapEdge` in forward orientation (`s = 0`). -/
private theorem lowerHalfCapEdge_stopVal_true {n : Nat} (H : SquareMatrix Canonical n) (hHerm : IsHermitian H)
    (g : Rational) (gPos : 0 < g)
    (gap : ∀ v : Data.Vector Canonical n, g * Norm.vector v ≤ Norm.vector (matrixVector H v)) :
    (lowerHalfCapEdge H hHerm g gPos gap true).stopVal = scalarDeterminant n (shifted H ⟨0, -0⟩) := by
  unfold ClearEdge.stopVal ClearEdge.stopParam
  have hF : (lowerHalfCapEdge H hHerm g gPos gap true).forward = true := detClearEdge_forward _ _ _ _ _ _ _ _
  have hU : (lowerHalfCapEdge H hHerm g gPos gap true).upper = 0 := detClearEdge_upper _ _ _ _ _ _ _ _
  rw [hF, ite_eq_left rfl, hU]
  exact lowerHalfCapEdge_evalAt H hHerm g gPos gap true 0

/-- Start value of `lowerHalfCapEdge` in backward orientation (`s = 0`). -/
private theorem lowerHalfCapEdge_startVal_false {n : Nat} (H : SquareMatrix Canonical n) (hHerm : IsHermitian H)
    (g : Rational) (gPos : 0 < g)
    (gap : ∀ v : Data.Vector Canonical n, g * Norm.vector v ≤ Norm.vector (matrixVector H v)) :
    (lowerHalfCapEdge H hHerm g gPos gap false).startVal = scalarDeterminant n (shifted H ⟨0, -0⟩) := by
  unfold ClearEdge.startVal ClearEdge.startParam
  have hF : (lowerHalfCapEdge H hHerm g gPos gap false).forward = false := detClearEdge_forward _ _ _ _ _ _ _ _
  have hU : (lowerHalfCapEdge H hHerm g gPos gap false).upper = 0 := detClearEdge_upper _ _ _ _ _ _ _ _
  rw [hF, ite_eq_right (by decide : ¬false = true), hU]
  exact lowerHalfCapEdge_evalAt H hHerm g gPos gap false 0

/-- Stop value of `lowerHalfCapEdge` in backward orientation (`s = -1`). -/
private theorem lowerHalfCapEdge_stopVal_false {n : Nat} (H : SquareMatrix Canonical n) (hHerm : IsHermitian H)
    (g : Rational) (gPos : 0 < g)
    (gap : ∀ v : Data.Vector Canonical n, g * Norm.vector v ≤ Norm.vector (matrixVector H v)) :
    (lowerHalfCapEdge H hHerm g gPos gap false).stopVal = scalarDeterminant n (shifted H ⟨0, -(-1)⟩) := by
  unfold ClearEdge.stopVal ClearEdge.stopParam
  have hF : (lowerHalfCapEdge H hHerm g gPos gap false).forward = false := detClearEdge_forward _ _ _ _ _ _ _ _
  have hL : (lowerHalfCapEdge H hHerm g gPos gap false).lower = -1 := detClearEdge_lower _ _ _ _ _ _ _ _
  rw [hF, ite_eq_right (by decide : ¬false = true), hL]
  exact lowerHalfCapEdge_evalAt H hHerm g gPos gap false (-1)

/-- Determinant of a Hermitian matrix is real (`im = 0`). -/
private theorem scalarDeterminant_hermitian_im_zero {n : Nat} {H : SquareMatrix Canonical n}
    (hH : IsHermitian H) : (scalarDeterminant n H).im = 0 := by
  have hAdj : adjoint H = H := (isHermitian_iff_adjoint H).mp hH
  have hConj : conj (scalarDeterminant n H) = scalarDeterminant n H := by
    rw [← scalarDeterminant_adjoint, hAdj]
  have hIm := congrArg Canonical.im hConj
  change -(scalarDeterminant n H).im = (scalarDeterminant n H).im at hIm
  apply Rat.Fraction.Field.mul_right_cancel_of_ne (show (2 : Rational) ≠ 0 by decide)
  calc
    (scalarDeterminant n H).im * 2 = (scalarDeterminant n H).im + (scalarDeterminant n H).im := by ring1
    _ = -(scalarDeterminant n H).im + (scalarDeterminant n H).im := congrArg (· + _) hIm.symm
    _ = 0 * 2 := by ring1

/-- Squaring a real determinant gives a purely real Gaussian with `re = r^2` and `im = 0`. -/
private theorem real_det_sq_eq {z : Canonical} (hIm : z.im = 0) :
    z * z = ⟨z.re * z.re, 0⟩ := by
  apply Gaussian.Basic.ext
  · change z.re * z.re - z.im * z.im = z.re * z.re
    rw [hIm]; ring1
  · change z.re * z.im + z.im * z.re = 0
    rw [hIm]; ring1

/-- Positive-real bridge edge connecting `⟨rB, 0⟩` to `⟨rA, 0⟩` along `[0, 1]` with `rA, rB > 0`.

On this bridge the scaled Cayley unitary stays fixed at the identity `I` (`det = +1`), so the
real ray moves linearly along the positive real axis and contributes zero winding. -/
private def positiveRealBridgeEdge (rB rA : Rational) (rBPos : 0 < rB) (rAPos : 0 < rA) : ClearEdge :=
  let bound : Rational := if rB ≤ rA then rB ^ 2 else rA ^ 2
  have boundPos : 0 < bound := by
    dsimp only [bound]
    by_cases h : rB ≤ rA
    · rw [ite_eq_left h]; exact exact_rational_sq_pos rBPos.ne.symm
    · rw [ite_eq_right h]; exact exact_rational_sq_pos rAPos.ne.symm
  { realPart := ⟨[rA - rB, rB]⟩
    imagPart := ⟨[0]⟩
    lower := 0
    upper := 1
    proper := by decide
    forward := true
    clearance :=
      { bound := bound
        positive := boundPos
        lower := fun u hu => by
          have hReal : (⟨[rA - rB, rB]⟩ : CoordinatePolynomial).eval u = (1 - u) * rB + u * rA := by
            change ((0 : Rational) * u + (rA - rB)) * u + rB = (1 - u) * rB + u * rA
            ring1
          have hImag : (⟨[0]⟩ : CoordinatePolynomial).eval u = 0 := by
            change (0 : Rational) * u + 0 = 0; ring1
          rw [hReal, hImag, show (0 : Rational) ^ 2 = 0 by decide, add_zero]
          have oneSubNonneg : 0 ≤ 1 - u := sub_nonneg_direct hu.2
          by_cases h : rB ≤ rA
          · have hB : bound = rB ^ 2 := by dsimp only [bound]; rw [ite_eq_left h]
            rw [hB]
            have geRB : rB ≤ (1 - u) * rB + u * rA := by
              have h1 := mul_le_mul_of_nonneg_left_direct h hu.1
              have h2 := add_le_add_direct (Basic.le_refl ((1 - u) * rB)) h1
              exact (show rB = (1 - u) * rB + u * rB by ring1).trans_le h2
            rw [pow_two, pow_two]
            exact mul_le_mul_direct geRB geRB rBPos.le (rBPos.le.trans geRB)
          · have hB : bound = rA ^ 2 := by dsimp only [bound]; rw [ite_eq_right h]
            rw [hB]
            have hALeB : rA ≤ rB := by
              cases Basic.le_total rB rA with
              | inl hle => exact (h hle).elim
              | inr hle => exact hle
            have geRA : rA ≤ (1 - u) * rB + u * rA := by
              have h1 := mul_le_mul_of_nonneg_left_direct hALeB oneSubNonneg
              have h2 := add_le_add_direct h1 (Basic.le_refl (u * rA))
              exact (show rA = (1 - u) * rA + u * rA by ring1).trans_le h2
            rw [pow_two, pow_two]
            exact mul_le_mul_direct geRA geRA rAPos.le (rAPos.le.trans geRA) } }

/-- Start value of `positiveRealBridgeEdge rB rA` is `⟨rB, 0⟩`. -/
private theorem positiveRealBridgeEdge_startVal (rB rA : Rational) (rBPos : 0 < rB) (rAPos : 0 < rA) :
    (positiveRealBridgeEdge rB rA rBPos rAPos).startVal = ⟨rB, 0⟩ := by
  unfold positiveRealBridgeEdge ClearEdge.startVal ClearEdge.evalAt ClearEdge.startParam
  dsimp only
  rw [show (if (true : Bool) = true then (0 : Rational) else 1) = 0 from rfl]
  apply Gaussian.Basic.ext
  · change ((0 : Rational) * 0 + (rA - rB)) * 0 + rB = rB; ring1
  · change (0 : Rational) * 0 + 0 = 0; ring1

/-- Stop value of `positiveRealBridgeEdge rB rA` is `⟨rA, 0⟩`. -/
private theorem positiveRealBridgeEdge_stopVal (rB rA : Rational) (rBPos : 0 < rB) (rAPos : 0 < rA) :
    (positiveRealBridgeEdge rB rA rBPos rAPos).stopVal = ⟨rA, 0⟩ := by
  unfold positiveRealBridgeEdge ClearEdge.stopVal ClearEdge.evalAt ClearEdge.stopParam
  dsimp only
  rw [show (if (true : Bool) = true then (1 : Rational) else 0) = 1 from rfl]
  apply Gaussian.Basic.ext
  · change ((0 : Rational) * 1 + (rA - rB)) * 1 + rB = rA; ring1
  · change (0 : Rational) * 1 + 0 = 0; ring1

/-- The positive-real bridge edge has raw Cauchy index `0`. -/
private theorem positiveRealBridgeEdge_rawIndex (rB rA : Rational) (rBPos : 0 < rB) (rAPos : 0 < rA) :
    (positiveRealBridgeEdge rB rA rBPos rAPos).rawIndex = 0 := by
  let constEdge : ClearEdge :=
    { realPart := DensePolynomial.constant 1
      imagPart := DensePolynomial.constant 0
      lower := 0
      upper := 1
      proper := by decide
      forward := true
      clearance :=
        { bound := 1
          positive := by decide
          lower := fun _ _ => by
            rw [DensePolynomial.eval_constant, DensePolynomial.eval_constant]
            exact (by decide : (1 : Rational) ≤ 1 ^ 2 + 0 ^ 2) } }
  have hDot : ∀ u : Rational, (0 : Rational) ≤ u ∧ u ≤ 1 →
      0 < constEdge.realPart.eval u * (positiveRealBridgeEdge rB rA rBPos rAPos).realPart.eval u +
        constEdge.imagPart.eval u * (positiveRealBridgeEdge rB rA rBPos rAPos).imagPart.eval u := by
    intro u hu
    change 0 < (DensePolynomial.constant (1 : Rational)).eval u *
        (⟨[rA - rB, rB]⟩ : CoordinatePolynomial).eval u +
        (DensePolynomial.constant (0 : Rational)).eval u * (⟨[0]⟩ : CoordinatePolynomial).eval u
    rw [DensePolynomial.eval_constant, DensePolynomial.eval_constant, one_mul, zero_mul, add_zero]
    have hReal : (⟨[rA - rB, rB]⟩ : CoordinatePolynomial).eval u = (1 - u) * rB + u * rA := by
      change ((0 : Rational) * u + (rA - rB)) * u + rB = (1 - u) * rB + u * rA
      ring1
    rw [hReal]
    have oneSubNonneg : 0 ≤ 1 - u := sub_nonneg_direct hu.2
    by_cases hULe0 : u ≤ 0
    · have hU0 : u = 0 := Basic.le_antisymm u 0 hULe0 hu.1
      rw [hU0]
      have eq1 : (1 - (0 : Rational)) * rB + 0 * rA = rB := by ring1
      rw [eq1]
      exact rBPos
    · have hUPos : 0 < u := lt_of_not_ge hULe0
      have t1 : 0 ≤ (1 - u) * rB := mul_nonneg_direct oneSubNonneg rBPos.le
      have t2 : 0 < u * rA := mul_pos_direct hUPos rAPos
      exact add_pos_of_nonneg_of_pos_direct t1 t2
  have hComp := constEdge.positiveDot_rawIndex (positiveRealBridgeEdge rB rA rBPos rAPos) rfl rfl rfl hDot
  have hConstRaw : constEdge.rawIndex = 0 := by
    unfold ClearEdge.rawIndex ClearEdge.startParam ClearEdge.stopParam
    dsimp only [constEdge]
    rw [show (if (true : Bool) = true then (0 : Rational) else 1) = 0 from rfl,
      show (if (true : Bool) = true then (1 : Rational) else 0) = 1 from rfl]
    exact cauchyIndex2_constants 1 0 0 1
  have hCorrConst (r : Rational) :
      Gaussian.Sign.CauchyComparison.vertexHomotopyCorrection2 ⟨1, 0⟩ ⟨r, 0⟩ =
        (Data.Rat.Sign.Jump.signJump 1 0 : Int) + (Data.Rat.Sign.Jump.signJump 1 0 : Int) := by
    unfold Gaussian.Sign.CauchyComparison.vertexHomotopyCorrection2
    dsimp only
    have hIm0 : (1 : Rational) * 0 - 0 * r = 0 := by ring1
    have hProd1 : ((1 : Rational) * r + 0 * 0) * ((1 : Rational) * 0 - 0 * r) = 0 := by
      rw [hIm0, mul_zero]
    have hProd2 : ((1 : Rational) * 0 - 0 * r) * (-(0 : Rational) * 0) = 0 := by
      rw [hIm0, zero_mul]
    rw [hProd1, hProd2]
  have hConstStart : constEdge.startVal = ⟨1, 0⟩ := by
    unfold ClearEdge.startVal ClearEdge.evalAt ClearEdge.startParam
    dsimp only [constEdge]
    rw [show (if (true : Bool) = true then (0 : Rational) else 1) = 0 from rfl,
      DensePolynomial.eval_constant, DensePolynomial.eval_constant]
  have hConstStop : constEdge.stopVal = ⟨1, 0⟩ := by
    unfold ClearEdge.stopVal ClearEdge.evalAt ClearEdge.stopParam
    dsimp only [constEdge]
    rw [show (if (true : Bool) = true then (1 : Rational) else 0) = 1 from rfl,
      DensePolynomial.eval_constant, DensePolynomial.eval_constant]
  rw [hComp, hConstRaw, hConstStart, hConstStop,
    positiveRealBridgeEdge_startVal, positiveRealBridgeEdge_stopVal,
    hCorrConst rB, hCorrConst rA]
  ring1

/-- Closed 1D Cayley determinant loop for any endpoint-gapped Hermitian piece chain.

Along the Hermitian path `t ∈ [a, b]`, the loop tracks the positive-real-scaled ray
`det(H(t) - i I)^2 = normSq(det(H(t) + i I)) * det U_{H(t)}`. At the endpoints `b` and `a`,
the scaled Cayley homotopies `s ↦ U_{H(b), s}` (`s : 1 → 0`) and `s ↦ U_{H(a), s}` (`s : 0 → 1`)
close the unit-circle path through the identity matrix `I` (`det I = +1`). -/
def cayleyLoop {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    (chain : Chain (piece :: tail))
    (gA gB : Rational) (gAPos : 0 < gA) (gBPos : 0 < gB)
    (gapA : ∀ v, gA * Norm.vector v ≤ Norm.vector (matrixVector (piece.eval piece.start) v))
    (gapB : ∀ v, gB * Norm.vector v ≤ Norm.vector (matrixVector (chain.lastPiece.eval chain.lastPiece.stop) v)) :
    ClosedLoop :=
  let A := piece.eval piece.start
  let B := chain.lastPiece.eval chain.lastPiece.stop
  let hA := piece.eval_hermitian chain.headHermitian piece.start
  let hB := chain.lastPiece.eval_hermitian chain.lastHermitian chain.lastPiece.stop
  let negOneNe : (-1 : Rational) ≠ 0 := by decide
  let bot := bottomChain (-1) negOneNe chain
  let pathSq := squareChain bot
  let rHalf := lowerHalfCapEdge B hB gB gBPos gapB true
  let lHalf := lowerHalfCapEdge A hA gA gAPos gapA false
  let rightSq := rHalf.mul rHalf rfl rfl rfl
  let leftSq := lHalf.mul lHalf rfl rfl rfl
  let detA0 := scalarDeterminant n (shifted A ⟨0, -0⟩)
  let detB0 := scalarDeterminant n (shifted B ⟨0, -0⟩)
  have hShiftZero (M : SquareMatrix Canonical n) : shifted M ⟨0, -0⟩ = M := by
    apply SquareMatrix.matrix_ext
    intro r c
    unfold shifted
    rw [SquareMatrix.add_apply, scaleIdentity_apply]
    by_cases h : r = c
    · rw [ite_eq_left h]
      apply Gaussian.Basic.ext
      · change (M r c).re + (-0) = (M r c).re; ring1
      · change (M r c).im + (-(-0)) = (M r c).im; ring1
    · rw [ite_eq_right h, add_zero]
  have detAIm : detA0.im = 0 := by
    dsimp only [detA0]; rw [hShiftZero]; exact scalarDeterminant_hermitian_im_zero hA
  have detBIm : detB0.im = 0 := by
    dsimp only [detB0]; rw [hShiftZero]; exact scalarDeterminant_hermitian_im_zero hB
  have rAPos : 0 < detA0.re * detA0.re := by
    have hLow := verticalCap_det_lower hA gAPos gapA 0
    have hNorm : normSq detA0 = detA0.re * detA0.re := by
      rw [Gaussian.Norm.Basic.normSq_eq_canonical]
      change detA0.re * detA0.re + detA0.im * detA0.im = detA0.re * detA0.re
      rw [detAIm]; ring1
    rw [← hNorm]
    exact (pow_pos_direct gAPos n).trans_le hLow
  have rBPos : 0 < detB0.re * detB0.re := by
    have hLow := verticalCap_det_lower hB gBPos gapB 0
    have hNorm : normSq detB0 = detB0.re * detB0.re := by
      rw [Gaussian.Norm.Basic.normSq_eq_canonical]
      change detB0.re * detB0.re + detB0.im * detB0.im = detB0.re * detB0.re
      rw [detBIm]; ring1
    rw [← hNorm]
    exact (pow_pos_direct gBPos n).trans_le hLow
  let bridge := positiveRealBridgeEdge (detB0.re * detB0.re) (detA0.re * detA0.re) rBPos rAPos
  have hRightStart : rightSq.startVal =
      scalarDeterminant n (shifted B ⟨0, -(-1)⟩) * scalarDeterminant n (shifted B ⟨0, -(-1)⟩) := by
    rw [mul_self_startVal, lowerHalfCapEdge_startVal_true]
  have hBridgeStart : bridge.startVal = rightSq.stopVal := by
    rw [positiveRealBridgeEdge_startVal, mul_self_stopVal, lowerHalfCapEdge_stopVal_true]
    exact (real_det_sq_eq detBIm).symm
  have hLeftStart : leftSq.startVal = bridge.stopVal := by
    rw [positiveRealBridgeEdge_stopVal, mul_self_startVal, lowerHalfCapEdge_startVal_false]
    exact real_det_sq_eq detAIm
  have hLeftStop : leftSq.stopVal =
      scalarDeterminant n (shifted A ⟨0, -(-1)⟩) * scalarDeterminant n (shifted A ⟨0, -(-1)⟩) := by
    rw [mul_self_stopVal, lowerHalfCapEdge_stopVal_false]
  let leftChain : ClearChain bridge.stopVal
      (scalarDeterminant n (shifted A ⟨0, -(-1)⟩) * scalarDeterminant n (shifted A ⟨0, -(-1)⟩)) :=
    .cons leftSq hLeftStart (ClearChain.transportStop hLeftStop (.nil leftSq.stopVal))
  let closingChain : ClearChain
      (scalarDeterminant n (shifted B ⟨0, -(-1)⟩) * scalarDeterminant n (shifted B ⟨0, -(-1)⟩))
      (scalarDeterminant n (shifted A ⟨0, -(-1)⟩) * scalarDeterminant n (shifted A ⟨0, -(-1)⟩)) :=
    .cons rightSq hRightStart (.cons bridge hBridgeStart leftChain)
  ⟨scalarDeterminant n (shifted A ⟨0, -(-1)⟩) * scalarDeterminant n (shifted A ⟨0, -(-1)⟩),
    pathSq.append closingChain⟩

/-- Closed 1D Cayley loop built directly from retained `EndpointClear` certificates. -/
def cayleyLoopOfClear {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    (chain : Chain (piece :: tail))
    {startDiag : Diagonalization (piece.eval piece.start)}
    {endDiag : Diagonalization (chain.lastPiece.eval chain.lastPiece.stop)}
    (startClear : EndpointClear startDiag) (endClear : EndpointClear endDiag) : ClosedLoop :=
  cayleyLoop chain
    startClear.inverse.actionGap endClear.inverse.actionGap
    startClear.inverse.actionGap_pos endClear.inverse.actionGap_pos
    startClear.inverse.actionGap_lower endClear.inverse.actionGap_lower

/-- Exact integer 1D Cayley winding number of an endpoint-gapped Hermitian piece chain. -/
def cayleyWinding {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    (chain : Chain (piece :: tail))
    (gA gB : Rational) (gAPos : 0 < gA) (gBPos : 0 < gB)
    (gapA : ∀ v, gA * Norm.vector v ≤ Norm.vector (matrixVector (piece.eval piece.start) v))
    (gapB : ∀ v, gB * Norm.vector v ≤ Norm.vector (matrixVector (chain.lastPiece.eval chain.lastPiece.stop) v)) :
    Int :=
  (cayleyLoop chain gA gB gAPos gBPos gapA gapB).winding

/-- Exact integer 1D Cayley winding number built from retained `EndpointClear` certificates. -/
def cayleyWindingOfClear {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    (chain : Chain (piece :: tail))
    {startDiag : Diagonalization (piece.eval piece.start)}
    {endDiag : Diagonalization (chain.lastPiece.eval chain.lastPiece.stop)}
    (startClear : EndpointClear startDiag) (endClear : EndpointClear endDiag) : Int :=
  (cayleyLoopOfClear chain startClear endClear).winding

/-- Exact integer 1D Cayley winding number built directly from a certified `PathInventory`. -/
def cayleyWindingOfInventory {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {chain : Chain (piece :: tail)} (inv : PathInventory chain) : Int :=
  cayleyWindingOfClear chain inv.startClear inv.endClear

/-! ## Conjugation symmetry and exact equality with `suspensionWinding` and `signedFlow` -/

/-- Conjugation symmetry along a horizontal piece edge: `bot(+1).rawIndex = -bot(-1).rawIndex`. -/
private theorem pieceHorizontalEdge_conj_rawIndex {n : Nat} (piece : RawPiece n)
    (hOrd : piece.start < piece.stop) (hHerm : CoefficientHermitian piece) :
    (pieceHorizontalEdge piece hOrd hHerm 1 (by decide) true).rawIndex =
      -(pieceHorizontalEdge piece hOrd hHerm (-1) (by decide) true).rawIndex := by
  let ePos := pieceHorizontalEdge piece hOrd hHerm 1 (by decide) true
  let eNeg := pieceHorizontalEdge piece hOrd hHerm (-1) (by decide) true
  have hEvalEq : ∀ t : Rational,
      ePos.realPart.eval t = eNeg.realPart.eval t ∧
        ePos.imagPart.eval t = (-eNeg.imagPart).eval t := by
    intro t
    have hP := pieceHorizontalEdge_evalAt piece hOrd hHerm 1 (by decide) true t
    have hN := pieceHorizontalEdge_evalAt piece hOrd hHerm (-1) (by decide) true t
    have hConj : scalarDeterminant n (shifted (piece.eval t) ⟨0, -1⟩) =
        conj (scalarDeterminant n (shifted (piece.eval t) ⟨0, -(-1)⟩)) := by
      have hNeg1 : (-(-1 : Rational)) = 1 := by decide
      rw [hNeg1]
      have hAdj := congrArg adjoint (adjoint_shifted_imag (piece.eval_hermitian hHerm t) 1)
      rw [adjoint_adjoint] at hAdj
      rw [hAdj, scalarDeterminant_adjoint]
    have hPosC : ePos.evalAt t = conj (eNeg.evalAt t) := hP.trans (hConj.trans (congrArg conj hN.symm))
    constructor
    · exact congrArg Canonical.re hPosC
    · rw [DensePolynomial.eval_neg]
      exact congrArg Canonical.im hPosC
  have hNonzero (t : Rational) (ht : piece.start ≤ t ∧ t ≤ piece.stop) :
      eNeg.realPart.eval t ≠ 0 ∨ eNeg.imagPart.eval t ≠ 0 := by
    have hInside : eNeg.lower ≤ t ∧ t ≤ eNeg.upper := by
      rw [pieceHorizontalEdge_lower, pieceHorizontalEdge_upper]; exact ht
    have hB := eNeg.clearance.lower t hInside
    have hPos := eNeg.clearance.positive
    by_cases hr : eNeg.realPart.eval t = 0
    · right
      intro hi
      have h0 : eNeg.realPart.eval t ^ 2 + eNeg.imagPart.eval t ^ 2 = 0 := by
        rw [hr, hi]; ring1
      change eNeg.clearance.bound ≤ eNeg.realPart.eval t ^ 2 + eNeg.imagPart.eval t ^ 2 at hB
      rw [h0] at hB
      exact (not_lt_of_ge hB) hPos
    · left; exact hr
  have h1 : cauchyIndex2 ePos.realPart ePos.imagPart piece.start piece.stop =
      cauchyIndex2 eNeg.realPart (-eNeg.imagPart) piece.start piece.stop :=
    cauchyIndex2_eq_of_eval_eq ePos.realPart ePos.imagPart eNeg.realPart (-eNeg.imagPart)
      piece.start piece.stop (fun t => (hEvalEq t).1) (fun t => (hEvalEq t).2)
  have h2 := cauchyIndex2_neg_denominator
    (hNonzero piece.start ⟨Basic.le_refl _, hOrd.le⟩)
    (hNonzero piece.stop ⟨hOrd.le, Basic.le_refl _⟩)
  have hRawPos : ePos.rawIndex = cauchyIndex2 ePos.realPart ePos.imagPart piece.start piece.stop := by
    unfold ClearEdge.rawIndex ClearEdge.startParam ClearEdge.stopParam
    rw [pieceHorizontalEdge_forward, ite_eq_left rfl, ite_eq_left rfl,
      pieceHorizontalEdge_lower, pieceHorizontalEdge_upper]
  have hRawNeg : eNeg.rawIndex = cauchyIndex2 eNeg.realPart eNeg.imagPart piece.start piece.stop := by
    unfold ClearEdge.rawIndex ClearEdge.startParam ClearEdge.stopParam
    rw [pieceHorizontalEdge_forward, ite_eq_left rfl, ite_eq_left rfl,
      pieceHorizontalEdge_lower, pieceHorizontalEdge_upper]
  change ePos.rawIndex = -eNeg.rawIndex
  rw [hRawPos, hRawNeg]
  exact h1.trans h2

/-- Conjugation symmetry along the full horizontal chain: `bottomChain (+1) = -bottomChain (-1)`. -/
private theorem bottomChain_conj_rawIndex {n : Nat} :
    {piece : RawPiece n} → {tail : List (RawPiece n)} → (chain : Chain (piece :: tail)) →
    (bottomChain 1 (by decide) chain).rawIndex = -(bottomChain (-1) (by decide) chain).rawIndex
  | piece, [], .single hOrd hHerm => by
      rw [bottomChain_single_rawIndex, bottomChain_single_rawIndex]
      exact pieceHorizontalEdge_conj_rawIndex piece hOrd hHerm
  | piece, next :: rest, .cons hOrd hHerm hBounds hEntries tailChain => by
      rw [bottomChain_cons_rawIndex, bottomChain_cons_rawIndex,
        pieceHorizontalEdge_conj_rawIndex piece hOrd hHerm, bottomChain_conj_rawIndex tailChain]
      ring1

/-- Conjugation symmetry on a vertical cap: `verticalCapEdge [-1, 1]` has twice the raw index of `[-1, 0]`. -/
private theorem verticalCapEdge_eq_two_mul_lowerHalf {n : Nat} (H : SquareMatrix Canonical n)
    (hHerm : IsHermitian H) (g : Rational) (gPos : 0 < g)
    (gap : ∀ v : Data.Vector Canonical n, g * Norm.vector v ≤ Norm.vector (matrixVector H v))
    (fwd : Bool) :
    (verticalCapEdge H hHerm g gPos gap 1 (by decide) fwd).rawIndex =
      2 * (lowerHalfCapEdge H hHerm g gPos gap fwd).rawIndex := by
  let P := realPart (Determinant.determinant n (verticalPolyMatrix H))
  let Q := imagPart (Determinant.determinant n (verticalPolyMatrix H))
  have hV (r : Rational) : (⟨P.eval r, Q.eval r⟩ : Canonical) =
      scalarDeterminant n (shifted H ⟨0, -r⟩) := by
    dsimp only [P, Q]
    rw [eval_realPart, eval_imagPart, Determinant.eval_determinant]
    change scalarDeterminant n (Evaluation.evalMatrix ⟨r, 0⟩ (verticalPolyMatrix H)) = _
    rw [eval_verticalPolyMatrix]
  have hEvalSym (s : Rational) :
      (subst P 0 (-1)).eval s = P.eval s ∧ (subst Q 0 (-1)).eval s = (-Q).eval s := by
    have hNeg : (0 : Rational) + (-1) * s = -s := by ring1
    have hConj : scalarDeterminant n (shifted H ⟨0, -(-s)⟩) =
        conj (scalarDeterminant n (shifted H ⟨0, -s⟩)) := by
      have hNegS : -(-s) = s := by ring1
      rw [hNegS, ← adjoint_shifted_imag hHerm s, scalarDeterminant_adjoint]
    have hC : (⟨P.eval (-s), Q.eval (-s)⟩ : Canonical) = conj ⟨P.eval s, Q.eval s⟩ :=
      (hV (-s)).trans (hConj.trans (congrArg conj (hV s).symm))
    constructor
    · rw [subst_eval, hNeg]
      exact congrArg Canonical.re hC
    · rw [subst_eval, hNeg, DensePolynomial.eval_neg]
      exact congrArg Canonical.im hC
  have hNonzero (s : Rational) : P.eval s ≠ 0 ∨ Q.eval s ≠ 0 := by
    have hLow := verticalCap_det_lower hHerm gPos gap s
    have hNormPos : 0 < P.eval s ^ 2 + Q.eval s ^ 2 := by
      have hEq : P.eval s ^ 2 + Q.eval s ^ 2 = normSq (scalarDeterminant n (shifted H ⟨0, -s⟩)) := by
        rw [← hV s, Gaussian.Norm.Basic.normSq_eq_canonical]; change _ = _ * _ + _ * _; ring1
      rw [hEq]
      exact (pow_pos_direct gPos n).trans_le hLow
    by_cases hp : P.eval s = 0
    · right
      intro hq
      rw [hp, hq] at hNormPos
      exact (by decide : ¬(0 : Rational) < 0 ^ 2 + 0 ^ 2) hNormPos
    · left; exact hp
  have hUpperEqLower : cauchyIndex2 P Q 0 1 = cauchyIndex2 P Q (-1) 0 := by
    have hAff := cauchyIndex2_affine P Q 0 (-1) 0 1 (by decide)
    have h0 : (0 : Rational) + (-1) * 0 = 0 := by ring1
    have h1 : (0 : Rational) + (-1) * 1 = -1 := by ring1
    rw [h0, h1] at hAff
    have hEq := cauchyIndex2_eq_of_eval_eq (subst P 0 (-1)) (subst Q 0 (-1)) P (-Q) 0 1
      (fun s => (hEvalSym s).1) (fun s => (hEvalSym s).2)
    have hNeg := cauchyIndex2_neg_denominator (hNonzero 0) (hNonzero 1)
    have hRev := cauchyIndex2_reverse P Q (-1) 0
    have hChain : cauchyIndex2 P Q 0 (-1) = -cauchyIndex2 P Q 0 1 := hAff.symm.trans (hEq.trans hNeg)
    rw [hRev] at hChain
    have hNegEq := congrArg Neg.neg hChain
    rw [neg_neg, neg_neg] at hNegEq
    exact hNegEq.symm
  have hSplit : cauchyIndex2 P Q (-1) 1 = 2 * cauchyIndex2 P Q (-1) 0 := by
    rw [cauchyIndex2_add P Q (-1) 0 1, hUpperEqLower]
    ring1
  let eFull := verticalCapEdge H hHerm g gPos gap 1 (by decide) fwd
  let eHalf := lowerHalfCapEdge H hHerm g gPos gap fwd
  have hFullEval (s : Rational) : eFull.realPart.eval s = P.eval s ∧ eFull.imagPart.eval s = Q.eval s := by
    have h := (verticalCapEdge_evalAt H hHerm g gPos gap 1 (by decide) fwd s).trans (hV s).symm
    exact ⟨congrArg Canonical.re h, congrArg Canonical.im h⟩
  have hHalfEval (s : Rational) : eHalf.realPart.eval s = P.eval s ∧ eHalf.imagPart.eval s = Q.eval s := by
    have h := (lowerHalfCapEdge_evalAt H hHerm g gPos gap fwd s).trans (hV s).symm
    exact ⟨congrArg Canonical.re h, congrArg Canonical.im h⟩
  cases fwd with
  | true =>
      have hRF : eFull.rawIndex = cauchyIndex2 P Q (-1) 1 := by
        unfold ClearEdge.rawIndex ClearEdge.startParam ClearEdge.stopParam
        rw [verticalCapEdge_forward, ite_eq_left rfl, ite_eq_left rfl,
          verticalCapEdge_lower, verticalCapEdge_upper]
        exact cauchyIndex2_eq_of_eval_eq _ _ _ _ _ _ (fun s => (hFullEval s).1) (fun s => (hFullEval s).2)
      have hRH : eHalf.rawIndex = cauchyIndex2 P Q (-1) 0 := by
        unfold ClearEdge.rawIndex ClearEdge.startParam ClearEdge.stopParam
        have hF : eHalf.forward = true := detClearEdge_forward _ _ _ _ _ _ _ _
        have hL : eHalf.lower = -1 := detClearEdge_lower _ _ _ _ _ _ _ _
        have hU : eHalf.upper = 0 := detClearEdge_upper _ _ _ _ _ _ _ _
        rw [hF, ite_eq_left rfl, ite_eq_left rfl, hL, hU]
        exact cauchyIndex2_eq_of_eval_eq _ _ _ _ _ _ (fun s => (hHalfEval s).1) (fun s => (hHalfEval s).2)
      change eFull.rawIndex = 2 * eHalf.rawIndex
      rw [hRF, hRH, hSplit]
  | false =>
      have hRF : eFull.rawIndex = cauchyIndex2 P Q 1 (-1) := by
        unfold ClearEdge.rawIndex ClearEdge.startParam ClearEdge.stopParam
        rw [verticalCapEdge_forward, ite_eq_right (by decide : ¬false = true),
          ite_eq_right (by decide : ¬false = true),
          verticalCapEdge_lower, verticalCapEdge_upper]
        exact cauchyIndex2_eq_of_eval_eq _ _ _ _ _ _ (fun s => (hFullEval s).1) (fun s => (hFullEval s).2)
      have hRH : eHalf.rawIndex = cauchyIndex2 P Q 0 (-1) := by
        unfold ClearEdge.rawIndex ClearEdge.startParam ClearEdge.stopParam
        have hF : eHalf.forward = false := detClearEdge_forward _ _ _ _ _ _ _ _
        have hL : eHalf.lower = -1 := detClearEdge_lower _ _ _ _ _ _ _ _
        have hU : eHalf.upper = 0 := detClearEdge_upper _ _ _ _ _ _ _ _
        rw [hF, ite_eq_right (by decide : ¬false = true), ite_eq_right (by decide : ¬false = true), hL, hU]
        exact cauchyIndex2_eq_of_eval_eq _ _ _ _ _ _ (fun s => (hHalfEval s).1) (fun s => (hHalfEval s).2)
      change eFull.rawIndex = 2 * eHalf.rawIndex
      rw [hRF, hRH, cauchyIndex2_reverse P Q (-1) 1, cauchyIndex2_reverse P Q (-1) 0, hSplit]
      ring1

/-- Raw winding of the 1D Cayley loop equals the raw winding of `suspensionLoop` at height `ε = 1`. -/
theorem cayleyLoop_rawWinding_eq_suspension {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    (chain : Chain (piece :: tail))
    (gA gB : Rational) (gAPos : 0 < gA) (gBPos : 0 < gB)
    (gapA : ∀ v, gA * Norm.vector v ≤ Norm.vector (matrixVector (piece.eval piece.start) v))
    (gapB : ∀ v, gB * Norm.vector v ≤ Norm.vector (matrixVector (chain.lastPiece.eval chain.lastPiece.stop) v)) :
    (cayleyLoop chain gA gB gAPos gBPos gapA gapB).rawWinding =
      (suspensionLoop chain gA gB gAPos gBPos gapA gapB 1 (by decide)).rawWinding := by
  let A := piece.eval piece.start
  let B := chain.lastPiece.eval chain.lastPiece.stop
  let hA := piece.eval_hermitian chain.headHermitian piece.start
  let hB := chain.lastPiece.eval_hermitian chain.lastHermitian chain.lastPiece.stop
  let bot := bottomChain (-1) (by decide) chain
  let rHalf := lowerHalfCapEdge B hB gB gBPos gapB true
  let lHalf := lowerHalfCapEdge A hA gA gAPos gapA false
  have hShiftZero (M : SquareMatrix Canonical n) : shifted M ⟨0, -0⟩ = M := by
    apply SquareMatrix.matrix_ext
    intro r c
    unfold shifted
    rw [SquareMatrix.add_apply, scaleIdentity_apply]
    by_cases h : r = c
    · rw [ite_eq_left h]
      apply Gaussian.Basic.ext
      · change (M r c).re + (-0) = (M r c).re; ring1
      · change (M r c).im + (-(-0)) = (M r c).im; ring1
    · rw [ite_eq_right h, add_zero]
  have hRStart : rHalf.startVal = scalarDeterminant n (shifted B ⟨0, -(-1)⟩) :=
    lowerHalfCapEdge_startVal_true B hB gB gBPos gapB
  have hRStop : rHalf.stopVal = ⟨(scalarDeterminant n B).re, 0⟩ := by
    rw [lowerHalfCapEdge_stopVal_true, hShiftZero]
    exact Gaussian.Basic.ext rfl (scalarDeterminant_hermitian_im_zero hB)
  have hLStart : lHalf.startVal = ⟨(scalarDeterminant n A).re, 0⟩ := by
    rw [lowerHalfCapEdge_startVal_false, hShiftZero]
    exact Gaussian.Basic.ext rfl (scalarDeterminant_hermitian_im_zero hA)
  have hLStop : lHalf.stopVal = scalarDeterminant n (shifted A ⟨0, -(-1)⟩) :=
    lowerHalfCapEdge_stopVal_false A hA gA gAPos gapA
  have hCayleyRaw : (cayleyLoop chain gA gB gAPos gBPos gapA gapB).rawWinding =
      2 * bot.rawIndex + 2 * rHalf.rawIndex + 2 * lHalf.rawIndex := by
    unfold cayleyLoop ClosedLoop.rawWinding
    dsimp only
    rw [ClearChain.rawIndex_append]
    change (squareChain bot).rawIndex +
      ((rHalf.mul rHalf rfl rfl rfl).rawIndex +
        ((positiveRealBridgeEdge _ _ _ _).rawIndex +
          ((lHalf.mul lHalf rfl rfl rfl).rawIndex +
            (ClearChain.transportStop _ _).rawIndex))) = _
    rw [squareChain_rawIndex, rHalf.mul_rawIndex rHalf rfl rfl rfl,
      lHalf.mul_rawIndex lHalf rfl rfl rfl,
      positiveRealBridgeEdge_rawIndex, ClearChain.rawIndex_transportStop_eq,
      hRStart, hRStop, hLStart, hLStop,
      productVertexCorrection_real, productVertexCorrection_real]
    change _ + (_ + (0 + (_ + 0))) = _
    ring1
  have hSuspRaw := suspensionLoop_rawWinding chain gA gB gAPos gBPos gapA gapB 1 (by decide)
  rw [hCayleyRaw, hSuspRaw, bottomChain_conj_rawIndex chain,
    verticalCapEdge_eq_two_mul_lowerHalf B hB gB gBPos gapB true,
    verticalCapEdge_eq_two_mul_lowerHalf A hA gA gAPos gapA false]
  ring1

/-- 1D Cayley winding equals the independent rectangular `suspensionWinding` at any height `ε > 0`. -/
theorem cayleyWinding_eq_suspensionWinding {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    (chain : Chain (piece :: tail))
    (gA gB : Rational) (gAPos : 0 < gA) (gBPos : 0 < gB)
    (gapA : ∀ v, gA * Norm.vector v ≤ Norm.vector (matrixVector (piece.eval piece.start) v))
    (gapB : ∀ v, gB * Norm.vector v ≤ Norm.vector (matrixVector (chain.lastPiece.eval chain.lastPiece.stop) v))
    (ε : Rational) (εPos : 0 < ε) :
    cayleyWinding chain gA gB gAPos gBPos gapA gapB =
      suspensionWinding chain gA gB gAPos gBPos gapA gapB ε εPos := by
  have h1 : cayleyWinding chain gA gB gAPos gBPos gapA gapB =
      suspensionWinding chain gA gB gAPos gBPos gapA gapB 1 (by decide) := by
    unfold cayleyWinding
    rw [suspensionWinding_eq_winding]
    exact ClosedLoop.winding_eq_of_rawWinding_eq
      (cayleyLoop_rawWinding_eq_suspension chain gA gB gAPos gBPos gapA gapB)
  exact h1.trans (suspensionWinding_indep_eps chain gA gB gAPos gBPos gapA gapB 1 (by decide)
    gA gB gAPos gBPos gapA gapB ε εPos)

/-- 1D Cayley winding equals `negInertia(H(a)) - negInertia(H(b))`. -/
theorem cayleyWinding_eq_inertia_diff {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    (chain : Chain (piece :: tail))
    (gA gB : Rational) (gAPos : 0 < gA) (gBPos : 0 < gB)
    (gapA : ∀ v, gA * Norm.vector v ≤ Norm.vector (matrixVector (piece.eval piece.start) v))
    (gapB : ∀ v, gB * Norm.vector v ≤ Norm.vector (matrixVector (chain.lastPiece.eval chain.lastPiece.stop) v)) :
    cayleyWinding chain gA gB gAPos gBPos gapA gapB =
      ((Diagonalization.build (piece.eval piece.start)
          (piece.eval_hermitian chain.headHermitian piece.start)).signCounts.negative : Int) -
        ((Diagonalization.build (chain.lastPiece.eval chain.lastPiece.stop)
          (chain.lastPiece.eval_hermitian chain.lastHermitian chain.lastPiece.stop)).signCounts.negative : Int) :=
  (cayleyWinding_eq_suspensionWinding chain gA gB gAPos gBPos gapA gapB 1 (by decide)).trans
    (suspensionWinding_eq_inertia_diff chain gA gB gAPos gBPos gapA gapB 1 (by decide))

/-- Main 1D Cayley winding theorem: the exact unit-circle Cayley determinant winding equals
the signed spectral flow summed from a complete certified transverse crossing inventory. -/
theorem cayleyWinding_eq_signedFlow {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {chain : Chain (piece :: tail)} (inv : PathInventory chain)
    (gA gB : Rational) (gAPos : 0 < gA) (gBPos : 0 < gB)
    (gapA : ∀ v, gA * Norm.vector v ≤ Norm.vector (matrixVector (piece.eval piece.start) v))
    (gapB : ∀ v, gB * Norm.vector v ≤ Norm.vector (matrixVector (chain.lastPiece.eval chain.lastPiece.stop) v)) :
    cayleyWinding chain gA gB gAPos gBPos gapA gapB = inv.signedFlow :=
  (cayleyWinding_eq_inertia_diff chain gA gB gAPos gBPos gapA gapB).trans
    inv.signedFlow_eq_inertia_diff.symm

/-- `cayleyWindingOfClear` equals `suspensionWindingOfClear` at any height `ε > 0`. -/
theorem cayleyWindingOfClear_eq_suspensionWindingOfClear {n : Nat} {piece : RawPiece n}
    {tail : List (RawPiece n)} (chain : Chain (piece :: tail))
    {startDiag : Diagonalization (piece.eval piece.start)}
    {endDiag : Diagonalization (chain.lastPiece.eval chain.lastPiece.stop)}
    (startClear : EndpointClear startDiag) (endClear : EndpointClear endDiag)
    (ε : Rational) (εPos : 0 < ε) :
    cayleyWindingOfClear chain startClear endClear =
      suspensionWindingOfClear chain startClear endClear ε εPos := by
  unfold cayleyWindingOfClear cayleyLoopOfClear
  rw [suspensionWindingOfClear_eq]
  exact cayleyWinding_eq_suspensionWinding chain
    startClear.inverse.actionGap endClear.inverse.actionGap
    startClear.inverse.actionGap_pos endClear.inverse.actionGap_pos
    startClear.inverse.actionGap_lower endClear.inverse.actionGap_lower ε εPos

/-- Main 1D Cayley winding theorem for `cayleyWindingOfClear`. -/
theorem cayleyWindingOfClear_eq_signedFlow {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {chain : Chain (piece :: tail)} (inv : PathInventory chain)
    (startClear : EndpointClear (Diagonalization.build (piece.eval piece.start)
      (piece.eval_hermitian chain.headHermitian piece.start)))
    (endClear : EndpointClear (Diagonalization.build (chain.lastPiece.eval chain.lastPiece.stop)
      (chain.lastPiece.eval_hermitian chain.lastHermitian chain.lastPiece.stop))) :
    cayleyWindingOfClear chain startClear endClear = inv.signedFlow :=
  cayleyWinding_eq_signedFlow inv
    startClear.inverse.actionGap endClear.inverse.actionGap
    startClear.inverse.actionGap_pos endClear.inverse.actionGap_pos
    startClear.inverse.actionGap_lower endClear.inverse.actionGap_lower

/-- Main 1D Cayley winding theorem requiring only a certified `PathInventory`. -/
theorem cayleyWindingOfInventory_eq_signedFlow {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {chain : Chain (piece :: tail)} (inv : PathInventory chain) :
    cayleyWindingOfInventory inv = inv.signedFlow :=
  cayleyWindingOfClear_eq_signedFlow inv inv.startClear inv.endClear

end Purelib.LinearAlgebra.SpectralFlow.Cayley
