module

public import Purelib.LinearAlgebra.SpectralFlow.Branches.Fibre
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.LinearAlgebra.Gaussian.Norm
import Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization.Inverse
import Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization.Shift
import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia.Comparison
import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia.Positive
import Purelib.LinearAlgebra.Matrix.Hermitian.QuadraticForm.Diagonal
import Purelib.LinearAlgebra.Matrix.NormalForm.Kernel
import Purelib.LinearAlgebra.Matrix.Pivot
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Constructive Riesz spectral projections and Davis–Kahan perturbation bounds

Constructs half-line and cluster Hermitian spectral projections `P_Σ`, proves
their exact algebraic invariants (Hermitian, idempotent, commutation with `A`,
uniqueness, monotonicity, pairwise orthogonality, completeness across a full
partition, and exact rank conservation `posInertia(P_Σ) = m_Σ`), proves the
constructive Frobenius Davis–Kahan perturbation bound with zero square roots,
and implements executable Newton–Schulz matrix-sign approximations with
certified rational distance bounds to the exact spectral projection.
-/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Branches

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical conj)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Rat.Fraction.Order.Field
open Purelib.Data.Rat.Fraction.Cast.Order
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Algebra.FiniteSum.Rational.Order
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix (matrixOfFn matrixOfFn_apply Rectangular NormalForm)
open Purelib.LinearAlgebra.Gaussian
open Purelib.LinearAlgebra.Matrix.Multiplication
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.SpectralFlow.Algebra
open Purelib.LinearAlgebra.SpectralFlow.Crossings

/-! ## 1. Matrix arithmetic helpers, trace, Frobenius norm, and projection algebra -/

/-- Exact Gaussian matrix trace `∑_i M_{ii}`. -/
@[expose] def trace {n : Nat} (M : SquareMatrix Canonical n) : Canonical :=
  sumFin fun i : Fin n => M i i

/-- Zero square matrix of dimension `n`. -/
@[expose] def zeroMatrix (n : Nat) : SquareMatrix Canonical n :=
  matrixOfFn fun _ _ => (0 : Canonical)

/-- Complementary projection matrix `I - P`. -/
@[expose] def complProj {n : Nat} (P : SquareMatrix Canonical n) : SquareMatrix Canonical n :=
  SquareMatrix.Arithmetic.add (scaleIdentity (n := n) (1 : Canonical)) (SquareMatrix.Arithmetic.neg P)

/-- Extract column `j` of a square matrix as a `Data.Vector Canonical n`. -/
@[expose] def matrixCol {n : Nat} (M : SquareMatrix Canonical n) (j : Fin n) :
    Data.Vector Canonical n :=
  Vector.Basic.vectorOfFn fun i => M i j

/-- `matrixCol` reads the `(i, j)` entry of `M`. -/
theorem matrixCol_apply {n : Nat} (M : SquareMatrix Canonical n) (j i : Fin n) :
    matrixCol M j i = M i j := Vector.Basic.vectorOfFn_apply _ _

/-- `matrixCol (mul A B) j = matrixVector A (matrixCol B j)`. -/
theorem matrixCol_mul {n : Nat} (A B : SquareMatrix Canonical n) (j : Fin n) :
    matrixCol (mul A B) j = matrixVector A (matrixCol B j) := by
  apply Vector.Basic.vector_ext
  intro i
  rw [matrixCol_apply, Matrix.Multiplication.mul_apply, matrixVector_apply]
  exact sumFin_congr fun k => by rw [matrixCol_apply]

/-- Sum of two Hermitian matrices is Hermitian. -/
theorem isHermitian_add_mat {n : Nat} {A B : SquareMatrix Canonical n}
    (hA : IsHermitian A) (hB : IsHermitian B) :
    IsHermitian (SquareMatrix.Arithmetic.add A B) := by
  intro r c
  rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.add_apply,
    Gaussian.Basic.conj_add, hA r c, hB r c]

/-- Matrix multiplication distributes over negation on the left. -/
theorem mat_neg_mul {n : Nat} (A B : SquareMatrix Canonical n) :
    mul (SquareMatrix.Arithmetic.neg A) B = SquareMatrix.Arithmetic.neg (mul A B) := by
  apply SquareMatrix.matrix_ext
  intro r c
  rw [Matrix.Multiplication.mul_apply, SquareMatrix.Arithmetic.neg_apply,
    Matrix.Multiplication.mul_apply, ← sumFin_neg]
  exact sumFin_congr fun k => by rw [SquareMatrix.Arithmetic.neg_apply]; ring1

/-- Matrix multiplication distributes over negation on the right. -/
theorem mat_mul_neg {n : Nat} (A B : SquareMatrix Canonical n) :
    mul A (SquareMatrix.Arithmetic.neg B) = SquareMatrix.Arithmetic.neg (mul A B) := by
  apply SquareMatrix.matrix_ext
  intro r c
  rw [Matrix.Multiplication.mul_apply, SquareMatrix.Arithmetic.neg_apply,
    Matrix.Multiplication.mul_apply, ← sumFin_neg]
  exact sumFin_congr fun k => by rw [SquareMatrix.Arithmetic.neg_apply]; ring1

/-- Right identity law for `scaleIdentity 1`. -/
theorem mul_id_right {n : Nat} (M : SquareMatrix Canonical n) :
    mul M (scaleIdentity (n := n) (1 : Canonical)) = M := by
  apply SquareMatrix.matrix_ext
  intro r c
  rw [Matrix.Multiplication.mul_apply]
  have h : sumFin (fun k : Fin n => M r k * scaleIdentity (n := n) (1 : Canonical) k c) =
      sumFin (fun k : Fin n => if k = c then M r c else 0) := by
    apply sumFin_congr
    intro k
    rw [scaleIdentity_apply]
    by_cases hkc : k = c
    · subst hkc; rw [ite_eq_left rfl, ite_eq_left rfl]; ring1
    · rw [ite_eq_right hkc, ite_eq_right hkc]; ring1
  rw [h, sumFin_ite_eq c]

/-- Left identity law for `scaleIdentity 1`. -/
theorem mul_id_left {n : Nat} (M : SquareMatrix Canonical n) :
    mul (scaleIdentity (n := n) (1 : Canonical)) M = M := by
  apply SquareMatrix.matrix_ext
  intro r c
  rw [Matrix.Multiplication.mul_apply]
  have h : sumFin (fun k : Fin n => scaleIdentity (n := n) (1 : Canonical) r k * M k c) =
      sumFin (fun k : Fin n => if k = r then M r c else 0) := by
    apply sumFin_congr
    intro k
    rw [scaleIdentity_apply]
    by_cases hkr : k = r
    · subst hkr; rw [ite_eq_left rfl, ite_eq_left rfl]; ring1
    · rw [ite_eq_right (fun h => hkr h.symm), ite_eq_right hkr]; ring1
  rw [h, sumFin_ite_eq r]

/-- Action of `scaleIdentity 1` on any vector is the identity. -/
theorem matrixVector_id {n : Nat} (v : Data.Vector Canonical n) :
    matrixVector (scaleIdentity (n := n) (1 : Canonical)) v = v := by
  apply Vector.Basic.vector_ext
  intro r
  rw [matrixVector_apply]
  have h : sumFin (fun k : Fin n => scaleIdentity (n := n) (1 : Canonical) r k * v k) =
      sumFin (fun k : Fin n => if k = r then v r else 0) := by
    apply sumFin_congr
    intro k
    rw [scaleIdentity_apply]
    by_cases hkr : k = r
    · subst hkr; rw [ite_eq_left rfl, ite_eq_left rfl]; ring1
    · rw [ite_eq_right (fun h => hkr h.symm), ite_eq_right hkr]; ring1
  rw [h, sumFin_ite_eq r]

/-- Quadratic form of `scaleIdentity 1` has real part `Norm.vector v`. -/
theorem quadraticForm_id_re {n : Nat} (v : Data.Vector Canonical n) :
    (quadraticForm (scaleIdentity (n := n) (1 : Canonical)) v).re = Norm.vector v := by
  have h1 : (1 : Canonical) = ⟨1, 0⟩ := rfl
  rw [h1, quadraticForm_scaleIdentity_re, one_mul]

/-- Trace of the zero matrix is `0`. -/
theorem trace_zero {n : Nat} : trace (zeroMatrix n) = 0 := by
  unfold trace zeroMatrix
  exact (sumFin_congr fun i => matrixOfFn_apply _ i i).trans sumFin_zero

/-- Multiplying on the left by `zeroMatrix` yields `zeroMatrix`. -/
theorem mul_zeroMatrix_left {n : Nat} (M : SquareMatrix Canonical n) :
    mul (zeroMatrix n) M = zeroMatrix n := by
  apply SquareMatrix.matrix_ext
  intro r c
  rw [Matrix.Multiplication.mul_apply, zeroMatrix, matrixOfFn_apply]
  exact (sumFin_congr fun k => by rw [matrixOfFn_apply]; ring1).trans sumFin_zero

/-- Multiplying on the right by `zeroMatrix` yields `zeroMatrix`. -/
theorem mul_zeroMatrix_right {n : Nat} (M : SquareMatrix Canonical n) :
    mul M (zeroMatrix n) = zeroMatrix n := by
  apply SquareMatrix.matrix_ext
  intro r c
  rw [Matrix.Multiplication.mul_apply, zeroMatrix, matrixOfFn_apply]
  exact (sumFin_congr fun k => by rw [matrixOfFn_apply]; ring1).trans sumFin_zero

/-- Trace distributes over matrix addition. -/
theorem trace_add {n : Nat} (A B : SquareMatrix Canonical n) :
    trace (SquareMatrix.Arithmetic.add A B) = trace A + trace B := by
  unfold trace
  rw [← sumFin_add]
  exact sumFin_congr fun i => SquareMatrix.Arithmetic.add_apply A B i i

/-- Trace commutes with matrix negation. -/
theorem trace_neg {n : Nat} (A : SquareMatrix Canonical n) :
    trace (SquareMatrix.Arithmetic.neg A) = -(trace A) := by
  unfold trace
  rw [← sumFin_neg]
  exact sumFin_congr fun i => SquareMatrix.Arithmetic.neg_apply A i i

/-- Cyclic symmetry of trace: `trace (mul A B) = trace (mul B A)`. -/
theorem trace_mul_comm {n : Nat} (A B : SquareMatrix Canonical n) :
    trace (mul A B) = trace (mul B A) := by
  unfold trace
  have hL : sumFin (fun i : Fin n => mul A B i i) =
      sumFin (fun i : Fin n => sumFin fun j : Fin n => A i j * B j i) :=
    sumFin_congr fun i => Matrix.Multiplication.mul_apply A B i i
  have hR : sumFin (fun j : Fin n => mul B A j j) =
      sumFin (fun j : Fin n => sumFin fun i : Fin n => B j i * A i j) :=
    sumFin_congr fun j => Matrix.Multiplication.mul_apply B A j j
  rw [hL, hR, sumFin_swap]
  exact sumFin_congr fun j => sumFin_congr fun i => _root_.mul_comm (A i j) (B j i)

/-- `trace (mul (adjoint X) (mul H X))` equals the sum of column quadratic forms. -/
theorem trace_adjoint_mul_mul_eq_col_quadForms {n : Nat} (X H : SquareMatrix Canonical n) :
    trace (mul (adjoint X) (mul H X)) =
      sumFin fun j : Fin n => quadraticForm H (matrixCol X j) := by
  unfold trace
  apply sumFin_congr
  intro j
  rw [Matrix.Multiplication.mul_apply]
  unfold quadraticForm Vector.Dot.dot
  apply sumFin_congr
  intro i
  rw [adjoint_apply, conjugateVector_apply, matrixCol_apply, Matrix.Multiplication.mul_apply, matrixVector_apply]
  congr 1
  exact sumFin_congr fun k => by rw [matrixCol_apply]

/-- `(trace (mul (adjoint X) X)).re = Norm.matrix X`. -/
theorem trace_adjoint_mul_self_re {n : Nat} (X : SquareMatrix Canonical n) :
    (trace (mul (adjoint X) X)).re = Norm.matrix X := by
  have h1 : trace (mul (adjoint X) X) =
      sumFin fun j : Fin n => sumFin fun i : Fin n => conj (X i j) * X i j := by
    unfold trace
    apply sumFin_congr
    intro j
    rw [Matrix.Multiplication.mul_apply]
    exact sumFin_congr fun i => by rw [adjoint_apply]
  rw [h1, sumFin_re]
  unfold Norm.matrix Norm.vector
  rw [sumFin_swap]
  apply sumFin_congr
  intro i
  rw [sumFin_re]
  apply sumFin_congr
  intro j
  rw [Gaussian.Basic.mul_re, Gaussian.Norm.Basic.normSq]
  change (X j i).re * (X j i).re - (-(X j i).im) * (X j i).im = (X j i).re ^ 2 + (X j i).im ^ 2
  ring1

/-- `Norm.matrix X` equals the sum of squared norms of its columns. -/
theorem norm_matrix_eq_sum_col_norm {n : Nat} (X : SquareMatrix Canonical n) :
    Norm.matrix X = sumFin fun j : Fin n => Norm.vector (matrixCol X j) := by
  unfold Norm.matrix Norm.vector
  rw [sumFin_swap]
  exact sumFin_congr fun j => sumFin_congr fun i => by rw [matrixCol_apply]

/-- `Norm.matrix (adjoint X) = Norm.matrix X`. -/
theorem norm_matrix_adjoint {n : Nat} (X : SquareMatrix Canonical n) :
    Norm.matrix (adjoint X) = Norm.matrix X := by
  rw [← trace_adjoint_mul_self_re (adjoint X), ← trace_adjoint_mul_self_re X,
    adjoint_adjoint, trace_mul_comm]

/-- `Norm.matrix (neg X) = Norm.matrix X`. -/
theorem norm_matrix_neg {n : Nat} (X : SquareMatrix Canonical n) :
    Norm.matrix (SquareMatrix.Arithmetic.neg X) = Norm.matrix X := by
  unfold Norm.matrix Norm.vector
  apply sumFin_congr
  intro i
  apply sumFin_congr
  intro j
  rw [SquareMatrix.Arithmetic.neg_apply, Gaussian.Norm.Basic.normSq, Gaussian.Norm.Basic.normSq,
    Gaussian.Basic.neg_re, Gaussian.Basic.neg_im]
  ring1

/-- Matrix Frobenius Young inequality:
`2 * s * (trace (mul (adjoint X) Y)).re ≤ s ^ 2 * Norm.matrix X + Norm.matrix Y`. -/
theorem trace_adjoint_mul_re_le_young {n : Nat} (s : Rational) (X Y : SquareMatrix Canonical n) :
    2 * s * (trace (mul (adjoint X) Y)).re ≤ s ^ 2 * Norm.matrix X + Norm.matrix Y := by
  have hTr : (trace (mul (adjoint X) Y)).re =
      sumFin fun i : Fin n => sumFin fun j : Fin n => (conj (X i j) * Y i j).re := by
    unfold trace
    rw [sumFin_re]
    have hL : sumFin (fun j : Fin n => (mul (adjoint X) Y j j).re) =
        sumFin (fun j : Fin n => sumFin fun i : Fin n => (conj (X i j) * Y i j).re) := by
      apply sumFin_congr
      intro j
      rw [Matrix.Multiplication.mul_apply, sumFin_re]
      exact sumFin_congr fun i => by rw [adjoint_apply]
    rw [hL, sumFin_swap]
  rw [hTr, ← sumFin_mul_left]
  unfold Norm.matrix Norm.vector
  rw [← sumFin_mul_left, ← sumFin_add]
  apply sumFin_le
  intro i
  rw [← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_add]
  apply sumFin_le
  intro j
  exact two_mul_conj_re_le s (X i j) (Y i j)

/-- Zero-norm matrix is entrywise zero. -/
theorem matrix_eq_zero_of_norm_eq_zero {n : Nat} (X : SquareMatrix Canonical n)
    (hZero : Norm.matrix X = 0) : X = zeroMatrix n := by
  apply SquareMatrix.matrix_ext
  intro i j
  rw [zeroMatrix, matrixOfFn_apply]
  have hRowLe : Norm.vector (X i) ≤ Norm.matrix X :=
    weight_le_sum (fun r => Norm.vector (X r)) (fun r => Norm.vector_nonnegative (X r)) i
  have hEntryLe : Gaussian.Norm.Basic.normSq (X i j) ≤ Norm.vector (X i) :=
    Norm.coordinate_le_vector (X i) j
  have hLe0 : Gaussian.Norm.Basic.normSq (X i j) ≤ 0 := (hEntryLe.trans hRowLe).trans_eq hZero
  have hEq0 : Gaussian.Norm.Basic.normSq (X i j) = 0 :=
    Rat.Fraction.Order.Basic.le_antisymm _ _ hLe0 (Gaussian.Norm.Basic.normSq_nonneg _)
  have hSqRe : (X i j).re ^ 2 ≤ 0 := by
    have hSum : (X i j).re ^ 2 + (X i j).im ^ 2 = 0 := hEq0
    have hL : (X i j).re ^ 2 ≤ (X i j).re ^ 2 + (X i j).im ^ 2 := by
      have h1 := add_le_add_direct (_root_.le_refl ((X i j).re ^ 2)) (sq_nonneg_direct (X i j).im)
      rw [add_zero] at h1; exact h1
    exact hL.trans_eq hSum
  have hSqIm : (X i j).im ^ 2 ≤ 0 := by
    have hSum : (X i j).re ^ 2 + (X i j).im ^ 2 = 0 := hEq0
    have hL : (X i j).im ^ 2 ≤ (X i j).re ^ 2 + (X i j).im ^ 2 := by
      have h1 := add_le_add_direct (sq_nonneg_direct (X i j).re) (_root_.le_refl ((X i j).im ^ 2))
      rw [zero_add] at h1; exact h1
    exact hL.trans_eq hSum
  have hRe0 : (X i j).re = 0 :=
    (sq_eq_zero_direct _).mp (Rat.Fraction.Order.Basic.le_antisymm _ _ hSqRe (sq_nonneg_direct _))
  have hIm0 : (X i j).im = 0 :=
    (sq_eq_zero_direct _).mp (Rat.Fraction.Order.Basic.le_antisymm _ _ hSqIm (sq_nonneg_direct _))
  exact Gaussian.Basic.ext hRe0 hIm0

/-- `adjoint` distributes over addition. -/
theorem adjoint_add_mat {n : Nat} (A B : SquareMatrix Canonical n) :
    adjoint (SquareMatrix.Arithmetic.add A B) = SquareMatrix.Arithmetic.add (adjoint A) (adjoint B) := by
  apply SquareMatrix.matrix_ext
  intro r c
  rw [adjoint_apply, SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.add_apply,
    adjoint_apply, adjoint_apply, Gaussian.Basic.conj_add]

/-- `adjoint` commutes with negation. -/
theorem adjoint_neg_mat {n : Nat} (A : SquareMatrix Canonical n) :
    adjoint (SquareMatrix.Arithmetic.neg A) = SquareMatrix.Arithmetic.neg (adjoint A) := by
  apply SquareMatrix.matrix_ext
  intro r c
  rw [adjoint_apply, SquareMatrix.Arithmetic.neg_apply, SquareMatrix.Arithmetic.neg_apply, adjoint_apply]
  apply Gaussian.Basic.ext
  · rfl
  · change -(-(A c r).im) = -(-(A c r).im); rfl

/-- `adjoint` of `scaleIdentity 1` is `scaleIdentity 1`. -/
theorem adjoint_id_mat {n : Nat} :
    adjoint (scaleIdentity (n := n) (1 : Canonical)) = scaleIdentity (n := n) (1 : Canonical) :=
  (isHermitian_iff_adjoint _).mp (Diagonalization.realScalarIdentity_hermitian 1)

/-- `complProj P` is Hermitian whenever `P` is Hermitian. -/
theorem isHermitian_complProj {n : Nat} {P : SquareMatrix Canonical n} (hP : IsHermitian P) :
    IsHermitian (complProj P) :=
  isHermitian_sub (Diagonalization.realScalarIdentity_hermitian 1) hP

/-- `complProj P` is idempotent whenever `P` is idempotent. -/
theorem complProj_idempotent {n : Nat} {P : SquareMatrix Canonical n} (hIdem : mul P P = P) :
    mul (complProj P) (complProj P) = complProj P := by
  unfold complProj
  rw [SquareMatrix.Arithmetic.add_mul, SquareMatrix.Arithmetic.mul_add, SquareMatrix.Arithmetic.mul_add,
    mat_neg_mul, mat_mul_neg, mat_mul_neg, mat_neg_mul, mul_id_right, mul_id_left, mul_id_right, hIdem]
  apply SquareMatrix.matrix_ext
  intro r c
  rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.add_apply,
    SquareMatrix.Arithmetic.neg_apply, SquareMatrix.Arithmetic.neg_apply,
    SquareMatrix.Arithmetic.neg_apply]
  ring1

/-- `P * (I - P) = 0` for any idempotent `P`. -/
theorem mul_complProj_eq_zero {n : Nat} {P : SquareMatrix Canonical n} (hIdem : mul P P = P) :
    mul P (complProj P) = zeroMatrix n := by
  unfold complProj zeroMatrix
  rw [SquareMatrix.Arithmetic.mul_add, mat_mul_neg, mul_id_right, hIdem]
  apply SquareMatrix.matrix_ext
  intro r c
  rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply, matrixOfFn_apply]
  ring1

/-- `(I - P) * P = 0` for any idempotent `P`. -/
theorem complProj_mul_eq_zero {n : Nat} {P : SquareMatrix Canonical n} (hIdem : mul P P = P) :
    mul (complProj P) P = zeroMatrix n := by
  unfold complProj zeroMatrix
  rw [SquareMatrix.Arithmetic.add_mul, mat_neg_mul, mul_id_left, hIdem]
  apply SquareMatrix.matrix_ext
  intro r c
  rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply, matrixOfFn_apply]
  ring1

/-- `A` commutes with `complProj P` whenever `A` commutes with `P`. -/
theorem commutes_complProj {n : Nat} {A P : SquareMatrix Canonical n} (hComm : mul A P = mul P A) :
    mul A (complProj P) = mul (complProj P) A := by
  unfold complProj
  rw [SquareMatrix.Arithmetic.mul_add, SquareMatrix.Arithmetic.add_mul,
    mat_mul_neg, mat_neg_mul, mul_id_right, mul_id_left, hComm]

/-- Frobenius Pythagorean theorem: if `trace (mul (adjoint X) Y) = 0` and
`trace (mul (adjoint Y) X) = 0`, then `Norm.matrix (X + Y) = Norm.matrix X + Norm.matrix Y`. -/
theorem norm_matrix_add_of_trace_zero {n : Nat} (X Y : SquareMatrix Canonical n)
    (hOrth1 : trace (mul (adjoint X) Y) = 0) (hOrth2 : trace (mul (adjoint Y) X) = 0) :
    Norm.matrix (SquareMatrix.Arithmetic.add X Y) = Norm.matrix X + Norm.matrix Y := by
  rw [← trace_adjoint_mul_self_re, ← trace_adjoint_mul_self_re X, ← trace_adjoint_mul_self_re Y,
    adjoint_add_mat, SquareMatrix.Arithmetic.add_mul, SquareMatrix.Arithmetic.mul_add,
    SquareMatrix.Arithmetic.mul_add, trace_add, trace_add, trace_add, hOrth1, hOrth2]
  rw [Gaussian.Basic.add_re, Gaussian.Basic.add_re, Gaussian.Basic.add_re]
  change (trace (mul (adjoint X) X)).re + 0 + (0 + (trace (mul (adjoint Y) Y)).re) = _
  ring1

/-- Pythagoras contraction: for a Hermitian projection `P`, `Norm.matrix (mul M P) ≤ Norm.matrix M`. -/
theorem norm_mul_proj_le {n : Nat} (M P : SquareMatrix Canonical n)
    (hHerm : IsHermitian P) (hIdem : mul P P = P) :
    Norm.matrix (mul M P) ≤ Norm.matrix M := by
  have hAdjP : adjoint P = P := (isHermitian_iff_adjoint P).mp hHerm
  have hAdjC : adjoint (complProj P) = complProj P :=
    (isHermitian_iff_adjoint _).mp (isHermitian_complProj hHerm)
  have hSplit : M = SquareMatrix.Arithmetic.add (mul M P) (mul M (complProj P)) := by
    rw [← SquareMatrix.Arithmetic.mul_add]
    have hSum : SquareMatrix.Arithmetic.add P (complProj P) = scaleIdentity (n := n) (1 : Canonical) := by
      apply SquareMatrix.matrix_ext
      intro r c
      unfold complProj
      rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.add_apply,
        SquareMatrix.Arithmetic.neg_apply]
      ring1
    rw [hSum, mul_id_right]
  have hOrth1 : trace (mul (adjoint (mul M P)) (mul M (complProj P))) = 0 := by
    rw [adjoint_mul, hAdjP, Matrix.Multiplication.mul_assoc, trace_mul_comm P,
      Matrix.Multiplication.mul_assoc, Matrix.Multiplication.mul_assoc,
      complProj_mul_eq_zero hIdem, mul_zeroMatrix_right, mul_zeroMatrix_right, trace_zero]
  have hOrth2 : trace (mul (adjoint (mul M (complProj P))) (mul M P)) = 0 := by
    rw [adjoint_mul, hAdjC, Matrix.Multiplication.mul_assoc, trace_mul_comm (complProj P),
      Matrix.Multiplication.mul_assoc, Matrix.Multiplication.mul_assoc,
      mul_complProj_eq_zero hIdem, mul_zeroMatrix_right, mul_zeroMatrix_right, trace_zero]
  have hPyth : Norm.matrix M = Norm.matrix (mul M P) + Norm.matrix (mul M (complProj P)) := by
    conv_lhs => rw [hSplit]
    exact norm_matrix_add_of_trace_zero _ _ hOrth1 hOrth2
  rw [hPyth]
  have h := add_le_add_direct (_root_.le_refl (Norm.matrix (mul M P)))
    (Norm.matrix_nonnegative (mul M (complProj P)))
  rw [add_zero] at h
  exact h

/-- Pythagorean decomposition of the difference of a Hermitian projection `P₀` and any
Hermitian matrix `P₁`:
`Norm.matrix (P₁ - P₀) = Norm.matrix ((I - P₀) P₁) + Norm.matrix ((I - P₁) P₀)`. -/
theorem norm_proj_diff_eq {n : Nat} (P₀ P₁ : SquareMatrix Canonical n)
    (hH0 : IsHermitian P₀) (hI0 : mul P₀ P₀ = P₀)
    (hH1 : IsHermitian P₁) :
    Norm.matrix (SquareMatrix.Arithmetic.add P₁ (SquareMatrix.Arithmetic.neg P₀)) =
      Norm.matrix (mul (complProj P₀) P₁) + Norm.matrix (mul (complProj P₁) P₀) := by
  have hAdj0 : adjoint P₀ = P₀ := (isHermitian_iff_adjoint P₀).mp hH0
  have hAdj1 : adjoint P₁ = P₁ := (isHermitian_iff_adjoint P₁).mp hH1
  have hAdjC0 : adjoint (complProj P₀) = complProj P₀ :=
    (isHermitian_iff_adjoint _).mp (isHermitian_complProj hH0)
  have hAdjC1 : adjoint (complProj P₁) = complProj P₁ :=
    (isHermitian_iff_adjoint _).mp (isHermitian_complProj hH1)
  have hDecomp : SquareMatrix.Arithmetic.add P₁ (SquareMatrix.Arithmetic.neg P₀) =
      SquareMatrix.Arithmetic.add (mul (complProj P₀) P₁)
        (SquareMatrix.Arithmetic.neg (mul P₀ (complProj P₁))) := by
    unfold complProj
    rw [SquareMatrix.Arithmetic.add_mul, mat_neg_mul, mul_id_left,
      SquareMatrix.Arithmetic.mul_add, mat_mul_neg, mul_id_right]
    apply SquareMatrix.matrix_ext
    intro r c
    rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply,
      SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.add_apply,
      SquareMatrix.Arithmetic.neg_apply, SquareMatrix.Arithmetic.neg_apply,
      SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply]
    ring1
  have hOrth1 : trace (mul (adjoint (mul (complProj P₀) P₁))
      (SquareMatrix.Arithmetic.neg (mul P₀ (complProj P₁)))) = 0 := by
    rw [adjoint_mul, hAdj1, hAdjC0, mat_mul_neg, trace_neg,
      Matrix.Multiplication.mul_assoc, ← Matrix.Multiplication.mul_assoc (complProj P₀) P₀ (complProj P₁),
      complProj_mul_eq_zero hI0, mul_zeroMatrix_left, mul_zeroMatrix_right, trace_zero, neg_zero]
  have hOrth2 : trace (mul (adjoint (SquareMatrix.Arithmetic.neg (mul P₀ (complProj P₁))))
      (mul (complProj P₀) P₁)) = 0 := by
    rw [adjoint_neg_mat, adjoint_mul, hAdj0, hAdjC1, mat_neg_mul, trace_neg,
      Matrix.Multiplication.mul_assoc, ← Matrix.Multiplication.mul_assoc P₀ (complProj P₀) P₁,
      mul_complProj_eq_zero hI0, mul_zeroMatrix_left, mul_zeroMatrix_right, trace_zero, neg_zero]
  rw [hDecomp, norm_matrix_add_of_trace_zero _ _ hOrth1 hOrth2, norm_matrix_neg]
  have hAdjTerm : adjoint (mul (complProj P₁) P₀) = mul P₀ (complProj P₁) := by
    rw [adjoint_mul, hAdj0, hAdjC1]
  rw [← hAdjTerm, norm_matrix_adjoint]

/-! ## 2. Exact half-line Hermitian spectral projections `P_{< μ}` -/

set_option genInjectivity false in
/-- Exact orthogonal spectral projection `P_{< μ}` onto the negative eigenspace of `A - μ I`,
with an explicit certified spectral gap `gap > 0`. -/
structure HalfLineProjection {n : Nat} (A : SquareMatrix Canonical n) (hA : IsHermitian A)
    (μ : Rational) : Type where
  /-- The orthogonal projection matrix `P_{< μ}`. -/
  proj : SquareMatrix Canonical n
  /-- Explicit positive spectral gap separating eigenvalues of `A` from `μ`. -/
  gap : Rational
  /-- Positivity of the spectral gap. -/
  gap_pos : 0 < gap
  /-- `P^* = P`. -/
  hermitian : IsHermitian proj
  /-- `P^2 = P`. -/
  idempotent : mul proj proj = proj
  /-- `A P = P A`. -/
  commutes : mul A proj = mul proj A
  /-- On `Ran(P)`, `A - μ I ⪯ -gap * I`. -/
  neg_on_range : ∀ v : Data.Vector Canonical n,
    (quadraticForm (shiftHermitian A μ) (matrixVector proj v)).re ≤
      -(gap * Norm.vector (matrixVector proj v))
  /-- On `Ran(I - P)`, `gap * I ⪯ A - μ I`. -/
  pos_on_compl : ∀ v : Data.Vector Canonical n,
    gap * Norm.vector (matrixVector (complProj proj) v) ≤
      (quadraticForm (shiftHermitian A μ) (matrixVector (complProj proj) v)).re

constructive_injectivity HalfLineProjection

/-- `shiftHermitian A μ` commutes with any matrix commuting with `A`. -/
theorem shiftHermitian_commutes {n : Nat} {A P : SquareMatrix Canonical n} (μ : Rational)
    (hComm : mul A P = mul P A) :
    mul (shiftHermitian A μ) P = mul P (shiftHermitian A μ) := by
  unfold shiftHermitian
  rw [SquareMatrix.Arithmetic.add_mul, SquareMatrix.Arithmetic.mul_add,
    mat_neg_mul, mat_mul_neg, scaleIdentity_mul, mul_scaleIdentity, hComm]
  congr 2
  apply SquareMatrix.matrix_ext
  intro r c
  rw [matrixOfFn_apply, matrixOfFn_apply]
  ring1

/-- Monotonicity annihilation: for `μ₁ ≤ μ₂`, `(I - P_{< μ₂}) P_{< μ₁} = 0`. -/
theorem halfLineProjection_order_zero {n : Nat} {A : SquareMatrix Canonical n} {hA : IsHermitian A}
    {μ₁ μ₂ : Rational} (hLe : μ₁ ≤ μ₂)
    (P₁ : HalfLineProjection A hA μ₁) (P₂ : HalfLineProjection A hA μ₂) :
    mul (complProj P₂.proj) P₁.proj = zeroMatrix n := by
  let X := mul (complProj P₂.proj) P₁.proj
  let B₁ := shiftHermitian A μ₁
  have hAdjP1 : adjoint P₁.proj = P₁.proj := (isHermitian_iff_adjoint _).mp P₁.hermitian
  have hAdjC2 : adjoint (complProj P₂.proj) = complProj P₂.proj :=
    (isHermitian_iff_adjoint _).mp (isHermitian_complProj P₂.hermitian)
  have hCommX : mul B₁ X = mul X B₁ := by
    dsimp only [X, B₁]
    rw [← Matrix.Multiplication.mul_assoc, shiftHermitian_commutes μ₁ (commutes_complProj P₂.commutes),
      Matrix.Multiplication.mul_assoc, shiftHermitian_commutes μ₁ P₁.commutes,
      ← Matrix.Multiplication.mul_assoc]
  have hTraceEq : (trace (mul (adjoint X) (mul B₁ X))).re =
      (trace (mul (adjoint (adjoint X)) (mul B₁ (adjoint X)))).re := by
    rw [adjoint_adjoint]
    have h1 : trace (mul (adjoint X) (mul B₁ X)) = trace (mul (adjoint X) (mul X B₁)) := by
      rw [hCommX]
    have h2 : trace (mul (adjoint X) (mul X B₁)) = trace (mul (mul X B₁) (adjoint X)) :=
      trace_mul_comm _ _
    have h3 : mul (mul X B₁) (adjoint X) = mul X (mul B₁ (adjoint X)) :=
      Matrix.Multiplication.mul_assoc _ _ _
    rw [h1, h2, h3]
  have hPosLhs : P₂.gap * Norm.matrix X ≤ (trace (mul (adjoint X) (mul B₁ X))).re := by
    rw [trace_adjoint_mul_mul_eq_col_quadForms, sumFin_re, norm_matrix_eq_sum_col_norm, ← sumFin_mul_left]
    apply sumFin_le
    intro j
    have hCol : matrixCol X j = matrixVector (complProj P₂.proj) (matrixCol P₁.proj j) :=
      matrixCol_mul (complProj P₂.proj) P₁.proj j
    rw [hCol]
    have hPos2 := P₂.pos_on_compl (matrixCol P₁.proj j)
    have hShiftDiff : (quadraticForm B₁ (matrixVector (complProj P₂.proj) (matrixCol P₁.proj j))).re =
        (quadraticForm (shiftHermitian A μ₂) (matrixVector (complProj P₂.proj) (matrixCol P₁.proj j))).re +
          (μ₂ - μ₁) * Norm.vector (matrixVector (complProj P₂.proj) (matrixCol P₁.proj j)) := by
      have hMatEq : B₁ = SquareMatrix.Arithmetic.add (shiftHermitian A μ₂)
          (scaleIdentity (n := n) ⟨μ₂ - μ₁, 0⟩) := by
        apply SquareMatrix.matrix_ext
        intro r c
        dsimp only [B₁, shiftHermitian]
        rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply,
          SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.add_apply,
          SquareMatrix.Arithmetic.neg_apply, scaleIdentity_apply, scaleIdentity_apply, scaleIdentity_apply]
        by_cases h : r = c
        · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
          apply Gaussian.Basic.ext
          · change (A r c).re + -μ₁ = (A r c).re + -μ₂ + (μ₂ - μ₁); ring1
          · change (A r c).im + -0 = (A r c).im + -0 + 0; ring1
        · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]
          apply Gaussian.Basic.ext
          · change (A r c).re + -0 = (A r c).re + -0 + 0; ring1
          · change (A r c).im + -0 = (A r c).im + -0 + 0; ring1
      rw [hMatEq, quadraticForm_add, Gaussian.Basic.add_re, quadraticForm_scaleIdentity_re]
    rw [hShiftDiff]
    have hExtra : 0 ≤ (μ₂ - μ₁) * Norm.vector (matrixVector (complProj P₂.proj) (matrixCol P₁.proj j)) :=
      mul_nonneg_direct (sub_nonneg_direct hLe) (Norm.vector_nonnegative _)
    have hAdd := add_le_add_direct hPos2 hExtra
    rw [add_zero] at hAdd
    exact hAdd
  have hNegRhs : (trace (mul (adjoint (adjoint X)) (mul B₁ (adjoint X)))).re ≤
      -(P₁.gap * Norm.matrix X) := by
    rw [trace_adjoint_mul_mul_eq_col_quadForms, sumFin_re, ← norm_matrix_adjoint X,
      norm_matrix_eq_sum_col_norm, ← sumFin_mul_left, ← sumFin_neg]
    apply sumFin_le
    intro j
    have hAdjX : adjoint X = mul P₁.proj (complProj P₂.proj) := by
      dsimp only [X]; rw [adjoint_mul, hAdjP1, hAdjC2]
    have hCol : matrixCol (adjoint X) j = matrixVector P₁.proj (matrixCol (complProj P₂.proj) j) := by
      rw [hAdjX]; exact matrixCol_mul P₁.proj (complProj P₂.proj) j
    rw [hCol]
    exact P₁.neg_on_range (matrixCol (complProj P₂.proj) j)
  have hBoth : P₂.gap * Norm.matrix X ≤ -(P₁.gap * Norm.matrix X) :=
    hPosLhs.trans (hTraceEq ▸ hNegRhs)
  have hSumLe0 : (P₁.gap + P₂.gap) * Norm.matrix X ≤ 0 := by
    have hAdd := add_le_add_right_direct hBoth (P₁.gap * Norm.matrix X)
    have hL : P₂.gap * Norm.matrix X + P₁.gap * Norm.matrix X = (P₁.gap + P₂.gap) * Norm.matrix X := by ring1
    have hR : -(P₁.gap * Norm.matrix X) + P₁.gap * Norm.matrix X = 0 := by ring1
    rw [hL, hR] at hAdd
    exact hAdd
  have hGapSumPos : 0 < P₁.gap + P₂.gap := add_pos_of_pos_of_nonneg_direct P₁.gap_pos P₂.gap_pos.le
  have hNormLe0 : Norm.matrix X ≤ 0 := by
    have h1 : Norm.matrix X * (P₁.gap + P₂.gap) ≤ 0 * (P₁.gap + P₂.gap) := by
      have hL : Norm.matrix X * (P₁.gap + P₂.gap) = (P₁.gap + P₂.gap) * Norm.matrix X := by ring1
      rw [hL, zero_mul]
      exact hSumLe0
    exact le_of_mul_le_mul_right_direct h1 hGapSumPos
  have hNorm0 : Norm.matrix X = 0 :=
    Rat.Fraction.Order.Basic.le_antisymm _ _ hNormLe0 (Norm.matrix_nonnegative X)
  exact matrix_eq_zero_of_norm_eq_zero X hNorm0

/-- Monotonicity absorption: for `μ₁ ≤ μ₂`, `P₂ P₁ = P₁` and `P₁ P₂ = P₁`. -/
theorem halfLineProjection_order_mul {n : Nat} {A : SquareMatrix Canonical n} {hA : IsHermitian A}
    {μ₁ μ₂ : Rational} (hLe : μ₁ ≤ μ₂)
    (P₁ : HalfLineProjection A hA μ₁) (P₂ : HalfLineProjection A hA μ₂) :
    mul P₂.proj P₁.proj = P₁.proj ∧ mul P₁.proj P₂.proj = P₁.proj := by
  have hZ := halfLineProjection_order_zero hLe P₁ P₂
  have hP2P1 : mul P₂.proj P₁.proj = P₁.proj := by
    apply SquareMatrix.matrix_ext
    intro r c
    have hE := congrArg (fun M : SquareMatrix Canonical n => M r c) hZ
    unfold complProj zeroMatrix at hE
    rw [SquareMatrix.Arithmetic.add_mul, mat_neg_mul, mul_id_left,
      SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply, matrixOfFn_apply] at hE
    have hSub : P₁.proj r c - mul P₂.proj P₁.proj r c = 0 := by
      have hEq : P₁.proj r c - mul P₂.proj P₁.proj r c = P₁.proj r c + -(mul P₂.proj P₁.proj r c) := by ring1
      rw [hEq]; exact hE
    have hAdd := congrArg (fun x : Canonical => x + mul P₂.proj P₁.proj r c) hSub
    have hL : P₁.proj r c - mul P₂.proj P₁.proj r c + mul P₂.proj P₁.proj r c = P₁.proj r c := by ring1
    have hR : (0 : Canonical) + mul P₂.proj P₁.proj r c = mul P₂.proj P₁.proj r c := by ring1
    rw [hL, hR] at hAdd
    exact hAdd.symm
  have hP1P2 : mul P₁.proj P₂.proj = P₁.proj := by
    have hAdj := congrArg adjoint hP2P1
    rw [adjoint_mul, (isHermitian_iff_adjoint _).mp P₁.hermitian,
      (isHermitian_iff_adjoint _).mp P₂.hermitian] at hAdj
    exact hAdj
  exact ⟨hP2P1, hP1P2⟩

/-- Uniqueness of the half-line spectral projection at a given rational threshold `μ`. -/
theorem halfLineProjection_unique {n : Nat} {A : SquareMatrix Canonical n} {hA : IsHermitian A}
    {μ : Rational} (P₁ P₂ : HalfLineProjection A hA μ) :
    P₁.proj = P₂.proj := by
  have h1 := (halfLineProjection_order_mul (_root_.le_refl μ) P₁ P₂).2
  have h2 := (halfLineProjection_order_mul (_root_.le_refl μ) P₂ P₁).1
  exact h1.symm.trans h2

/-- Constructive asymmetric Frobenius Davis–Kahan perturbation theorem (zero square roots):
if `P₀` and `P₁` are half-line projections of `A₀` and `A₁` at threshold `μ`, then
`(P₀.gap + P₁.gap) ^ 2 * Norm.matrix (P₁ - P₀) ≤ 2 * Norm.matrix (A₁ - A₀)`. -/
theorem halfLineProjection_davisKahan {n : Nat}
    {A₀ A₁ : SquareMatrix Canonical n} {hA₀ : IsHermitian A₀} {hA₁ : IsHermitian A₁}
    {μ : Rational}
    (P₀ : HalfLineProjection A₀ hA₀ μ) (P₁ : HalfLineProjection A₁ hA₁ μ) :
    (P₀.gap + P₁.gap) ^ 2 *
        Norm.matrix (SquareMatrix.Arithmetic.add P₁.proj (SquareMatrix.Arithmetic.neg P₀.proj)) ≤
      2 * Norm.matrix (SquareMatrix.Arithmetic.add A₁ (SquareMatrix.Arithmetic.neg A₀)) := by
  have hCross : ∀ (M₀ M₁ : SquareMatrix Canonical n) (hM₀ : IsHermitian M₀) (hM₁ : IsHermitian M₁)
      (Q₀ : HalfLineProjection M₀ hM₀ μ) (Q₁ : HalfLineProjection M₁ hM₁ μ),
      (Q₀.gap + Q₁.gap) ^ 2 * Norm.matrix (mul (complProj Q₁.proj) Q₀.proj) ≤
        Norm.matrix (SquareMatrix.Arithmetic.add M₁ (SquareMatrix.Arithmetic.neg M₀)) := by
    intro M₀ M₁ hM₀ hM₁ Q₀ Q₁
    let g := Q₀.gap + Q₁.gap
    have hgPos : 0 < g := add_pos_of_pos_of_nonneg_direct Q₀.gap_pos Q₁.gap_pos.le
    let X := mul (complProj Q₁.proj) Q₀.proj
    let B₀ := shiftHermitian M₀ μ
    let B₁ := shiftHermitian M₁ μ
    let Δ := SquareMatrix.Arithmetic.add M₁ (SquareMatrix.Arithmetic.neg M₀)
    have hAdjQ0 : adjoint Q₀.proj = Q₀.proj := (isHermitian_iff_adjoint _).mp Q₀.hermitian
    have hAdjC1 : adjoint (complProj Q₁.proj) = complProj Q₁.proj :=
      (isHermitian_iff_adjoint _).mp (isHermitian_complProj Q₁.hermitian)
    have hDiffB : SquareMatrix.Arithmetic.add B₁ (SquareMatrix.Arithmetic.neg B₀) = Δ := by
      apply SquareMatrix.matrix_ext
      intro r c'
      dsimp only [B₀, B₁, Δ, shiftHermitian]
      rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply,
        SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply,
        SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply,
        SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply]
      ring1
    have hSylvester : SquareMatrix.Arithmetic.add (mul B₁ X) (SquareMatrix.Arithmetic.neg (mul X B₀)) =
        mul (complProj Q₁.proj) (mul Δ Q₀.proj) := by
      have hL1 : mul B₁ X = mul (complProj Q₁.proj) (mul B₁ Q₀.proj) := by
        dsimp only [X]
        rw [← Matrix.Multiplication.mul_assoc, shiftHermitian_commutes μ (commutes_complProj Q₁.commutes),
          Matrix.Multiplication.mul_assoc]
      have hL2 : mul X B₀ = mul (complProj Q₁.proj) (mul B₀ Q₀.proj) := by
        dsimp only [X]
        rw [Matrix.Multiplication.mul_assoc, ← shiftHermitian_commutes μ Q₀.commutes]
      rw [hL1, hL2, ← mat_mul_neg, ← SquareMatrix.Arithmetic.mul_add,
        ← mat_neg_mul, ← SquareMatrix.Arithmetic.add_mul, hDiffB]
    have hLower1 : Q₁.gap * Norm.matrix X ≤ (trace (mul (adjoint X) (mul B₁ X))).re := by
      rw [trace_adjoint_mul_mul_eq_col_quadForms, sumFin_re, norm_matrix_eq_sum_col_norm, ← sumFin_mul_left]
      apply sumFin_le
      intro j
      have hCol : matrixCol X j = matrixVector (complProj Q₁.proj) (matrixCol Q₀.proj j) :=
        matrixCol_mul (complProj Q₁.proj) Q₀.proj j
      rw [hCol]
      exact Q₁.pos_on_compl (matrixCol Q₀.proj j)
    have hLower2 : Q₀.gap * Norm.matrix X ≤ -(trace (mul (adjoint X) (mul X B₀))).re := by
      have hEq : trace (mul (adjoint X) (mul X B₀)) =
          trace (mul (adjoint (adjoint X)) (mul B₀ (adjoint X))) := by
        rw [adjoint_adjoint, trace_mul_comm (adjoint X), Matrix.Multiplication.mul_assoc]
      rw [hEq, trace_adjoint_mul_mul_eq_col_quadForms, sumFin_re, ← norm_matrix_adjoint X,
        norm_matrix_eq_sum_col_norm, ← sumFin_mul_left]
      have hNegLe : sumFin (fun j : Fin n => (quadraticForm B₀ (matrixCol (adjoint X) j)).re) ≤
          -(sumFin fun j : Fin n => Q₀.gap * Norm.vector (matrixCol (adjoint X) j)) := by
        rw [← sumFin_neg]
        apply sumFin_le
        intro j
        have hAdjX : adjoint X = mul Q₀.proj (complProj Q₁.proj) := by
          dsimp only [X]; rw [adjoint_mul, hAdjQ0, hAdjC1]
        have hCol : matrixCol (adjoint X) j = matrixVector Q₀.proj (matrixCol (complProj Q₁.proj) j) := by
          rw [hAdjX]; exact matrixCol_mul Q₀.proj (complProj Q₁.proj) j
        rw [hCol]
        exact Q₀.neg_on_range (matrixCol (complProj Q₁.proj) j)
      have hFlip := neg_le_neg_direct hNegLe
      have hDbl : -(-(sumFin fun j : Fin n => Q₀.gap * Norm.vector (matrixCol (adjoint X) j))) =
          sumFin fun j : Fin n => Q₀.gap * Norm.vector (matrixCol (adjoint X) j) := by ring1
      rw [hDbl] at hFlip
      exact hFlip
    have hLhsLower : g * Norm.matrix X ≤
        (trace (mul (adjoint X) (mul (complProj Q₁.proj) (mul Δ Q₀.proj)))).re := by
      rw [← hSylvester, SquareMatrix.Arithmetic.mul_add, mat_mul_neg,
        trace_add, trace_neg, Gaussian.Basic.add_re, Gaussian.Basic.neg_re]
      have hSum := add_le_add_direct hLower1 hLower2
      have hL : Q₁.gap * Norm.matrix X + Q₀.gap * Norm.matrix X = g * Norm.matrix X := by
        dsimp only [g]; ring1
      rw [hL] at hSum
      exact hSum
    have hSimplifyRhs : mul (adjoint X) (mul (complProj Q₁.proj) (mul Δ Q₀.proj)) =
        mul (adjoint X) (mul Δ Q₀.proj) := by
      have hLeft : mul (adjoint X) (complProj Q₁.proj) = adjoint X := by
        dsimp only [X]
        rw [adjoint_mul, hAdjQ0, hAdjC1, Matrix.Multiplication.mul_assoc, complProj_idempotent Q₁.idempotent]
      rw [← Matrix.Multiplication.mul_assoc, hLeft]
    rw [hSimplifyRhs] at hLhsLower
    have hYoung := trace_adjoint_mul_re_le_young g X (mul Δ Q₀.proj)
    have hScaled : 2 * g ^ 2 * Norm.matrix X ≤ g ^ 2 * Norm.matrix X + Norm.matrix (mul Δ Q₀.proj) := by
      have hMul := mul_le_mul_of_nonneg_left_direct hLhsLower (show (0 : Rational) ≤ 2 * g by
        exact mul_nonneg_direct (by decide +kernel) hgPos.le)
      have hL : 2 * g * (g * Norm.matrix X) = 2 * g ^ 2 * Norm.matrix X := by ring1
      rw [hL] at hMul
      exact hMul.trans hYoung
    have hSub : g ^ 2 * Norm.matrix X ≤ Norm.matrix (mul Δ Q₀.proj) := by
      have h := add_le_add_right_direct hScaled (-(g ^ 2 * Norm.matrix X))
      have hL : 2 * g ^ 2 * Norm.matrix X + -(g ^ 2 * Norm.matrix X) = g ^ 2 * Norm.matrix X := by ring1
      have hR : g ^ 2 * Norm.matrix X + Norm.matrix (mul Δ Q₀.proj) + -(g ^ 2 * Norm.matrix X) =
          Norm.matrix (mul Δ Q₀.proj) := by ring1
      rw [hL, hR] at h
      exact h
    exact hSub.trans (norm_mul_proj_le Δ Q₀.proj Q₀.hermitian Q₀.idempotent)
  have h1 := hCross A₀ A₁ hA₀ hA₁ P₀ P₁
  have h2 := hCross A₁ A₀ hA₁ hA₀ P₁ P₀
  have hNegDiff : SquareMatrix.Arithmetic.add A₀ (SquareMatrix.Arithmetic.neg A₁) =
      SquareMatrix.Arithmetic.neg (SquareMatrix.Arithmetic.add A₁ (SquareMatrix.Arithmetic.neg A₀)) := by
    apply SquareMatrix.matrix_ext
    intro r c'
    rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply,
      SquareMatrix.Arithmetic.neg_apply, SquareMatrix.Arithmetic.add_apply,
      SquareMatrix.Arithmetic.neg_apply]
    ring1
  have hGapSym : (P₁.gap + P₀.gap) ^ 2 = (P₀.gap + P₁.gap) ^ 2 := by ring1
  rw [hNegDiff, norm_matrix_neg, hGapSym] at h2
  have hSum := add_le_add_direct h2 h1
  rw [norm_proj_diff_eq P₀.proj P₁.proj P₀.hermitian P₀.idempotent P₁.hermitian]
  have hL : (P₀.gap + P₁.gap) ^ 2 * (Norm.matrix (mul (complProj P₀.proj) P₁.proj) +
        Norm.matrix (mul (complProj P₁.proj) P₀.proj)) =
      (P₀.gap + P₁.gap) ^ 2 * Norm.matrix (mul (complProj P₀.proj) P₁.proj) +
        (P₀.gap + P₁.gap) ^ 2 * Norm.matrix (mul (complProj P₁.proj) P₀.proj) := by ring1
  have hR : 2 * Norm.matrix (SquareMatrix.Arithmetic.add A₁ (SquareMatrix.Arithmetic.neg A₀)) =
      Norm.matrix (SquareMatrix.Arithmetic.add A₁ (SquareMatrix.Arithmetic.neg A₀)) +
        Norm.matrix (SquareMatrix.Arithmetic.add A₁ (SquareMatrix.Arithmetic.neg A₀)) := by ring1
  rw [hL, hR]
  exact hSum

/-- Quadratic form of a Hermitian projection `P` equals `Norm.vector (matrixVector P v)`. -/
theorem quadraticForm_projection_re {n : Nat} {P : SquareMatrix Canonical n}
    (hH : IsHermitian P) (hI : mul P P = P) (v : Data.Vector Canonical n) :
    (quadraticForm P v).re = Norm.vector (matrixVector P v) := by
  have hAdj : adjoint P = P := (isHermitian_iff_adjoint P).mp hH
  have hEq : quadraticForm P v = Vector.Dot.dot (conjugateVector (matrixVector P v)) (matrixVector P v) := by
    have h1 : quadraticForm P v =
        Vector.Dot.dot (vectorMatrix (conjugateVector v) (adjoint P)) (matrixVector P v) := by
      unfold quadraticForm
      conv_lhs => rw [← hI, matrixVector_mul]
      rw [← dot_vectorMatrix_matrixVector, hAdj]
    rw [h1, ← conjugateVector_matrixVector]
  rw [hEq]
  unfold Vector.Dot.dot Norm.vector
  rw [sumFin_re]
  apply sumFin_congr
  intro i
  rw [conjugateVector_apply, Gaussian.Basic.mul_re, Gaussian.Norm.Basic.normSq]
  change (matrixVector P v i).re * (matrixVector P v i).re -
      (-(matrixVector P v i).im) * (matrixVector P v i).im =
    (matrixVector P v i).re ^ 2 + (matrixVector P v i).im ^ 2
  ring1

/-- Rank conservation: for any `HalfLineProjection A hA μ`, `posInertia(P.proj) = negInertiaAt A hA μ`. -/
theorem halfLineProjection_rank_eq_negInertia {n : Nat} {A : SquareMatrix Canonical n}
    {hA : IsHermitian A} {μ : Rational} (P : HalfLineProjection A hA μ) :
    (Diagonalization.build P.proj P.hermitian).signCounts.positive = negInertiaAt A hA μ := by
  let B := shiftHermitian A μ
  have hB := isHermitian_shiftHermitian hA μ
  have hAdjP : adjoint P.proj = P.proj := (isHermitian_iff_adjoint _).mp P.hermitian
  have hAdjC : adjoint (complProj P.proj) = complProj P.proj :=
    (isHermitian_iff_adjoint _).mp (isHermitian_complProj P.hermitian)
  have hSplitQ (v : Data.Vector Canonical n) :
      (quadraticForm B v).re =
        (quadraticForm B (matrixVector P.proj v)).re +
          (quadraticForm B (matrixVector (complProj P.proj) v)).re := by
    have hMatSplit : B = SquareMatrix.Arithmetic.add
        (mul (adjoint P.proj) (mul B P.proj))
        (mul (adjoint (complProj P.proj)) (mul B (complProj P.proj))) := by
      rw [hAdjP, hAdjC, shiftHermitian_commutes μ P.commutes,
        shiftHermitian_commutes μ (commutes_complProj P.commutes),
        ← Matrix.Multiplication.mul_assoc, ← Matrix.Multiplication.mul_assoc,
        P.idempotent, complProj_idempotent P.idempotent, ← SquareMatrix.Arithmetic.add_mul]
      have hSum : SquareMatrix.Arithmetic.add P.proj (complProj P.proj) =
          scaleIdentity (n := n) (1 : Canonical) := by
        apply SquareMatrix.matrix_ext
        intro r c
        unfold complProj
        rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.add_apply,
          SquareMatrix.Arithmetic.neg_apply]
        ring1
      rw [hSum, mul_id_left]
    conv_lhs => rw [hMatSplit]
    rw [quadraticForm_add, Gaussian.Basic.add_re]
    have h1 : quadraticForm (mul (adjoint P.proj) (mul B P.proj)) v =
        quadraticForm B (matrixVector P.proj v) := by
      rw [← Matrix.Multiplication.mul_assoc]
      exact quadraticForm_congruence B P.proj v
    have h2 : quadraticForm (mul (adjoint (complProj P.proj)) (mul B (complProj P.proj))) v =
        quadraticForm B (matrixVector (complProj P.proj) v) := by
      rw [← Matrix.Multiplication.mul_assoc]
      exact quadraticForm_congruence B (complProj P.proj) v
    rw [h1, h2]
  let R : Rational := spectralRadiusBound B + P.gap
  have hRPos : 0 < R :=
    add_pos_of_pos_of_nonneg_direct (spectralRadiusBound_pos B) P.gap_pos.le
  have hRNorm : Norm.matrix B ≤ R ^ 2 := by
    have hLeR : spectralRadiusBound B ≤ R := by
      dsimp only [R]
      have h := add_le_add_direct (_root_.le_refl (spectralRadiusBound B)) P.gap_pos.le
      rw [add_zero] at h; exact h
    exact (norm_matrix_le_spectralRadiusBound_sq B).trans
      (pow_le_pow_direct (spectralRadiusBound_pos B).le hLeR 2)
  let Mlo : SquareMatrix Canonical n :=
    SquareMatrix.Arithmetic.add (SquareMatrix.Arithmetic.scale ⟨P.gap, 0⟩ (complProj P.proj))
      (SquareMatrix.Arithmetic.scale ⟨-R, 0⟩ P.proj)
  let Mhi : SquareMatrix Canonical n :=
    SquareMatrix.Arithmetic.add (SquareMatrix.Arithmetic.scale ⟨R, 0⟩ (complProj P.proj))
      (SquareMatrix.Arithmetic.scale ⟨-P.gap, 0⟩ P.proj)
  have hMloHerm : IsHermitian Mlo :=
    isHermitian_add_mat (isHermitian_scale_real (isHermitian_complProj P.hermitian) P.gap)
      (isHermitian_scale_real P.hermitian (-R))
  have hMhiHerm : IsHermitian Mhi :=
    isHermitian_add_mat (isHermitian_scale_real (isHermitian_complProj P.hermitian) R)
      (isHermitian_scale_real P.hermitian (-P.gap))
  have hQuadScale (s : Rational) (Q : SquareMatrix Canonical n) (v : Data.Vector Canonical n) :
      (quadraticForm (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ Q) v).re = s * (quadraticForm Q v).re := by
    have hEq : quadraticForm (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ Q) v =
        (⟨s, 0⟩ : Canonical) * quadraticForm Q v := by
      unfold quadraticForm Vector.Dot.dot
      rw [← sumFin_mul_left]
      apply sumFin_congr
      intro i
      rw [matrixVector_apply, matrixVector_apply]
      have hRow : sumFin (fun j => SquareMatrix.Arithmetic.scale ⟨s, 0⟩ Q i j * v j) =
          (⟨s, 0⟩ : Canonical) * sumFin (fun j => Q i j * v j) := by
        rw [← sumFin_mul_left]
        exact sumFin_congr fun j => by rw [SquareMatrix.Arithmetic.scale_apply]; ring1
      rw [hRow]; ring1
    rw [hEq, Gaussian.Basic.mul_re]
    change s * (quadraticForm Q v).re - 0 * (quadraticForm Q v).im = s * (quadraticForm Q v).re
    ring1
  have hLeLo : LoewnerLe Mlo B := by
    apply (loewnerLe_iff_quadraticForm_le Mlo B).mpr
    intro v
    rw [hSplitQ v]
    dsimp only [Mlo]
    rw [quadraticForm_add, Gaussian.Basic.add_re, hQuadScale, hQuadScale,
      quadraticForm_projection_re (isHermitian_complProj P.hermitian) (complProj_idempotent P.idempotent),
      quadraticForm_projection_re P.hermitian P.idempotent]
    have h1 := P.pos_on_compl v
    have h2 := (quadraticForm_re_abs_le_of_matrixNorm B hRPos.le hRNorm (matrixVector P.proj v)).1
    have hNeg : -R * Norm.vector (matrixVector P.proj v) = -(R * Norm.vector (matrixVector P.proj v)) := by ring1
    rw [hNeg]
    have hSum := add_le_add_direct h2 h1
    have hCommL : -(R * Norm.vector (matrixVector P.proj v)) +
        P.gap * Norm.vector (matrixVector (complProj P.proj) v) =
      P.gap * Norm.vector (matrixVector (complProj P.proj) v) +
        -(R * Norm.vector (matrixVector P.proj v)) := by ring1
    rw [hCommL] at hSum
    exact hSum
  have hLeHi : LoewnerLe B Mhi := by
    apply (loewnerLe_iff_quadraticForm_le B Mhi).mpr
    intro v
    rw [hSplitQ v]
    dsimp only [Mhi]
    rw [quadraticForm_add, Gaussian.Basic.add_re, hQuadScale, hQuadScale,
      quadraticForm_projection_re (isHermitian_complProj P.hermitian) (complProj_idempotent P.idempotent),
      quadraticForm_projection_re P.hermitian P.idempotent]
    have h1 := P.neg_on_range v
    have h2 := (quadraticForm_re_abs_le_of_matrixNorm B hRPos.le hRNorm (matrixVector (complProj P.proj) v)).2
    have hNeg : -P.gap * Norm.vector (matrixVector P.proj v) =
        -(P.gap * Norm.vector (matrixVector P.proj v)) := by ring1
    rw [hNeg]
    have hSum := add_le_add_direct h1 h2
    have hCommR : -(P.gap * Norm.vector (matrixVector P.proj v)) +
        R * Norm.vector (matrixVector (complProj P.proj) v) =
      R * Norm.vector (matrixVector (complProj P.proj) v) +
        -(P.gap * Norm.vector (matrixVector P.proj v)) := by ring1
    rw [hCommR] at hSum
    exact hSum
  have hNegLin (a b : Rational) (ha : 0 < a) (hb : 0 < b) :
      let M := SquareMatrix.Arithmetic.add (SquareMatrix.Arithmetic.scale ⟨a, 0⟩ (complProj P.proj))
        (SquareMatrix.Arithmetic.scale ⟨-b, 0⟩ P.proj)
      (Diagonalization.build M
        (isHermitian_add_mat (isHermitian_scale_real (isHermitian_complProj P.hermitian) a)
          (isHermitian_scale_real P.hermitian (-b)))).signCounts.negative =
        (Diagonalization.build P.proj P.hermitian).signCounts.positive := by
    intro M
    have hM := isHermitian_add_mat (isHermitian_scale_real (isHermitian_complProj P.hermitian) a)
      (isHermitian_scale_real P.hermitian (-b))
    have hMEq : M = SquareMatrix.Arithmetic.add (scaleIdentity (n := n) ⟨a, 0⟩)
        (SquareMatrix.Arithmetic.scale ⟨-(a + b), 0⟩ P.proj) := by
      apply SquareMatrix.matrix_ext
      intro r c
      dsimp only [M, complProj]
      rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.scale_apply,
        SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply,
        SquareMatrix.Arithmetic.scale_apply, SquareMatrix.Arithmetic.add_apply,
        SquareMatrix.Arithmetic.scale_apply, scaleIdentity_apply, scaleIdentity_apply]
      by_cases h : r = c
      · rw [ite_eq_left h, ite_eq_left h]
        apply Gaussian.Basic.ext
        · change a * (1 + -(P.proj r c).re) - 0 * (0 + -(P.proj r c).im) +
              ((-b) * (P.proj r c).re - 0 * (P.proj r c).im) =
            a + (-(a + b) * (P.proj r c).re - 0 * (P.proj r c).im)
          ring1
        · change a * (0 + -(P.proj r c).im) + 0 * (1 + -(P.proj r c).re) +
              ((-b) * (P.proj r c).im + 0 * (P.proj r c).re) =
            0 + (-(a + b) * (P.proj r c).im + 0 * (P.proj r c).re)
          ring1
      · rw [ite_eq_right h, ite_eq_right h]
        apply Gaussian.Basic.ext
        · change a * (0 + -(P.proj r c).re) - 0 * (0 + -(P.proj r c).im) +
              ((-b) * (P.proj r c).re - 0 * (P.proj r c).im) =
            0 + (-(a + b) * (P.proj r c).re - 0 * (P.proj r c).im)
          ring1
        · change a * (0 + -(P.proj r c).im) + 0 * (0 + -(P.proj r c).re) +
              ((-b) * (P.proj r c).im + 0 * (P.proj r c).re) =
            0 + (-(a + b) * (P.proj r c).im + 0 * (P.proj r c).re)
          ring1
    have hNegM_eq : (Diagonalization.build M hM).signCounts.negative =
        (Diagonalization.build (shiftHermitian P.proj (a / (a + b)))
          (isHermitian_shiftHermitian P.hermitian (a / (a + b)))).signCounts.positive := by
      have habPos : 0 < a + b := add_pos_of_pos_of_nonneg_direct ha hb.le
      have hNegScale : M = SquareMatrix.Arithmetic.scale ⟨-(a + b), 0⟩
          (shiftHermitian P.proj (a / (a + b))) := by
        rw [hMEq]
        apply SquareMatrix.matrix_ext
        intro r c
        unfold shiftHermitian
        rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.scale_apply,
          SquareMatrix.Arithmetic.scale_apply, SquareMatrix.Arithmetic.add_apply,
          SquareMatrix.Arithmetic.neg_apply, scaleIdentity_apply, scaleIdentity_apply]
        have hCancel : (a + b) * (a / (a + b)) = a := by
          have h1 := Rat.Fraction.Field.div_mul_cancel_of_ne a (a + b) (ne_of_gt habPos)
          have h2 : (a + b) * (a / (a + b)) = (a / (a + b)) * (a + b) := by ring1
          rw [h2]; exact h1
        by_cases h : r = c
        · rw [ite_eq_left h, ite_eq_left h]
          apply Gaussian.Basic.ext
          · change a + (-(a + b) * (P.proj r c).re - 0 * (P.proj r c).im) =
              -(a + b) * ((P.proj r c).re + -(a / (a + b))) - 0 * ((P.proj r c).im + -0)
            have hExp : -(a + b) * ((P.proj r c).re + -(a / (a + b))) =
                -(a + b) * (P.proj r c).re + (a + b) * (a / (a + b)) := by ring1
            rw [hExp, hCancel]; ring1
          · change 0 + (-(a + b) * (P.proj r c).im + 0 * (P.proj r c).re) =
              -(a + b) * ((P.proj r c).im + -0) + 0 * ((P.proj r c).re + -(a / (a + b)))
            ring1
        · rw [ite_eq_right h, ite_eq_right h]
          apply Gaussian.Basic.ext
          · change 0 + (-(a + b) * (P.proj r c).re - 0 * (P.proj r c).im) =
              -(a + b) * ((P.proj r c).re + -0) - 0 * ((P.proj r c).im + -0)
            ring1
          · change 0 + (-(a + b) * (P.proj r c).im + 0 * (P.proj r c).re) =
              -(a + b) * ((P.proj r c).im + -0) + 0 * ((P.proj r c).re + -0)
            ring1
      have hNegab : -(a + b) < 0 := by
        have h := neg_lt_neg_direct habPos
        rw [neg_zero] at h
        exact h
      have hSC := Diagonalization.signCounts_scale_neg (isHermitian_shiftHermitian P.hermitian (a / (a + b)))
        hNegab (Diagonalization.build (shiftHermitian P.proj (a / (a + b)))
          (isHermitian_shiftHermitian P.hermitian (a / (a + b))))
        (Diagonalization.build (SquareMatrix.Arithmetic.scale ⟨-(a + b), 0⟩
          (shiftHermitian P.proj (a / (a + b))))
          (isHermitian_scale_real (isHermitian_shiftHermitian P.hermitian (a / (a + b))) (-(a + b))))
      have hEqM := signCounts_eq_of_matrix_eq hNegScale hM
        (isHermitian_scale_real (isHermitian_shiftHermitian P.hermitian (a / (a + b))) (-(a + b)))
      exact (congrArg SignCounts.negative hEqM).trans (congrArg SignCounts.negative hSC)
    rw [hNegM_eq]
    have habPos : 0 < a + b := add_pos_of_pos_of_nonneg_direct ha hb.le
    let t : Rational := a / (a + b)
    have htPos : 0 < t := div_pos_direct ha habPos
    have htLt1 : t < 1 := by
      apply (div_lt_iff_pos habPos).mpr
      rw [one_mul]
      have h := add_lt_add_left_direct hb a
      rw [add_zero] at h
      exact h
    have hLeUp : LoewnerLe (shiftHermitian P.proj t) P.proj := by
      apply (loewnerLe_iff_quadraticForm_le _ _).mpr
      intro v
      dsimp only [shiftHermitian]
      rw [quadraticForm_add, quadraticForm_neg, Gaussian.Basic.add_re, Gaussian.Basic.neg_re,
        quadraticForm_scaleIdentity_re]
      have hNonneg : 0 ≤ t * Norm.vector v := mul_nonneg_direct htPos.le (Norm.vector_nonnegative v)
      have hSub := add_le_add_direct (_root_.le_refl (quadraticForm P.proj v).re) (neg_le_neg_direct hNonneg)
      rw [neg_zero, add_zero] at hSub
      exact hSub
    have hUp := posInertia_mono_of_loewnerLe (isHermitian_shiftHermitian P.hermitian t) P.hermitian hLeUp
    have hLow : (Diagonalization.build P.proj P.hermitian).signCounts.positive ≤
        (Diagonalization.build (shiftHermitian P.proj t)
          (isHermitian_shiftHermitian P.hermitian t)).signCounts.positive := by
      let dP := Diagonalization.build P.proj P.hermitian
      let dT := Diagonalization.build (shiftHermitian P.proj t) (isHermitian_shiftHermitian P.hermitian t)
      let fP : Fin n → Rational := fun i => (dP.diagonal i i).re
      let fT : Fin n → Rational := fun i => (dT.diagonal i i).re
      by_cases hBound : dP.signCounts.positive ≤ dT.signCounts.positive
      · exact hBound
      · have hWide : dT.signCounts.positive < dP.signCounts.positive := Nat.lt_of_not_ge hBound
        let embP : Rectangular Canonical n dP.signCounts.positive := SignCounts.positiveEmbedding fP
        let projT : Rectangular Canonical dT.signCounts.positive n := SignCounts.positiveProjection fT
        let mapMat := mul dT.basisInverse.inverse (mul P.proj dP.basis)
        let composite := Rectangular.mul projT (Rectangular.mul mapMat embP)
        let coords := NormalForm.computeWideKernel composite hWide
        have coordsNz : coords ≠ Vector.Basic.vectorOfFn (fun _ => 0) :=
          NormalForm.computeWideKernel_ne_zero composite hWide (by decide +kernel)
        let u := Rectangular.apply embP coords
        have uNz : u ≠ Vector.Basic.vectorOfFn (fun _ => 0) := by
          intro h0
          apply coordsNz
          apply SignCounts.positiveEmbedding_injective fP
          exact h0.trans (Rectangular.apply_zero embP).symm
        let v0 := matrixVector dP.basis u
        let v := matrixVector P.proj v0
        have hvNormPos : 0 < Norm.vector v := by
          rw [← quadraticForm_projection_re P.hermitian P.idempotent v0]
          have hEq : quadraticForm P.proj v0 = quadraticForm dP.diagonal u := by
            dsimp only [v0]
            rw [← quadraticForm_congruence, dP.congruence]
          rw [hEq]
          cases Matrix.Pivot.scanRow (fun i => u i) with
          | zero allZero =>
              exact (uNz (Vector.Basic.vector_ext fun i => by
                rw [Vector.Basic.vectorOfFn_apply]; exact allZero i)).elim
          | found idx hIdxNz =>
              have hPosIdx : 0 < (dP.diagonal idx idx).re := by
                cases SignCounts.positiveEmbedding_support fP coords idx with
                | inl hp => exact hp
                | inr hz => exact (hIdxNz hz).elim
              have uSupp : ∀ i, 0 ≤ (dP.diagonal i i).re ∨ u i = 0 := fun i =>
                match SignCounts.positiveEmbedding_support fP coords i with
                | Or.inl hp => Or.inl hp.le
                | Or.inr hz => Or.inr hz
              exact quadraticForm_diagonal_pos_support dP.diagonal_valid
                (dP.diagonal_entry_im_zero P.hermitian) u uSupp idx hPosIdx hIdxNz
        let w := matrixVector dT.basisInverse.inverse v
        have hKer := NormalForm.matrix_computeWideKernel composite hWide
        change Rectangular.apply (Rectangular.mul projT (Rectangular.mul mapMat embP)) coords = _ at hKer
        rw [Rectangular.apply_mul, Rectangular.apply_mul, ← matrixVector_eq_rectangular] at hKer
        have wEq : w = matrixVector mapMat u := by
          dsimp only [w, v, v0, mapMat]
          rw [matrixVector_mul, matrixVector_mul]
        rw [← wEq] at hKer
        have wSupp := SignCounts.positiveProjection_kernel_support fT w hKer
        have hQuadNonpos : (quadraticForm (shiftHermitian P.proj t) v).re ≤ 0 := by
          have hEqT : quadraticForm (shiftHermitian P.proj t) v = quadraticForm dT.diagonal w := by
            have hInvT := dT.inverse_congruence
            conv_lhs => rw [← hInvT]
            exact quadraticForm_congruence dT.diagonal dT.basisInverse.inverse v
          rw [hEqT]
          exact quadraticForm_diagonal_nonpos_support dT.diagonal_valid
            (dT.diagonal_entry_im_zero (isHermitian_shiftHermitian P.hermitian t)) w wSupp
        have hQuadPos : 0 < (quadraticForm (shiftHermitian P.proj t) v).re := by
          dsimp only [shiftHermitian]
          rw [quadraticForm_add, quadraticForm_neg, Gaussian.Basic.add_re, Gaussian.Basic.neg_re,
            quadraticForm_scaleIdentity_re, quadraticForm_projection_re P.hermitian P.idempotent]
          have hPv : matrixVector P.proj v = v := by
            dsimp only [v]; rw [← matrixVector_mul, P.idempotent]
          rw [hPv]
          have hId : Norm.vector v + -(t * Norm.vector v) = (1 - t) * Norm.vector v := by ring1
          rw [hId]
          exact mul_pos_direct (sub_pos_direct htLt1) hvNormPos
        exact (not_lt_of_ge hQuadNonpos hQuadPos).elim
    exact Nat.le_antisymm hUp hLow
  have hAntiLo := negInertia_anti_of_loewnerLe hMloHerm hB hLeLo
  have hAntiHi := negInertia_anti_of_loewnerLe hB hMhiHerm hLeHi
  have hEqLo := hNegLin P.gap R P.gap_pos hRPos
  have hEqHi := hNegLin R P.gap hRPos P.gap_pos
  have h1 : negInertiaAt A hA μ ≤ (Diagonalization.build P.proj P.hermitian).signCounts.positive :=
    hAntiLo.trans_eq hEqLo
  have h2 : (Diagonalization.build P.proj P.hermitian).signCounts.positive ≤ negInertiaAt A hA μ :=
    hEqHi ▸ hAntiHi
  exact Nat.le_antisymm h2 h1

/-- Trivial half-line projection `P = 0` below `-strictSpectralRadius A`. -/
@[expose] def halfLineProjection_zero_below_radius {n : Nat}
    (A : SquareMatrix Canonical n) (hA : IsHermitian A) :
    HalfLineProjection A hA (-strictSpectralRadius A) where
  proj := zeroMatrix n
  gap := spectralRadiusBound A
  gap_pos := spectralRadiusBound_pos A
  hermitian := fun _ _ => by unfold zeroMatrix; rw [matrixOfFn_apply, matrixOfFn_apply]; rfl
  idempotent := mul_zeroMatrix_left (zeroMatrix n)
  commutes := (mul_zeroMatrix_right A).trans (mul_zeroMatrix_left A).symm
  neg_on_range := fun v => by
    have hZ : matrixVector (zeroMatrix n) v = Vector.Basic.vectorOfFn fun _ => (0 : Canonical) := by
      apply Vector.Basic.vector_ext
      intro i
      rw [matrixVector_apply, Vector.Basic.vectorOfFn_apply]
      exact (sumFin_congr fun j => by unfold zeroMatrix; rw [matrixOfFn_apply]; ring1).trans sumFin_zero
    rw [hZ]
    have hNz : Norm.vector (Vector.Basic.vectorOfFn fun _ : Fin n => (0 : Canonical)) = 0 := by
      rw [Norm.vector_ofFn]
      exact (sumFin_congr fun _ => Gaussian.Norm.Basic.normSq_zero).trans sumFin_zero
    have hQz : quadraticForm (shiftHermitian A (-strictSpectralRadius A))
        (Vector.Basic.vectorOfFn fun _ : Fin n => (0 : Canonical)) = 0 := by
      unfold quadraticForm Vector.Dot.dot
      exact (sumFin_congr fun i => by
        rw [conjugateVector_apply, Vector.Basic.vectorOfFn_apply]
        have hc0 : conj (0 : Canonical) = 0 := rfl
        rw [hc0]; ring1).trans sumFin_zero
    rw [hNz, hQz]
    have hR : -(spectralRadiusBound A * 0) = 0 := by ring1
    rw [hR]
    exact _root_.le_refl (0 : Rational)
  pos_on_compl := fun v => by
    have hC : complProj (zeroMatrix n) = scaleIdentity (n := n) (1 : Canonical) := by
      apply SquareMatrix.matrix_ext
      intro r c
      unfold complProj zeroMatrix
      rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply, matrixOfFn_apply]
      ring1
    rw [hC, matrixVector_id]
    have hAbs := (quadraticForm_re_abs_le_of_matrixNorm A (spectralRadiusBound_pos A).le
      (norm_matrix_le_spectralRadiusBound_sq A) v).1
    unfold shiftHermitian
    rw [quadraticForm_add, quadraticForm_neg, Gaussian.Basic.add_re, Gaussian.Basic.neg_re,
      quadraticForm_scaleIdentity_re, strictSpectralRadius_eq_add A]
    have hAdd := add_le_add_right_direct hAbs ((spectralRadiusBound A + spectralRadiusBound A) * Norm.vector v)
    have hL : -(spectralRadiusBound A * Norm.vector v) +
        (spectralRadiusBound A + spectralRadiusBound A) * Norm.vector v =
        spectralRadiusBound A * Norm.vector v := by ring1
    have hR : (quadraticForm A v).re + (spectralRadiusBound A + spectralRadiusBound A) * Norm.vector v =
        (quadraticForm A v).re + -(-(spectralRadiusBound A + spectralRadiusBound A) * Norm.vector v) := by ring1
    rw [hL, hR] at hAdd
    exact hAdd

/-- Trivial half-line projection `P = I` above `strictSpectralRadius A`. -/
@[expose] def halfLineProjection_id_above_radius {n : Nat}
    (A : SquareMatrix Canonical n) (hA : IsHermitian A) :
    HalfLineProjection A hA (strictSpectralRadius A) where
  proj := scaleIdentity (n := n) (1 : Canonical)
  gap := spectralRadiusBound A
  gap_pos := spectralRadiusBound_pos A
  hermitian := Diagonalization.realScalarIdentity_hermitian 1
  idempotent := mul_id_right (scaleIdentity (n := n) (1 : Canonical))
  commutes := (mul_id_right A).trans (mul_id_left A).symm
  neg_on_range := fun v => by
    rw [matrixVector_id]
    have hAbs := (quadraticForm_re_abs_le_of_matrixNorm A (spectralRadiusBound_pos A).le
      (norm_matrix_le_spectralRadiusBound_sq A) v).2
    unfold shiftHermitian
    rw [quadraticForm_add, quadraticForm_neg, Gaussian.Basic.add_re, Gaussian.Basic.neg_re,
      quadraticForm_scaleIdentity_re, strictSpectralRadius_eq_add A]
    have hAdd := add_le_add_right_direct hAbs (-((spectralRadiusBound A + spectralRadiusBound A) * Norm.vector v))
    have hR : spectralRadiusBound A * Norm.vector v +
        -((spectralRadiusBound A + spectralRadiusBound A) * Norm.vector v) =
        -(spectralRadiusBound A * Norm.vector v) := by ring1
    rw [hR] at hAdd
    exact hAdd
  pos_on_compl := fun v => by
    have hC : complProj (scaleIdentity (n := n) (1 : Canonical)) = zeroMatrix n := by
      apply SquareMatrix.matrix_ext
      intro r c
      unfold complProj zeroMatrix
      rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply, matrixOfFn_apply]
      ring1
    rw [hC]
    have hZ : matrixVector (zeroMatrix n) v = Vector.Basic.vectorOfFn fun _ => (0 : Canonical) := by
      apply Vector.Basic.vector_ext
      intro i
      rw [matrixVector_apply, Vector.Basic.vectorOfFn_apply]
      exact (sumFin_congr fun j => by unfold zeroMatrix; rw [matrixOfFn_apply]; ring1).trans sumFin_zero
    rw [hZ]
    have hNz : Norm.vector (Vector.Basic.vectorOfFn fun _ : Fin n => (0 : Canonical)) = 0 := by
      rw [Norm.vector_ofFn]
      exact (sumFin_congr fun _ => Gaussian.Norm.Basic.normSq_zero).trans sumFin_zero
    have hQz : quadraticForm (shiftHermitian A (strictSpectralRadius A))
        (Vector.Basic.vectorOfFn fun _ : Fin n => (0 : Canonical)) = 0 := by
      unfold quadraticForm Vector.Dot.dot
      exact (sumFin_congr fun i => by
        rw [conjugateVector_apply, Vector.Basic.vectorOfFn_apply]
        have hc0 : conj (0 : Canonical) = 0 := rfl
        rw [hc0]; ring1).trans sumFin_zero
    rw [hNz, hQz]
    have hL : spectralRadiusBound A * 0 = 0 := by ring1
    rw [hL]
    exact _root_.le_refl (0 : Rational)

/-- Construct a `HalfLineProjection` directly for any diagonal Hermitian matrix `A`
whose diagonal entries are all strictly separated from `μ` by `gap > 0`. -/
@[expose] def HalfLineProjection.ofDiagonal {n : Nat} (A : SquareMatrix Canonical n)
    (hA : IsHermitian A) (hDiag : IsDiagonal A) (hReal : ∀ i, (A i i).im = 0)
    (μ gap : Rational) (hGapPos : 0 < gap)
    (hSep : ∀ i : Fin n, (A i i).re ≤ μ - gap ∨ μ + gap ≤ (A i i).re) :
    HalfLineProjection A hA μ :=
  let P : SquareMatrix Canonical n := matrixOfFn fun r c =>
    if r = c then (if (A r r).re < μ then (1 : Canonical) else 0) else 0
  have hPDiag : IsDiagonal P := fun r c hNe => by
    dsimp only [P]; rw [matrixOfFn_apply, ite_eq_right hNe]
  have hPHerm : IsHermitian P := fun r c => by
    dsimp only [P]; rw [matrixOfFn_apply, matrixOfFn_apply]
    by_cases h : r = c
    · subst h; rw [ite_eq_left rfl]
      by_cases hLt : (A r r).re < μ
      · rw [ite_eq_left hLt]; rfl
      · rw [ite_eq_right hLt]; rfl
    · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.symm)]; rfl
  have hPIdem : mul P P = P := by
    apply SquareMatrix.matrix_ext
    intro r c
    rw [Matrix.Multiplication.mul_apply]
    dsimp only [P]
    rw [matrixOfFn_apply]
    have hTerm : sumFin (fun k : Fin n =>
        (matrixOfFn fun i j => if i = j then (if (A i i).re < μ then (1 : Canonical) else 0) else 0) r k *
        (matrixOfFn fun i j => if i = j then (if (A i i).re < μ then (1 : Canonical) else 0) else 0) k c) =
        sumFin (fun k : Fin n =>
          if k = r then (if r = c then (if (A r r).re < μ then (1 : Canonical) else 0) else 0) else 0) := by
      apply sumFin_congr
      intro k
      rw [matrixOfFn_apply, matrixOfFn_apply]
      by_cases hkr : k = r
      · subst hkr
        rw [ite_eq_left rfl]
        by_cases hrc : k = c
        · subst hrc
          rw [ite_eq_left rfl, ite_eq_left rfl]
          by_cases hLt : (A k k).re < μ
          · rw [ite_eq_left hLt]; ring1
          · rw [ite_eq_right hLt]; ring1
        · rw [ite_eq_right hrc, ite_eq_left rfl]; ring1
      · rw [ite_eq_right (fun h => hkr h.symm), ite_eq_right hkr]; ring1
    rw [hTerm, sumFin_ite_eq r]
  have hPComm : mul A P = mul P A := by
    apply SquareMatrix.matrix_ext
    intro r c
    rw [Matrix.Multiplication.mul_apply, Matrix.Multiplication.mul_apply]
    have hL : sumFin (fun k : Fin n => A r k * P k c) =
        sumFin (fun k : Fin n => if k = r then A r r * P r c else 0) := by
      apply sumFin_congr
      intro k
      by_cases hkr : k = r
      · subst hkr; rw [ite_eq_left rfl]
      · rw [ite_eq_right hkr, hDiag r k (fun h => hkr h.symm)]; ring1
    have hR : sumFin (fun k : Fin n => P r k * A k c) =
        sumFin (fun k : Fin n => if k = c then P r c * A c c else 0) := by
      apply sumFin_congr
      intro k
      by_cases hkc : k = c
      · subst hkc; rw [ite_eq_left rfl]
      · rw [ite_eq_right hkc, hDiag k c hkc]; ring1
    rw [hL, hR, sumFin_ite_eq r, sumFin_ite_eq c]
    by_cases hrc : r = c
    · subst hrc; ring1
    · rw [hPDiag r c hrc]; ring1
  { proj := P
    gap := gap
    gap_pos := hGapPos
    hermitian := hPHerm
    idempotent := hPIdem
    commutes := hPComm
    neg_on_range := fun v => by
      have hShiftDiag : IsDiagonal (shiftHermitian A μ) := fun r c hNe => by
        unfold shiftHermitian
        rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply,
          hDiag r c hNe, scaleIdentity_apply, ite_eq_right hNe]; ring1
      have hShiftReal : ∀ i, (shiftHermitian A μ i i).im = 0 := fun i => by
        unfold shiftHermitian
        rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply,
          scaleIdentity_apply, ite_eq_left rfl, Gaussian.Basic.add_im, Gaussian.Basic.neg_im, hReal i]
        change (0 : Rational) + -(0 : Rational) = 0; ring1
      rw [quadraticForm_diagonal_re hShiftDiag hShiftReal]
      unfold Norm.vector
      rw [← sumFin_mul_left, ← sumFin_neg]
      apply sumFin_le
      intro i
      have hCoord : matrixVector P v i = if (A i i).re < μ then v i else 0 := by
        rw [matrixVector_apply]
        have hEq : sumFin (fun j : Fin n => P i j * v j) =
            sumFin (fun j : Fin n => if j = i then (if (A i i).re < μ then v i else 0) else 0) := by
          apply sumFin_congr
          intro j
          by_cases hji : j = i
          · subst hji
            rw [ite_eq_left rfl]
            dsimp only [P]; rw [matrixOfFn_apply, ite_eq_left rfl]
            by_cases hLt : (A j j).re < μ
            · rw [ite_eq_left hLt, ite_eq_left hLt]; ring1
            · rw [ite_eq_right hLt, ite_eq_right hLt]; ring1
          · rw [ite_eq_right hji, hPDiag i j (fun h => hji h.symm)]; ring1
        rw [hEq, sumFin_ite_eq i]
      rw [hCoord]
      by_cases hLt : (A i i).re < μ
      · rw [ite_eq_left hLt]
        have hEntryRe : (shiftHermitian A μ i i).re = (A i i).re - μ := by
          unfold shiftHermitian
          rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply,
            scaleIdentity_apply, ite_eq_left rfl, Gaussian.Basic.add_re, Gaussian.Basic.neg_re]
          change (A i i).re + -μ = (A i i).re - μ; ring1
        have hLeNegGap : (A i i).re - μ ≤ -gap := by
          cases hSep i with
          | inl h1 =>
              have h := add_le_add_right_direct h1 (-μ)
              have hL : (A i i).re + -μ = (A i i).re - μ := by ring1
              have hR : μ - gap + -μ = -gap := by ring1
              rw [hL, hR] at h; exact h
          | inr h2 =>
              have hGt : μ < (A i i).re := by
                have h := add_lt_add_left_direct hGapPos μ
                rw [add_zero] at h
                exact lt_of_lt_of_le h h2
              exact (not_lt_of_ge hGt.le hLt).elim
        rw [hEntryRe]
        have hNSq : (v i).normSq = Gaussian.Norm.Basic.normSq (v i) := by
          unfold Canonical.normSq Gaussian.Norm.Basic.normSq; ring1
        rw [hNSq]
        have hMul := mul_le_mul_of_nonneg_right_direct hLeNegGap (Gaussian.Norm.Basic.normSq_nonneg (v i))
        have hEqR : -gap * Gaussian.Norm.Basic.normSq (v i) =
            -(gap * Gaussian.Norm.Basic.normSq (v i)) := by ring1
        rw [hEqR] at hMul
        exact hMul
      · rw [ite_eq_right hLt]
        have hNSq0 : (0 : Canonical).normSq = 0 := by decide +kernel
        rw [hNSq0, Gaussian.Norm.Basic.normSq_zero]
        have hL : (shiftHermitian A μ i i).re * 0 = 0 := by ring1
        have hR : -(gap * 0) = 0 := by ring1
        rw [hL, hR]
    pos_on_compl := fun v => by
      have hShiftDiag : IsDiagonal (shiftHermitian A μ) := fun r c hNe => by
        unfold shiftHermitian
        rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply,
          hDiag r c hNe, scaleIdentity_apply, ite_eq_right hNe]; ring1
      have hShiftReal : ∀ i, (shiftHermitian A μ i i).im = 0 := fun i => by
        unfold shiftHermitian
        rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply,
          scaleIdentity_apply, ite_eq_left rfl, Gaussian.Basic.add_im, Gaussian.Basic.neg_im, hReal i]
        change (0 : Rational) + -(0 : Rational) = 0; ring1
      rw [quadraticForm_diagonal_re hShiftDiag hShiftReal]
      unfold Norm.vector
      rw [← sumFin_mul_left]
      apply sumFin_le
      intro i
      have hCoord : matrixVector (complProj P) v i = if (A i i).re < μ then 0 else v i := by
        rw [matrixVector_apply]
        have hEq : sumFin (fun j : Fin n => complProj P i j * v j) =
            sumFin (fun j : Fin n => if j = i then (if (A i i).re < μ then 0 else v i) else 0) := by
          apply sumFin_congr
          intro j
          unfold complProj
          rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply, scaleIdentity_apply]
          by_cases hji : j = i
          · subst hji
            rw [ite_eq_left rfl, ite_eq_left rfl]
            dsimp only [P]; rw [matrixOfFn_apply, ite_eq_left rfl]
            by_cases hLt : (A j j).re < μ
            · rw [ite_eq_left hLt, ite_eq_left hLt]; ring1
            · rw [ite_eq_right hLt, ite_eq_right hLt]; ring1
          · rw [ite_eq_right hji, ite_eq_right (fun h => hji h.symm), hPDiag i j (fun h => hji h.symm)]; ring1
        rw [hEq, sumFin_ite_eq i]
      rw [hCoord]
      by_cases hLt : (A i i).re < μ
      · rw [ite_eq_left hLt]
        have hNSq0 : (0 : Canonical).normSq = 0 := by decide +kernel
        rw [hNSq0, Gaussian.Norm.Basic.normSq_zero]
        have hL : gap * 0 = 0 := by ring1
        have hR : (shiftHermitian A μ i i).re * 0 = 0 := by ring1
        rw [hL, hR]
      · rw [ite_eq_right hLt]
        have hEntryRe : (shiftHermitian A μ i i).re = (A i i).re - μ := by
          unfold shiftHermitian
          rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply,
            scaleIdentity_apply, ite_eq_left rfl, Gaussian.Basic.add_re, Gaussian.Basic.neg_re]
          change (A i i).re + -μ = (A i i).re - μ; ring1
        have hGeGap : gap ≤ (A i i).re - μ := by
          cases hSep i with
          | inl h1 =>
              have h2 : μ - gap < μ := by
                have h := add_lt_add_left_direct hGapPos (μ - gap)
                have hL : μ - gap + 0 = μ - gap := by ring1
                have hR : μ - gap + gap = μ := by ring1
                rw [hL, hR] at h
                exact h
              exact (hLt (lt_of_le_of_lt h1 h2)).elim
          | inr h2 =>
              have h := add_le_add_right_direct h2 (-μ)
              have hL : μ + gap + -μ = gap := by ring1
              have hR : (A i i).re + -μ = (A i i).re - μ := by ring1
              rw [hL, hR] at h; exact h
        rw [hEntryRe]
        have hNSq : (v i).normSq = Gaussian.Norm.Basic.normSq (v i) := by
          unfold Canonical.normSq Gaussian.Norm.Basic.normSq; ring1
        rw [hNSq]
        exact mul_le_mul_of_nonneg_right_direct hGeGap (Gaussian.Norm.Basic.normSq_nonneg (v i)) }

/-- Certify any rational Hermitian idempotent commuting matrix `P` into a `HalfLineProjection`
using two decidable Loewner checks (`negInertia = 0`). -/
@[expose] def HalfLineProjection.ofCertifiedMatrix {n : Nat}
    (A : SquareMatrix Canonical n) (hA : IsHermitian A) (μ gap : Rational) (hGapPos : 0 < gap)
    (P : SquareMatrix Canonical n) (hHerm : IsHermitian P) (hIdem : mul P P = P)
    (hComm : mul A P = mul P A)
    (hNegLoewner : LoewnerLe (mul P (mul (shiftHermitian A μ) P))
      (SquareMatrix.Arithmetic.scale ⟨-gap, 0⟩ P))
    (hPosLoewner : LoewnerLe (SquareMatrix.Arithmetic.scale ⟨gap, 0⟩ (complProj P))
      (mul (complProj P) (mul (shiftHermitian A μ) (complProj P)))) :
    HalfLineProjection A hA μ where
  proj := P
  gap := gap
  gap_pos := hGapPos
  hermitian := hHerm
  idempotent := hIdem
  commutes := hComm
  neg_on_range := fun v => by
    have hAdjP : adjoint P = P := (isHermitian_iff_adjoint P).mp hHerm
    have hL := (loewnerLe_iff_quadraticForm_le _ _).mp hNegLoewner v
    have hCong : quadraticForm (mul P (mul (shiftHermitian A μ) P)) v =
        quadraticForm (shiftHermitian A μ) (matrixVector P v) := by
      have hAssoc : mul P (mul (shiftHermitian A μ) P) = mul (mul (adjoint P) (shiftHermitian A μ)) P := by
        rw [hAdjP, Matrix.Multiplication.mul_assoc]
      rw [hAssoc]
      exact quadraticForm_congruence (shiftHermitian A μ) P v
    have hScale : (quadraticForm (SquareMatrix.Arithmetic.scale ⟨-gap, 0⟩ P) v).re =
        -(gap * Norm.vector (matrixVector P v)) := by
      have hEq : quadraticForm (SquareMatrix.Arithmetic.scale ⟨-gap, 0⟩ P) v =
          (⟨-gap, 0⟩ : Canonical) * quadraticForm P v := by
        unfold quadraticForm Vector.Dot.dot
        rw [← sumFin_mul_left]
        apply sumFin_congr
        intro i
        rw [matrixVector_apply, matrixVector_apply]
        have hRow : sumFin (fun j => SquareMatrix.Arithmetic.scale ⟨-gap, 0⟩ P i j * v j) =
            (⟨-gap, 0⟩ : Canonical) * sumFin (fun j => P i j * v j) := by
          rw [← sumFin_mul_left]
          exact sumFin_congr fun j => by rw [SquareMatrix.Arithmetic.scale_apply]; ring1
        rw [hRow]; ring1
      rw [hEq, Gaussian.Basic.mul_re, quadraticForm_projection_re hHerm hIdem]
      change -gap * Norm.vector (matrixVector P v) - 0 * (quadraticForm P v).im = _
      ring1
    rw [hCong, hScale] at hL
    exact hL
  pos_on_compl := fun v => by
    have hAdjC : adjoint (complProj P) = complProj P :=
      (isHermitian_iff_adjoint _).mp (isHermitian_complProj hHerm)
    have hL := (loewnerLe_iff_quadraticForm_le _ _).mp hPosLoewner v
    have hCong : quadraticForm (mul (complProj P) (mul (shiftHermitian A μ) (complProj P))) v =
        quadraticForm (shiftHermitian A μ) (matrixVector (complProj P) v) := by
      have hAssoc : mul (complProj P) (mul (shiftHermitian A μ) (complProj P)) =
          mul (mul (adjoint (complProj P)) (shiftHermitian A μ)) (complProj P) := by
        rw [hAdjC, Matrix.Multiplication.mul_assoc]
      rw [hAssoc]
      exact quadraticForm_congruence (shiftHermitian A μ) (complProj P) v
    have hScale : (quadraticForm (SquareMatrix.Arithmetic.scale ⟨gap, 0⟩ (complProj P)) v).re =
        gap * Norm.vector (matrixVector (complProj P) v) := by
      have hEq : quadraticForm (SquareMatrix.Arithmetic.scale ⟨gap, 0⟩ (complProj P)) v =
          (⟨gap, 0⟩ : Canonical) * quadraticForm (complProj P) v := by
        unfold quadraticForm Vector.Dot.dot
        rw [← sumFin_mul_left]
        apply sumFin_congr
        intro i
        rw [matrixVector_apply, matrixVector_apply]
        have hRow : sumFin (fun j => SquareMatrix.Arithmetic.scale ⟨gap, 0⟩ (complProj P) i j * v j) =
            (⟨gap, 0⟩ : Canonical) * sumFin (fun j => complProj P i j * v j) := by
          rw [← sumFin_mul_left]
          exact sumFin_congr fun j => by rw [SquareMatrix.Arithmetic.scale_apply]; ring1
        rw [hRow]; ring1
      rw [hEq, Gaussian.Basic.mul_re,
        quadraticForm_projection_re (isHermitian_complProj hHerm) (complProj_idempotent hIdem)]
      change gap * Norm.vector (matrixVector (complProj P) v) - 0 * (quadraticForm (complProj P) v).im = _
      ring1
    rw [hCong, hScale] at hL
    exact hL

/-! ## 3. Cluster spectral projections `P_Σ = P_{< μ_+} - P_{< μ_-}` -/

set_option genInjectivity false in
/-- Exact spectral projection onto a separated eigenvalue cluster `Σ ⊂ (lower, upper)`
built as the difference `P_{< upper} - P_{< lower}` of two half-line projections. -/
structure ClusterProjection {n : Nat} (A : SquareMatrix Canonical n) (hA : IsHermitian A)
    (cand : EigenvalueCandidate) : Type where
  /-- Certified eigenvalue enclosure witness for `cand`. -/
  witness : EigenvalueWitness A hA cand
  /-- Half-line projection `P_{< lower}`. -/
  lowerProj : HalfLineProjection A hA cand.lower
  /-- Half-line projection `P_{< upper}`. -/
  upperProj : HalfLineProjection A hA cand.upper

constructive_injectivity ClusterProjection

namespace ClusterProjection

/-- The cluster spectral projection matrix `P_Σ = P_{< upper} - P_{< lower}`. -/
@[expose] def proj {n : Nat} {A : SquareMatrix Canonical n} {hA : IsHermitian A}
    {cand : EigenvalueCandidate} (C : ClusterProjection A hA cand) : SquareMatrix Canonical n :=
  SquareMatrix.Arithmetic.add C.upperProj.proj (SquareMatrix.Arithmetic.neg C.lowerProj.proj)

/-- `P_Σ^* = P_Σ`. -/
theorem hermitian {n : Nat} {A : SquareMatrix Canonical n} {hA : IsHermitian A}
    {cand : EigenvalueCandidate} (C : ClusterProjection A hA cand) :
    IsHermitian C.proj :=
  isHermitian_sub C.upperProj.hermitian C.lowerProj.hermitian

/-- `P_Σ^2 = P_Σ`. -/
theorem idempotent {n : Nat} {A : SquareMatrix Canonical n} {hA : IsHermitian A}
    {cand : EigenvalueCandidate} (C : ClusterProjection A hA cand) :
    mul C.proj C.proj = C.proj := by
  have hOrd := halfLineProjection_order_mul C.witness.ordered.le C.lowerProj C.upperProj
  unfold proj
  rw [SquareMatrix.Arithmetic.add_mul, SquareMatrix.Arithmetic.mul_add, SquareMatrix.Arithmetic.mul_add,
    mat_neg_mul, mat_mul_neg, mat_mul_neg, mat_neg_mul,
    C.upperProj.idempotent, C.lowerProj.idempotent, hOrd.1, hOrd.2]
  apply SquareMatrix.matrix_ext
  intro r c
  rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.add_apply,
    SquareMatrix.Arithmetic.neg_apply, SquareMatrix.Arithmetic.neg_apply,
    SquareMatrix.Arithmetic.neg_apply]
  ring1

/-- `A P_Σ = P_Σ A`. -/
theorem commutes {n : Nat} {A : SquareMatrix Canonical n} {hA : IsHermitian A}
    {cand : EigenvalueCandidate} (C : ClusterProjection A hA cand) :
    mul A C.proj = mul C.proj A := by
  unfold proj
  rw [SquareMatrix.Arithmetic.mul_add, SquareMatrix.Arithmetic.add_mul,
    mat_mul_neg, mat_neg_mul, C.upperProj.commutes, C.lowerProj.commutes]

/-- Pairwise orthogonality: for any two disjoint clusters (`cand₁.upper ≤ cand₂.lower`),
`P_{Σ₁} P_{Σ₂} = 0` and `P_{Σ₂} P_{Σ₁} = 0`. -/
theorem pairwise_orthogonal {n : Nat} {A : SquareMatrix Canonical n} {hA : IsHermitian A}
    {cand₁ cand₂ : EigenvalueCandidate} (hSep : cand₁.upper ≤ cand₂.lower)
    (C₁ : ClusterProjection A hA cand₁) (C₂ : ClusterProjection A hA cand₂) :
    mul C₁.proj C₂.proj = zeroMatrix n ∧ mul C₂.proj C₁.proj = zeroMatrix n := by
  have h1 := halfLineProjection_order_mul hSep C₁.upperProj C₂.lowerProj
  have h2 := halfLineProjection_order_mul (hSep.trans C₂.witness.ordered.le) C₁.upperProj C₂.upperProj
  have h3 := halfLineProjection_order_mul (C₁.witness.ordered.le.trans hSep) C₁.lowerProj C₂.lowerProj
  have h4 := halfLineProjection_order_mul
    ((C₁.witness.ordered.le.trans hSep).trans C₂.witness.ordered.le) C₁.lowerProj C₂.upperProj
  have h12 : mul C₁.proj C₂.proj = zeroMatrix n := by
    unfold proj zeroMatrix
    rw [SquareMatrix.Arithmetic.add_mul, SquareMatrix.Arithmetic.mul_add, SquareMatrix.Arithmetic.mul_add,
      mat_neg_mul, mat_mul_neg, mat_mul_neg, mat_neg_mul, h2.2, h1.2, h4.2, h3.2]
    apply SquareMatrix.matrix_ext
    intro r c
    rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.add_apply,
      SquareMatrix.Arithmetic.neg_apply, SquareMatrix.Arithmetic.neg_apply,
      SquareMatrix.Arithmetic.neg_apply, SquareMatrix.Arithmetic.neg_apply, matrixOfFn_apply]
    ring1
  have h21 : mul C₂.proj C₁.proj = zeroMatrix n := by
    have hAdj := congrArg adjoint h12
    rw [adjoint_mul, (isHermitian_iff_adjoint _).mp C₁.hermitian,
      (isHermitian_iff_adjoint _).mp C₂.hermitian] at hAdj
    have hAdj0 : adjoint (zeroMatrix n) = zeroMatrix n := by
      apply SquareMatrix.matrix_ext
      intro r c; rw [adjoint_apply, zeroMatrix, matrixOfFn_apply, matrixOfFn_apply]; rfl
    exact hAdj.trans hAdj0
  exact ⟨h12, h21⟩

/-- Rank conservation: the positive inertia (rank) of `P_Σ` equals `cand.multiplicity`. -/
theorem rank_eq_multiplicity {n : Nat} {A : SquareMatrix Canonical n} {hA : IsHermitian A}
    {cand : EigenvalueCandidate} (C : ClusterProjection A hA cand) :
    (Diagonalization.build C.proj C.hermitian).signCounts.positive = cand.multiplicity := by
  have hSubAdd : ∀ (X Y : SquareMatrix Canonical n) (hX : IsHermitian X) (hY : IsHermitian Y),
      (Diagonalization.build (SquareMatrix.Arithmetic.add X Y) (isHermitian_add_mat hX hY)).signCounts.positive ≤
        (Diagonalization.build X hX).signCounts.positive + (Diagonalization.build Y hY).signCounts.positive := by
    intro X Y hX hY
    let dX := Diagonalization.build X hX
    let dY := Diagonalization.build Y hY
    let dXY := Diagonalization.build (SquareMatrix.Arithmetic.add X Y) (isHermitian_add_mat hX hY)
    by_cases hLe : dXY.signCounts.positive ≤ dX.signCounts.positive + dY.signCounts.positive
    · exact hLe
    · have hWide : dX.signCounts.positive + dY.signCounts.positive < dXY.signCounts.positive :=
        Nat.lt_of_not_ge hLe
      let fX : Fin n → Rational := fun i => (dX.diagonal i i).re
      let fY : Fin n → Rational := fun i => (dY.diagonal i i).re
      let fXY : Fin n → Rational := fun i => (dXY.diagonal i i).re
      let pX : Nat := (SignCounts.ofFamily fX).positive
      let pY : Nat := (SignCounts.ofFamily fY).positive
      let pXY : Nat := (SignCounts.ofFamily fXY).positive
      have hWide' : pX + pY < pXY := hWide
      let embXY := SignCounts.positiveEmbedding fXY
      let projX := SignCounts.positiveProjection fX
      let projY := SignCounts.positiveProjection fY
      let mapX := Rectangular.mul projX (Rectangular.mul (mul dX.basisInverse.inverse dXY.basis) embXY)
      let mapY := Rectangular.mul projY (Rectangular.mul (mul dY.basisInverse.inverse dXY.basis) embXY)
      let stacked : Rectangular Canonical (pX + pY) pXY :=
        Rectangular.ofFn fun r c =>
          if hr : r.val < pX then mapX ⟨r.val, hr⟩ c
          else mapY ⟨r.val - pX, by have hGe := Nat.le_of_not_lt hr; have hrl := r.isLt; omega0⟩ c
      let coords := NormalForm.computeWideKernel stacked hWide'
      have coordsNz : coords ≠ Vector.Basic.vectorOfFn (fun _ => 0) :=
        NormalForm.computeWideKernel_ne_zero stacked hWide' (by decide +kernel)
      let u := Rectangular.apply embXY coords
      have uNz : u ≠ Vector.Basic.vectorOfFn (fun _ => 0) := by
        intro h0
        apply coordsNz
        apply SignCounts.positiveEmbedding_injective fXY
        exact h0.trans (Rectangular.apply_zero embXY).symm
      let v := matrixVector dXY.basis u
      have hKer := NormalForm.matrix_computeWideKernel stacked hWide'
      have hKerX : Rectangular.apply projX (matrixVector dX.basisInverse.inverse v) =
          Vector.Basic.vectorOfFn fun _ => (0 : Canonical) := by
        apply Vector.Basic.vector_ext
        intro r
        rw [Vector.Basic.vectorOfFn_apply]
        have hRow := congrArg (fun vec : Data.Vector Canonical (pX + pY) =>
          vec ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right _ _)⟩) hKer
        have hAt := Rectangular.apply_at stacked coords ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right _ _)⟩
        have hZ0 : (Vector.Basic.vectorOfFn fun _ : Fin (pX + pY) => (0 : Canonical))
            ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right _ _)⟩ = 0 :=
          Vector.Basic.vectorOfFn_apply _ _
        have hSum0 : sumFin (fun c =>
            stacked ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right _ _)⟩ c * coords c) = 0 :=
          hAt.symm.trans (hRow.trans hZ0)
        have hEqRow : sumFin (fun c => stacked ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right _ _)⟩ c * coords c) =
            Rectangular.apply mapX coords r := by
          rw [Rectangular.apply_at]
          apply sumFin_congr
          intro c
          dsimp only [stacked]
          rw [Rectangular.ofFn_apply, dite_eq_left r.isLt]
        rw [hEqRow] at hSum0
        dsimp only [mapX] at hSum0
        rw [Rectangular.apply_mul, Rectangular.apply_mul, ← matrixVector_eq_rectangular] at hSum0
        have hV : matrixVector (mul dX.basisInverse.inverse dXY.basis) u =
            matrixVector dX.basisInverse.inverse v := by
          dsimp only [v]; rw [matrixVector_mul]
        rw [hV] at hSum0
        exact hSum0
      have hKerY : Rectangular.apply projY (matrixVector dY.basisInverse.inverse v) =
          Vector.Basic.vectorOfFn fun _ => (0 : Canonical) := by
        apply Vector.Basic.vector_ext
        intro r
        rw [Vector.Basic.vectorOfFn_apply]
        have hrIdx : pX + r.val < pX + pY := Nat.add_lt_add_left r.isLt _
        have hRow := congrArg (fun vec : Data.Vector Canonical (pX + pY) => vec ⟨pX + r.val, hrIdx⟩) hKer
        have hAt := Rectangular.apply_at stacked coords ⟨pX + r.val, hrIdx⟩
        have hZ0 : (Vector.Basic.vectorOfFn fun _ : Fin (pX + pY) => (0 : Canonical)) ⟨pX + r.val, hrIdx⟩ = 0 :=
          Vector.Basic.vectorOfFn_apply _ _
        have hSum0 : sumFin (fun c => stacked ⟨pX + r.val, hrIdx⟩ c * coords c) = 0 :=
          hAt.symm.trans (hRow.trans hZ0)
        have hEqRow : sumFin (fun c => stacked ⟨pX + r.val, hrIdx⟩ c * coords c) =
            Rectangular.apply mapY coords r := by
          rw [Rectangular.apply_at]
          apply sumFin_congr
          intro c
          dsimp only [stacked]
          rw [Rectangular.ofFn_apply, dite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _))]
          have hSubEq : (⟨pX + r.val - pX, by have hrl := r.isLt; omega0⟩ : Fin pY) = r :=
            Fin.ext (Nat.add_sub_cancel_left _ _)
          rw [hSubEq]
        rw [hEqRow] at hSum0
        dsimp only [mapY] at hSum0
        rw [Rectangular.apply_mul, Rectangular.apply_mul, ← matrixVector_eq_rectangular] at hSum0
        have hV : matrixVector (mul dY.basisInverse.inverse dXY.basis) u =
            matrixVector dY.basisInverse.inverse v := by
          dsimp only [v]; rw [matrixVector_mul]
        rw [hV] at hSum0
        exact hSum0
      have hQX : (quadraticForm X v).re ≤ 0 := by
        have hEqX : quadraticForm X v = quadraticForm dX.diagonal (matrixVector dX.basisInverse.inverse v) := by
          conv_lhs => rw [← dX.inverse_congruence]
          exact quadraticForm_congruence dX.diagonal dX.basisInverse.inverse v
        rw [hEqX]
        exact quadraticForm_diagonal_nonpos_support dX.diagonal_valid (dX.diagonal_entry_im_zero hX) _
          (SignCounts.positiveProjection_kernel_support fX _ hKerX)
      have hQY : (quadraticForm Y v).re ≤ 0 := by
        have hEqY : quadraticForm Y v = quadraticForm dY.diagonal (matrixVector dY.basisInverse.inverse v) := by
          conv_lhs => rw [← dY.inverse_congruence]
          exact quadraticForm_congruence dY.diagonal dY.basisInverse.inverse v
        rw [hEqY]
        exact quadraticForm_diagonal_nonpos_support dY.diagonal_valid (dY.diagonal_entry_im_zero hY) _
          (SignCounts.positiveProjection_kernel_support fY _ hKerY)
      have hQXY : 0 < (quadraticForm (SquareMatrix.Arithmetic.add X Y) v).re := by
        have hEqXY : quadraticForm (SquareMatrix.Arithmetic.add X Y) v = quadraticForm dXY.diagonal u := by
          dsimp only [v]; rw [← quadraticForm_congruence, dXY.congruence]
        rw [hEqXY]
        cases Matrix.Pivot.scanRow (fun i => u i) with
        | zero allZero =>
            exact (uNz (Vector.Basic.vector_ext fun i => by
              rw [Vector.Basic.vectorOfFn_apply]; exact allZero i)).elim
        | found idx hIdxNz =>
            have hPosIdx : 0 < (dXY.diagonal idx idx).re := by
              cases SignCounts.positiveEmbedding_support fXY coords idx with
              | inl hp => exact hp
              | inr hz => exact (hIdxNz hz).elim
            have uSupp : ∀ i, 0 ≤ (dXY.diagonal i i).re ∨ u i = 0 := fun i =>
              match SignCounts.positiveEmbedding_support fXY coords i with
              | Or.inl hp => Or.inl hp.le
              | Or.inr hz => Or.inr hz
            exact quadraticForm_diagonal_pos_support dXY.diagonal_valid
              (dXY.diagonal_entry_im_zero (isHermitian_add_mat hX hY)) u uSupp idx hPosIdx hIdxNz
      rw [quadraticForm_add, Gaussian.Basic.add_re] at hQXY
      have hSumNonpos : (quadraticForm X v).re + (quadraticForm Y v).re ≤ 0 := by
        have h := add_le_add_direct hQX hQY
        rw [add_zero] at h
        exact h
      exact (not_lt_of_ge hSumNonpos hQXY).elim
  have hOrthSum : ∀ (U V : SquareMatrix Canonical n) (hU : IsHermitian U) (hV : IsHermitian V),
      mul U U = U → mul V V = V → mul U V = zeroMatrix n →
      (Diagonalization.build U hU).signCounts.positive + (Diagonalization.build V hV).signCounts.positive ≤
        (Diagonalization.build (SquareMatrix.Arithmetic.add U V) (isHermitian_add_mat hU hV)).signCounts.positive := by
    intro U V hU hV hIU hIV hUV0
    let dU := Diagonalization.build U hU
    let dV := Diagonalization.build V hV
    let dUV := Diagonalization.build (SquareMatrix.Arithmetic.add U V) (isHermitian_add_mat hU hV)
    by_cases hLe : dU.signCounts.positive + dV.signCounts.positive ≤ dUV.signCounts.positive
    · exact hLe
    · have hWide : dUV.signCounts.positive < dU.signCounts.positive + dV.signCounts.positive :=
        Nat.lt_of_not_ge hLe
      let fU : Fin n → Rational := fun i => (dU.diagonal i i).re
      let fV : Fin n → Rational := fun i => (dV.diagonal i i).re
      let fUV : Fin n → Rational := fun i => (dUV.diagonal i i).re
      let pU : Nat := (SignCounts.ofFamily fU).positive
      let pV : Nat := (SignCounts.ofFamily fV).positive
      let pUV : Nat := (SignCounts.ofFamily fUV).positive
      have hWide' : pUV < pU + pV := hWide
      let embU := SignCounts.positiveEmbedding fU
      let embV := SignCounts.positiveEmbedding fV
      let projUV := SignCounts.positiveProjection fUV
      let mapU := Rectangular.mul (mul U dU.basis) embU
      let mapV := Rectangular.mul (mul V dV.basis) embV
      let combined : Rectangular Canonical n (pU + pV) :=
        Rectangular.ofFn fun r c =>
          if hc : c.val < pU then mapU r ⟨c.val, hc⟩
          else mapV r ⟨c.val - pU, by have hGe := Nat.le_of_not_lt hc; have hcl := c.isLt; omega0⟩
      let composite := Rectangular.mul projUV (Rectangular.mul dUV.basisInverse.inverse combined)
      let coords := NormalForm.computeWideKernel composite hWide'
      have coordsNz : coords ≠ Vector.Basic.vectorOfFn (fun _ => 0) :=
        NormalForm.computeWideKernel_ne_zero composite hWide' (by decide +kernel)
      let cU : Data.Vector Canonical pU :=
        Vector.Basic.vectorOfFn fun i => coords ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩
      let cV : Data.Vector Canonical pV :=
        Vector.Basic.vectorOfFn fun i => coords ⟨pU + i.val, Nat.add_lt_add_left i.isLt _⟩
      let u0 := matrixVector dU.basis (Rectangular.apply embU cU)
      let v0 := matrixVector dV.basis (Rectangular.apply embV cV)
      let vecU := matrixVector U u0
      let vecV := matrixVector V v0
      let totalVec := Rectangular.apply combined coords
      have hSplitVec : ∀ i : Fin n, totalVec i = vecU i + vecV i := by
        intro i
        have hVecU : vecU = Rectangular.apply mapU cU := by
          dsimp only [vecU, u0, mapU]
          rw [← matrixVector_mul, matrixVector_eq_rectangular, ← Rectangular.apply_mul]
        have hVecV : vecV = Rectangular.apply mapV cV := by
          dsimp only [vecV, v0, mapV]
          rw [← matrixVector_mul, matrixVector_eq_rectangular, ← Rectangular.apply_mul]
        rw [hVecU, hVecV]
        dsimp only [totalVec]
        rw [Rectangular.apply_at, Rectangular.apply_at, Rectangular.apply_at]
        have hSumCast : ∀ {m k : Nat} (h : m = k) (f : Fin m → Canonical) (g : Fin k → Canonical),
            (∀ j, f j = g ⟨j.val, h ▸ j.isLt⟩) → sumFin f = sumFin g := by
          intro m k h; cases h; intro f g hfg; exact sumFin_congr hfg
        have hSplitSum : ∀ (a b : Nat) (g : Fin (a + b) → Canonical),
            sumFin g =
              sumFin (fun j : Fin a => g ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩) +
              sumFin (fun j : Fin b => g ⟨a + j.val, Nat.add_lt_add_left j.isLt _⟩) := by
          intro a b g
          induction a with
          | zero =>
              have hZ : sumFin (fun j : Fin 0 => g ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩) = 0 := rfl
              rw [hZ]
              have hEq := hSumCast (Nat.zero_add b) g
                (fun j : Fin b => g ⟨0 + j.val, Nat.add_lt_add_left j.isLt _⟩)
                (fun j => congrArg g (Fin.ext (Nat.zero_add j.val).symm))
              exact hEq.trans (zero_add _).symm
          | succ a' ih =>
              have hAssoc : a' + 1 + b = (a' + b) + 1 := by omega0
              let g' : Fin ((a' + b) + 1) → Canonical :=
                fun idx => g ⟨idx.val, hAssoc.symm ▸ idx.isLt⟩
              have hSumEq : sumFin g = sumFin g' :=
                hSumCast hAssoc g g' (fun _ => rfl)
              rw [hSumEq, sumFin_succ, ih (fun j : Fin (a' + b) => g' j.succ)]
              rw [sumFin_succ]
              have h0 : g' 0 = g ⟨0, Nat.lt_of_lt_of_le (Nat.succ_pos a') (Nat.le_add_right _ _)⟩ := rfl
              have h1 : sumFin (fun j : Fin a' =>
                    g' (⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩ : Fin (a' + b)).succ) =
                  sumFin (fun j : Fin a' =>
                    g ⟨j.succ.val, Nat.lt_of_lt_of_le j.succ.isLt (Nat.le_add_right _ _)⟩) :=
                sumFin_congr fun j => congrArg g (Fin.ext rfl)
              have h2 : sumFin (fun j : Fin b => g' (⟨a' + j.val, Nat.add_lt_add_left j.isLt _⟩ : Fin (a' + b)).succ) =
                  sumFin (fun j : Fin b => g ⟨a' + 1 + j.val, Nat.add_lt_add_left j.isLt _⟩) :=
                sumFin_congr fun j => congrArg g (Fin.ext (Nat.add_right_comm a' j.val 1))
              rw [h0, h1, h2, ← add_assoc]
              rfl
        rw [hSplitSum pU pV]
        congr 1
        · apply sumFin_congr
          intro j
          dsimp only [combined, cU]
          rw [Rectangular.ofFn_apply, dite_eq_left j.isLt, Vector.Basic.vectorOfFn_apply]
        · apply sumFin_congr
          intro j
          dsimp only [combined, cV]
          rw [Rectangular.ofFn_apply, dite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)),
            Vector.Basic.vectorOfFn_apply]
          have hSubEq : (⟨pU + j.val - pU, by have hjl := j.isLt; omega0⟩ : Fin pV) = j :=
            Fin.ext (Nat.add_sub_cancel_left _ _)
          rw [hSubEq]
      have hQuadTotal : (quadraticForm (SquareMatrix.Arithmetic.add U V) totalVec).re =
          Norm.vector vecU + Norm.vector vecV := by
        have hTotU : matrixVector U totalVec = vecU := by
          apply Vector.Basic.vector_ext
          intro i
          rw [matrixVector_apply]
          have hSplit : sumFin (fun j => U i j * totalVec j) =
              sumFin (fun j => U i j * vecU j) + sumFin (fun j => U i j * vecV j) := by
            rw [← sumFin_add]
            exact sumFin_congr fun j => by rw [hSplitVec j]; ring1
          rw [hSplit]
          have hUU : sumFin (fun j => U i j * vecU j) = vecU i := by
            rw [← matrixVector_apply]; dsimp only [vecU]; rw [← matrixVector_mul, hIU]
          have hUV : sumFin (fun j => U i j * vecV j) = 0 := by
            rw [← matrixVector_apply]; dsimp only [vecV]
            rw [← matrixVector_mul, hUV0, matrixVector_apply]
            exact (sumFin_congr fun k => by unfold zeroMatrix; rw [matrixOfFn_apply]; ring1).trans sumFin_zero
          rw [hUU, hUV]; ring1
        have hVU0 : mul V U = zeroMatrix n := by
          have hAdj := congrArg adjoint hUV0
          rw [adjoint_mul, (isHermitian_iff_adjoint _).mp hU, (isHermitian_iff_adjoint _).mp hV] at hAdj
          have hAdj0 : adjoint (zeroMatrix n) = zeroMatrix n := by
            apply SquareMatrix.matrix_ext
            intro r c; rw [adjoint_apply, zeroMatrix, matrixOfFn_apply, matrixOfFn_apply]; rfl
          exact hAdj.trans hAdj0
        have hTotV : matrixVector V totalVec = vecV := by
          apply Vector.Basic.vector_ext
          intro i
          rw [matrixVector_apply]
          have hSplit : sumFin (fun j => V i j * totalVec j) =
              sumFin (fun j => V i j * vecU j) + sumFin (fun j => V i j * vecV j) := by
            rw [← sumFin_add]
            exact sumFin_congr fun j => by rw [hSplitVec j]; ring1
          rw [hSplit]
          have hVU : sumFin (fun j => V i j * vecU j) = 0 := by
            rw [← matrixVector_apply]; dsimp only [vecU]
            rw [← matrixVector_mul, hVU0, matrixVector_apply]
            exact (sumFin_congr fun k => by unfold zeroMatrix; rw [matrixOfFn_apply]; ring1).trans sumFin_zero
          have hVV : sumFin (fun j => V i j * vecV j) = vecV i := by
            rw [← matrixVector_apply]; dsimp only [vecV]; rw [← matrixVector_mul, hIV]
          rw [hVU, hVV]; ring1
        rw [quadraticForm_add, Gaussian.Basic.add_re,
          quadraticForm_projection_re hU hIU, quadraticForm_projection_re hV hIV, hTotU, hTotV]
      have hKer := NormalForm.matrix_computeWideKernel composite hWide'
      change Rectangular.apply
        (Rectangular.mul projUV (Rectangular.mul dUV.basisInverse.inverse combined)) coords = _ at hKer
      rw [Rectangular.apply_mul, Rectangular.apply_mul, ← matrixVector_eq_rectangular] at hKer
      have hNonpos : (quadraticForm (SquareMatrix.Arithmetic.add U V) totalVec).re ≤ 0 := by
        have hEq := quadraticForm_congruence dUV.diagonal dUV.basisInverse.inverse totalVec
        have hInv := dUV.inverse_congruence
        have hQ : quadraticForm (SquareMatrix.Arithmetic.add U V) totalVec =
            quadraticForm dUV.diagonal (matrixVector dUV.basisInverse.inverse totalVec) := by
          conv_lhs => rw [← hInv]
          exact hEq
        rw [hQ]
        exact quadraticForm_diagonal_nonpos_support dUV.diagonal_valid
          (dUV.diagonal_entry_im_zero (isHermitian_add_mat hU hV)) _
          (SignCounts.positiveProjection_kernel_support fUV _ hKer)
      have hPosSum : 0 < Norm.vector vecU + Norm.vector vecV := by
        have hEither : cU ≠ Vector.Basic.vectorOfFn (fun _ => 0) ∨ cV ≠ Vector.Basic.vectorOfFn (fun _ => 0) := by
          cases Matrix.Pivot.scanRow (fun i => cU i) with
          | found idx hNz =>
              left; intro h0
              have hEq := congrArg (fun vec : Data.Vector Canonical pU => vec idx) h0
              have hZ : (Vector.Basic.vectorOfFn fun _ : Fin pU => (0 : Canonical)) idx = 0 :=
                Vector.Basic.vectorOfFn_apply _ idx
              exact hNz (hEq.trans hZ)
          | zero allU =>
              right; intro h0
              apply coordsNz
              apply Vector.Basic.vector_ext
              intro idx
              rw [Vector.Basic.vectorOfFn_apply]
              by_cases hLt : idx.val < pU
              · have hU0 := allU ⟨idx.val, hLt⟩
                dsimp only [cU] at hU0
                rw [Vector.Basic.vectorOfFn_apply] at hU0
                exact hU0
              · have hIdxLt := idx.isLt
                have hGe := Nat.le_of_not_lt hLt
                have hV0 := congrArg (fun vec : Data.Vector Canonical pV =>
                  vec ⟨idx.val - pU, by omega0⟩) h0
                have hZ : (Vector.Basic.vectorOfFn fun _ : Fin pV => (0 : Canonical))
                    ⟨idx.val - pU, by omega0⟩ = 0 :=
                  Vector.Basic.vectorOfFn_apply _ _
                have hV0' : cV ⟨idx.val - pU, by omega0⟩ = 0 := hV0.trans hZ
                dsimp only [cV] at hV0'
                rw [Vector.Basic.vectorOfFn_apply] at hV0'
                have hIdxEq : (⟨pU + (idx.val - pU), by omega0⟩ : Fin (pU + pV)) = idx :=
                  Fin.ext (Nat.add_sub_of_le hGe)
                rw [hIdxEq] at hV0'
                exact hV0'
        cases hEither with
        | inl hU_nz =>
            have hNormU : 0 < Norm.vector vecU := by
              rw [← quadraticForm_projection_re hU hIU u0]
              have hEq : quadraticForm U u0 = quadraticForm dU.diagonal (Rectangular.apply embU cU) := by
                dsimp only [u0]; rw [← quadraticForm_congruence, dU.congruence]
              rw [hEq]
              let wU := Rectangular.apply embU cU
              have wUNz : wU ≠ Vector.Basic.vectorOfFn (fun _ => 0) := by
                intro h0; apply hU_nz
                apply SignCounts.positiveEmbedding_injective fU
                exact h0.trans (Rectangular.apply_zero embU).symm
              cases Matrix.Pivot.scanRow (fun i => wU i) with
              | zero allZero =>
                  exact (wUNz (Vector.Basic.vector_ext fun i => by
                    rw [Vector.Basic.vectorOfFn_apply]; exact allZero i)).elim
              | found idx hIdxNz =>
                  have hPosIdx : 0 < (dU.diagonal idx idx).re := by
                    cases SignCounts.positiveEmbedding_support fU cU idx with
                    | inl hp => exact hp
                    | inr hz => exact (hIdxNz hz).elim
                  have wSupp : ∀ i, 0 ≤ (dU.diagonal i i).re ∨ wU i = 0 := fun i =>
                    match SignCounts.positiveEmbedding_support fU cU i with
                    | Or.inl hp => Or.inl hp.le
                    | Or.inr hz => Or.inr hz
                  exact quadraticForm_diagonal_pos_support dU.diagonal_valid
                    (dU.diagonal_entry_im_zero hU) wU wSupp idx hPosIdx hIdxNz
            exact add_pos_of_pos_of_nonneg_direct hNormU (Norm.vector_nonnegative vecV)
        | inr hV_nz =>
            have hNormV : 0 < Norm.vector vecV := by
              rw [← quadraticForm_projection_re hV hIV v0]
              have hEq : quadraticForm V v0 = quadraticForm dV.diagonal (Rectangular.apply embV cV) := by
                dsimp only [v0]; rw [← quadraticForm_congruence, dV.congruence]
              rw [hEq]
              let wV := Rectangular.apply embV cV
              have wVNz : wV ≠ Vector.Basic.vectorOfFn (fun _ => 0) := by
                intro h0; apply hV_nz
                apply SignCounts.positiveEmbedding_injective fV
                exact h0.trans (Rectangular.apply_zero embV).symm
              cases Matrix.Pivot.scanRow (fun i => wV i) with
              | zero allZero =>
                  exact (wVNz (Vector.Basic.vector_ext fun i => by
                    rw [Vector.Basic.vectorOfFn_apply]; exact allZero i)).elim
              | found idx hIdxNz =>
                  have hPosIdx : 0 < (dV.diagonal idx idx).re := by
                    cases SignCounts.positiveEmbedding_support fV cV idx with
                    | inl hp => exact hp
                    | inr hz => exact (hIdxNz hz).elim
                  have wSupp : ∀ i, 0 ≤ (dV.diagonal i i).re ∨ wV i = 0 := fun i =>
                    match SignCounts.positiveEmbedding_support fV cV i with
                    | Or.inl hp => Or.inl hp.le
                    | Or.inr hz => Or.inr hz
                  exact quadraticForm_diagonal_pos_support dV.diagonal_valid
                    (dV.diagonal_entry_im_zero hV) wV wSupp idx hPosIdx hIdxNz
            have h := add_pos_of_pos_of_nonneg_direct hNormV (Norm.vector_nonnegative vecU)
            have hComm : Norm.vector vecV + Norm.vector vecU = Norm.vector vecU + Norm.vector vecV := by ring1
            rw [hComm] at h
            exact h
      rw [hQuadTotal] at hNonpos
      exact (not_lt_of_ge hNonpos hPosSum).elim
  have hSumEq : SquareMatrix.Arithmetic.add C.lowerProj.proj C.proj = C.upperProj.proj := by
    apply SquareMatrix.matrix_ext
    intro r c
    unfold proj
    rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.add_apply,
      SquareMatrix.Arithmetic.neg_apply]
    ring1
  have hOrthLC : mul C.lowerProj.proj C.proj = zeroMatrix n := by
    have hOrd := halfLineProjection_order_mul C.witness.ordered.le C.lowerProj C.upperProj
    unfold proj zeroMatrix
    rw [SquareMatrix.Arithmetic.mul_add, mat_mul_neg, hOrd.2, C.lowerProj.idempotent]
    apply SquareMatrix.matrix_ext
    intro r c
    rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply, matrixOfFn_apply]
    ring1
  have hSub := hSubAdd C.lowerProj.proj C.proj C.lowerProj.hermitian C.hermitian
  have hSup := hOrthSum C.lowerProj.proj C.proj C.lowerProj.hermitian C.hermitian
    C.lowerProj.idempotent C.idempotent hOrthLC
  have hEqUpper := congrArg SignCounts.positive
    (signCounts_eq_of_matrix_eq hSumEq (isHermitian_add_mat C.lowerProj.hermitian C.hermitian) C.upperProj.hermitian)
  have hRankHi := halfLineProjection_rank_eq_negInertia C.upperProj
  have hRankLo := halfLineProjection_rank_eq_negInertia C.lowerProj
  have hCnt := C.witness.count_eq
  have hMono := negInertiaAt_mono A hA C.witness.ordered.le
  rw [hEqUpper, hRankHi, hRankLo] at hSub hSup
  omega0

/-- Completeness across a full partition: for any sequence of half-line projections at thresholds
`μ_0, μ_1, ..., μ_r` with `P_0 = 0` and `P_r = I`, the cluster projections `P_{k+1} - P_k` sum to `I`. -/
theorem completeness_telescope {n r : Nat}
    (P : Fin (r + 1) → SquareMatrix Canonical n)
    (hStart : P ⟨0, Nat.succ_pos r⟩ = zeroMatrix n)
    (hEnd : P ⟨r, Nat.lt_succ_self r⟩ = scaleIdentity (n := n) (1 : Canonical)) :
    matrixOfFn (fun row col =>
      sumFin fun k : Fin r =>
        SquareMatrix.Arithmetic.add (P ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)
          (SquareMatrix.Arithmetic.neg (P ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)) row col) =
      scaleIdentity (n := n) (1 : Canonical) := by
  apply SquareMatrix.matrix_ext
  intro row col
  rw [matrixOfFn_apply]
  have hTel : ∀ (m : Nat) (f : Fin (m + 1) → Canonical),
      sumFin (fun k : Fin m => f ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ + -(f ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)) =
        f ⟨m, Nat.lt_succ_self m⟩ + -(f ⟨0, Nat.succ_pos m⟩) := by
    intro m f
    induction m with
    | zero =>
        change (0 : Canonical) = f 0 + -(f 0)
        ring1
    | succ k ih =>
        rw [sumFin_succ]
        have hSub := ih (fun j => f j.succ)
        have hTail : sumFin (fun j : Fin k =>
            f ⟨j.succ.val + 1, Nat.succ_lt_succ j.succ.isLt⟩ +
              -(f ⟨j.succ.val, Nat.lt_succ_of_lt j.succ.isLt⟩)) =
            f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ + -(f ⟨1, Nat.succ_lt_succ (Nat.succ_pos k)⟩) := by
          have hCong : sumFin (fun j : Fin k =>
              f ⟨j.succ.val + 1, Nat.succ_lt_succ j.succ.isLt⟩ +
                -(f ⟨j.succ.val, Nat.lt_succ_of_lt j.succ.isLt⟩)) =
              sumFin (fun j : Fin k =>
                f (⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Fin (k + 1)).succ +
                  -(f (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (k + 1)).succ)) :=
            sumFin_congr fun j => rfl
          exact hCong.trans hSub
        rw [hTail]
        change (f ⟨1, Nat.succ_lt_succ (Nat.succ_pos k)⟩ + -(f ⟨0, Nat.succ_pos (k + 1)⟩)) +
            (f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ + -(f ⟨1, Nat.succ_lt_succ (Nat.succ_pos k)⟩)) =
          f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ + -(f ⟨0, Nat.succ_pos (k + 1)⟩)
        ring1
  have hEq := hTel r (fun idx => P idx row col)
  have hL : sumFin (fun k : Fin r =>
      SquareMatrix.Arithmetic.add (P ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)
        (SquareMatrix.Arithmetic.neg (P ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)) row col) =
      sumFin (fun k : Fin r =>
        P ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ row col + -(P ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ row col)) :=
    sumFin_congr fun k => by rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply]
  rw [hL, hEq, hStart, hEnd]
  unfold zeroMatrix
  rw [matrixOfFn_apply]
  ring1

/-- Transport a `HalfLineProjection` along a threshold equality `μ₁ = μ₂`. -/
private def transportHalfLine {n : Nat} {A : SquareMatrix Canonical n} {hA : IsHermitian A}
    {μ₁ μ₂ : Rational} (hEq : μ₁ = μ₂) (P : HalfLineProjection A hA μ₁) :
    HalfLineProjection A hA μ₂ :=
  hEq ▸ P

/-- `transportHalfLine` preserves the underlying projection matrix. -/
private theorem transportHalfLine_proj {n : Nat} {A : SquareMatrix Canonical n} {hA : IsHermitian A}
    {μ₁ μ₂ : Rational} (hEq : μ₁ = μ₂) (P : HalfLineProjection A hA μ₁) :
    (transportHalfLine hEq P).proj = P.proj := by
  subst hEq; rfl

/-- `transportHalfLine` preserves the spectral gap. -/
private theorem transportHalfLine_gap {n : Nat} {A : SquareMatrix Canonical n} {hA : IsHermitian A}
    {μ₁ μ₂ : Rational} (hEq : μ₁ = μ₂) (P : HalfLineProjection A hA μ₁) :
    (transportHalfLine hEq P).gap = P.gap := by
  subst hEq; rfl

/-- Pythagorean Frobenius comparison for two `ClusterProjection`s:
`Norm.matrix (C₁.proj - C₀.proj) ≤ Norm.matrix (L₁ - L₀) + Norm.matrix (U₁ - U₀)`
(avoiding the factor-of-2 triangle-inequality loss via orthogonality of `L₀` and `I - U₀`). -/
theorem norm_diff_le_endpoints {n : Nat}
    {A₀ A₁ : SquareMatrix Canonical n} {hA₀ : IsHermitian A₀} {hA₁ : IsHermitian A₁}
    {cand₀ cand₁ : EigenvalueCandidate}
    (C₀ : ClusterProjection A₀ hA₀ cand₀) (C₁ : ClusterProjection A₁ hA₁ cand₁) :
    Norm.matrix (SquareMatrix.Arithmetic.add C₁.proj (SquareMatrix.Arithmetic.neg C₀.proj)) ≤
      Norm.matrix (SquareMatrix.Arithmetic.add C₁.lowerProj.proj (SquareMatrix.Arithmetic.neg C₀.lowerProj.proj)) +
        Norm.matrix
          (SquareMatrix.Arithmetic.add C₁.upperProj.proj (SquareMatrix.Arithmetic.neg C₀.upperProj.proj)) := by
  have hCross : ∀ {M₀ M₁ : SquareMatrix Canonical n} {hM₀ : IsHermitian M₀} {hM₁ : IsHermitian M₁}
      {k₀ k₁ : EigenvalueCandidate}
      (K₀ : ClusterProjection M₀ hM₀ k₀) (K₁ : ClusterProjection M₁ hM₁ k₁),
      Norm.matrix (mul (complProj K₀.proj) K₁.proj) ≤
        Norm.matrix (mul (complProj K₁.lowerProj.proj) K₀.lowerProj.proj) +
          Norm.matrix (mul (complProj K₀.upperProj.proj) K₁.upperProj.proj) := by
    intro M₀ M₁ hM₀ hM₁ k₀ k₁ K₀ K₁
    let L₀ := K₀.lowerProj.proj
    let U₀ := K₀.upperProj.proj
    let L₁ := K₁.lowerProj.proj
    let U₁ := K₁.upperProj.proj
    have hOrd0 := halfLineProjection_order_mul K₀.witness.ordered.le K₀.lowerProj K₀.upperProj
    have hOrd1 := halfLineProjection_order_mul K₁.witness.ordered.le K₁.lowerProj K₁.upperProj
    have hComplSplit : complProj K₀.proj = SquareMatrix.Arithmetic.add L₀ (complProj U₀) := by
      apply SquareMatrix.matrix_ext
      intro r c'
      unfold complProj proj
      dsimp only [L₀, U₀]
      rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply,
        SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply,
        SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.add_apply,
        SquareMatrix.Arithmetic.neg_apply]
      ring1
    have hProdSplit : mul (complProj K₀.proj) K₁.proj =
        SquareMatrix.Arithmetic.add (mul L₀ K₁.proj) (mul (complProj U₀) K₁.proj) := by
      rw [hComplSplit, SquareMatrix.Arithmetic.add_mul]
    have hAdjL0 : adjoint L₀ = L₀ := (isHermitian_iff_adjoint _).mp K₀.lowerProj.hermitian
    have hAdjCU0 : adjoint (complProj U₀) = complProj U₀ :=
      (isHermitian_iff_adjoint _).mp (isHermitian_complProj K₀.upperProj.hermitian)
    have hAdjC1 : adjoint K₁.proj = K₁.proj := (isHermitian_iff_adjoint _).mp K₁.hermitian
    have hL0CU0 : mul L₀ (complProj U₀) = zeroMatrix n := by
      unfold complProj
      rw [SquareMatrix.Arithmetic.mul_add, mat_mul_neg, mul_id_right, hOrd0.2]
      apply SquareMatrix.matrix_ext
      intro r c'
      unfold zeroMatrix
      rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply, matrixOfFn_apply]
      ring1
    have hCU0L0 : mul (complProj U₀) L₀ = zeroMatrix n := by
      unfold complProj
      rw [SquareMatrix.Arithmetic.add_mul, mat_neg_mul, mul_id_left, hOrd0.1]
      apply SquareMatrix.matrix_ext
      intro r c'
      unfold zeroMatrix
      rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply, matrixOfFn_apply]
      ring1
    have hOrth1 : trace (mul (adjoint (mul L₀ K₁.proj)) (mul (complProj U₀) K₁.proj)) = 0 := by
      rw [adjoint_mul, hAdjL0, hAdjC1, Matrix.Multiplication.mul_assoc,
        ← Matrix.Multiplication.mul_assoc L₀ (complProj U₀) K₁.proj,
        hL0CU0, mul_zeroMatrix_left, mul_zeroMatrix_right, trace_zero]
    have hOrth2 : trace (mul (adjoint (mul (complProj U₀) K₁.proj)) (mul L₀ K₁.proj)) = 0 := by
      rw [adjoint_mul, hAdjCU0, hAdjC1, Matrix.Multiplication.mul_assoc,
        ← Matrix.Multiplication.mul_assoc (complProj U₀) L₀ K₁.proj,
        hCU0L0, mul_zeroMatrix_left, mul_zeroMatrix_right, trace_zero]
    rw [hProdSplit, norm_matrix_add_of_trace_zero _ _ hOrth1 hOrth2]
    have hK1_L : K₁.proj = mul (complProj L₁) U₁ := by
      unfold complProj proj
      dsimp only [L₁, U₁]
      rw [SquareMatrix.Arithmetic.add_mul, mat_neg_mul, mul_id_left, hOrd1.2]
    have hK1_U : K₁.proj = mul U₁ (complProj L₁) := by
      unfold complProj proj
      dsimp only [L₁, U₁]
      rw [SquareMatrix.Arithmetic.mul_add, mat_mul_neg, mul_id_right, hOrd1.1]
    have hBoundL : Norm.matrix (mul L₀ K₁.proj) ≤ Norm.matrix (mul (complProj L₁) L₀) := by
      rw [hK1_L, ← Matrix.Multiplication.mul_assoc]
      have h1 := norm_mul_proj_le (mul L₀ (complProj L₁)) U₁ K₁.upperProj.hermitian K₁.upperProj.idempotent
      have hAdjEq : adjoint (mul (complProj L₁) L₀) = mul L₀ (complProj L₁) := by
        rw [adjoint_mul, hAdjL0, (isHermitian_iff_adjoint _).mp (isHermitian_complProj K₁.lowerProj.hermitian)]
      exact h1.trans_eq (by rw [← hAdjEq, norm_matrix_adjoint])
    have hBoundU : Norm.matrix (mul (complProj U₀) K₁.proj) ≤ Norm.matrix (mul (complProj U₀) U₁) := by
      rw [hK1_U, ← Matrix.Multiplication.mul_assoc]
      exact norm_mul_proj_le (mul (complProj U₀) U₁) (complProj L₁)
        (isHermitian_complProj K₁.lowerProj.hermitian) (complProj_idempotent K₁.lowerProj.idempotent)
    exact add_le_add_direct hBoundL hBoundU
  rw [norm_proj_diff_eq C₀.proj C₁.proj C₀.hermitian C₀.idempotent C₁.hermitian,
    norm_proj_diff_eq C₀.lowerProj.proj C₁.lowerProj.proj C₀.lowerProj.hermitian C₀.lowerProj.idempotent
      C₁.lowerProj.hermitian,
    norm_proj_diff_eq C₀.upperProj.proj C₁.upperProj.proj C₀.upperProj.hermitian C₀.upperProj.idempotent
      C₁.upperProj.hermitian]
  have hSum := add_le_add_direct (hCross C₀ C₁) (hCross C₁ C₀)
  have hRearr :
      (Norm.matrix (mul (complProj C₁.lowerProj.proj) C₀.lowerProj.proj) +
        Norm.matrix (mul (complProj C₀.upperProj.proj) C₁.upperProj.proj)) +
      (Norm.matrix (mul (complProj C₀.lowerProj.proj) C₁.lowerProj.proj) +
        Norm.matrix (mul (complProj C₁.upperProj.proj) C₀.upperProj.proj)) =
      (Norm.matrix (mul (complProj C₀.lowerProj.proj) C₁.lowerProj.proj) +
        Norm.matrix (mul (complProj C₁.lowerProj.proj) C₀.lowerProj.proj)) +
      (Norm.matrix (mul (complProj C₀.upperProj.proj) C₁.upperProj.proj) +
        Norm.matrix (mul (complProj C₁.upperProj.proj) C₀.upperProj.proj)) := by ring1
  rw [hRearr] at hSum
  exact hSum

/-- Asymmetric, 2× sharper Davis–Kahan perturbation bound for `ClusterProjection`s:
with `gL = C₀.lowerProj.gap + C₁.lowerProj.gap` and `gU = C₀.upperProj.gap + C₁.upperProj.gap`,
`gL ^ 2 * gU ^ 2 * Norm.matrix (C₁.proj - C₀.proj) ≤ 2 * (gL ^ 2 + gU ^ 2) * Norm.matrix (A₁ - A₀)`.
(When all four gaps equal `c`, this specializes to `c ^ 2 * Norm.matrix (C₁ - C₀) ≤ Norm.matrix (A₁ - A₀)`.) -/
theorem davisKahan {n : Nat}
    {A₀ A₁ : SquareMatrix Canonical n} {hA₀ : IsHermitian A₀} {hA₁ : IsHermitian A₁}
    {cand₀ cand₁ : EigenvalueCandidate}
    (hSameLower : cand₀.lower = cand₁.lower) (hSameUpper : cand₀.upper = cand₁.upper)
    (C₀ : ClusterProjection A₀ hA₀ cand₀) (C₁ : ClusterProjection A₁ hA₁ cand₁) :
    let gL := C₀.lowerProj.gap + C₁.lowerProj.gap
    let gU := C₀.upperProj.gap + C₁.upperProj.gap
    gL ^ 2 * gU ^ 2 *
        Norm.matrix (SquareMatrix.Arithmetic.add C₁.proj (SquareMatrix.Arithmetic.neg C₀.proj)) ≤
      2 * (gL ^ 2 + gU ^ 2) *
        Norm.matrix (SquareMatrix.Arithmetic.add A₁ (SquareMatrix.Arithmetic.neg A₀)) := by
  let gL := C₀.lowerProj.gap + C₁.lowerProj.gap
  let gU := C₀.upperProj.gap + C₁.upperProj.gap
  let dU := SquareMatrix.Arithmetic.add C₁.upperProj.proj (SquareMatrix.Arithmetic.neg C₀.upperProj.proj)
  let dL := SquareMatrix.Arithmetic.add C₁.lowerProj.proj (SquareMatrix.Arithmetic.neg C₀.lowerProj.proj)
  let Δ := SquareMatrix.Arithmetic.add A₁ (SquareMatrix.Arithmetic.neg A₀)
  have hPyth := norm_diff_le_endpoints C₀ C₁
  have hDK_U : gU ^ 2 * Norm.matrix dU ≤ 2 * Norm.matrix Δ := by
    let U₁' := transportHalfLine hSameUpper.symm C₁.upperProj
    have h := halfLineProjection_davisKahan C₀.upperProj U₁'
    rw [transportHalfLine_proj, transportHalfLine_gap] at h
    exact h
  have hDK_L : gL ^ 2 * Norm.matrix dL ≤ 2 * Norm.matrix Δ := by
    let L₁' := transportHalfLine hSameLower.symm C₁.lowerProj
    have h := halfLineProjection_davisKahan C₀.lowerProj L₁'
    rw [transportHalfLine_proj, transportHalfLine_gap] at h
    exact h
  have hMul := mul_le_mul_of_nonneg_left_direct hPyth
    (mul_nonneg_direct (sq_nonneg_direct gL) (sq_nonneg_direct gU))
  have hScaleL := mul_le_mul_of_nonneg_left_direct hDK_L (sq_nonneg_direct gU)
  have hScaleU := mul_le_mul_of_nonneg_left_direct hDK_U (sq_nonneg_direct gL)
  have hSum := add_le_add_direct hScaleL hScaleU
  have hL : gL ^ 2 * gU ^ 2 * (Norm.matrix dL + Norm.matrix dU) =
      gU ^ 2 * (gL ^ 2 * Norm.matrix dL) + gL ^ 2 * (gU ^ 2 * Norm.matrix dU) := by ring1
  have hR : gU ^ 2 * (2 * Norm.matrix Δ) + gL ^ 2 * (2 * Norm.matrix Δ) =
      2 * (gL ^ 2 + gU ^ 2) * Norm.matrix Δ := by ring1
  rw [hL] at hMul
  rw [hR] at hSum
  exact hMul.trans hSum

end ClusterProjection

/-! ## 4. Executable Newton–Schulz matrix-sign enclosure for arbitrary Hermitian matrices -/

/-- One Newton–Schulz matrix-sign iteration `S' = (1/2) (S + S⁻¹)` from a clear inverse. -/
@[expose] def matrixSignStep {n : Nat} {S : SquareMatrix Canonical n}
    {d : Diagonalization S} (inv : Diagonalization.ClearInverse d) : SquareMatrix Canonical n :=
  SquareMatrix.Arithmetic.scale ⟨(1 : Rational) / 2, 0⟩
    (SquareMatrix.Arithmetic.add S inv.inverse.val.inverse)

/-- The inverse of an invertible Hermitian matrix is Hermitian. -/
theorem clearInverse_hermitian {n : Nat} {S : SquareMatrix Canonical n}
    (hS : IsHermitian S) {d : Diagonalization S} (inv : Diagonalization.ClearInverse d) :
    IsHermitian inv.inverse.val.inverse := by
  have hAdjS : adjoint S = S := (isHermitian_iff_adjoint S).mp hS
  have hR := inv.inverse.val.right_identity
  rw [inv.inverse.property] at hR
  have hAdjR := congrArg adjoint hR
  rw [adjoint_mul, hAdjS, adjoint_id_mat] at hAdjR
  have hEq : adjoint inv.inverse.val.inverse = inv.inverse.val.inverse := by
    calc
      adjoint inv.inverse.val.inverse =
          mul (adjoint inv.inverse.val.inverse) (scaleIdentity (n := n) (1 : Canonical)) :=
        (mul_id_right _).symm
      _ = mul (adjoint inv.inverse.val.inverse) (mul S inv.inverse.val.inverse) := by rw [← hR]
      _ = mul (mul (adjoint inv.inverse.val.inverse) S) inv.inverse.val.inverse :=
        (Matrix.Multiplication.mul_assoc _ _ _).symm
      _ = mul (scaleIdentity (n := n) (1 : Canonical)) inv.inverse.val.inverse := by rw [hAdjR]
      _ = inv.inverse.val.inverse := mul_id_left _
  exact (isHermitian_iff_adjoint _).mpr hEq

/-- The inverse of `S` commutes with any matrix `A` that commutes with `S`. -/
theorem clearInverse_commutes {n : Nat} {A S : SquareMatrix Canonical n}
    (hComm : mul A S = mul S A) {d : Diagonalization S} (inv : Diagonalization.ClearInverse d) :
    mul A inv.inverse.val.inverse = mul inv.inverse.val.inverse A := by
  have hL := inv.inverse.val.left_identity
  have hR := inv.inverse.val.right_identity
  rw [inv.inverse.property] at hL hR
  calc
    mul A inv.inverse.val.inverse =
        mul (scaleIdentity (n := n) (1 : Canonical)) (mul A inv.inverse.val.inverse) :=
      (mul_id_left _).symm
    _ = mul (mul inv.inverse.val.inverse S) (mul A inv.inverse.val.inverse) := by rw [← hL]
    _ = mul inv.inverse.val.inverse (mul (mul S A) inv.inverse.val.inverse) := by
      rw [Matrix.Multiplication.mul_assoc, Matrix.Multiplication.mul_assoc]
    _ = mul inv.inverse.val.inverse (mul (mul A S) inv.inverse.val.inverse) := by rw [hComm]
    _ = mul inv.inverse.val.inverse (mul A (mul S inv.inverse.val.inverse)) := by
      rw [Matrix.Multiplication.mul_assoc]
    _ = mul inv.inverse.val.inverse (mul A (scaleIdentity (n := n) (1 : Canonical))) := by rw [hR]
    _ = mul inv.inverse.val.inverse A := by rw [mul_id_right]

/-- `matrixSignStep` preserves Hermiticity. -/
theorem matrixSignStep_hermitian {n : Nat} {S : SquareMatrix Canonical n}
    (hS : IsHermitian S) {d : Diagonalization S} (inv : Diagonalization.ClearInverse d) :
    IsHermitian (matrixSignStep inv) :=
  isHermitian_scale_real (isHermitian_add_mat hS (clearInverse_hermitian hS inv)) ((1 : Rational) / 2)

/-- `matrixSignStep` preserves commutation with `A`. -/
theorem matrixSignStep_commutes {n : Nat} {A S : SquareMatrix Canonical n}
    (hComm : mul A S = mul S A) {d : Diagonalization S} (inv : Diagonalization.ClearInverse d) :
    mul A (matrixSignStep inv) = mul (matrixSignStep inv) A := by
  unfold matrixSignStep
  rw [SquareMatrix.Arithmetic.mul_scale, SquareMatrix.Arithmetic.scale_mul,
    SquareMatrix.Arithmetic.mul_add, SquareMatrix.Arithmetic.add_mul,
    hComm, clearInverse_commutes hComm inv]

/-- Approximate half-line spectral projection `P̃ = (1/2) (I - S)` associated to an approximate
matrix sign `S`. -/
@[expose] def projectionApprox {n : Nat} (S : SquareMatrix Canonical n) : SquareMatrix Canonical n :=
  SquareMatrix.Arithmetic.scale ⟨(1 : Rational) / 2, 0⟩
    (SquareMatrix.Arithmetic.add (scaleIdentity (n := n) (1 : Canonical)) (SquareMatrix.Arithmetic.neg S))

/-- `projectionApprox S` is Hermitian whenever `S` is Hermitian. -/
theorem projectionApprox_hermitian {n : Nat} {S : SquareMatrix Canonical n} (hS : IsHermitian S) :
    IsHermitian (projectionApprox S) :=
  isHermitian_scale_real (isHermitian_sub (Diagonalization.realScalarIdentity_hermitian 1) hS)
    ((1 : Rational) / 2)

/-- `projectionApprox S` commutes with `A` whenever `S` commutes with `A`. -/
theorem projectionApprox_commutes {n : Nat} {A S : SquareMatrix Canonical n}
    (hComm : mul A S = mul S A) :
    mul A (projectionApprox S) = mul (projectionApprox S) A := by
  unfold projectionApprox
  rw [SquareMatrix.Arithmetic.mul_scale, SquareMatrix.Arithmetic.scale_mul,
    SquareMatrix.Arithmetic.mul_add, SquareMatrix.Arithmetic.add_mul,
    mat_mul_neg, mat_neg_mul, mul_id_right, mul_id_left, hComm]

private theorem projectionApprox_idempotent_entry (i s s2 : Canonical) :
    (⟨(1 : Rational) / 2, 0⟩ : Canonical) * ((⟨(1 : Rational) / 2, 0⟩ : Canonical) * (i + -s + (-s + - -s2))) +
      -((⟨(1 : Rational) / 2, 0⟩ : Canonical) * (i + -s)) =
    (⟨(1 : Rational) / 4, 0⟩ : Canonical) * (s2 + -i) := by
  have hQ : ((1 : Rational) / 2) * ((1 : Rational) / 2) = (1 : Rational) / 4 := by decide +kernel
  have hH : (1 : Rational) / 4 + -((1 : Rational) / 2) = -((1 : Rational) / 4) := by decide +kernel
  have h2H : (1 : Rational) / 4 * (-2) + (1 : Rational) / 2 = 0 := by decide +kernel
  have hScal (a b x : Rational) :
      (1 : Rational) / 2 * ((1 : Rational) / 2 * (a + -b + (-b + - -x))) + -((1 : Rational) / 2 * (a + -b)) =
      (1 : Rational) / 4 * (x + -a) := by
    have hL : (1 : Rational) / 2 * ((1 : Rational) / 2 * (a + -b + (-b + - -x))) + -((1 : Rational) / 2 * (a + -b)) =
        (((1 : Rational) / 2) * ((1 : Rational) / 2)) * x +
          (((1 : Rational) / 2) * ((1 : Rational) / 2) + -((1 : Rational) / 2)) * a +
          (((1 : Rational) / 2) * ((1 : Rational) / 2) * (-2) + (1 : Rational) / 2) * b := by ring1
    rw [hL, hQ, hH, h2H]
    ring1
  have hRealMul : ∀ (c : Rational) (z : Canonical),
      (⟨c, 0⟩ : Canonical) * z = ⟨c * z.re, c * z.im⟩ := by
    intro c z
    apply Gaussian.Basic.ext
    · change c * z.re - 0 * z.im = c * z.re; ring1
    · change c * z.im + 0 * z.re = c * z.im; ring1
  rw [hRealMul, hRealMul, hRealMul, hRealMul]
  apply Gaussian.Basic.ext
  · exact hScal i.re s.re s2.re
  · exact hScal i.im s.im s2.im

/-- Exact idempotency defect identity: `P̃² - P̃ = (1/4) (S² - I)`. -/
theorem projectionApprox_idempotent_defect {n : Nat} (S : SquareMatrix Canonical n) :
    SquareMatrix.Arithmetic.add (mul (projectionApprox S) (projectionApprox S))
      (SquareMatrix.Arithmetic.neg (projectionApprox S)) =
      SquareMatrix.Arithmetic.scale ⟨(1 : Rational) / 4, 0⟩
        (SquareMatrix.Arithmetic.add (mul S S)
          (SquareMatrix.Arithmetic.neg (scaleIdentity (n := n) (1 : Canonical)))) := by
  unfold projectionApprox
  rw [SquareMatrix.Arithmetic.mul_scale, SquareMatrix.Arithmetic.scale_mul,
    SquareMatrix.Arithmetic.add_mul, SquareMatrix.Arithmetic.mul_add, SquareMatrix.Arithmetic.mul_add,
    mat_neg_mul, mat_mul_neg, mat_mul_neg, mat_neg_mul, mul_id_right, mul_id_left, mul_id_right]
  apply SquareMatrix.matrix_ext
  intro r c
  rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply,
    SquareMatrix.Arithmetic.scale_apply, SquareMatrix.Arithmetic.scale_apply,
    SquareMatrix.Arithmetic.scale_apply, SquareMatrix.Arithmetic.scale_apply,
    SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.add_apply,
    SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply,
    SquareMatrix.Arithmetic.neg_apply, SquareMatrix.Arithmetic.neg_apply,
    SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply]
  exact projectionApprox_idempotent_entry (scaleIdentity (n := n) (1 : Canonical) r c) (S r c) (mul S S r c)

/-- Optimal certified Frobenius enclosure bound for an approximate matrix sign `S`:
if `S` is Hermitian, commutes with `P`, and for some `0 ≤ c` satisfies
`(v^* S v).re ≤ -c * ‖v‖²` on `Ran(P)` and `(v^* S v).re ≥ c * ‖v‖²` on `Ran(I - P)`, then
`4 * (c + 1) ^ 2 * Norm.matrix (projectionApprox S - P) ≤ Norm.matrix (S² - I)`.
In particular: `c = 0` yields `4 * ‖P̃ - P‖² ≤ ‖S² - I‖²`, and `c = 1` yields the asymptotically
exact `16 * ‖P̃ - P‖² ≤ ‖S² - I‖²`. -/
theorem projectionApprox_enclosure_bound {n : Nat}
    (S P : SquareMatrix Canonical n) (hS : IsHermitian S)
    (hP : IsHermitian P) (hIdem : mul P P = P) (hComm : mul S P = mul P S)
    {c : Rational} (hcNonneg : 0 ≤ c)
    (hNeg : ∀ v : Data.Vector Canonical n,
      (quadraticForm S (matrixVector P v)).re ≤ -(c * Norm.vector (matrixVector P v)))
    (hPos : ∀ v : Data.Vector Canonical n,
      c * Norm.vector (matrixVector (complProj P) v) ≤ (quadraticForm S (matrixVector (complProj P) v)).re) :
    4 * (c + 1) ^ 2 *
        Norm.matrix (SquareMatrix.Arithmetic.add (projectionApprox S) (SquareMatrix.Arithmetic.neg P)) ≤
      Norm.matrix (SquareMatrix.Arithmetic.add (mul S S)
        (SquareMatrix.Arithmetic.neg (scaleIdentity (n := n) (1 : Canonical)))) := by
  let J : SquareMatrix Canonical n :=
    SquareMatrix.Arithmetic.add (complProj P) (SquareMatrix.Arithmetic.neg P)
  have hAdjS : adjoint S = S := (isHermitian_iff_adjoint S).mp hS
  have hAdjP : adjoint P = P := (isHermitian_iff_adjoint P).mp hP
  have hAdjC : adjoint (complProj P) = complProj P :=
    (isHermitian_iff_adjoint _).mp (isHermitian_complProj hP)
  have hJHerm : IsHermitian J := isHermitian_sub (isHermitian_complProj hP) hP
  have hAdjJ : adjoint J = J := (isHermitian_iff_adjoint J).mp hJHerm
  have hJSq : mul J J = scaleIdentity (n := n) (1 : Canonical) := by
    dsimp only [J]
    rw [SquareMatrix.Arithmetic.add_mul, SquareMatrix.Arithmetic.mul_add, SquareMatrix.Arithmetic.mul_add,
      mat_neg_mul, mat_mul_neg, mat_mul_neg, mat_neg_mul,
      complProj_idempotent hIdem, hIdem, complProj_mul_eq_zero hIdem, mul_complProj_eq_zero hIdem]
    apply SquareMatrix.matrix_ext
    intro r col
    unfold complProj zeroMatrix
    rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.add_apply,
      SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply,
      SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply,
      SquareMatrix.Arithmetic.neg_apply, SquareMatrix.Arithmetic.neg_apply,
      matrixOfFn_apply]
    ring1
  have hCommSJ : mul S J = mul J S := by
    dsimp only [J]
    rw [SquareMatrix.Arithmetic.mul_add, SquareMatrix.Arithmetic.add_mul,
      mat_mul_neg, mat_neg_mul, commutes_complProj hComm, hComm]
  let D : SquareMatrix Canonical n :=
    SquareMatrix.Arithmetic.add (mul J S) (SquareMatrix.Arithmetic.neg (scaleIdentity (n := n) (1 : Canonical)))
  have hDiffD : SquareMatrix.Arithmetic.add (projectionApprox S) (SquareMatrix.Arithmetic.neg P) =
      SquareMatrix.Arithmetic.scale ⟨-((1 : Rational) / 2), 0⟩ (mul J D) := by
    dsimp only [D]
    rw [SquareMatrix.Arithmetic.mul_add, mat_mul_neg,
      ← Matrix.Multiplication.mul_assoc, hJSq, mul_id_left, mul_id_right]
    have hHalf2 : (-((1 : Rational) / 2)) * 2 = -1 := by decide +kernel
    have hLin (i s p : Rational) :
        (1 : Rational) / 2 * (i + -s) + -p = -((1 : Rational) / 2) * (s + -(i + -p + -p)) := by
      have hR : -((1 : Rational) / 2) * (s + -(i + -p + -p)) =
          (1 : Rational) / 2 * (i + -s) + ((-((1 : Rational) / 2)) * 2) * p := by ring1
      rw [hR, hHalf2]; ring1
    have hEntry (i s p : Canonical) :
        (⟨(1 : Rational) / 2, 0⟩ : Canonical) * (i + -s) + -p =
          (⟨-((1 : Rational) / 2), 0⟩ : Canonical) * (s + -(i + -p + -p)) := by
      apply Gaussian.Basic.ext
      · rw [Gaussian.Basic.add_re, Gaussian.Basic.mul_re, Gaussian.Basic.mul_re,
          Gaussian.Basic.neg_re, Gaussian.Basic.add_re, Gaussian.Basic.neg_re,
          Gaussian.Basic.add_re, Gaussian.Basic.neg_re, Gaussian.Basic.add_re,
          Gaussian.Basic.neg_re, Gaussian.Basic.add_re, Gaussian.Basic.neg_re]
        have h0 : ∀ t : Rational, (0 : Rational) * t = 0 := fun t => by ring1
        change (1 : Rational) / 2 * (i.re + -s.re) - 0 * _ + -p.re =
          -((1 : Rational) / 2) * (s.re + -(i.re + -p.re + -p.re)) - 0 * _
        rw [h0, h0]
        have hSub0 : ∀ t : Rational, t - 0 = t := fun t => by ring1
        rw [hSub0, hSub0]
        exact hLin i.re s.re p.re
      · rw [Gaussian.Basic.add_im, Gaussian.Basic.mul_im, Gaussian.Basic.mul_im,
          Gaussian.Basic.neg_im, Gaussian.Basic.add_im, Gaussian.Basic.neg_im,
          Gaussian.Basic.add_im, Gaussian.Basic.neg_im, Gaussian.Basic.add_im,
          Gaussian.Basic.neg_im, Gaussian.Basic.add_im, Gaussian.Basic.neg_im]
        have h0 : ∀ t : Rational, (0 : Rational) * t = 0 := fun t => by ring1
        change (1 : Rational) / 2 * (i.im + -s.im) + 0 * _ + -p.im =
          -((1 : Rational) / 2) * (s.im + -(i.im + -p.im + -p.im)) + 0 * _
        rw [h0, h0]
        have hAdd0 : ∀ t : Rational, t + 0 = t := fun t => by ring1
        rw [hAdd0, hAdd0]
        exact hLin i.im s.im p.im
    apply SquareMatrix.matrix_ext
    intro r col
    unfold projectionApprox
    dsimp only [J, complProj]
    rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply,
      SquareMatrix.Arithmetic.scale_apply, SquareMatrix.Arithmetic.add_apply,
      SquareMatrix.Arithmetic.neg_apply, SquareMatrix.Arithmetic.scale_apply,
      SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply,
      SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply,
      SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply]
    exact hEntry (scaleIdentity (n := n) (1 : Canonical) r col) (S r col) (P r col)
  have hNormDiff : 4 * Norm.matrix (SquareMatrix.Arithmetic.add (projectionApprox S)
      (SquareMatrix.Arithmetic.neg P)) = Norm.matrix D := by
    rw [hDiffD]
    have hNegHalfSq : (-((1 : Rational) / 2)) ^ 2 = (1 : Rational) / 4 := by decide +kernel
    have hFourQ : (4 : Rational) * ((1 : Rational) / 4) = 1 := by decide +kernel
    have hScaleN : Norm.matrix (SquareMatrix.Arithmetic.scale ⟨-((1 : Rational) / 2), 0⟩ (mul J D)) =
        ((1 : Rational) / 4) * Norm.matrix (mul J D) := by
      unfold Norm.matrix Norm.vector
      rw [← sumFin_mul_left]
      apply sumFin_congr
      intro i
      rw [← sumFin_mul_left]
      apply sumFin_congr
      intro j
      rw [SquareMatrix.Arithmetic.scale_apply, Gaussian.Norm.Basic.normSq, Gaussian.Norm.Basic.normSq,
        Gaussian.Basic.mul_re, Gaussian.Basic.mul_im]
      change (-((1 : Rational) / 2) * (mul J D i j).re - 0 * (mul J D i j).im) ^ 2 +
          (-((1 : Rational) / 2) * (mul J D i j).im + 0 * (mul J D i j).re) ^ 2 =
        (1 : Rational) / 4 * ((mul J D i j).re ^ 2 + (mul J D i j).im ^ 2)
      have hL : (-((1 : Rational) / 2) * (mul J D i j).re - 0 * (mul J D i j).im) ^ 2 +
          (-((1 : Rational) / 2) * (mul J D i j).im + 0 * (mul J D i j).re) ^ 2 =
        (-((1 : Rational) / 2)) ^ 2 * ((mul J D i j).re ^ 2 + (mul J D i j).im ^ 2) := by ring1
      rw [hL, hNegHalfSq]
    have hNormJD : Norm.matrix (mul J D) = Norm.matrix D := by
      rw [← trace_adjoint_mul_self_re (mul J D), ← trace_adjoint_mul_self_re D,
        adjoint_mul, hAdjJ, Matrix.Multiplication.mul_assoc,
        ← Matrix.Multiplication.mul_assoc J J D, hJSq, mul_id_left]
    rw [hScaleN, hNormJD, ← _root_.mul_assoc, hFourQ, one_mul]
  let B := SquareMatrix.Arithmetic.add (mul S S)
    (SquareMatrix.Arithmetic.neg (scaleIdentity (n := n) (1 : Canonical)))
  let M := SquareMatrix.Arithmetic.add (mul J S) (scaleIdentity (n := n) (1 : Canonical))
  have hB_eq : B = mul M D := by
    dsimp only [B, M, D]
    rw [SquareMatrix.Arithmetic.add_mul, SquareMatrix.Arithmetic.mul_add, SquareMatrix.Arithmetic.mul_add,
      mat_mul_neg, mat_mul_neg, mul_id_right, mul_id_left, mul_id_right]
    have hJSJS : mul (mul J S) (mul J S) = mul S S := by
      rw [Matrix.Multiplication.mul_assoc, ← Matrix.Multiplication.mul_assoc S J S, hCommSJ,
        ← Matrix.Multiplication.mul_assoc, ← Matrix.Multiplication.mul_assoc J J S, hJSq, mul_id_left]
    rw [hJSJS]
    apply SquareMatrix.matrix_ext
    intro r col
    rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply,
      SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.add_apply,
      SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply,
      SquareMatrix.Arithmetic.neg_apply]
    ring1
  let N := SquareMatrix.Arithmetic.add (mul J S) (SquareMatrix.Arithmetic.neg (scaleIdentity (n := n) ⟨c, 0⟩))
  have hNPos : ∀ v : Data.Vector Canonical n, 0 ≤ (quadraticForm N v).re := by
    intro v
    have hSplitN : N = SquareMatrix.Arithmetic.add
        (mul (adjoint (complProj P)) (mul N (complProj P)))
        (mul (adjoint P) (mul N P)) := by
      have hCommNP : mul N P = mul P N := by
        dsimp only [N, J]
        rw [SquareMatrix.Arithmetic.add_mul, SquareMatrix.Arithmetic.mul_add,
          mat_neg_mul, mat_mul_neg]
        congr 1
        · rw [Matrix.Multiplication.mul_assoc, hComm, ← Matrix.Multiplication.mul_assoc]
          have hJP : mul (SquareMatrix.Arithmetic.add (complProj P) (SquareMatrix.Arithmetic.neg P)) P =
              mul P (SquareMatrix.Arithmetic.add (complProj P) (SquareMatrix.Arithmetic.neg P)) := by
            rw [SquareMatrix.Arithmetic.add_mul, SquareMatrix.Arithmetic.mul_add,
              mat_neg_mul, mat_mul_neg, complProj_mul_eq_zero hIdem, mul_complProj_eq_zero hIdem]
          rw [hJP, Matrix.Multiplication.mul_assoc]
        · congr 1
          rw [scaleIdentity_mul, mul_scaleIdentity]
          apply SquareMatrix.matrix_ext
          intro r col
          rw [matrixOfFn_apply, matrixOfFn_apply]
          ring1
      rw [hAdjP, hAdjC, hCommNP, commutes_complProj hCommNP,
        ← Matrix.Multiplication.mul_assoc, ← Matrix.Multiplication.mul_assoc,
        complProj_idempotent hIdem, hIdem, ← SquareMatrix.Arithmetic.add_mul]
      have hSum : SquareMatrix.Arithmetic.add (complProj P) P = scaleIdentity (n := n) (1 : Canonical) := by
        apply SquareMatrix.matrix_ext
        intro r col
        unfold complProj
        rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.add_apply,
          SquareMatrix.Arithmetic.neg_apply]
        ring1
      rw [hSum, mul_id_left]
    conv_rhs => rw [hSplitN]
    rw [quadraticForm_add, Gaussian.Basic.add_re]
    have hC1 : quadraticForm (mul (adjoint (complProj P)) (mul N (complProj P))) v =
        quadraticForm N (matrixVector (complProj P) v) := by
      rw [← Matrix.Multiplication.mul_assoc]; exact quadraticForm_congruence N (complProj P) v
    have hC2 : quadraticForm (mul (adjoint P) (mul N P)) v =
        quadraticForm N (matrixVector P v) := by
      rw [← Matrix.Multiplication.mul_assoc]; exact quadraticForm_congruence N P v
    rw [hC1, hC2]
    have hTerm1 : 0 ≤ (quadraticForm N (matrixVector (complProj P) v)).re := by
      let u := matrixVector (complProj P) v
      have hJu : matrixVector J u = u := by
        dsimp only [J, u]
        rw [← matrixVector_mul, SquareMatrix.Arithmetic.add_mul, mat_neg_mul,
          complProj_idempotent hIdem, mul_complProj_eq_zero hIdem]
        apply Vector.Basic.vector_ext
        intro i
        rw [matrixVector_apply, matrixVector_apply]
        exact sumFin_congr fun j => by
          rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply,
            zeroMatrix, matrixOfFn_apply]; ring1
      have hQJS : quadraticForm (mul J S) u = quadraticForm S u := by
        unfold quadraticForm
        rw [← hCommSJ, matrixVector_mul, hJu]
      dsimp only [N]
      rw [quadraticForm_add, quadraticForm_neg, Gaussian.Basic.add_re, Gaussian.Basic.neg_re,
        hQJS, quadraticForm_scaleIdentity_re]
      have h := add_le_add_right_direct (hPos v) (-(c * Norm.vector u))
      have hL : c * Norm.vector u + -(c * Norm.vector u) = 0 := by ring1
      rw [hL] at h
      exact h
    have hTerm2 : 0 ≤ (quadraticForm N (matrixVector P v)).re := by
      let u := matrixVector P v
      have hJu : matrixVector J u = Vector.Basic.vectorOfFn fun i => -(u i) := by
        dsimp only [J, u]
        rw [← matrixVector_mul, SquareMatrix.Arithmetic.add_mul, mat_neg_mul,
          complProj_mul_eq_zero hIdem, hIdem]
        apply Vector.Basic.vector_ext
        intro i
        rw [matrixVector_apply, Vector.Basic.vectorOfFn_apply, matrixVector_apply, ← sumFin_neg]
        exact sumFin_congr fun j => by
          rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply,
            zeroMatrix, matrixOfFn_apply]; ring1
      have hQJS : quadraticForm (mul J S) u = -(quadraticForm S u) := by
        unfold quadraticForm
        rw [← hCommSJ, matrixVector_mul, hJu]
        unfold Vector.Dot.dot
        rw [← sumFin_neg]
        apply sumFin_congr
        intro i
        rw [matrixVector_apply, matrixVector_apply]
        have hRow : sumFin (fun j => S i j * Vector.Basic.vectorOfFn (fun k => -(u k)) j) =
            -(sumFin fun j => S i j * u j) := by
          rw [← sumFin_neg]
          exact sumFin_congr fun j => by rw [Vector.Basic.vectorOfFn_apply]; ring1
        rw [hRow]; ring1
      dsimp only [N]
      rw [quadraticForm_add, quadraticForm_neg, Gaussian.Basic.add_re, Gaussian.Basic.neg_re,
        hQJS, Gaussian.Basic.neg_re, quadraticForm_scaleIdentity_re]
      have h := add_le_add_right_direct (neg_le_neg_direct (hNeg v)) (-(c * Norm.vector u))
      have hL : -( -(c * Norm.vector u)) + -(c * Norm.vector u) = 0 := by ring1
      rw [hL] at h
      exact h
    have h := add_le_add_direct hTerm1 hTerm2
    rw [add_zero] at h
    exact h
  have hMLower : ∀ v : Data.Vector Canonical n, (c + 1) * Norm.vector v ≤ (quadraticForm M v).re := by
    intro v
    have hMSplit : M = SquareMatrix.Arithmetic.add N (scaleIdentity (n := n) ⟨c + 1, 0⟩) := by
      apply SquareMatrix.matrix_ext
      intro r col
      dsimp only [M, N]
      rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.add_apply,
        SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply,
        scaleIdentity_apply, scaleIdentity_apply, scaleIdentity_apply]
      by_cases hEq : r = col
      · rw [ite_eq_left hEq, ite_eq_left hEq, ite_eq_left hEq]
        apply Gaussian.Basic.ext
        · change (mul J S r col).re + 1 = (mul J S r col).re + -c + (c + 1); ring1
        · change (mul J S r col).im + 0 = (mul J S r col).im + -0 + 0; ring1
      · rw [ite_eq_right hEq, ite_eq_right hEq, ite_eq_right hEq]
        ring1
    rw [hMSplit, quadraticForm_add, Gaussian.Basic.add_re, quadraticForm_scaleIdentity_re]
    have h := add_le_add_right_direct (hNPos v) ((c + 1) * Norm.vector v)
    rw [zero_add] at h
    exact h
  have hTrDB : (c + 1) * Norm.matrix D ≤ (trace (mul (adjoint D) B)).re := by
    rw [hB_eq, trace_adjoint_mul_mul_eq_col_quadForms, sumFin_re, norm_matrix_eq_sum_col_norm, ← sumFin_mul_left]
    exact sumFin_le fun j => hMLower (matrixCol D j)
  have hc1Nonneg : (0 : Rational) ≤ c + 1 := by
    have h := add_le_add_direct hcNonneg (show (0 : Rational) ≤ 1 by decide +kernel)
    rw [add_zero] at h
    exact h
  have hYoung := trace_adjoint_mul_re_le_young (c + 1) D B
  have hScaled : 2 * (c + 1) ^ 2 * Norm.matrix D ≤ (c + 1) ^ 2 * Norm.matrix D + Norm.matrix B := by
    have hMul := mul_le_mul_of_nonneg_left_direct hTrDB
      (mul_nonneg_direct (show (0 : Rational) ≤ 2 by decide +kernel) hc1Nonneg)
    have hL : 2 * (c + 1) * ((c + 1) * Norm.matrix D) = 2 * (c + 1) ^ 2 * Norm.matrix D := by ring1
    rw [hL] at hMul
    exact hMul.trans hYoung
  have hSub : (c + 1) ^ 2 * Norm.matrix D ≤ Norm.matrix B := by
    have h := add_le_add_right_direct hScaled (-((c + 1) ^ 2 * Norm.matrix D))
    have hL : 2 * (c + 1) ^ 2 * Norm.matrix D + -((c + 1) ^ 2 * Norm.matrix D) =
        (c + 1) ^ 2 * Norm.matrix D := by ring1
    have hR : (c + 1) ^ 2 * Norm.matrix D + Norm.matrix B + -((c + 1) ^ 2 * Norm.matrix D) =
        Norm.matrix B := by ring1
    rw [hL, hR] at h
    exact h
  rw [← hNormDiff] at hSub
  have hRearr : (c + 1) ^ 2 * (4 * Norm.matrix (SquareMatrix.Arithmetic.add (projectionApprox S)
        (SquareMatrix.Arithmetic.neg P))) =
      4 * (c + 1) ^ 2 * Norm.matrix (SquareMatrix.Arithmetic.add (projectionApprox S)
        (SquareMatrix.Arithmetic.neg P)) := by ring1
  rw [hRearr] at hSub
  exact hSub

end Purelib.LinearAlgebra.SpectralFlow.Branches
