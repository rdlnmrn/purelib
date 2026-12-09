module

public import Purelib.LinearAlgebra.PolynomialMatrix.Basic
public import Purelib.LinearAlgebra.PolynomialMatrix.Evaluation
public import Purelib.LinearAlgebra.Matrix.Hermitian
public import Purelib.Polynomial.Dense.Gaussian.Conjugate

/-! Polynomial matrix products, conjugate transposes, and congruences on real parameter values. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Algebra

open Purelib.Data
open Gaussian.Basic (Canonical)
open Rat.Fraction (Rational)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_succ sumFin_congr)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix
open Multiplication (mul)
open Hermitian (adjoint adjoint_apply)
open Purelib.LinearAlgebra.PolynomialMatrix
open Purelib.LinearAlgebra.PolynomialMatrix.Basic (GaussianMatrix)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian

/-- Entrywise polynomial conjugate transpose `P*` (conjugating coefficients and transposing indices). -/
@[expose] def polyAdjoint {n : Nat} (P : GaussianMatrix n) : GaussianMatrix n :=
  matrixOfFn fun r c => Conjugate.polynomial (P c r)

/-- Finite sum of `k` dense Gaussian polynomials. -/
@[expose] def polySumFin : {k : Nat} → (Fin k → DensePolynomial Canonical) → DensePolynomial Canonical
  | 0, _ => 0
  | _ + 1, f => f 0 + polySumFin fun i => f i.succ

/-- Evaluating `polySumFin f` at `z` equals `sumFin` of the pointwise evaluations. -/
private theorem eval_polySumFin : ∀ {k : Nat} (f : Fin k → DensePolynomial Canonical) (z : Canonical),
    (polySumFin f).eval z = sumFin (fun i => (f i).eval z)
  | 0, _, _ => rfl
  | _ + 1, f, z => by
      rw [sumFin_succ]
      change (f 0 + polySumFin fun i => f i.succ).eval z =
        (f 0).eval z + sumFin fun i => (f i.succ).eval z
      rw [DensePolynomial.eval_add, eval_polySumFin]

/-- Exact product of two polynomial matrices over `DensePolynomial Canonical`. -/
@[expose] def polyMatMul {n : Nat} (A B : GaussianMatrix n) : GaussianMatrix n :=
  matrixOfFn fun r c => polySumFin fun k : Fin n => A r k * B k c

/-- Evaluating `polyAdjoint P` at a real rational `t` gives `adjoint (evalMatrix ⟨t, 0⟩ P)`. -/
theorem eval_polyAdjoint {n : Nat} (P : GaussianMatrix n) (t : Rational) :
    Evaluation.evalMatrix ⟨t, 0⟩ (polyAdjoint P) = adjoint (Evaluation.evalMatrix ⟨t, 0⟩ P) := by
  apply SquareMatrix.matrix_ext
  intro r c
  rw [Evaluation.evalMatrix_apply, adjoint_apply, Evaluation.evalMatrix_apply]
  unfold polyAdjoint
  rw [matrixOfFn_apply, Conjugate.eval,
    show (⟨t, 0⟩ : Canonical).conj = ⟨t, 0⟩ from Canonical.ext rfl neg_zero]
  rfl

/-- Evaluating `polyMatMul A B` at any `z : Canonical` gives the scalar matrix product. -/
theorem eval_polyMatMul {n : Nat} (A B : GaussianMatrix n) (z : Canonical) :
    Evaluation.evalMatrix z (polyMatMul A B) =
      mul (Evaluation.evalMatrix z A) (Evaluation.evalMatrix z B) := by
  apply SquareMatrix.matrix_ext
  intro r c
  rw [Evaluation.evalMatrix_apply, Multiplication.mul_apply]
  unfold polyMatMul
  rw [matrixOfFn_apply, eval_polySumFin]
  apply sumFin_congr
  intro k
  rw [DensePolynomial.eval_mul, Evaluation.evalMatrix_apply, Evaluation.evalMatrix_apply]

/-- Polynomial Hermitian congruence `P* H P`. -/
@[expose] def polyCongruence {n : Nat} (P H : GaussianMatrix n) : GaussianMatrix n :=
  polyMatMul (polyMatMul (polyAdjoint P) H) P

/-- Evaluating `polyCongruence P H` at a real rational `t` gives `P(t)* H(t) P(t)`. -/
theorem eval_polyCongruence {n : Nat} (P H : GaussianMatrix n) (t : Rational) :
    Evaluation.evalMatrix ⟨t, 0⟩ (polyCongruence P H) =
      mul (mul (adjoint (Evaluation.evalMatrix ⟨t, 0⟩ P)) (Evaluation.evalMatrix ⟨t, 0⟩ H))
        (Evaluation.evalMatrix ⟨t, 0⟩ P) := by
  unfold polyCongruence
  rw [eval_polyMatMul, eval_polyMatMul, eval_polyAdjoint]

end Purelib.LinearAlgebra.SpectralFlow.Algebra
