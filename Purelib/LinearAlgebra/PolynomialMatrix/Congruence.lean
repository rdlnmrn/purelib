module

public import Purelib.LinearAlgebra.PolynomialMatrix.Evaluation
public import Purelib.LinearAlgebra.Matrix.Hermitian
public import Purelib.Data.Gaussian.Field

/-! Constant polynomial matrices and Hermitian congruence by a fixed Gaussian basis. -/

public section

namespace Purelib.LinearAlgebra.PolynomialMatrix

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix.Hermitian (adjoint)
open Purelib.LinearAlgebra.Matrix.Multiplication (mul)

/-- Embed the original scalar matrix as a matrix of constant polynomials. -/
@[expose] def constant {K : Type*} {n : Nat} (a : SquareMatrix K n) : Basic.Matrix K n :=
  SquareMatrix.matrixOfFn fun i j => DensePolynomial.constant (a i j)

/-- Evaluating a constant matrix at any parameter returns the original scalar matrix. -/
theorem eval_constant {K : Type*} [ExplicitField K] [DecidableEq K] {n : Nat} (a : SquareMatrix K n) (t : K) :
    Evaluation.evalMatrix t (constant a) = a := by
  apply SquareMatrix.matrix_ext
  intro i j
  rw [Evaluation.evalMatrix_apply, constant, SquareMatrix.matrixOfFn_apply, DensePolynomial.eval_constant]

/-- Apply the fixed Gaussian basis and its original adjoint to a polynomial matrix. -/
def inBasis {n : Nat} (a : Basic.Matrix Canonical n) (u : SquareMatrix Canonical n) : Basic.Matrix Canonical n :=
  Basic.mul (Basic.mul (constant (adjoint u)) a) (constant u)

/-- The polynomial congruence specializes to the same constant basis at every parameter. -/
theorem eval_inBasis {n : Nat} (a : Basic.Matrix Canonical n) (u : SquareMatrix Canonical n) (t : Canonical) :
    Evaluation.evalMatrix t (inBasis a u) = mul (mul (adjoint u) (Evaluation.evalMatrix t a)) u := by
  rw [inBasis, Evaluation.eval_matrixMul, Evaluation.eval_matrixMul, eval_constant, eval_constant]

end Purelib.LinearAlgebra.PolynomialMatrix

end
