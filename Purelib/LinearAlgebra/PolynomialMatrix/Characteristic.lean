module

public import Purelib.LinearAlgebra.PolynomialMatrix.Determinant.Bivariate
public import Purelib.LinearAlgebra.PolynomialMatrix.Evaluation
public import Purelib.Polynomial.Dense.Bivariate.Specialization
public import Purelib.Data.Gaussian.Field

/-! Actual characteristic determinant of a polynomial matrix family. -/

public section

namespace Purelib.LinearAlgebra.PolynomialMatrix.Characteristic

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.Polynomial.Dense

/-- The bivariate entries of the actual pencil `z I - H(t)`.

The outer variable is the spectral coordinate and the inner variable is the
original parameter. Every constant-in-spectral-coordinate entry retains the
original polynomial coefficient table. -/
@[expose] def pencil {n : Nat} (entries : Basic.Matrix Canonical n) :
    SquareMatrix (Bivariate.Basic.DenseBivariate Canonical) n :=
  SquareMatrix.matrixOfFn fun row column =>
    Bivariate.Basic.sub (if row = column then Bivariate.Basic.outerX else Bivariate.Basic.zero)
      ⟨[entries row column]⟩

/-- The actual bivariate Laplace determinant of the original polynomial pencil. -/
@[expose] def polynomial {n : Nat} (entries : Basic.Matrix Canonical n) :
    Bivariate.Basic.DenseBivariate Canonical :=
  Determinant.Bivariate.determinant n (pencil entries)

/-- A pencil entry evaluates to the same spectral scalar minus the original entry. -/
theorem eval_pencil {n : Nat} (entries : Basic.Matrix Canonical n) (z t : Canonical)
    (row column : Fin n) :
    Bivariate.Basic.eval (pencil entries row column) z t =
      (if row = column then z else 0) - (entries row column).eval t := by
  rw [pencil, SquareMatrix.matrixOfFn_apply, Bivariate.Basic.eval_sub]
  have value : Bivariate.Basic.eval
      (⟨[entries row column]⟩ : Bivariate.Basic.DenseBivariate Canonical) z t =
      (entries row column).eval t := by
    change (0 : Canonical) * z + (entries row column).eval t = _
    rw [zero_mul, zero_add]
  rw [value]
  by_cases same : row = column
  · rw [ite_eq_left same, Bivariate.Basic.eval_outerX, ite_eq_left same]
  · rw [ite_eq_right same, Bivariate.Basic.eval_zero, ite_eq_right same]

/-- Bivariate evaluation gives the actual scalar Laplace determinant of `z I - H(t)`. -/
theorem eval_polynomial {n : Nat} (entries : Basic.Matrix Canonical n) (z t : Canonical) :
    Bivariate.Basic.eval (polynomial entries) z t =
      SquareMatrix.Determinant.Laplace.scalarDeterminant n
        (SquareMatrix.matrixOfFn fun row column =>
          (if row = column then z else 0) - (entries row column).eval t) := by
  rw [polynomial, Determinant.Bivariate.eval_determinant]
  apply SquareMatrix.Determinant.Laplace.scalarDeterminant_congr
  intro row column
  rw [SquareMatrix.matrixOfFn_apply, SquareMatrix.matrixOfFn_apply, eval_pencil]

/-- Specialization retains the original parameter and evaluates as its actual characteristic determinant. -/
theorem eval_specialization {n : Nat} (entries : Basic.Matrix Canonical n) (z t : Canonical) :
    (Bivariate.Specialization.atInner t (polynomial entries)).eval z =
      SquareMatrix.Determinant.Laplace.scalarDeterminant n
        (SquareMatrix.matrixOfFn fun row column =>
          (if row = column then z else 0) - (entries row column).eval t) := by
  rw [Bivariate.Specialization.eval_atInner, eval_polynomial]

end Purelib.LinearAlgebra.PolynomialMatrix.Characteristic
