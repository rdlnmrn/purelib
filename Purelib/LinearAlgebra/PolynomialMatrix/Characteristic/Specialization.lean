module

public import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic
public import Purelib.LinearAlgebra.PolynomialMatrix.Pencil
public import Purelib.LinearAlgebra.PolynomialMatrix.Determinant.Leading
import Purelib.Polynomial.Dense.Gaussian.Extensionality

/-! Coefficient-level specialization of the actual characteristic determinant. -/

public section

namespace Purelib.LinearAlgebra.PolynomialMatrix.Characteristic

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Basic (DensePolynomial)

/-- The actual characteristic specialization equals the actual pencil determinant after normalization.

The normalized coefficient tables belong to the same original polynomial
entries and parameter evaluation. The right side is the existing Laplace
determinant, not the independently computed scaled-inverse fallback scalar. -/
theorem normalize_specialization_eq_determinant {n : Nat} (entries : Basic.Matrix Canonical n)
    (t : Canonical) :
    (Bivariate.Specialization.atInner t (polynomial entries)).normalize =
      (Determinant.determinant n (Pencil.coefficients (Evaluation.evalMatrix t entries))).normalize := by
  apply Gaussian.Extensionality.gaussian_normalized_eq_of_eval_eq
  · exact DensePolynomial.normalize_normalize _
  · exact DensePolynomial.normalize_normalize _
  · intro z
    rw [DensePolynomial.eval_normalize, DensePolynomial.eval_normalize, eval_specialization,
      Determinant.eval_determinant]
    apply SquareMatrix.Determinant.Laplace.scalarDeterminant_congr
    intro row column
    rw [SquareMatrix.matrixOfFn_apply, SquareMatrix.matrixOfFn_apply, Pencil.eval_entry,
      Evaluation.evalMatrix_apply]

/-- The normalized actual characteristic specialization has degree at most the matrix dimension.

The bound uses the original evaluated pencil and the same Laplace determinant;
it applies in dimension zero as well as at every displayed parameter value. -/
theorem specialization_degreeAtMost {n : Nat} (entries : Basic.Matrix Canonical n)
    (t : Canonical) :
    Leading.DegreeAtMost (Bivariate.Specialization.atInner t (polynomial entries)).normalize n := by
  have bound := Determinant.degreeAtMost n (Pencil.coefficients (Evaluation.evalMatrix t entries))
    (Pencil.leading (Evaluation.evalMatrix t entries)).atMost
  rw [normalize_specialization_eq_determinant, bound.normalized]
  exact bound

/-- The actual normalized characteristic specialization is monic of degree the dimension.

Its retained polynomial is the specialization of the original bivariate
determinant, with no reference to a scaled-inverse fallback scalar. -/
theorem specialization_monicLeading {n : Nat} (entries : Basic.Matrix Canonical n)
    (t : Canonical) :
    Leading.LeadingTerm (Bivariate.Specialization.atInner t (polynomial entries)).normalize n 1 := by
  have leading := Determinant.monicLeading n (Pencil.coefficients (Evaluation.evalMatrix t entries))
    (Pencil.leading (Evaluation.evalMatrix t entries))
  rw [normalize_specialization_eq_determinant, leading.normalized]
  exact leading

end Purelib.LinearAlgebra.PolynomialMatrix.Characteristic
