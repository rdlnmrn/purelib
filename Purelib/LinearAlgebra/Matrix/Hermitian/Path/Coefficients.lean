module

public import Purelib.LinearAlgebra.Matrix.Hermitian.Path.Piece
public import Purelib.Polynomial.Dense.Rational.Basic
public import Purelib.Polynomial.Dense.Gaussian.Components
import Purelib.Polynomial.Dense.Gaussian.Extensionality
import Purelib.LinearAlgebra.Matrix.Hermitian.Coercivity
import Purelib.LinearAlgebra.Vector.Unit

/-! Real-axis recognition of coefficientwise Hermitian polynomial matrices and their rational diagonal entries. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Hermitian.Path.RawPiece

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Gaussian
open Purelib.LinearAlgebra.PolynomialMatrix.Evaluation (evalMatrix_apply)
open Purelib.LinearAlgebra.Vector.Unit (unitVector)

variable {n : Nat} (p : RawPiece n)

/-- Hermitian evaluations on the rational axis suffice for coefficientwise Hermitian symmetry. -/
theorem coefficientHermitian_of_eval (evaluations : ∀ t, IsHermitian (p.eval t)) : CoefficientHermitian p := by
  intro i j
  apply Extensionality.gaussian_normalized_eq_of_real_eval_eq
    (DensePolynomial.normalize_normalize _) (DensePolynomial.normalize_normalize _)
  intro t
  have eq := evaluations t i j
  unfold RawPiece.eval at eq
  rw [evalMatrix_apply, evalMatrix_apply] at eq
  have fixed : (⟨t, 0⟩ : Canonical).conj = ⟨t, 0⟩ := Canonical.ext rfl neg_zero
  rw [DensePolynomial.eval_normalize, DensePolynomial.eval_normalize, Conjugate.eval, fixed]
  exact eq

/-- The real polynomial on the original diagonal coordinate. -/
@[expose] def diagonalPolynomial (i : Fin n) : CoordinatePolynomial := Components.realPart (p.entries i i)

/-- The original diagonal entry of a Hermitian polynomial matrix is the real-axis embedding of its polynomial. -/
theorem eval_diagonalPolynomial (h : CoefficientHermitian p) (t : Rational) (i : Fin n) :
    p.eval t i i = ⟨(p.diagonalPolynomial i).eval t, 0⟩ := by
  apply Canonical.ext
  · unfold diagonalPolynomial RawPiece.eval
    rw [evalMatrix_apply]
    exact (Components.eval_realPart _ _).symm
  · have real := quadraticForm_im_zero (p.eval_hermitian h t) (unitVector i)
    rwa [quadraticForm_unitVector] at real

end Purelib.LinearAlgebra.Matrix.Hermitian.Path.RawPiece

end
