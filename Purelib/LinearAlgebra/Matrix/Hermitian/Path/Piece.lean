module

public import Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization.Endpoint
public import Purelib.LinearAlgebra.PolynomialMatrix.Evaluation
public import Purelib.LinearAlgebra.PolynomialMatrix.Determinant
public import Purelib.Polynomial.Dense.Gaussian.Conjugate
import Purelib.LinearAlgebra.Matrix.Pivot
import Purelib.Data.Gaussian.Field
meta import Purelib.Elab.ConstructiveInjectivity

/-! Original polynomial matrix pieces and their finite Hermitian checks. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Hermitian.Path

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.LinearAlgebra.PolynomialMatrix
open Purelib.Polynomial.Dense.Gaussian
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix

set_option genInjectivity false in
/-- A polynomial matrix piece retains its original bounds and coefficient tables. -/
structure RawPiece (n : Nat) where
  /-- The initial rational parameter. -/
  start : Rational
  /-- The final rational parameter. -/
  stop : Rational
  /-- The original Gaussian polynomial entries. -/
  entries : Basic.Matrix Canonical n

constructive_injectivity RawPiece

/-- Coefficientwise Hermitian equality, allowing harmless leading zero coefficients. -/
@[expose] def CoefficientHermitian {n : Nat} (piece : RawPiece n) : Prop :=
  ∀ row column, (piece.entries row column).normalize =
    (Conjugate.polynomial (piece.entries column row)).normalize

/-- Evaluate the original polynomial matrix at a real rational parameter. -/
@[expose] def RawPiece.eval {n : Nat} (piece : RawPiece n) (t : Rational) :
    SquareMatrix Canonical n :=
  Evaluation.evalMatrix ⟨t, 0⟩ piece.entries

/-- Coefficientwise Hermitian equality implies Hermitian evaluations at every real parameter. -/
theorem RawPiece.eval_hermitian {n : Nat} (piece : RawPiece n)
    (hermitian : CoefficientHermitian piece) (t : Rational) : IsHermitian (piece.eval t) := by
  intro row column
  change Evaluation.evalMatrix (⟨t, 0⟩ : Canonical) piece.entries row column =
    Purelib.Data.Gaussian.Basic.conj (Evaluation.evalMatrix (⟨t, 0⟩ : Canonical) piece.entries column row)
  rw [Evaluation.evalMatrix_apply, Evaluation.evalMatrix_apply]
  have equal := congrArg (fun p : DensePolynomial Canonical => p.eval (⟨t, 0⟩ : Canonical))
    (hermitian row column)
  rw [DensePolynomial.eval_normalize, DensePolynomial.eval_normalize, Conjugate.eval] at equal
  have realConj : Canonical.conj (⟨t, 0⟩ : Canonical) = ⟨t, 0⟩ := by
    apply Purelib.Data.Gaussian.Basic.ext
    · rfl
    · exact neg_zero
  rw [realConj] at equal
  exact equal

set_option genInjectivity false in
/-- A finite check retains either a precise failed condition or the valid original piece. -/
inductive PieceCheck {n : Nat} (piece : RawPiece n) where
  /-- The displayed bounds are not strictly increasing. -/
  | unordered (failure : ¬ piece.start < piece.stop)
  /-- The two original coefficient tables disagree at the retained indices. -/
  | nonHermitian (row column : Fin n)
      (failure : (piece.entries row column).normalize ≠
        (Conjugate.polynomial (piece.entries column row)).normalize)
  /-- The original bounds and all original coefficient tables pass. -/
  | valid (ordered : piece.start < piece.stop) (hermitian : CoefficientHermitian piece)

constructive_injectivity PieceCheck

/-- Check ordering and scan every original matrix coordinate for a Hermitian mismatch. -/
@[expose] def checkPiece {n : Nat} (piece : RawPiece n) : PieceCheck piece := by
  if ordered : piece.start < piece.stop then
    let mismatch := fun row column : Fin n =>
      if (piece.entries row column).normalize =
          (Conjugate.polynomial (piece.entries column row)).normalize then (0 : Nat) else 1
    match Pivot.scan mismatch with
    | .found row column nonzero =>
      apply PieceCheck.nonHermitian row column
      intro equal
      apply nonzero
      exact ite_eq_left equal
    | .zero allZero =>
      apply PieceCheck.valid ordered
      unfold CoefficientHermitian
      intro row column
      by_cases equal : (piece.entries row column).normalize =
          (Conjugate.polynomial (piece.entries column row)).normalize
      · exact equal
      · have impossible := allZero row column
        change (if (piece.entries row column).normalize =
          (Conjugate.polynomial (piece.entries column row)).normalize then (0 : Nat) else 1) = 0 at impossible
        rw [ite_eq_right equal] at impossible
        exact Nat.noConfusion impossible
  else
    exact .unordered ordered

/-- Prepare a gap or singular witness from this piece's actual evaluation. -/
@[expose] def RawPiece.prepareAt {n : Nat} (piece : RawPiece n)
    (hermitian : CoefficientHermitian piece) (t : Rational) :
    Diagonalization.EndpointPreparation (piece.eval t) (piece.eval_hermitian hermitian t) :=
  Diagonalization.prepareEndpoint (piece.eval t) (piece.eval_hermitian hermitian t)

/-- The actual Laplace determinant polynomial of an original matrix piece. -/
@[expose] def RawPiece.determinant {n : Nat} (piece : RawPiece n) :
    Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial :=
  Determinant.determinant n piece.entries

/-- The determinant polynomial evaluates to the determinant of the same original matrix reading. -/
theorem RawPiece.eval_determinant {n : Nat} (piece : RawPiece n) (t : Rational) :
    piece.determinant.eval ⟨t, 0⟩ =
      Purelib.LinearAlgebra.Matrix.Determinant.Laplace.scalarDeterminant n (piece.eval t) := by
  unfold RawPiece.determinant
  rw [Determinant.eval_determinant]
  apply Purelib.LinearAlgebra.Matrix.Determinant.Laplace.scalarDeterminant_congr
  intro row column
  rw [SquareMatrix.matrixOfFn_apply, RawPiece.eval, PolynomialMatrix.Evaluation.evalMatrix_apply]

end Purelib.LinearAlgebra.Matrix.Hermitian.Path

end
