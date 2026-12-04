module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.EventCandidate.Source
public import Purelib.LinearAlgebra.Matrix.Tensor
import Purelib.Data.Vector.Basic
import Purelib.LinearAlgebra.Matrix.Arithmetic
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.List.Fold
import Purelib.Data.List.Map
import Purelib.Polynomial.Dense.Power
import Purelib.LinearAlgebra.PolynomialMatrix.Evaluation
import Purelib.Tactic.Ring

/-! Separated coefficient actions on the original pair of companion power vectors. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply vector_ext)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.PolynomialMatrix
open Purelib.Polynomial
open Purelib.Polynomial.Dense (Companion)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Riemann.RootContinuation.CoherentRoot (GaussianPolynomial)
open Purelib.Algebra.FiniteSum.Fin

/-- Evaluate a separated polynomial term on the two original companion matrices. -/
def tensorCoefficient {q r : GaussianPolynomial} (first : Companion q) (second : Companion r)
    (left right : GaussianPolynomial) : SquareMatrix Canonical (q.natDegree * r.natDegree) :=
  SquareMatrix.Tensor.product (companionCoefficient first.matrix left) (companionCoefficient second.matrix right)

/-- The separated action retains both original coefficient errors at arbitrary sample values.

Neither sample is assumed to be a root. The two Horner error coordinates come from
the original companions and include their mixed product. -/
theorem tensorCoefficient_residual {q r : GaussianPolynomial} (first : Companion q) (second : Companion r)
    (left right : GaussianPolynomial) (parameter spectral : Canonical) (row : Fin (q.natDegree * r.natDegree)) :
    SquareMatrix.Multiplication.matrixVector (tensorCoefficient first second left right)
        (SquareMatrix.Tensor.vector (first.powers parameter) (second.powers spectral)) row -
      (left.eval parameter * right.eval spectral) *
        SquareMatrix.Tensor.vector (first.powers parameter) (second.powers spectral) row =
      (q.eval parameter * companionCoefficientError first.matrix
          (vectorOfFn fun index => if index.val + 1 = q.natDegree then first.leadingInverse else 0)
          parameter left.coeffs (Purelib.Data.Fin.divNat row)) *
        (right.eval spectral * second.powers spectral (Purelib.Data.Fin.modNat row)) +
      (left.eval parameter * first.powers parameter (Purelib.Data.Fin.divNat row)) *
        (r.eval spectral * companionCoefficientError second.matrix
          (vectorOfFn fun index => if index.val + 1 = r.natDegree then second.leadingInverse else 0)
          spectral right.coeffs (Purelib.Data.Fin.modNat row)) +
      (q.eval parameter * companionCoefficientError first.matrix
          (vectorOfFn fun index => if index.val + 1 = q.natDegree then first.leadingInverse else 0)
          parameter left.coeffs (Purelib.Data.Fin.divNat row)) *
        (r.eval spectral * companionCoefficientError second.matrix
          (vectorOfFn fun index => if index.val + 1 = r.natDegree then second.leadingInverse else 0)
          spectral right.coeffs (Purelib.Data.Fin.modNat row)) := by
  unfold tensorCoefficient
  rw [SquareMatrix.Tensor.product_action, SquareMatrix.Tensor.vector_apply]
  have firstError := companionCoefficient_residual first left parameter (Purelib.Data.Fin.divNat row)
  have secondError := companionCoefficient_residual second right spectral (Purelib.Data.Fin.modNat row)
  calc
    _ = (SquareMatrix.Multiplication.matrixVector (companionCoefficient first.matrix left)
          (first.powers parameter) (Purelib.Data.Fin.divNat row) -
          left.eval parameter * first.powers parameter (Purelib.Data.Fin.divNat row)) *
        (right.eval spectral * second.powers spectral (Purelib.Data.Fin.modNat row)) +
        (left.eval parameter * first.powers parameter (Purelib.Data.Fin.divNat row)) *
          (SquareMatrix.Multiplication.matrixVector (companionCoefficient second.matrix right)
            (second.powers spectral) (Purelib.Data.Fin.modNat row) -
            right.eval spectral * second.powers spectral (Purelib.Data.Fin.modNat row)) +
        (SquareMatrix.Multiplication.matrixVector (companionCoefficient first.matrix left)
            (first.powers parameter) (Purelib.Data.Fin.divNat row) -
            left.eval parameter * first.powers parameter (Purelib.Data.Fin.divNat row)) *
          (SquareMatrix.Multiplication.matrixVector (companionCoefficient second.matrix right)
            (second.powers spectral) (Purelib.Data.Fin.modNat row) -
            right.eval spectral * second.powers spectral (Purelib.Data.Fin.modNat row)) := by ring1
    _ = _ := by rw [firstError, secondError]

/-- Sum separated polynomial terms on the same two companion matrices. -/
def tensorCoefficients {q r : GaussianPolynomial} (first : Companion q) (second : Companion r) :
    List (GaussianPolynomial × GaussianPolynomial) → SquareMatrix Canonical (q.natDegree * r.natDegree)
  | [] => SquareMatrix.Arithmetic.zero
  | (left, right) :: remaining =>
      SquareMatrix.add (tensorCoefficient first second left right) (tensorCoefficients first second remaining)

/-- Evaluate the same ordered separated terms at two displayed scalars. -/
@[expose] def separatedValue (parameter spectral : Canonical) :
    List (GaussianPolynomial × GaussianPolynomial) → Canonical
  | [] => 0
  | (left, right) :: remaining =>
      left.eval parameter * right.eval spectral + separatedValue parameter spectral remaining

/-- Expand each original descending bivariate coefficient at its actual spectral power. -/
def bivariateTerms : List GaussianPolynomial → List (GaussianPolynomial × GaussianPolynomial)
  | [] => []
  | coefficient :: remaining =>
      (coefficient, Dense.Power.power ⟨[1, 0]⟩ remaining.length) :: bivariateTerms remaining

/-- The spectral coordinate polynomial reads back the same scalar coordinate. -/
theorem spectralCoordinate_eval (spectral : Canonical) : (⟨[1, 0]⟩ : GaussianPolynomial).eval spectral = spectral := by
  change ((0 * spectral + 1) * spectral + 0 : Canonical) = spectral
  ring1

/-- The separated expansion evaluates the original descending bivariate coefficient list. -/
theorem separatedValue_bivariateTerms (parameter spectral : Canonical) (coefficients : List GaussianPolynomial) :
    separatedValue parameter spectral (bivariateTerms coefficients) =
      DensePolynomial.evalCoeffs spectral (coefficients.map fun coefficient => coefficient.eval parameter) := by
  induction coefficients with
  | nil => rfl
  | cons coefficient remaining ih =>
      rw [bivariateTerms, separatedValue, List.map_cons, DensePolynomial.evalCoeffs_cons_expansion,
        Purelib.Data.List.Map.length_map, Dense.Power.eval_power, spectralCoordinate_eval, ih]

/-- The separated expansion reads the same original bivariate polynomial at both displayed samples. -/
theorem separatedValue_bivariate (table : Dense.Bivariate.Basic.DenseBivariate Canonical)
    (parameter spectral : Canonical) :
    separatedValue parameter spectral (bivariateTerms table.coeffs) =
      Dense.Bivariate.Basic.eval table spectral parameter := by
  rw [separatedValue_bivariateTerms]
  unfold DensePolynomial.evalCoeffs Dense.Bivariate.Basic.eval
  exact Purelib.Data.List.Fold.foldl_map _ _ _ _

/-- The two source-polynomial errors and their mixed term for one separated coefficient. -/
@[expose] def tensorCoefficientError {q r : GaussianPolynomial} (first : Companion q) (second : Companion r)
    (left right : GaussianPolynomial) (parameter spectral : Canonical) (row : Fin (q.natDegree * r.natDegree)) :
    Canonical :=
  let firstError := q.eval parameter * companionCoefficientError first.matrix
    (vectorOfFn fun index => if index.val + 1 = q.natDegree then first.leadingInverse else 0)
    parameter left.coeffs (Purelib.Data.Fin.divNat row)
  let secondError := r.eval spectral * companionCoefficientError second.matrix
    (vectorOfFn fun index => if index.val + 1 = r.natDegree then second.leadingInverse else 0)
    spectral right.coeffs (Purelib.Data.Fin.modNat row)
  firstError * (right.eval spectral * second.powers spectral (Purelib.Data.Fin.modNat row)) +
    (left.eval parameter * first.powers parameter (Purelib.Data.Fin.divNat row)) * secondError +
    firstError * secondError

/-- Sum the same source-polynomial errors for the original separated coefficient terms. -/
@[expose] def separatedError {q r : GaussianPolynomial} (first : Companion q) (second : Companion r)
    (parameter spectral : Canonical) (row : Fin (q.natDegree * r.natDegree)) :
    List (GaussianPolynomial × GaussianPolynomial) → Canonical
  | [] => 0
  | (left, right) :: remaining =>
      tensorCoefficientError first second left right parameter spectral row +
        separatedError first second parameter spectral row remaining

/-- The fixed tensor matrix has exactly the summed separated-term discrepancies. -/
theorem tensorCoefficients_residual {q r : GaussianPolynomial} (first : Companion q) (second : Companion r)
    (parameter spectral : Canonical) (row : Fin (q.natDegree * r.natDegree))
    (terms : List (GaussianPolynomial × GaussianPolynomial)) :
    SquareMatrix.Multiplication.matrixVector (tensorCoefficients first second terms)
        (SquareMatrix.Tensor.vector (first.powers parameter) (second.powers spectral)) row -
      separatedValue parameter spectral terms *
        SquareMatrix.Tensor.vector (first.powers parameter) (second.powers spectral) row =
      separatedError first second parameter spectral row terms := by
  induction terms with
  | nil =>
      change SquareMatrix.Multiplication.matrixVector SquareMatrix.Arithmetic.zero
        (SquareMatrix.Tensor.vector (first.powers parameter) (second.powers spectral)) row -
          0 * SquareMatrix.Tensor.vector (first.powers parameter) (second.powers spectral) row = 0
      have zeroAction : SquareMatrix.Multiplication.matrixVector SquareMatrix.Arithmetic.zero
          (SquareMatrix.Tensor.vector (first.powers parameter) (second.powers spectral)) row = 0 := by
        rw [SquareMatrix.Multiplication.matrixVector_apply]
        calc
          _ = sumFin (fun _ : Fin (q.natDegree * r.natDegree) => (0 : Canonical)) := by
            apply sumFin_congr
            intro column
            rw [SquareMatrix.Arithmetic.zero_apply, zero_mul]
          _ = 0 := sumFin_zero
      rw [zeroAction]
      ring1
  | cons term remaining ih =>
      cases term with
      | mk left right =>
        simp only [tensorCoefficients, separatedValue, separatedError,
          SquareMatrix.Multiplication.matrixVector_add]
        unfold tensorCoefficientError
        rw [← tensorCoefficient_residual, ← ih]
        ring1

/-- Construct one fixed-carrier operator from the original bivariate coefficient table. -/
def bivariateOperator {q r : GaussianPolynomial} (first : Companion q) (second : Companion r)
    (table : Dense.Bivariate.Basic.DenseBivariate Canonical) :
    SquareMatrix Canonical (q.natDegree * r.natDegree) :=
  tensorCoefficients first second (bivariateTerms table.coeffs)

/-- The bivariate action error is the computed sum of both original companion errors.

The operator reads the same displayed bivariate table and has one fixed product
dimension, even when either scalar sample is not an original polynomial root. -/
theorem bivariateOperator_residual {q r : GaussianPolynomial} (first : Companion q) (second : Companion r)
    (table : Dense.Bivariate.Basic.DenseBivariate Canonical)
    (parameter spectral : Canonical) (row : Fin (q.natDegree * r.natDegree)) :
    SquareMatrix.Multiplication.matrixVector (bivariateOperator first second table)
        (SquareMatrix.Tensor.vector (first.powers parameter) (second.powers spectral)) row -
      Dense.Bivariate.Basic.eval table spectral parameter *
        SquareMatrix.Tensor.vector (first.powers parameter) (second.powers spectral) row =
      separatedError first second parameter spectral row (bivariateTerms table.coeffs) := by
  unfold bivariateOperator
  rw [← separatedValue_bivariate table parameter spectral]
  exact tensorCoefficients_residual first second parameter spectral row (bivariateTerms table.coeffs)

/-- Prepare the polynomial pencil of the same original bivariate companion operator. -/
def bivariatePencil {q r : GaussianPolynomial} (first : Companion q) (second : Companion r)
    (table : Dense.Bivariate.Basic.DenseBivariate Canonical) :
    Pencil.Certificate (bivariateOperator first second table) :=
  Pencil.prepare (bivariateOperator first second table)

/-- The retained pencil reads the bivariate value through both original companion residuals.

The inverse row and polynomial belong to the same computed pencil. The tensor
unit coordinate comes from the two original positive-dimensional companions;
neither displayed sample is assumed to be a root. -/
theorem bivariatePencil_residual {q r : GaussianPolynomial} (first : Companion q) (second : Companion r)
    (table : Dense.Bivariate.Basic.DenseBivariate Canonical) (parameter spectral : Canonical) :
    (bivariatePencil first second table).polynomial.eval (Dense.Bivariate.Basic.eval table spectral parameter) =
      SquareMatrix.Multiplication.matrixVector
        (Evaluation.evalMatrix (Dense.Bivariate.Basic.eval table spectral parameter)
          (bivariatePencil first second table).data.inverse)
        (vectorOfFn fun row => -separatedError first second parameter spectral row (bivariateTerms table.coeffs))
        (Fin.mkDivMod first.firstIndex second.firstIndex) := by
  let value := Dense.Bivariate.Basic.eval table spectral parameter
  let powers := SquareMatrix.Tensor.vector (first.powers parameter) (second.powers spectral)
  let index := Fin.mkDivMod first.firstIndex second.firstIndex
  have unit : powers index = 1 := by
    rw [SquareMatrix.Tensor.vector_pair, Companion.powers_first, Companion.powers_first, mul_one]
  have scalar := (bivariatePencil first second table).residual_component value powers index
  rw [unit, mul_one] at scalar
  have residual :
      vectorOfFn (fun row => value * powers row -
        SquareMatrix.Multiplication.matrixVector (bivariateOperator first second table) powers row) =
      vectorOfFn (fun row => -separatedError first second parameter spectral row (bivariateTerms table.coeffs)) := by
    apply vector_ext
    intro row
    rw [vectorOfFn_apply, vectorOfFn_apply]
    have equation := bivariateOperator_residual first second table parameter spectral row
    change SquareMatrix.Multiplication.matrixVector (bivariateOperator first second table) powers row -
      value * powers row = _ at equation
    rw [← equation]
    ring1
  exact scalar.trans (congrArg (fun result => SquareMatrix.Multiplication.matrixVector
    (Evaluation.evalMatrix value (bivariatePencil first second table).data.inverse) result index) residual)

end Purelib.LinearAlgebra.SpectralFlow.Clusters
