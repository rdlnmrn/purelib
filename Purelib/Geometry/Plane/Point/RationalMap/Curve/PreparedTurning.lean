module

public import Purelib.RationalFunctions.Curve.Turning.Map.Differential
public import Purelib.Geometry.Plane.Point.RationalMap.Curve.MatrixAction
public import Purelib.Polynomial.Dense.Map.Basic
import Purelib.Polynomial.Dense.Map.Ring
import Purelib.Polynomial.Multivariate.Rational.Restriction
import Purelib.Polynomial.Ascending.Gaussian.RationalEmbedding.Derivative
import Purelib.Polynomial.Dense.Gaussian.Extensionality

/-!
# Prepared turning coordinate tables

The original prepared edge and denominator-quadrance tables are converted
coefficient by coefficient. Their derivative tables come from the same
retained curve differential, and both coordinate expressions belong to the
original prepared rational map.
-/

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.RationalEmbedding.PolynomialEmbedding (coordinate)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Multivariate (Sparse)

/-- Embed each original rational coefficient on the Gaussian real axis. -/
@[expose] def gaussianTable (polynomial : DensePolynomial Rational) : DensePolynomial Canonical :=
  Dense.Map.map coordinate polynomial

private theorem coordinate_add (a b : Rational) :
    coordinate (a + b) = coordinate a + coordinate b := by
  apply Gaussian.Basic.ext <;> simp only [coordinate,
    Gaussian.Basic.add_re, Gaussian.Basic.add_im, -eq_self, -iff_self, add_zero] <;> rfl

private theorem coordinate_injective :
    Function.Injective coordinate := by
  intro a b same
  exact congrArg Gaussian.Basic.re same

private theorem gaussianTable_eval (polynomial : DensePolynomial Rational) (time : Rational) :
    (gaussianTable polynomial).eval ⟨time, 0⟩ = ⟨polynomial.eval time, 0⟩ := by
  exact (Dense.Map.map_eval coordinate
    Gaussian.RationalEmbedding.coordinate_zero coordinate_add Gaussian.RationalEmbedding.coordinate_mul
    polynomial time).symm

private theorem restricted_eval (polynomial : DensePolynomial Rational) (time : Rational) :
    (RationalMap.Horizontal.restricted 0 (Sparse.ofDense 0 polynomial)).eval ⟨time, 0⟩ =
      ⟨polynomial.eval time, 0⟩ := by
  change (Ascending.Gaussian.Dense.Evaluation.toDense
    (Ascending.Gaussian.RationalEmbedding.Basic.ofRational
      (Sparse.horizontal 0 (Sparse.ofDense 0 polynomial)))).eval _ = _
  rw [Ascending.Gaussian.RationalEmbedding.Evaluation.toDense_eval, Sparse.horizontal_eval, Sparse.ofDense_eval]
  rfl

private theorem restricted_derivative_eval (polynomial : DensePolynomial Rational) (time : Rational) :
    (Dense.Derivative.derivative (RationalMap.Horizontal.restricted 0 (Sparse.ofDense 0 polynomial))).eval ⟨time, 0⟩ =
      ⟨(Dense.Derivative.derivative polynomial).eval time, 0⟩ := by
  change (Dense.Gaussian.GCD.derivative (Ascending.Gaussian.Dense.Evaluation.toDense
    (Ascending.Gaussian.RationalEmbedding.Basic.ofRational
      (Sparse.horizontal 0 (Sparse.ofDense 0 polynomial))))).eval _ = _
  rw [Ascending.Gaussian.RationalEmbedding.Derivative.toDense_derivative, Sparse.horizontal_derivative_eval,
    Sparse.ofDense_partial, ite_eq_left rfl]
  rfl

private theorem derivative_fold_normalized (coefficients : List Rational)
    (state : DensePolynomial Rational × DensePolynomial Rational)
    (normalized : state.2.normalize = state.2) :
    ((coefficients.foldl Dense.Derivative.derivativeStep state).2).normalize =
      (coefficients.foldl Dense.Derivative.derivativeStep state).2 := by
  induction coefficients generalizing state with
  | nil => exact normalized
  | cons coefficient tail ih =>
      change ((tail.foldl Dense.Derivative.derivativeStep
        (Dense.Derivative.derivativeStep state coefficient)).2).normalize = _
      apply ih
      exact DensePolynomial.normalize_add _ _

private theorem rational_derivative_normalized (polynomial : DensePolynomial Rational) :
    (Dense.Derivative.derivative polynomial).normalize = Dense.Derivative.derivative polynomial := by
  exact derivative_fold_normalized polynomial.coeffs (0, 0) DensePolynomial.normalize_zero

private theorem gaussianTable_value_eq (polynomial : DensePolynomial Rational) :
    (gaussianTable polynomial).normalize =
      (RationalMap.Horizontal.restricted 0 (Sparse.ofDense 0 polynomial)).normalize := by
  apply Dense.Gaussian.Extensionality.gaussian_normalized_eq_of_real_eval_eq
    (DensePolynomial.normalize_normalize _) (DensePolynomial.normalize_normalize _)
  intro time
  rw [DensePolynomial.eval_normalize, DensePolynomial.eval_normalize, gaussianTable_eval, restricted_eval]

private theorem derivative_eq (polynomial : DensePolynomial Rational) :
    gaussianTable (Dense.Derivative.derivative polynomial) =
      Dense.Derivative.derivative (RationalMap.Horizontal.restricted 0 (Sparse.ofDense 0 polynomial)) := by
  apply Dense.Gaussian.Extensionality.gaussian_normalized_eq_of_real_eval_eq
  · change (Dense.Map.map coordinate _).normalize = _
    rw [← Dense.Map.map_normalize _ Gaussian.RationalEmbedding.coordinate_zero coordinate_injective,
      rational_derivative_normalized]
    rfl
  · exact RationalMap.Horizontal.derivative_normalized _
  · intro time
    rw [gaussianTable_eval, restricted_derivative_eval]

variable {curve : RationalCurve} {start stop : Rational}

/-- Both original map expressions adopt the original prepared coordinate and derivative tables.

The shared denominator is converted once. Each derivative is mapped from the
retained original differential rather than computed from the assembled curve.
-/
@[expose] def expressionTables (prepared : Prepared curve start stop) :
    RationalMap.Horizontal.ExpressionTables 0 (prepared.rationalMap 0).x ×
      RationalMap.Horizontal.ExpressionTables 0 (prepared.rationalMap 0).y :=
  let denominator := gaussianTable (Coordinates.denominatorNormSq curve)
  let denominatorDerivative := gaussianTable prepared.denominatorDerivativeTable
  let den : RationalMap.Horizontal.OperandTable 0 (Sparse.ofDense 0 (Coordinates.denominatorNormSq curve)) :=
    ⟨denominator, by exact gaussianTable_value_eq _, denominatorDerivative, by
      change gaussianTable prepared.denominatorDerivativeTable = _
      rw [prepared.denominatorDerivativeTable_eq]
      exact derivative_eq _⟩
  ⟨⟨⟨gaussianTable prepared.edge.realPart, by exact gaussianTable_value_eq _,
        gaussianTable prepared.realDerivativeTable,
        by rw [prepared.realDerivativeTable_eq]; exact derivative_eq _⟩, den⟩,
    ⟨⟨gaussianTable prepared.edge.imagPart, by exact gaussianTable_value_eq _,
        gaussianTable prepared.imaginaryDerivativeTable,
        by rw [prepared.imaginaryDerivativeTable_eq]; exact derivative_eq _⟩, den⟩⟩

/-- The first numerator is the converted original prepared real edge. -/
theorem expressionTables_real (prepared : Prepared curve start stop) :
    (prepared.expressionTables).1.numerator.value = gaussianTable prepared.edge.realPart := (rfl)

/-- The second numerator is the converted original prepared imaginary edge. -/
theorem expressionTables_imaginary (prepared : Prepared curve start stop) :
    (prepared.expressionTables).2.numerator.value = gaussianTable prepared.edge.imagPart := (rfl)

/-- Both denominator operands retain the same converted original quadrance. -/
theorem expressionTables_denominators (prepared : Prepared curve start stop) :
    (prepared.expressionTables).1.denominator.value = gaussianTable (Coordinates.denominatorNormSq curve) ∧
    (prepared.expressionTables).2.denominator.value = gaussianTable (Coordinates.denominatorNormSq curve) :=
  ⟨rfl, rfl⟩

/-- The first numerator derivative is mapped from the original differential cache. -/
theorem expressionTables_realDerivative (prepared : Prepared curve start stop) :
    (prepared.expressionTables).1.numerator.derivative = gaussianTable prepared.realDerivativeTable := (rfl)

/-- The second numerator derivative is mapped from the original differential cache. -/
theorem expressionTables_imaginaryDerivative (prepared : Prepared curve start stop) :
    (prepared.expressionTables).2.numerator.derivative = gaussianTable prepared.imaginaryDerivativeTable := (rfl)

/-- Both denominator derivatives map the same retained original differential cache. -/
theorem expressionTables_denominatorDerivatives (prepared : Prepared curve start stop) :
    (prepared.expressionTables).1.denominator.derivative = gaussianTable prepared.denominatorDerivativeTable ∧
    (prepared.expressionTables).2.denominator.derivative = gaussianTable prepared.denominatorDerivativeTable :=
  ⟨rfl, rfl⟩

end Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared
