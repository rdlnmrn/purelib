module

public import Purelib.RationalFunctions.Ascending.Rational.Bounds
public import Purelib.Polynomial.Ascending.Rational.Dense
public import Purelib.Polynomial.Dense.Rational.Bounds.Quotient
import Purelib.RationalFunctions.Ascending.Rational.Evaluation
import Purelib.Polynomial.Dense.Derivative
public import Purelib.Polynomial.Dense.Rational.Factorization.Basic
import Purelib.Polynomial.Ascending.Rational.Derivative
import Purelib.Polynomial.Ascending.Rational.GaussianEvaluation
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Retained scalar coordinate bounds for original rational parameter maps

The original rational expression remains the parent of both actual dense
coefficient views and their formal derivatives. Existing quotient-bound
caches read those same tables; no curve, map or differential is fitted from
point evaluations or constructed again by a bound reader.
-/

public section

namespace Purelib.RationalFunctions.Ascending.Rational.Basic.RationalPolynomial

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.RationalEmbedding.PolynomialEmbedding (coordinate)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.Polynomial.Ascending.Rational

variable (expression : RationalPolynomial) (numerator denominator : DensePolynomial Rational)
variable (numeratorOriginal : numerator = Dense.toDense expression.numerator)
variable (denominatorOriginal : denominator = Dense.toDense expression.denominator)

include denominatorOriginal in
/-- The actual original rational denominator domain excludes zero in the same retained scalar coordinate table. -/
theorem dense_denominator_ne (time : Rational) (defined : expression.Defined (Gaussian.Cast.Path.ofCoordinate time)) :
    denominator.eval time ≠ 0 := by
  rewrite [denominatorOriginal, Dense.eval]
  intro zero
  apply defined
  exact (GaussianEvaluation.eval_scalar time expression.denominator).trans (by rewrite [zero]; rfl)

include numeratorOriginal denominatorOriginal in
/-- The same original map value reads its actual two supplied scalar coefficient tables. -/
theorem dense_eval (time : Rational) (defined : expression.Defined (Gaussian.Cast.Path.ofCoordinate time)) :
    expression.eval (Gaussian.Cast.Path.ofCoordinate time) =
      (⟨numerator.eval time / denominator.eval time, 0⟩ : Canonical) := by
  have nonzero := dense_denominator_ne expression denominator denominatorOriginal time defined
  have first : numerator.eval time = Evaluation.scalarEval time expression.numerator := by
    rewrite [numeratorOriginal, Dense.eval]
    rfl
  have last : denominator.eval time = Evaluation.scalarEval time expression.denominator := by
    rewrite [denominatorOriginal, Dense.eval]
    rfl
  rewrite [last] at nonzero
  rewrite [first, last]
  exact expression.eval_scalar time nonzero

variable (numeratorDerivative denominatorDerivative : DensePolynomial Rational)
variable (numeratorDerivativeOriginal : numeratorDerivative = Dense.Derivative.derivative numerator)
variable (denominatorDerivativeOriginal : denominatorDerivative = Dense.Derivative.derivative denominator)

include numeratorOriginal denominatorOriginal numeratorDerivativeOriginal denominatorDerivativeOriginal in
/-- Actual supplied scalar derivative tables read the original rational map's same formal Jacobian.

The literal table-conversion and derivative equations certify all four
retained tables. The original denominator witness pays its actual squared
denominator; no derivative identity is inferred from a value equality.
-/
theorem dense_derivativeEval (time : Rational)
    (defined : expression.Defined (Gaussian.Cast.Path.ofCoordinate time)) :
    expression.derivativeEval (Gaussian.Cast.Path.ofCoordinate time) =
      (⟨(numeratorDerivative.eval time * denominator.eval time -
        numerator.eval time * denominatorDerivative.eval time) / denominator.eval time ^ 2, 0⟩ : Canonical) := by
  have first : numerator.eval time = Evaluation.scalarEval time expression.numerator := by
    rewrite [numeratorOriginal, Dense.eval]
    rfl
  have last : denominator.eval time = Evaluation.scalarEval time expression.denominator := by
    rewrite [denominatorOriginal, Dense.eval]
    rfl
  have firstDerivative : numeratorDerivative.eval time =
      Evaluation.scalarEval time (Derivative.derivative expression.numerator) := by
    rewrite [numeratorDerivativeOriginal, numeratorOriginal]
    exact Dense.derivative_eval expression.numerator time
  have lastDerivative : denominatorDerivative.eval time =
      Evaluation.scalarEval time (Derivative.derivative expression.denominator) := by
    rewrite [denominatorDerivativeOriginal, denominatorOriginal]
    exact Dense.derivative_eval expression.denominator time
  have nonzero := dense_denominator_ne expression denominator denominatorOriginal time defined
  have squareNonzero : denominator.eval time ^ 2 ≠ 0 := by
    rewrite [show denominator.eval time ^ 2 = denominator.eval time * denominator.eval time by ring1]
    exact Rat.Fraction.Field.mul_ne_zero_direct nonzero nonzero
  dsimp only [derivativeEval]
  have scalarReading (polynomial : Ascending.Rational.Basic.CoefficientPolynomial) :
      GaussianEvaluation.eval polynomial (Gaussian.Cast.Path.ofCoordinate time) =
        coordinate (Evaluation.scalarEval time polynomial) := GaussianEvaluation.eval_scalar time polynomial
  rewrite [scalarReading (Derivative.derivative expression.numerator), scalarReading expression.denominator,
    scalarReading expression.numerator, scalarReading (Derivative.derivative expression.denominator),
    ← first, ← last, ← firstDerivative, ← lastDerivative]
  have top : coordinate (numeratorDerivative.eval time) * coordinate (denominator.eval time) -
      coordinate (numerator.eval time) * coordinate (denominatorDerivative.eval time) =
      coordinate (numeratorDerivative.eval time * denominator.eval time -
        numerator.eval time * denominatorDerivative.eval time) := by
    apply Gaussian.Basic.ext <;>
      dsimp only [coordinate, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
        Gaussian.Basic.sub_re, Gaussian.Basic.sub_im] <;> ring1
  have bottom : coordinate (denominator.eval time) * coordinate (denominator.eval time) =
      coordinate (denominator.eval time ^ 2) := by
    apply Gaussian.Basic.ext <;>
      dsimp only [coordinate, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im] <;> ring1
  rewrite [top, bottom]
  exact (Gaussian.RationalEmbedding.coordinate_div _ _ squareNonzero).symm

include denominatorOriginal in
/-- The original domain excludes zeros of both retained denominator factors.

The factorization is the exact finite coefficient identity for the actual
original denominator; the result concerns only the supplied defined point.
-/
theorem dense_factor_denominator_ne (factor reducedDenominator : DensePolynomial Rational)
    (factorization : Dense.Rational.Factorization denominator factor reducedDenominator)
    (time : Rational) (defined : expression.Defined (Gaussian.Cast.Path.ofCoordinate time)) :
    factor.eval time ≠ 0 ∧ reducedDenominator.eval time ≠ 0 := by
  have nonzero := dense_denominator_ne expression denominator denominatorOriginal time defined
  have identity := Dense.Rational.Factorization.eval_factorization factorization time
  constructor
  · intro zero
    apply nonzero
    rw [identity, zero, Rat.Fraction.Field.zero_mul_direct]
  · intro zero
    apply nonzero
    rw [identity, zero, Rat.Fraction.Field.mul_zero_direct]

include numeratorOriginal denominatorOriginal in
/-- Cancel a retained common factor in the original map's pointwise derivative.

Both exact finite coefficient factorizations identify the original dense
tables and their formal derivatives with the displayed products. The original
domain proves the factor and reduced denominator nonzero at this point; no
denominator floor or extension to an undefined point is assumed.
-/
theorem dense_derivativeEval_factor (factor reducedNumerator reducedDenominator : DensePolynomial Rational)
    (numeratorFactor : Dense.Rational.Factorization numerator factor reducedNumerator)
    (denominatorFactor : Dense.Rational.Factorization denominator factor reducedDenominator)
    (time : Rational) (defined : expression.Defined (Gaussian.Cast.Path.ofCoordinate time)) :
    expression.derivativeEval (Gaussian.Cast.Path.ofCoordinate time) =
      (⟨((Dense.Derivative.derivative reducedNumerator).eval time * reducedDenominator.eval time -
        reducedNumerator.eval time * (Dense.Derivative.derivative reducedDenominator).eval time) /
          reducedDenominator.eval time ^ 2, 0⟩ : Canonical) := by
  have nonzero := dense_factor_denominator_ne expression denominator denominatorOriginal
    factor reducedDenominator denominatorFactor time defined
  have numeratorValue := Dense.Rational.Factorization.eval_factorization numeratorFactor time
  have denominatorValue := Dense.Rational.Factorization.eval_factorization denominatorFactor time
  have numeratorDerivative := Dense.Rational.Factorization.eval_derivative_factorization numeratorFactor time
  have denominatorDerivative := Dense.Rational.Factorization.eval_derivative_factorization denominatorFactor time
  rw [Dense.Derivative.eval_derivative_mul] at numeratorDerivative denominatorDerivative
  rw [dense_derivativeEval expression numerator denominator numeratorOriginal denominatorOriginal
    (Dense.Derivative.derivative numerator) (Dense.Derivative.derivative denominator) rfl rfl time defined]
  apply congrArg (fun value : Rational => (⟨value, 0⟩ : Canonical))
  rw [numeratorValue, denominatorValue, numeratorDerivative, denominatorDerivative]
  have factorSquareNonzero : factor.eval time ^ 2 ≠ 0 := by
    rw [show factor.eval time ^ 2 = factor.eval time * factor.eval time by ring1]
    exact Rat.Fraction.Field.mul_ne_zero_direct nonzero.1 nonzero.1
  have numeratorIdentity :
      ((Dense.Derivative.derivative factor).eval time * reducedNumerator.eval time +
          factor.eval time * (Dense.Derivative.derivative reducedNumerator).eval time) *
          (factor.eval time * reducedDenominator.eval time) -
        (factor.eval time * reducedNumerator.eval time) *
          ((Dense.Derivative.derivative factor).eval time * reducedDenominator.eval time +
            factor.eval time * (Dense.Derivative.derivative reducedDenominator).eval time) =
      factor.eval time ^ 2 *
        ((Dense.Derivative.derivative reducedNumerator).eval time * reducedDenominator.eval time -
          reducedNumerator.eval time * (Dense.Derivative.derivative reducedDenominator).eval time) := by ring1
  rw [numeratorIdentity, show (factor.eval time * reducedDenominator.eval time) ^ 2 =
    factor.eval time ^ 2 * reducedDenominator.eval time ^ 2 by ring1]
  exact Rat.Fraction.Field.mul_div_mul_left_direct _ _ _ factorSquareNonzero

variable (interval : Rat.Interval.Bounds)
variable (values : Quotient.Values numerator denominator numeratorDerivative denominatorDerivative interval)
variable (floor : Rational) (floorPositive : 0 < floor)
variable (lower : ∀ point, interval.Contains point → floor ≤ denominator.eval point ^ 2)
variable (defined : ∀ point, interval.Contains point → expression.Defined (Gaussian.Cast.Path.ofCoordinate point))

include numeratorOriginal denominatorOriginal numeratorDerivativeOriginal denominatorDerivativeOriginal
include floorPositive lower defined

/-- Genuine retained scalar-table bounds pay the original map's actual squared Jacobian. -/
theorem dense_tangent_sq_le {time : Rational} (inside : interval.Contains time) :
    (expression.derivativeEval (Gaussian.Cast.Path.ofCoordinate time)).re ^ 2 ≤
      Quotient.tangentBound values.numeratorBounds values.denominatorBounds
        values.numeratorDerivativeBounds values.denominatorDerivativeBounds floor := by
  rewrite [dense_derivativeEval expression numerator denominator numeratorOriginal denominatorOriginal
    numeratorDerivative denominatorDerivative numeratorDerivativeOriginal denominatorDerivativeOriginal time
    (defined time inside)]
  have original := Quotient.tangent_sq_le numerator denominator numeratorDerivative denominatorDerivative interval
    numeratorDerivativeOriginal denominatorDerivativeOriginal values.numeratorBounds values.denominatorBounds
    values.numeratorDerivativeBounds values.denominatorDerivativeBounds values.numeratorBounds_original
    values.denominatorBounds_original values.numeratorDerivativeBounds_original
    values.denominatorDerivativeBounds_original
    floor floorPositive lower inside
  rewrite [← numeratorDerivativeOriginal, ← denominatorDerivativeOriginal] at original
  exact original

omit numeratorDerivativeOriginal denominatorDerivativeOriginal in
/-- The same retained original map readings obey their original scalar quotient displacement estimate. -/
theorem dense_displacement_sq_le {x y : Rational} (xInside : interval.Contains x) (yInside : interval.Contains y) :
    ((expression.eval (Gaussian.Cast.Path.ofCoordinate x)).re -
      (expression.eval (Gaussian.Cast.Path.ofCoordinate y)).re) ^ 2 ≤
        Quotient.differenceBound values.numeratorBounds values.denominatorBounds floor * (x - y) ^ 2 := by
  rewrite [dense_eval expression numerator denominator numeratorOriginal denominatorOriginal x (defined x xInside),
    dense_eval expression numerator denominator numeratorOriginal denominatorOriginal y (defined y yInside)]
  exact Quotient.difference_sq_le numerator denominator interval values.numeratorBounds values.denominatorBounds
    values.numeratorBounds_original values.denominatorBounds_original floor floorPositive lower xInside yInside

/-- The actual original map Jacobian and readings obey the same supplied six-cache quadratic remainder bound. -/
theorem dense_remainder_sq_le {x y : Rational} (xInside : interval.Contains x) (yInside : interval.Contains y) :
    ((expression.eval (Gaussian.Cast.Path.ofCoordinate x)).re -
      (expression.eval (Gaussian.Cast.Path.ofCoordinate y)).re -
        (expression.derivativeEval (Gaussian.Cast.Path.ofCoordinate y)).re * (x - y)) ^ 2 ≤
      Quotient.remainderBound values.numeratorBounds values.denominatorBounds
        values.numeratorDerivativeBounds values.denominatorDerivativeBounds
        values.numeratorTaylor values.denominatorTaylor floor * (x - y) ^ 4 := by
  rewrite [dense_eval expression numerator denominator numeratorOriginal denominatorOriginal x (defined x xInside),
    dense_eval expression numerator denominator numeratorOriginal denominatorOriginal y (defined y yInside),
    dense_derivativeEval expression numerator denominator numeratorOriginal denominatorOriginal
      numeratorDerivative denominatorDerivative numeratorDerivativeOriginal denominatorDerivativeOriginal y
      (defined y yInside)]
  have original := Quotient.remainder_sq_le numerator denominator numeratorDerivative denominatorDerivative interval
    numeratorDerivativeOriginal denominatorDerivativeOriginal values.numeratorBounds values.denominatorBounds
    values.numeratorDerivativeBounds values.denominatorDerivativeBounds values.numeratorBounds_original
    values.denominatorBounds_original values.numeratorDerivativeBounds_original
    values.denominatorDerivativeBounds_original
    values.numeratorTaylor values.denominatorTaylor values.numeratorTaylor_original values.denominatorTaylor_original
    floor floorPositive lower xInside yInside
  rewrite [← numeratorDerivativeOriginal, ← denominatorDerivativeOriginal] at original
  exact original

omit floorPositive lower defined in
/-- The actual rational logarithmic coefficient is the same normalized positive-reference pullback.

The original expression, four supplied coefficient tables and their exact
conversion/formal derivative equations determine both sides. Actual domain
and point zero exclusion justify the two divisions. This scalar law keeps
the physical interval width and the same normalization factor; it assumes
no source admission, primitive reading, output or logarithm relation.
-/
theorem dense_normalize_logarithmic (lowerValue upperValue factor time : Rational)
    (ordered : lowerValue < upperValue) (factorOriginal : factor = 1 / (upperValue - lowerValue))
    (domain : expression.Defined
      (Gaussian.Cast.Path.ofCoordinate (interval.lower + (interval.upper - interval.lower) * time)))
    (nonzero : expression.eval
      (Gaussian.Cast.Path.ofCoordinate (interval.lower + (interval.upper - interval.lower) * time)) ≠ 0) :
    coordinate (interval.upper - interval.lower) *
        (expression.derivativeEval
          (Gaussian.Cast.Path.ofCoordinate (interval.lower + (interval.upper - interval.lower) * time)) /
          expression.eval
            (Gaussian.Cast.Path.ofCoordinate (interval.lower + (interval.upper - interval.lower) * time))) =
      coordinate ((upperValue - lowerValue) /
        (lowerValue + (upperValue - lowerValue) *
          Quotient.normalize numerator denominator interval (-lowerValue) factor time)) *
        coordinate (Quotient.normalizeTangent numerator denominator numeratorDerivative denominatorDerivative
          interval factor time) := by
  let actual := interval.lower + (interval.upper - interval.lower) * time
  have scalarNonzero : numerator.eval actual / denominator.eval actual ≠ 0 := by
    intro zero
    apply nonzero
    rewrite [dense_eval expression numerator denominator numeratorOriginal denominatorOriginal _ domain, zero]
    rfl
  have coefficient := Quotient.normalize_logarithmic numerator denominator numeratorDerivative denominatorDerivative
    interval lowerValue upperValue factor time ordered factorOriginal
  have original := dense_derivativeEval expression numerator denominator numeratorOriginal denominatorOriginal
    numeratorDerivative denominatorDerivative numeratorDerivativeOriginal denominatorDerivativeOriginal actual domain
  rewrite [original, dense_eval expression numerator denominator numeratorOriginal denominatorOriginal actual domain]
  change coordinate (interval.upper - interval.lower) *
    (coordinate ((numeratorDerivative.eval actual * denominator.eval actual -
      numerator.eval actual * denominatorDerivative.eval actual) / denominator.eval actual ^ 2) /
      coordinate (numerator.eval actual / denominator.eval actual)) = _
  rewrite [← Gaussian.RationalEmbedding.coordinate_div _ _ scalarNonzero,
    ← Gaussian.RationalEmbedding.coordinate_mul, ← Gaussian.RationalEmbedding.coordinate_mul]
  apply congrArg coordinate
  have numeratorReading : numeratorDerivative.eval actual * denominator.eval actual -
      numerator.eval actual * denominatorDerivative.eval actual =
        denominator.eval actual * numeratorDerivative.eval actual -
          numerator.eval actual * denominatorDerivative.eval actual := by ring1
  rewrite [numeratorReading]
  exact coefficient.symm

end Purelib.RationalFunctions.Ascending.Rational.Basic.RationalPolynomial
