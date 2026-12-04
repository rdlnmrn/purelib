module

public import Purelib.Polynomial.Dense.Rational.Ascending
public import Purelib.Polynomial.Dense.Rational.Map.Gaussian
public import Purelib.Polynomial.Ascending.Rational.GaussianEvaluation
import Purelib.Polynomial.Dense.Map.Basic
import Purelib.Data.List.Fold
import Purelib.Data.List.Reverse

/-!
# Gaussian evaluation of a converted ascending rational polynomial

The finite reversal, normalization and coefficient embedding preserve the
original ascending Horner evaluation at every Gaussian rational point.
-/

public section

namespace Purelib.Polynomial.Dense.Rational.Ascending

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Data.Gaussian.Cast

/-- A mapped ascending right fold reads the original Gaussian Horner recursion. -/
private theorem mapped_fold (point : Gaussian.Basic.Canonical) :
    ∀ coefficients : List Fraction.Rational,
      (coefficients.map CoordinateTaylor.ofCoordinate).foldr
          (fun value state => state * point + value) 0 =
        Ascending.Rational.GaussianEvaluation.evalCoefficients point coefficients
  | [] => rfl
  | coefficient :: remaining => by
      change ((remaining.map CoordinateTaylor.ofCoordinate).foldr
        (fun value state => state * point + value) 0) * point +
          CoordinateTaylor.ofCoordinate coefficient =
        Gaussian.Scale.scale coefficient 1 +
          point * Ascending.Rational.GaussianEvaluation.evalCoefficients point remaining
      rewrite [mapped_fold point remaining]
      calc
        _ = Gaussian.Scale.scale coefficient 1 +
            Ascending.Rational.GaussianEvaluation.evalCoefficients point remaining * point := by
          have embedded : CoordinateTaylor.ofCoordinate coefficient =
              Gaussian.Scale.scale coefficient 1 := Gaussian.Scale.coordinate_scale_one coefficient
          rewrite [embedded]
          exact Gaussian.Basic.add_comm _ _
        _ = _ := congrArg (fun value => Gaussian.Scale.scale coefficient 1 + value)
          (Gaussian.Basic.mul_comm _ _)

/-- The actual normalized dense embedding evaluates as the original ascending Gaussian polynomial.

Normalization removes only leading zero coefficients before mapping; the
point is an arbitrary Gaussian rational, not necessarily a real-axis point.
-/
theorem eval_gaussian_ofAscending (polynomial : Ascending.Rational.Basic.CoefficientPolynomial)
    (point : Gaussian.Basic.Canonical) :
    (Map.Gaussian.gaussianPolynomial (ofAscending polynomial)).eval point =
      Ascending.Rational.GaussianEvaluation.eval polynomial point := by
  let raw : DensePolynomial Fraction.Rational := ⟨polynomial.coefficients.reverse⟩
  change (Dense.Map.map CoordinateTaylor.ofCoordinate raw.normalize).eval point = _
  rewrite [Dense.Map.map_normalize_eval CoordinateTaylor.ofCoordinate
    Gaussian.Cast.ofCoordinate_zero raw point]
  change DensePolynomial.evalCoeffs point
      (polynomial.coefficients.reverse.map CoordinateTaylor.ofCoordinate) = _
  rewrite [Data.List.Reverse.map_reverse]
  change ((polynomial.coefficients.map CoordinateTaylor.ofCoordinate).reverse.foldl
      (fun value coefficient => value * point + coefficient) 0) = _
  rewrite [Data.List.Fold.foldl_reverse]
  exact mapped_fold point polynomial.coefficients

end Purelib.Polynomial.Dense.Rational.Ascending

end
