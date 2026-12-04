module

public import Purelib.Polynomial.Ascending.Rational.Integral
public import Purelib.Polynomial.Ascending.Rational.Composition.Derivative
import Purelib.Polynomial.Ascending.Rational.GaussianEvaluation.Composition

/-!
# Exact polynomial differential pullbacks

An original polynomial map substitutes into the same retained integrand and
multiplies by its actual coefficient derivative. The original finite chain
rule and endpoint FTC identify this pullback's exact integral, including
non-affine maps and the supplied ordered endpoints.
-/

public section

namespace Purelib.Polynomial.Ascending.Rational.Integral

open Purelib.Polynomial.Ascending.Rational
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)
open Purelib.Data.Gaussian.Basic (Canonical)

/-- Compute the differential pullback using the original map's retained derivative and actual finite substitution. -/
@[expose] def pullback (integrand map : CoefficientPolynomial) : CoefficientPolynomial :=
  let tangent := Derivative.derivative map
  let substituted := Composition.compose integrand map
  Basic.mul tangent substituted

/-- Every actual pullback reading is the original integrand at the mapped point times the same map's tangent reading. -/
theorem pullback_eval (integrand map : CoefficientPolynomial) (point : Canonical) :
    GaussianEvaluation.eval (pullback integrand map) point =
      GaussianEvaluation.eval (Derivative.derivative map) point *
        GaussianEvaluation.eval integrand (GaussianEvaluation.eval map point) := by
  dsimp only [pullback]
  rewrite [GaussianEvaluation.eval_mul, GaussianEvaluation.Composition.eval_compose]
  rfl

/-- The original substituted antiderivative is a checked primitive of the same actual polynomial pullback. -/
theorem pullback_primitive (integrand map : CoefficientPolynomial) :
    Coefficientwise.CoefficientwiseEqual
      (Derivative.derivative (Composition.compose (Antiderivative.antiderivative 0 integrand) map))
      (pullback integrand map) := by
  have original := Composition.Derivative.derivative_compose (Antiderivative.antiderivative 0 integrand) map
  rewrite [Antiderivative.derivative_antiderivative] at original
  exact original

/-- Exact polynomial substitution preserves the integral with the actual mapped terminal and initial endpoints. -/
theorem definiteIntegral_pullback (integrand map : CoefficientPolynomial) (start finish : Canonical) :
    definiteIntegral (pullback integrand map) start finish =
      definiteIntegral integrand (GaussianEvaluation.eval map start) (GaussianEvaluation.eval map finish) := by
  have original := definiteIntegral_of_primitive (pullback integrand map)
    (Composition.compose (Antiderivative.antiderivative 0 integrand) map)
      (pullback_primitive integrand map) start finish
  rewrite [GaussianEvaluation.Composition.eval_compose, GaussianEvaluation.Composition.eval_compose] at original
  exact original

end Purelib.Polynomial.Ascending.Rational.Integral
