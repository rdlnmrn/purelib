module

public import Purelib.RationalFunctions.Ascending.Rational.Substitution
import Purelib.Polynomial.Ascending.Rational.Evaluation
import Purelib.Polynomial.Ascending.Rational.Derivative
import Purelib.Polynomial.Ascending.Rational.GaussianEvaluation
import Purelib.Tactic.Ring

/-!
# Original affine rational maps and differential pullbacks

The map is the original rational embedding of its two-term polynomial.
Real evaluation and the genuine quotient-rule derivative read the same
original origin and signed slope. Linear-fractional pullback laws concern
the actual retained numerator and denominator tables before quotient
cancellation, so they supply genuine scalar source bounds.
-/

public section

namespace Purelib.RationalFunctions.Ascending.Rational.Basic.RationalPolynomial

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Ascending.Rational

/-- The original rational embedding of the supplied affine polynomial map. -/
def affine (origin slope : Rational) : RationalPolynomial :=
  ofPolynomial (Basic.linear origin slope)

/-- The original affine rational map has no denominator exclusions at any Gaussian argument. -/
theorem affine_defined (origin slope : Rational) (point : Canonical) :
    (affine origin slope).Defined point := ofPolynomial_defined _ _

/-- The actual affine map evaluates to its original origin plus signed slope times the real parameter. -/
theorem affine_eval (origin slope time : Rational) :
    (affine origin slope).eval ⟨time, 0⟩ = (⟨origin + slope * time, 0⟩ : Canonical) := by
  rewrite [affine, ofPolynomial_eval]
  have actual : GaussianEvaluation.eval (Basic.linear origin slope) ⟨time, 0⟩ =
      (⟨Evaluation.scalarEval time (Basic.linear origin slope), 0⟩ : Canonical) :=
    GaussianEvaluation.eval_scalar time _
  rewrite [Evaluation.scalarEval_linear] at actual
  exact actual

/-- The same original quotient-rule derivative reads the signed slope at every Gaussian point. -/
theorem affine_derivativeEval (origin slope : Rational) (point : Canonical) :
    (affine origin slope).derivativeEval point = (⟨slope, 0⟩ : Canonical) := by
  rewrite [affine, ofPolynomial_derivativeEval]
  apply Gaussian.Basic.ext <;>
    simp only [GaussianEvaluation.eval, GaussianEvaluation.evalCoefficients, Basic.linear,
      Derivative.derivative, Derivative.derivativeFrom,
      Gaussian.Scale.scale_re, Gaussian.Scale.scale_im, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
      Gaussian.Basic.add_re, Gaussian.Basic.add_im, Gaussian.Basic.one_re, Gaussian.Basic.one_im,
      Gaussian.Basic.zero_re, Gaussian.Basic.zero_im] <;> ring1

/-- Actual cleared affine Horner tables read the original polynomial and retain a unit denominator. -/
private theorem affine_substitution_tables (origin slope time : Rational) :
    ∀ coefficients : List Rational,
      Evaluation.scalarEval time (Substitution.coefficients (affine origin slope) coefficients).numerator =
          Evaluation.scalarEvalCoefficients (origin + slope * time) coefficients ∧
        Evaluation.scalarEval time (Substitution.coefficients (affine origin slope) coefficients).denominator = 1
  | [] => by
      constructor
      · rfl
      · change Evaluation.scalarEval time Basic.one = 1
        exact Evaluation.scalarEval_constant time 1
  | coefficient :: tail => by
      have retained := affine_substitution_tables origin slope time tail
      have unit : Evaluation.scalarEval time Basic.one = 1 := Evaluation.scalarEval_constant time 1
      dsimp only [Substitution.coefficients, Substitution.step]
      constructor
      · rewrite [Evaluation.scalarEval_add, Evaluation.scalarEval_scale, Evaluation.scalarEval_mul,
          Evaluation.scalarEval_mul, retained.1, retained.2]
        change coefficient * (Evaluation.scalarEval time Basic.one * 1) +
          Evaluation.scalarEval time (Basic.linear origin slope) *
            Evaluation.scalarEvalCoefficients (origin + slope * time) tail = _
        rewrite [unit, Evaluation.scalarEval_linear]
        change coefficient * (1 * 1) + (origin + slope * time) * _ = coefficient + (origin + slope * time) * _
        ring1
      · rewrite [Evaluation.scalarEval_mul, retained.2]
        change Evaluation.scalarEval time Basic.one * 1 = 1
        rewrite [unit]
        rfl

/-- The actual two-term affine derivative tables read their signed slope and unit denominator. -/
private theorem affine_derivative_tables (origin slope time : Rational) :
    Evaluation.scalarEval time (affine origin slope).derivative.numerator = slope ∧
      Evaluation.scalarEval time (affine origin slope).derivative.denominator = 1 := by
  dsimp only [affine, ofPolynomial, derivative, Basic.linear, Basic.one, Basic.constant, Basic.zero,
    Basic.mul, Basic.mulCoefficients, Basic.add, Basic.addCoefficients, Basic.scale,
    Derivative.derivative, Derivative.derivativeFrom, Evaluation.scalarEval,
    Evaluation.scalarEvalCoefficients, List.map]
  constructor <;> ring1

/-- Every original affine differential pullback numerator includes its actual signed Jacobian. -/
theorem pullback_affine_numerator_eval (integrand : RationalPolynomial) (origin slope time : Rational) :
    Evaluation.scalarEval time (integrand.pullback (affine origin slope)).numerator =
      slope * Evaluation.scalarEval (origin + slope * time) integrand.numerator := by
  dsimp only [pullback, mul, compose, div]
  rewrite [Evaluation.scalarEval_mul, Evaluation.scalarEval_mul, (affine_derivative_tables origin slope time).1,
    (affine_substitution_tables origin slope time integrand.numerator.coefficients).1,
    (affine_substitution_tables origin slope time integrand.denominator.coefficients).2]
  exact congrArg (slope * ·) (Purelib.Data.Rat.Fraction.Field.mul_one_direct _)

/-- The same actual affine pullback denominator reads the original denominator at the actual mapped parameter. -/
theorem pullback_affine_denominator_eval (integrand : RationalPolynomial) (origin slope time : Rational) :
    Evaluation.scalarEval time (integrand.pullback (affine origin slope)).denominator =
      Evaluation.scalarEval (origin + slope * time) integrand.denominator := by
  dsimp only [pullback, mul, compose, div]
  rewrite [Evaluation.scalarEval_mul, Evaluation.scalarEval_mul, (affine_derivative_tables origin slope time).2,
    (affine_substitution_tables origin slope time integrand.numerator.coefficients).2,
    (affine_substitution_tables origin slope time integrand.denominator.coefficients).1]
  exact (Purelib.Data.Rat.Fraction.Field.one_mul _).trans (Purelib.Data.Rat.Fraction.Field.one_mul _)

/-- Actual cleared numerator tables of a linear-fractional affine pullback include its genuine signed Jacobian. -/
theorem pullback_affine_numerator (integrand : RationalPolynomial) (a b c d origin slope time : Rational)
    (original : integrand = ⟨Basic.linear a b, Basic.linear c d⟩) :
    Evaluation.scalarEval time (integrand.pullback (affine origin slope)).numerator =
      slope * (a + b * (origin + slope * time)) := by
  rewrite [original]
  dsimp only [pullback, affine, mul, compose, div, ofPolynomial, derivative,
    Substitution.coefficients, Substitution.step, Basic.linear, Basic.zero, Basic.one,
    Basic.constant, Basic.mul, Basic.mulCoefficients, Basic.add, Basic.addCoefficients, Basic.scale,
    Derivative.derivative, Derivative.derivativeFrom, Evaluation.scalarEval,
    Evaluation.scalarEvalCoefficients, List.map]
  ring1

/-- Actual cleared denominator tables of the same original affine pullback read the mapped original denominator. -/
theorem pullback_affine_denominator (integrand : RationalPolynomial) (a b c d origin slope time : Rational)
    (original : integrand = ⟨Basic.linear a b, Basic.linear c d⟩) :
    Evaluation.scalarEval time (integrand.pullback (affine origin slope)).denominator =
      c + d * (origin + slope * time) := by
  rewrite [original]
  dsimp only [pullback, affine, mul, compose, div, ofPolynomial, derivative,
    Substitution.coefficients, Substitution.step, Basic.linear, Basic.zero, Basic.one,
    Basic.constant, Basic.mul, Basic.mulCoefficients, Basic.add, Basic.addCoefficients, Basic.scale,
    Derivative.derivative, Derivative.derivativeFrom, Evaluation.scalarEval,
    Evaluation.scalarEvalCoefficients, List.map]
  ring1

end Purelib.RationalFunctions.Ascending.Rational.Basic.RationalPolynomial
