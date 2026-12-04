module

public import Purelib.RationalFunctions.Ascending.Rational.Evaluation
public import Purelib.Polynomial.Ascending.Rational.Derivative
public import Purelib.Polynomial.Ascending.Rational.GaussianEvaluation
import Purelib.Data.Gaussian.Field
import Purelib.Tactic.Ring

/-!
# Original rational polynomial derivatives

The quotient-rule constructor computes the two original polynomial derivatives
once. Its numerator and squared denominator remain finite coefficient tables;
their exact Gaussian readbacks agree with the original derivative evaluation.
-/

public section

namespace Purelib.RationalFunctions.Ascending.Rational.Basic.RationalPolynomial

open Purelib.Polynomial.Ascending.Rational
open Purelib.Polynomial.Ascending.Rational.Basic (add mul scale)
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)

/-- Construct the actual quotient-rule expression from the original numerator and denominator.

The two formal derivatives are computed once before constructing the original
cross products. Domain evidence remains attached to the original denominator.
-/
@[expose] def derivative (expression : RationalPolynomial) : RationalPolynomial :=
  let numeratorDerivative := Derivative.derivative expression.numerator
  let denominatorDerivative := Derivative.derivative expression.denominator
  let positive := mul numeratorDerivative expression.denominator
  let negative := mul expression.numerator denominatorDerivative
  ⟨add positive (scale (-1) negative),
    mul expression.denominator expression.denominator⟩

/-- The computed numerator reads the original quotient-rule difference at the same Gaussian point. -/
theorem derivative_numerator (expression : RationalPolynomial) (point : Canonical) :
    GaussianEvaluation.eval expression.derivative.numerator point =
      GaussianEvaluation.eval (Derivative.derivative expression.numerator) point *
        GaussianEvaluation.eval expression.denominator point -
      GaussianEvaluation.eval expression.numerator point *
        GaussianEvaluation.eval (Derivative.derivative expression.denominator) point := by
  dsimp only [derivative]
  rewrite [GaussianEvaluation.eval_add, GaussianEvaluation.eval_scale,
    GaussianEvaluation.eval_mul, GaussianEvaluation.eval_mul]
  apply Gaussian.Basic.ext <;>
    simp only [Gaussian.Basic.add_re, Gaussian.Basic.add_im, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im,
      Gaussian.Scale.scale_re, Gaussian.Scale.scale_im] <;> ring1

/-- The computed denominator reads the square of the same original denominator evaluation. -/
theorem derivative_denominator (expression : RationalPolynomial) (point : Canonical) :
    GaussianEvaluation.eval expression.derivative.denominator point =
      GaussianEvaluation.eval expression.denominator point *
        GaussianEvaluation.eval expression.denominator point :=
  GaussianEvaluation.eval_mul expression.denominator expression.denominator point

/-- Evaluation of the actual derivative expression equals the original quotient-rule reading. -/
theorem derivative_eval (expression : RationalPolynomial) (point : Canonical) :
    expression.derivative.eval point = expression.derivativeEval point := by
  dsimp only [eval, derivativeEval]
  rewrite [derivative_numerator, derivative_denominator]
  rfl

/-- The actual derivative denominator is nonzero wherever the original denominator is nonzero. -/
theorem derivative_defined (expression : RationalPolynomial) (point : Canonical)
    (defined : GaussianEvaluation.eval expression.denominator point ≠ 0) :
    GaussianEvaluation.eval expression.derivative.denominator point ≠ 0 := by
  rewrite [derivative_denominator]
  exact Gaussian.Field.mul_ne_zero_direct defined defined

end Purelib.RationalFunctions.Ascending.Rational.Basic.RationalPolynomial
