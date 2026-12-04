module

public import Purelib.RationalFunctions.Ascending.Rational.Secant
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Quotient and secant bounds on original rational expressions

Positive squared-denominator floors and actual finite numerator bounds control
the original quotient readings. The same construction applied to the original
two-point secant gives a paid variation bound, without a mean-value theorem or
an assumed bound on the difference of the quotient values.
-/

public section

namespace Purelib.RationalFunctions.Ascending.Rational.Basic.RationalPolynomial

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Polynomial.Ascending.Rational

/-- Actual finite numerator and positive denominator-floor bounds for the same original quotient. -/
@[expose] def ValueBounds (expression : RationalPolynomial) (point : Canonical) (floor bound : Rational) : Prop :=
  0 < floor ∧ floor ≤ (GaussianEvaluation.eval expression.denominator point).normSq ∧
    (GaussianEvaluation.eval expression.numerator point).normSq ≤ bound

/-- Actual original secant-numerator and two denominator-floor certificates.

These are bounds on the displayed finite polynomial readings, before quotient
cancellation. They do not assume a bound on the rational value difference.
-/
@[expose] def SecantBounds (expression : RationalPolynomial) (first second : Canonical)
    (floor bound : Rational) : Prop :=
  0 < floor ∧ floor ≤ (GaussianEvaluation.eval expression.denominator first).normSq ∧
    floor ≤ (GaussianEvaluation.eval expression.denominator second).normSq ∧
      (Secant.polynomialKernel expression.numerator first second *
          GaussianEvaluation.eval expression.denominator second -
        GaussianEvaluation.eval expression.numerator second *
          Secant.polynomialKernel expression.denominator first second).normSq ≤ bound

/-- Actual squared numerator and denominator readings bound their same Gaussian quotient. -/
theorem quotient_normSq_le (numerator denominator : Canonical) (nonzero : denominator ≠ 0)
    (floor bound : Rational) (positive : 0 < floor)
    (lower : floor ≤ denominator.normSq) (upper : numerator.normSq ≤ bound) :
    (numerator / denominator).normSq ≤ bound / floor := by
  rewrite [Canonical.normSq_div _ _ nonzero]
  change numerator.normSq / denominator.normSq ≤ bound / floor
  exact (Fraction.Order.Field.divide_mono upper (positive.trans_le lower)).trans
    (Fraction.Order.Field.div_le_div_of_nonneg_left_direct
      ((Canonical.normSq_nonneg numerator).trans upper) positive lower)

/-- The original rational expression is bounded from its actual numerator and denominator certificates. -/
theorem eval_normSq_le (expression : RationalPolynomial) (point : Canonical)
    (defined : expression.Defined point) (floor bound : Rational) (positive : 0 < floor)
    (lower : floor ≤ (GaussianEvaluation.eval expression.denominator point).normSq)
    (upper : (GaussianEvaluation.eval expression.numerator point).normSq ≤ bound) :
    (expression.eval point).normSq ≤ bound / floor :=
  quotient_normSq_le _ _ defined floor bound positive lower upper

/-- The same original polynomial secants and denominator values bound the original rational secant kernel. -/
theorem kernel_normSq_le (expression : RationalPolynomial) (first second : Canonical)
    (firstDefined : expression.Defined first) (secondDefined : expression.Defined second)
    (floor bound : Rational) (positive : 0 < floor)
    (firstLower : floor ≤ (GaussianEvaluation.eval expression.denominator first).normSq)
    (secondLower : floor ≤ (GaussianEvaluation.eval expression.denominator second).normSq)
    (upper : (Secant.polynomialKernel expression.numerator first second *
        GaussianEvaluation.eval expression.denominator second -
      GaussianEvaluation.eval expression.numerator second *
        Secant.polynomialKernel expression.denominator first second).normSq ≤ bound) :
    (expression.kernel first second).normSq ≤ bound / (floor * floor) := by
  apply quotient_normSq_le _ _ (Gaussian.Field.mul_ne_zero_direct firstDefined secondDefined)
    (floor * floor) bound (Fraction.Order.Arithmetic.mul_pos_direct positive positive) _ upper
  rewrite [Canonical.normSq_mul]
  exact Fraction.Order.Arithmetic.mul_le_mul_direct firstLower secondLower positive.le
    (Canonical.normSq_nonneg _)

/-- An actual bounded secant gives the squared difference bound for those same original quotient readings. -/
theorem difference_normSq_le (expression : RationalPolynomial) (first second : Canonical)
    (firstDefined : expression.Defined first) (secondDefined : expression.Defined second)
    (bound : Rational) (kernelBound : (expression.kernel first second).normSq ≤ bound) :
    (expression.eval first - expression.eval second).normSq ≤ (first - second).normSq * bound := by
  rewrite [expression.eval_sub_factor first second firstDefined secondDefined, Canonical.normSq_mul]
  exact Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct kernelBound
    (Canonical.normSq_nonneg _)

end Purelib.RationalFunctions.Ascending.Rational.Basic.RationalPolynomial
