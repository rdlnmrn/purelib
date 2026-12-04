module

public import Purelib.RationalFunctions.Ascending.Rational.Bounds
public import Purelib.Polynomial.Ascending.Rational.Secant.Coefficientwise
public import Purelib.Polynomial.Ascending.Rational.Nonnegative.Interval
import Purelib.Data.Gaussian.Scale
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Genuine bounds for proportionate original quotient tables

Coefficientwise proportional numerator and denominator tables give a zero
original quotient secant. Nonnegative denominator coefficients with a positive
constant give explicit whole-unit squared-denominator and numerator bounds.
The original expression and all retained trailing zeros remain unchanged.
-/

public section

namespace Purelib.RationalFunctions.Ascending.Rational.Basic.RationalPolynomial

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial.Ascending.Rational

/-- The actual quotient-rule secant numerator vanishes when its original tables are coefficientwise proportional. -/
theorem secantNumerator_proportional (expression : RationalPolynomial) (factor : Rational)
    (proportional : Coefficientwise.CoefficientwiseEqual expression.numerator
      (Basic.scale factor expression.denominator)) (first second : Canonical) :
    Secant.polynomialKernel expression.numerator first second * GaussianEvaluation.eval expression.denominator second -
      GaussianEvaluation.eval expression.numerator second *
        Secant.polynomialKernel expression.denominator first second = 0 := by
  rewrite [Secant.polynomialKernel_congr proportional first second, Secant.polynomialKernel_scale,
    GaussianEvaluation.eval_eq_of_coefficientwise proportional second, GaussianEvaluation.eval_scale]
  apply Gaussian.Basic.ext <;>
    simp only [Gaussian.Basic.sub_re, Gaussian.Basic.sub_im, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
      Gaussian.Scale.scale_re, Gaussian.Scale.scale_im, Gaussian.Basic.zero_re, Gaussian.Basic.zero_im] <;> ring1

/-- Positive denominator floors and original coefficient proportionality give a genuine zero secant bound. -/
theorem secantBounds_proportional (expression : RationalPolynomial) (factor : Rational)
    (proportional : Coefficientwise.CoefficientwiseEqual expression.numerator
      (Basic.scale factor expression.denominator)) (first second : Canonical) (floor : Rational)
    (positive : 0 < floor) (firstLower : floor ≤ (GaussianEvaluation.eval expression.denominator first).normSq)
    (secondLower : floor ≤ (GaussianEvaluation.eval expression.denominator second).normSq) :
    expression.SecantBounds first second floor 0 := by
  refine ⟨positive, firstLower, secondLower, ?_⟩
  rewrite [secantNumerator_proportional expression factor proportional first second, Canonical.normSq_zero]
  exact Purelib.Data.Rat.Fraction.Order.Basic.le_refl _

/-- Actual denominator quadrance bounds control the original proportional numerator at the same point. -/
theorem valueBounds_proportional (expression : RationalPolynomial) (factor : Rational)
    (proportional : Coefficientwise.CoefficientwiseEqual expression.numerator
      (Basic.scale factor expression.denominator)) (point : Canonical) (floor upper : Rational)
    (positive : 0 < floor) (lower : floor ≤ (GaussianEvaluation.eval expression.denominator point).normSq)
    (bounded : (GaussianEvaluation.eval expression.denominator point).normSq ≤ upper) :
    expression.ValueBounds point floor (factor ^ 2 * upper) := by
  refine ⟨positive, lower, ?_⟩
  rewrite [GaussianEvaluation.eval_eq_of_coefficientwise proportional point, GaussianEvaluation.eval_scale]
  have scale : (Gaussian.Scale.scale factor (GaussianEvaluation.eval expression.denominator point)).normSq =
      factor ^ 2 * (GaussianEvaluation.eval expression.denominator point).normSq := by
    change (factor * _) * (factor * _) + (factor * _) * (factor * _) = _
    change _ = factor ^ 2 * (_ * _ + _ * _)
    ring1
  exact scale.trans_le (Arithmetic.mul_le_mul_of_nonneg_left_direct bounded (Arithmetic.sq_nonneg_direct factor))

/-- Whole-unit denominator bounds follow from the actual nonnegative table and its positive constant coefficient. -/
theorem denominator_unit_bounds (expression : RationalPolynomial)
    (nonnegative : Nonnegative.CoefficientsNonnegative expression.denominator)
    (positive : 0 < Basic.coefficient expression.denominator 0) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    (Basic.coefficient expression.denominator 0) ^ 2 ≤
        (GaussianEvaluation.eval expression.denominator ⟨time, 0⟩).normSq ∧
      (GaussianEvaluation.eval expression.denominator ⟨time, 0⟩).normSq ≤
        (Evaluation.scalarEval 1 expression.denominator) ^ 2 := by
  have actual := Nonnegative.Evaluation.unit_bounds nonnegative time lower upper
  have squares := Arithmetic.pow_le_pow_direct positive.le actual.1 2
  have upperSquares := Arithmetic.pow_le_pow_direct (positive.le.trans actual.1) actual.2 2
  have reading : (GaussianEvaluation.eval expression.denominator ⟨time, 0⟩).normSq =
      (Evaluation.scalarEval time expression.denominator) ^ 2 := by
    have value : GaussianEvaluation.eval expression.denominator ⟨time, 0⟩ =
        (⟨Evaluation.scalarEval time expression.denominator, 0⟩ : Canonical) :=
      GaussianEvaluation.eval_scalar time expression.denominator
    rewrite [value]
    change _ * _ + (0 : Rational) * 0 = _
    ring1
  exact ⟨squares.trans_eq reading.symm, reading.trans_le upperSquares⟩

/-- The original proportional numerator has a genuine whole-unit value bound with the same retained denominator. -/
theorem valueBounds_proportional_unit (expression : RationalPolynomial) (factor : Rational)
    (proportional : Coefficientwise.CoefficientwiseEqual expression.numerator
      (Basic.scale factor expression.denominator))
    (nonnegative : Nonnegative.CoefficientsNonnegative expression.denominator)
    (positive : 0 < Basic.coefficient expression.denominator 0) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    expression.ValueBounds ⟨time, 0⟩ ((Basic.coefficient expression.denominator 0) ^ 2)
      (factor ^ 2 * (Evaluation.scalarEval 1 expression.denominator) ^ 2) := by
  have floorPositive : 0 < (Basic.coefficient expression.denominator 0) ^ 2 :=
    (Arithmetic.mul_pos_direct positive positive).trans_eq (by ring1)
  have denominator := denominator_unit_bounds expression nonnegative positive time lower upper
  exact valueBounds_proportional expression factor proportional _ _ _ floorPositive denominator.1 denominator.2

/-- Actual original denominator tables and coefficient proportionality give zero whole-unit secant bounds. -/
theorem secantBounds_proportional_unit (expression : RationalPolynomial) (factor : Rational)
    (proportional : Coefficientwise.CoefficientwiseEqual expression.numerator
      (Basic.scale factor expression.denominator))
    (nonnegative : Nonnegative.CoefficientsNonnegative expression.denominator)
    (positive : 0 < Basic.coefficient expression.denominator 0) (first second : Rational)
    (firstLower : 0 ≤ first) (firstUpper : first ≤ 1) (secondLower : 0 ≤ second) (secondUpper : second ≤ 1) :
    expression.SecantBounds ⟨first, 0⟩ ⟨second, 0⟩ ((Basic.coefficient expression.denominator 0) ^ 2) 0 :=
  secantBounds_proportional expression factor proportional _ _ _
    ((Arithmetic.mul_pos_direct positive positive).trans_eq (by ring1))
    (denominator_unit_bounds expression nonnegative positive first firstLower firstUpper).1
    (denominator_unit_bounds expression nonnegative positive second secondLower secondUpper).1

end Purelib.RationalFunctions.Ascending.Rational.Basic.RationalPolynomial
