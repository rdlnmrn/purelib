module

public import Purelib.RationalFunctions.Curve.Differential
public import Purelib.Geometry.Rational.Plane.Turn.Differential
import Purelib.Data.Gaussian.Field
import Purelib.Tactic.Ring

/-!
# Products of original rational curves

The product retains the actual two finite numerator and denominator products.
Point and tangent laws read the supplied original derivative caches, on the
same original denominator domains. Their logarithmic differential therefore
adds on the actual zero-excluding physical curves, without a branch or period
assumption.
-/

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Algebra.Field (ExplicitField)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane

/-- Multiply the two original rational curves using their actual finite polynomial products.

Both original curves remain inputs. The numerator and denominator products
are computed once; all later physical point and differential readings use
these same retained coefficient tables.
-/
@[expose] def mul (left right : RationalCurve) : RationalCurve :=
  let numerator := left.numerator * right.numerator
  let denominator := left.denominator * right.denominator
  ⟨numerator, denominator⟩

/-- The retained product numerator evaluates to the two original numerator readings. -/
theorem numeratorAt_mul (left right : RationalCurve) (time : Rational) :
    (left.mul right).numeratorAt time = left.numeratorAt time * right.numeratorAt time :=
  DensePolynomial.eval_mul _ _ _

/-- The retained product denominator evaluates to the two original denominator readings. -/
theorem denominatorAt_mul (left right : RationalCurve) (time : Rational) :
    (left.mul right).denominatorAt time = left.denominatorAt time * right.denominatorAt time :=
  DensePolynomial.eval_mul _ _ _

/-- Both original denominator witnesses certify the same actual product domain. -/
theorem denominatorAt_mul_ne (left right : RationalCurve) (time : Rational)
    (leftDefined : left.denominatorAt time ≠ 0) (rightDefined : right.denominatorAt time ≠ 0) :
    (left.mul right).denominatorAt time ≠ 0 := by
  rewrite [denominatorAt_mul]
  exact Gaussian.Field.mul_ne_zero_direct leftDefined rightDefined

/-- The actual product curve evaluates to the product of its two original physical points. -/
theorem point_mul (left right : RationalCurve) (time : Rational)
    (leftDefined : left.denominatorAt time ≠ 0) (rightDefined : right.denominatorAt time ≠ 0) :
    (left.mul right).point time = left.point time * right.point time := by
  apply Gaussian.Field.mul_right_cancel_of_ne
    (Gaussian.Field.mul_ne_zero_direct leftDefined rightDefined)
  calc
    _ = (left.mul right).numeratorAt time := by
      rewrite [← denominatorAt_mul]
      exact ((left.mul right).numeratorAt_eq_point_mul_denominatorAt time
        (denominatorAt_mul_ne left right time leftDefined rightDefined)).symm
    _ = (left.point time * left.denominatorAt time) *
        (right.point time * right.denominatorAt time) := by
      rewrite [numeratorAt_mul, left.numeratorAt_eq_point_mul_denominatorAt time leftDefined,
        right.numeratorAt_eq_point_mul_denominatorAt time rightDefined]
      rfl
    _ = _ := by ring1

/-- The actual product point is nonzero on the two original zero-excluding domains. -/
theorem point_mul_ne (left right : RationalCurve) (time : Rational)
    (leftDefined : left.denominatorAt time ≠ 0) (rightDefined : right.denominatorAt time ≠ 0)
    (leftNonzero : left.point time ≠ 0) (rightNonzero : right.point time ≠ 0) :
    (left.mul right).point time ≠ 0 := by
  rewrite [point_mul left right time leftDefined rightDefined]
  exact Gaussian.Field.mul_ne_zero_direct leftNonzero rightNonzero

namespace Differential

/-- The supplied product numerator derivative reads the genuine finite polynomial product rule. -/
theorem numerator_mul {left right : RationalCurve} (leftDifferential : Differential left)
    (rightDifferential : Differential right) (product : Differential (left.mul right)) (time : Rational) :
    product.numeratorDerivative.eval (Gaussian.Cast.Path.ofCoordinate time) =
      leftDifferential.numeratorDerivative.eval (Gaussian.Cast.Path.ofCoordinate time) * right.numeratorAt time +
        left.numeratorAt time * rightDifferential.numeratorDerivative.eval (Gaussian.Cast.Path.ofCoordinate time) := by
  rewrite [product.numeratorDerivative_eq, leftDifferential.numeratorDerivative_eq,
    rightDifferential.numeratorDerivative_eq]
  exact Derivative.eval_derivative_mul left.numerator right.numerator _

/-- The supplied product denominator derivative reads the same original product rule. -/
theorem denominator_mul {left right : RationalCurve} (leftDifferential : Differential left)
    (rightDifferential : Differential right) (product : Differential (left.mul right)) (time : Rational) :
    product.denominatorDerivative.eval (Gaussian.Cast.Path.ofCoordinate time) =
      leftDifferential.denominatorDerivative.eval (Gaussian.Cast.Path.ofCoordinate time) * right.denominatorAt time +
        left.denominatorAt time *
          rightDifferential.denominatorDerivative.eval (Gaussian.Cast.Path.ofCoordinate time) := by
  rewrite [product.denominatorDerivative_eq, leftDifferential.denominatorDerivative_eq,
    rightDifferential.denominatorDerivative_eq]
  exact Derivative.eval_derivative_mul left.denominator right.denominator _

/-- Actual quotient-rule tangents satisfy the product rule using all three supplied original caches.

The original denominator witnesses establish every cancellation. No tangent
identity is assumed and no differential cache is rebuilt by the proof.
-/
theorem tangent_mul {left right : RationalCurve} (leftDifferential : Differential left)
    (rightDifferential : Differential right) (product : Differential (left.mul right)) (time : Rational)
    (leftDefined : left.denominatorAt time ≠ 0) (rightDefined : right.denominatorAt time ≠ 0) :
    product.tangent time =
      leftDifferential.tangent time * right.point time + left.point time * rightDifferential.tangent time := by
  apply Gaussian.Field.mul_right_cancel_of_ne
    (Gaussian.Field.mul_ne_zero_direct leftDefined rightDefined)
  calc
    _ = product.numeratorDerivative.eval (Gaussian.Cast.Path.ofCoordinate time) -
        (left.mul right).point time *
          product.denominatorDerivative.eval (Gaussian.Cast.Path.ofCoordinate time) := by
      rewrite [← denominatorAt_mul]
      exact product.tangent_mul_denominator time (denominatorAt_mul_ne left right time leftDefined rightDefined)
    _ = (leftDifferential.numeratorDerivative.eval (Gaussian.Cast.Path.ofCoordinate time) -
          left.point time * leftDifferential.denominatorDerivative.eval (Gaussian.Cast.Path.ofCoordinate time)) *
            right.point time * right.denominatorAt time +
        left.point time * (rightDifferential.numeratorDerivative.eval (Gaussian.Cast.Path.ofCoordinate time) -
          right.point time * rightDifferential.denominatorDerivative.eval (Gaussian.Cast.Path.ofCoordinate time)) *
            left.denominatorAt time := by
      rewrite [leftDifferential.numerator_mul rightDifferential product time,
        leftDifferential.denominator_mul rightDifferential product time,
        point_mul left right time leftDefined rightDefined,
        left.numeratorAt_eq_point_mul_denominatorAt time leftDefined,
        right.numeratorAt_eq_point_mul_denominatorAt time rightDefined]
      ring1
    _ = _ := by
      rewrite [← leftDifferential.tangent_mul_denominator time leftDefined,
        ← rightDifferential.tangent_mul_denominator time rightDefined]
      ring1

/-- The genuine product curve's turning coefficient adds the two original nonzero turning coefficients.

All three quotient differential caches remain inputs. Actual denominator
domains justify the product point and tangent laws; the two original point
zero exclusions justify cancellation in their turning denominators. No
scan, branch, period or desired turning equality is supplied.
-/
theorem turning_mul {left right : RationalCurve} (leftDifferential : Differential left)
    (rightDifferential : Differential right) (product : Differential (left.mul right)) (time : Rational)
    (leftDefined : left.denominatorAt time ≠ 0) (rightDefined : right.denominatorAt time ≠ 0)
    (leftNonzero : left.point time ≠ 0) (rightNonzero : right.point time ≠ 0) :
    Turn.Differential.eta
      (⟨((left.mul right).point time).re, ((left.mul right).point time).im⟩ : Pair Rat.Fraction.Rational 1)
      ⟨(product.tangent time).re, (product.tangent time).im⟩ =
    Turn.Differential.eta (⟨(left.point time).re, (left.point time).im⟩ : Pair Rat.Fraction.Rational 1)
      ⟨(leftDifferential.tangent time).re, (leftDifferential.tangent time).im⟩ +
    Turn.Differential.eta (⟨(right.point time).re, (right.point time).im⟩ : Pair Rat.Fraction.Rational 1)
      ⟨(rightDifferential.tangent time).re, (rightDifferential.tangent time).im⟩ := by
  have asProduct (first second : Canonical) :
      (⟨(first * second).re, (first * second).im⟩ : Pair Rat.Fraction.Rational 1) =
        (⟨first.re, first.im⟩ : Pair Rat.Fraction.Rational 1) * ⟨second.re, second.im⟩ := by
    apply Pair.ext
    · simp only [Gaussian.Basic.mul_re, Pair.mul_re]
      ring1
    · rfl
  have asSum (first second : Canonical) :
      (⟨(first + second).re, (first + second).im⟩ : Pair Rat.Fraction.Rational 1) =
        (⟨first.re, first.im⟩ : Pair Rat.Fraction.Rational 1) + ⟨second.re, second.im⟩ := by
    apply Pair.ext <;> rfl
  have firstNonzero : (⟨(left.point time).re, (left.point time).im⟩ : Pair Rat.Fraction.Rational 1) ≠ 0 := by
    intro zero
    exact leftNonzero (Gaussian.Basic.ext (congrArg Pair.re zero) (congrArg Pair.im zero))
  have secondNonzero : (⟨(right.point time).re, (right.point time).im⟩ : Pair Rat.Fraction.Rational 1) ≠ 0 := by
    intro zero
    exact rightNonzero (Gaussian.Basic.ext (congrArg Pair.re zero) (congrArg Pair.im zero))
  rewrite [point_mul _ _ _ leftDefined rightDefined,
    tangent_mul leftDifferential rightDifferential product time leftDefined rightDefined,
    asProduct, asSum, asProduct, asProduct]
  exact Turn.Differential.product_derivative (by decide) _ _ _ _ firstNonzero secondNonzero

/-- The true logarithmic differential of a physical product is the sum of the two original differentials.

Both physical zero exclusions and denominator domains are explicit. All
three differential inputs are the original retained caches; the identity
does not select a branch, an integral or a period coefficient.
-/
theorem logarithmic_mul {left right : RationalCurve} (leftDifferential : Differential left)
    (rightDifferential : Differential right) (product : Differential (left.mul right)) (time : Rational)
    (leftDefined : left.denominatorAt time ≠ 0) (rightDefined : right.denominatorAt time ≠ 0)
    (leftNonzero : left.point time ≠ 0) (rightNonzero : right.point time ≠ 0) :
    product.tangent time / (left.mul right).point time =
      leftDifferential.tangent time / left.point time + rightDifferential.tangent time / right.point time := by
  rewrite [point_mul left right time leftDefined rightDefined]
  apply Gaussian.Field.mul_right_cancel_of_ne (Gaussian.Field.mul_ne_zero_direct leftNonzero rightNonzero)
  calc
    _ = product.tangent time := ExplicitField.div_mul_cancel _
      (Gaussian.Field.mul_ne_zero_direct leftNonzero rightNonzero)
    _ = leftDifferential.tangent time * right.point time + left.point time * rightDifferential.tangent time :=
      leftDifferential.tangent_mul rightDifferential product time leftDefined rightDefined
    _ = (leftDifferential.tangent time / left.point time * left.point time) * right.point time +
        left.point time * (rightDifferential.tangent time / right.point time * right.point time) := by
      rewrite [ExplicitField.div_mul_cancel _ leftNonzero, ExplicitField.div_mul_cancel _ rightNonzero]
      rfl
    _ = _ := by ring1

end Differential

end Purelib.RationalFunctions.Curve.RationalCurve
