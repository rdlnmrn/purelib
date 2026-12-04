module

public import Purelib.RationalFunctions.Curve.Differential
import Purelib.Data.Gaussian.Field
import Purelib.Polynomial.Dense.Derivative
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Algebra.Field.ExplicitField
import Purelib.Tactic.Ring

/-!
# Scalar multiplication and polynomial division of rational curves

Scalar multiplication retains the original denominator and scales the
numerator. Polynomial division retains the original numerator and multiplies
the denominator by the supplied divisor. Both operations compare supplied
differential caches through genuine formal derivative laws.
-/

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Basic (DensePolynomial)

/-- Scale the original rational numerator and retain the exact same original denominator. -/
@[expose] def scale (curve : RationalCurve) (factor : Canonical) : RationalCurve :=
  ⟨DensePolynomial.scale factor curve.numerator, curve.denominator⟩

/-- Constant curve scaling retains the literal same original denominator polynomial. -/
theorem scale_denominator (curve : RationalCurve) (factor : Canonical) :
    (curve.scale factor).denominator = curve.denominator := rfl

/-- The original scaled numerator reads the same scalar times its original numerator reading. -/
theorem scale_numerator (curve : RationalCurve) (factor : Canonical) (time : Rational) :
    (curve.scale factor).numeratorAt time = factor * curve.numeratorAt time :=
  DensePolynomial.eval_scale factor _ _

/-- The scaled original curve reads the same actual scalar multiple of its original quotient point. -/
theorem scale_point (curve : RationalCurve) (factor : Canonical) (time : Rational) :
    (curve.scale factor).point time = factor * curve.point time := by
  dsimp only [point]
  rewrite [scale_numerator]
  exact Gaussian.Basic.mul_assoc _ _ _

/-- The scaled curve retains the actual same original nonzero-denominator domain. -/
theorem scale_defined (curve : RationalCurve) (factor : Canonical) (time : Rational)
    (defined : curve.denominatorAt time ≠ 0) : (curve.scale factor).denominatorAt time ≠ 0 := defined

/-- Divide the actual original quotient by a supplied polynomial, retaining its same numerator cache. -/
@[expose] def dividePolynomial (curve : RationalCurve) (divisor : DensePolynomial Canonical) : RationalCurve :=
  ⟨curve.numerator, curve.denominator * divisor⟩

/-- Polynomial division retains the literal same original numerator table. -/
theorem dividePolynomial_numerator (curve : RationalCurve) (divisor : DensePolynomial Canonical) :
    (curve.dividePolynomial divisor).numerator = curve.numerator := rfl

/-- The divided curve's denominator reads both actual original denominator factors. -/
theorem dividePolynomial_denominator (curve : RationalCurve) (divisor : DensePolynomial Canonical)
    (time : Rational) :
    (curve.dividePolynomial divisor).denominatorAt time =
      curve.denominatorAt time * divisor.eval (Gaussian.Cast.Path.ofCoordinate time) :=
  DensePolynomial.eval_mul _ _ _

/-- The original curve denominator and polynomial divisor certify the actual divided-curve domain. -/
theorem dividePolynomial_defined (curve : RationalCurve) (divisor : DensePolynomial Canonical)
    (time : Rational) (defined : curve.denominatorAt time ≠ 0)
    (divisorNonzero : divisor.eval (Gaussian.Cast.Path.ofCoordinate time) ≠ 0) :
    (curve.dividePolynomial divisor).denominatorAt time ≠ 0 := by
  rewrite [dividePolynomial_denominator]
  exact Gaussian.Field.mul_ne_zero_direct defined divisorNonzero

/-- The actual divided quotient reads its original point divided by the same polynomial reading. -/
theorem dividePolynomial_point (curve : RationalCurve) (divisor : DensePolynomial Canonical)
    (time : Rational) (defined : curve.denominatorAt time ≠ 0)
    (divisorNonzero : divisor.eval (Gaussian.Cast.Path.ofCoordinate time) ≠ 0) :
    (curve.dividePolynomial divisor).point time =
      curve.point time * (divisor.eval (Gaussian.Cast.Path.ofCoordinate time))⁻¹ := by
  apply Gaussian.Field.mul_right_cancel_of_ne (curve.dividePolynomial_defined divisor time defined divisorNonzero)
  have original := (curve.dividePolynomial divisor).numeratorAt_eq_point_mul_denominatorAt time
    (curve.dividePolynomial_defined divisor time defined divisorNonzero)
  rewrite [dividePolynomial_denominator] at original
  change curve.numeratorAt time = _ at original
  rewrite [dividePolynomial_denominator, ← original,
    curve.numeratorAt_eq_point_mul_denominatorAt time defined]
  have cancel := Gaussian.Basic.Canonical.inv_mul_cancel _ divisorNonzero
  symm
  calc
    _ = curve.point time * curve.denominatorAt time *
        ((divisor.eval (Gaussian.Cast.Path.ofCoordinate time))⁻¹ *
          divisor.eval (Gaussian.Cast.Path.ofCoordinate time)) := by ring1
    _ = curve.point time * curve.denominatorAt time := by
      rewrite [cancel, Gaussian.Basic.mul_one]
      rfl

namespace Differential

/-- Actual supplied scaled-curve and source-curve derivative caches obey the genuine constant-factor tangent rule. -/
theorem tangent_scale {curve : RationalCurve} (source : Differential curve) (factor : Canonical)
    (target : Differential (curve.scale factor)) (time : Rational) :
    target.tangent time = factor * source.tangent time := by
  rewrite [target.tangent_readback, source.tangent_readback]
  dsimp only [scale, numeratorAt, denominatorAt, Gaussian.Derivative.derivative]
  rewrite [Derivative.eval_derivative_scale, DensePolynomial.eval_scale]
  rewrite [Purelib.Algebra.Field.ExplicitField.div_eq_mul_inv,
    Purelib.Algebra.Field.ExplicitField.div_eq_mul_inv]
  ring1

/-- Supplied original derivative banks obey the true polynomial-divisor quotient rule.

The numerator is the same original cache, while the actual formal product
rule differentiates the retained denominator product. Both original
nonzero denominator witnesses are used for cancellation.
-/
theorem tangent_dividePolynomial {curve : RationalCurve} (source : Differential curve)
    (divisor : DensePolynomial Canonical) (target : Differential (curve.dividePolynomial divisor))
    (time : Rational) (defined : curve.denominatorAt time ≠ 0)
    (divisorNonzero : divisor.eval (Gaussian.Cast.Path.ofCoordinate time) ≠ 0) :
    target.tangent time =
      source.tangent time * (divisor.eval (Gaussian.Cast.Path.ofCoordinate time))⁻¹ -
        (curve.point time * (Gaussian.Derivative.derivative divisor).eval (Gaussian.Cast.Path.ofCoordinate time)) *
          ((divisor.eval (Gaussian.Cast.Path.ofCoordinate time))⁻¹ *
            (divisor.eval (Gaussian.Cast.Path.ofCoordinate time))⁻¹) := by
  let value := divisor.eval (Gaussian.Cast.Path.ofCoordinate time)
  let derivative := (Gaussian.Derivative.derivative divisor).eval (Gaussian.Cast.Path.ofCoordinate time)
  have inverse : value⁻¹ * value = 1 := Gaussian.Basic.Canonical.inv_mul_cancel _ divisorNonzero
  have targetReading := target.tangent_mul_denominator time
    (curve.dividePolynomial_defined divisor time defined divisorNonzero)
  have sourceReading := source.tangent_mul_denominator time defined
  rewrite [dividePolynomial_denominator, target.numeratorDerivative_eq, target.denominatorDerivative_eq]
    at targetReading
  change target.tangent time * (curve.denominatorAt time * value) =
    (Gaussian.Derivative.derivative curve.numerator).eval (Gaussian.Cast.Path.ofCoordinate time) -
      (curve.dividePolynomial divisor).point time *
        (Gaussian.Derivative.derivative (curve.denominator * divisor)).eval _ at targetReading
  rewrite [source.numeratorDerivative_eq, source.denominatorDerivative_eq] at sourceReading
  have product : (Gaussian.Derivative.derivative (curve.denominator * divisor)).eval
      (Gaussian.Cast.Path.ofCoordinate time) =
      (Gaussian.Derivative.derivative curve.denominator).eval (Gaussian.Cast.Path.ofCoordinate time) * value +
        curve.denominatorAt time * derivative :=
    Derivative.eval_derivative_mul _ _ _
  rewrite [dividePolynomial_point curve divisor time defined divisorNonzero, product] at targetReading
  apply Gaussian.Field.mul_right_cancel_of_ne
    (Gaussian.Field.mul_ne_zero_direct defined divisorNonzero)
  change target.tangent time * (curve.denominatorAt time * value) =
    (source.tangent time * value⁻¹ - (curve.point time * derivative) * (value⁻¹ * value⁻¹)) *
      (curve.denominatorAt time * value)
  rewrite [targetReading]
  have sourceDerivative :
      (Gaussian.Derivative.derivative curve.numerator).eval (Gaussian.Cast.Path.ofCoordinate time) =
        source.tangent time * curve.denominatorAt time +
          curve.point time * (Gaussian.Derivative.derivative curve.denominator).eval
            (Gaussian.Cast.Path.ofCoordinate time) := by
    rewrite [sourceReading]
    ring1
  rewrite [sourceDerivative]
  change _ - (curve.point time * value⁻¹) *
    ((Gaussian.Derivative.derivative curve.denominator).eval (Gaussian.Cast.Path.ofCoordinate time) * value +
      curve.denominatorAt time * derivative) = _
  have first : (curve.point time * value⁻¹) *
      ((Gaussian.Derivative.derivative curve.denominator).eval (Gaussian.Cast.Path.ofCoordinate time) * value +
        curve.denominatorAt time * derivative) =
      curve.point time * (Gaussian.Derivative.derivative curve.denominator).eval
        (Gaussian.Cast.Path.ofCoordinate time) +
          curve.point time * value⁻¹ * curve.denominatorAt time * derivative := by
    calc
      _ = curve.point time * (Gaussian.Derivative.derivative curve.denominator).eval
          (Gaussian.Cast.Path.ofCoordinate time) * (value⁻¹ * value) +
            curve.point time * value⁻¹ * curve.denominatorAt time * derivative := by ring1
      _ = _ := by rewrite [inverse, Gaussian.Basic.mul_one]; rfl
  have last :
      (source.tangent time * value⁻¹ - (curve.point time * derivative) * (value⁻¹ * value⁻¹)) *
        (curve.denominatorAt time * value) =
      source.tangent time * curve.denominatorAt time -
        curve.point time * value⁻¹ * curve.denominatorAt time * derivative := by
    calc
      _ = (source.tangent time * curve.denominatorAt time -
        curve.point time * value⁻¹ * curve.denominatorAt time * derivative) * (value⁻¹ * value) := by ring1
      _ = _ := by rewrite [inverse, Gaussian.Basic.mul_one]; rfl
  rewrite [first, last]
  ring1

/-- Differentiate a supplied scaled numerator and retain the original denominator derivative.

The supplied target curve has its exact original scaling equation. Its new
numerator derivative is computed once from that same retained numerator;
the unchanged denominator derivative is read from the source cache.
-/
def scale {curve : RationalCurve} (source : Differential curve) (factor : Canonical)
    (target : RationalCurve) (original : target = curve.scale factor) : Differential target :=
  let numeratorDerivative := Gaussian.Derivative.derivative target.numerator
  ⟨numeratorDerivative, rfl, source.denominatorDerivative,
    source.denominatorDerivative_eq.trans
      (congrArg (fun value : RationalCurve => Gaussian.Derivative.derivative value.denominator) original).symm⟩

/-- The scaled differential retains the same original denominator derivative table. -/
theorem scale_denominatorDerivative {curve : RationalCurve} (source : Differential curve) (factor : Canonical)
    (target : RationalCurve) (original : target = curve.scale factor) :
    (source.scale factor target original).denominatorDerivative = source.denominatorDerivative := by
  exact Eq.trans (show _ = _ from rfl) (Eq.refl _)

/-- The new numerator derivative comes from the same supplied target numerator polynomial. -/
theorem scale_numeratorDerivative {curve : RationalCurve} (source : Differential curve) (factor : Canonical)
    (target : RationalCurve) (original : target = curve.scale factor) :
    (source.scale factor target original).numeratorDerivative =
      Gaussian.Derivative.derivative target.numerator := by
  exact Eq.trans (show _ = _ from rfl) (Eq.refl _)

end Differential

end Purelib.RationalFunctions.Curve.RationalCurve
