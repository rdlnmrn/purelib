module

public import Purelib.RationalFunctions.Curve.Differential
public import Purelib.Polynomial.Dense.Derivative.Quotient
public import Purelib.Polynomial.Dense.Gaussian.NonzeroEvaluation.Interval
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Multiplication
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Polynomial-multiple equations for original rational-curve differentials

The original curve and its supplied derivative caches determine a cleared
equation residual. A finite interval scan computes a denominator-safe point
where a nonzero rational curve fails the supplied nonzero polynomial-multiple
equation. Constant coefficients retain their original constructors.
-/

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Differential

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Basic (DensePolynomial)

/-- Clear a constant-multiple differential equation using the original curve and its supplied derivative caches. -/
@[expose] def constantMultipleResidual {curve : RationalCurve} (data : Differential curve)
    (coefficient : Canonical) : DensePolynomial Canonical :=
  Derivative.Quotient.residual coefficient curve.numerator curve.denominator
    data.numeratorDerivative data.denominatorDerivative

/-- A nonzero curve and nonzero coefficient give a nonzero original cleared equation residual. -/
theorem constantMultipleResidual_nonzero {curve : RationalCurve} (data : Differential curve)
    (coefficient : Canonical) (coefficientNonzero : coefficient ≠ 0)
    (numeratorNonzero : curve.numerator.isZero = false)
    (denominatorNonzero : curve.denominator.isZero = false) :
    (data.constantMultipleResidual coefficient).isZero = false :=
  Derivative.Quotient.residual_nonzero coefficient _ _ _ _ coefficientNonzero
    numeratorNonzero denominatorNonzero data.numeratorDerivative_eq data.denominatorDerivative_eq

/-- The cleared residual reads the actual tangent error times the same original squared denominator.

Both pointwise readings consume the supplied original derivative tables.
Cancellation uses the original curve denominator at that same parameter.
-/
theorem constantMultipleResidual_eval {curve : RationalCurve} (data : Differential curve)
    (coefficient : Canonical) (parameter : Rational) (defined : curve.denominatorAt parameter ≠ 0) :
    (data.constantMultipleResidual coefficient).eval (Gaussian.Cast.Path.ofCoordinate parameter) =
      (data.tangent parameter - coefficient * curve.point parameter) *
        (curve.denominatorAt parameter * curve.denominatorAt parameter) := by
  have derivativeReading := data.tangent_mul_denominator parameter defined
  have numeratorReading := curve.numeratorAt_eq_point_mul_denominatorAt parameter defined
  change ((data.numeratorDerivative * curve.denominator - curve.numerator * data.denominatorDerivative) -
      DensePolynomial.scale coefficient (curve.numerator * curve.denominator)).eval _ = _
  rewrite [DensePolynomial.eval_sub, DensePolynomial.eval_sub, DensePolynomial.eval_mul,
    DensePolynomial.eval_mul, DensePolynomial.eval_scale, DensePolynomial.eval_mul]
  change data.numeratorDerivative.eval (Gaussian.Cast.Path.ofCoordinate parameter) * curve.denominatorAt parameter -
      curve.numeratorAt parameter * data.denominatorDerivative.eval (Gaussian.Cast.Path.ofCoordinate parameter) -
      coefficient * (curve.numeratorAt parameter * curve.denominatorAt parameter) = _
  rewrite [numeratorReading]
  calc
    _ = (data.numeratorDerivative.eval (Gaussian.Cast.Path.ofCoordinate parameter) -
          curve.point parameter * data.denominatorDerivative.eval (Gaussian.Cast.Path.ofCoordinate parameter)) *
        curve.denominatorAt parameter - coefficient * curve.point parameter *
          (curve.denominatorAt parameter * curve.denominatorAt parameter) := by ring1
    _ = _ := by
      rewrite [← derivativeReading]
      ring1

/-- A nonzero original residual value proves failure of the actual supplied constant-multiple tangent equation. -/
theorem tangent_ne_constantMultiple {curve : RationalCurve} (data : Differential curve)
    (coefficient : Canonical) (parameter : Rational) (defined : curve.denominatorAt parameter ≠ 0)
    (residualNonzero :
      (data.constantMultipleResidual coefficient).eval (Gaussian.Cast.Path.ofCoordinate parameter) ≠ 0) :
    data.tangent parameter ≠ coefficient * curve.point parameter := by
  intro equation
  apply residualNonzero
  rewrite [data.constantMultipleResidual_eval coefficient parameter defined, equation,
    Gaussian.Basic.sub_self, Gaussian.Basic.zero_mul]
  rfl

set_option genInjectivity false in
/-- A computed failure of a supplied rational-curve differential equation inside its original interval.

The original curve and supplied derivative record remain indices. The
selected parameter is in the original denominator domain, and its actual
point and tangent readings are each retained once with their source equations.
-/
structure Counterexample {curve : RationalCurve} (data : Differential curve)
    (coefficient : Canonical) (a b : Rational) where
  /-- The parameter computed by the finite interior scan. -/
  parameter : Rational
  /-- The same parameter is strictly inside the original supplied interval. -/
  inside : a < parameter ∧ parameter < b
  /-- The original denominator is nonzero at that same parameter. -/
  defined : curve.denominatorAt parameter ≠ 0
  /-- The original point reading retained once. -/
  value : Canonical
  /-- The retained value belongs to the original curve. -/
  value_eq : value = curve.point parameter
  /-- The supplied original tangent reading retained once. -/
  tangent : Canonical
  /-- The retained tangent consumes the same supplied differential. -/
  tangent_eq : tangent = data.tangent parameter
  /-- The retained original readings violate the proposed equation. -/
  failure : tangent ≠ coefficient * value

constructive_injectivity Counterexample

namespace Counterexample

/-- Compute an actual denominator-safe failure inside every proper supplied rational interval.

The actual residual and its product with the original denominator are each
computed once. The bounded selected-coordinate scan supplies the parameter;
both retained pointwise readings consume the original curve and supplied cache.
-/
@[expose] def ofNonzero {curve : RationalCurve} (data : Differential curve)
    (coefficient : Canonical) {a b : Rational} (less : a < b)
    (coefficientNonzero : coefficient ≠ 0) (numeratorNonzero : curve.numerator.isZero = false)
    (denominatorNonzero : curve.denominator.isZero = false) : Counterexample data coefficient a b :=
  let residual := data.constantMultipleResidual coefficient
  let testPolynomial := curve.denominator * residual
  have residualNonzero := data.constantMultipleResidual_nonzero coefficient coefficientNonzero
    numeratorNonzero denominatorNonzero
  have testNonzero := DensePolynomial.isZero_mul_eq_false denominatorNonzero residualNonzero
  let parameter := Gaussian.NonzeroEvaluation.Interval.parameter testPolynomial testNonzero less
  have selected := Gaussian.NonzeroEvaluation.Interval.parameter_spec testPolynomial testNonzero less
  have productNonzero : curve.denominatorAt parameter *
      residual.eval (Gaussian.Cast.Path.ofCoordinate parameter) ≠ 0 := by
    change curve.denominator.eval (Gaussian.Cast.Path.ofCoordinate parameter) * residual.eval _ ≠ 0
    rewrite [← DensePolynomial.eval_mul]
    exact selected.1
  have defined : curve.denominatorAt parameter ≠ 0 := by
    intro zero
    apply productNonzero
    rewrite [zero, Gaussian.Basic.zero_mul]
    rfl
  have residualValueNonzero : residual.eval (Gaussian.Cast.Path.ofCoordinate parameter) ≠ 0 := by
    intro zero
    apply productNonzero
    rewrite [zero, Gaussian.Basic.mul_zero]
    rfl
  let value := curve.point parameter
  let tangent := data.tangent parameter
  ⟨parameter, selected.2, defined, value, rfl, tangent, rfl,
    data.tangent_ne_constantMultiple coefficient parameter defined residualValueNonzero⟩

/-- A supplied nonzero original curve value constructs a finite equation failure in any proper interval.

The original point and denominator evidence establish that both source
polynomials are nonzero. The constructor then consumes the same supplied
derivative caches and the original bounded interval scan.
-/
@[expose] def ofNonzeroValue {curve : RationalCurve} (data : Differential curve)
    (coefficient : Canonical) {a b : Rational} (less : a < b)
    (coefficientNonzero : coefficient ≠ 0) (initial : Rational)
    (initialDomain : curve.denominatorAt initial ≠ 0) (initialNonzero : curve.point initial ≠ 0) :
    Counterexample data coefficient a b :=
  have numeratorValueNonzero : curve.numeratorAt initial ≠ 0 := by
    intro zero
    apply initialNonzero
    change curve.numeratorAt initial * (curve.denominatorAt initial)⁻¹ = 0
    rewrite [zero, Gaussian.Basic.zero_mul]
    rfl
  ofNonzero data coefficient less coefficientNonzero
    (DensePolynomial.isZero_false_of_eval_ne numeratorValueNonzero)
    (DensePolynomial.isZero_false_of_eval_ne initialDomain)

end Counterexample

/-- Clear a polynomial-multiple equation using the original curve and the same supplied derivative tables. -/
@[expose] def polynomialMultipleResidual {curve : RationalCurve} (data : Differential curve)
    (coefficient : DensePolynomial Canonical) : DensePolynomial Canonical :=
  Derivative.Quotient.polynomialResidual coefficient curve.numerator curve.denominator
    data.numeratorDerivative data.denominatorDerivative

/-- Every nonzero polynomial coefficient gives a nonzero residual for the same nonzero original rational curve. -/
theorem polynomialMultipleResidual_nonzero {curve : RationalCurve} (data : Differential curve)
    (coefficient : DensePolynomial Canonical) (coefficientNonzero : coefficient.isZero = false)
    (numeratorNonzero : curve.numerator.isZero = false) (denominatorNonzero : curve.denominator.isZero = false) :
    (data.polynomialMultipleResidual coefficient).isZero = false :=
  Derivative.Quotient.polynomialResidual_nonzero coefficient _ _ _ _ coefficientNonzero numeratorNonzero
    denominatorNonzero data.numeratorDerivative_eq data.denominatorDerivative_eq

/-- The cleared polynomial residual reads the actual original tangent error times the same squared denominator. -/
theorem polynomialMultipleResidual_eval {curve : RationalCurve} (data : Differential curve)
    (coefficient : DensePolynomial Canonical) (parameter : Rational) (defined : curve.denominatorAt parameter ≠ 0) :
    (data.polynomialMultipleResidual coefficient).eval (Gaussian.Cast.Path.ofCoordinate parameter) =
      (data.tangent parameter - coefficient.eval (Gaussian.Cast.Path.ofCoordinate parameter) * curve.point parameter) *
        (curve.denominatorAt parameter * curve.denominatorAt parameter) := by
  have derivativeReading := data.tangent_mul_denominator parameter defined
  have numeratorReading := curve.numeratorAt_eq_point_mul_denominatorAt parameter defined
  change ((data.numeratorDerivative * curve.denominator - curve.numerator * data.denominatorDerivative) -
      coefficient * (curve.numerator * curve.denominator)).eval _ = _
  rewrite [DensePolynomial.eval_sub, DensePolynomial.eval_sub, DensePolynomial.eval_mul,
    DensePolynomial.eval_mul, DensePolynomial.eval_mul, DensePolynomial.eval_mul]
  change data.numeratorDerivative.eval (Gaussian.Cast.Path.ofCoordinate parameter) * curve.denominatorAt parameter -
      curve.numeratorAt parameter * data.denominatorDerivative.eval (Gaussian.Cast.Path.ofCoordinate parameter) -
      coefficient.eval (Gaussian.Cast.Path.ofCoordinate parameter) *
        (curve.numeratorAt parameter * curve.denominatorAt parameter) = _
  rewrite [numeratorReading]
  calc
    _ = (data.numeratorDerivative.eval (Gaussian.Cast.Path.ofCoordinate parameter) -
          curve.point parameter * data.denominatorDerivative.eval (Gaussian.Cast.Path.ofCoordinate parameter)) *
        curve.denominatorAt parameter - coefficient.eval (Gaussian.Cast.Path.ofCoordinate parameter) *
          curve.point parameter * (curve.denominatorAt parameter * curve.denominatorAt parameter) := by ring1
    _ = _ := by
      rewrite [← derivativeReading]
      ring1

/-- A nonzero residual value proves failure of the supplied original polynomial-multiple tangent equation. -/
theorem tangent_ne_polynomialMultiple {curve : RationalCurve} (data : Differential curve)
    (coefficient : DensePolynomial Canonical) (parameter : Rational) (defined : curve.denominatorAt parameter ≠ 0)
    (nonzero : (data.polynomialMultipleResidual coefficient).eval (Gaussian.Cast.Path.ofCoordinate parameter) ≠ 0) :
    data.tangent parameter ≠ coefficient.eval (Gaussian.Cast.Path.ofCoordinate parameter) * curve.point parameter := by
  intro equation
  apply nonzero
  rewrite [data.polynomialMultipleResidual_eval coefficient parameter defined, equation,
    Gaussian.Basic.sub_self, Gaussian.Basic.zero_mul]
  rfl

/-- A retained finite polynomial-equation failure keeps the original curve, derivative and actual polynomial owner.

The computed parameter has its true interval and denominator evidence.
Its actual point and tangent are cached once with their full equations;
the failure uses the coefficient evaluated at that same parameter.
-/
abbrev PolynomialCounterexample {curve : RationalCurve} (data : Differential curve)
    (coefficient : DensePolynomial Canonical) (a b : Rational) : Type :=
  Σ parameter : {time : Rational // a < time ∧ time < b ∧ curve.denominatorAt time ≠ 0},
    {actual : Canonical × Canonical // actual.1 = curve.point parameter.val ∧
      actual.2 = data.tangent parameter.val ∧
      actual.2 ≠ coefficient.eval (Gaussian.Cast.Path.ofCoordinate parameter.val) * actual.1}

namespace PolynomialCounterexample

variable {curve : RationalCurve} {data : Differential curve} {coefficient : DensePolynomial Canonical}
  {a b : Rational}

/-- Return the actual retained denominator-safe failure parameter. -/
def parameter (saved : PolynomialCounterexample data coefficient a b) : Rational := saved.1.val

/-- The retained failure parameter lies strictly inside its original supplied interval. -/
theorem inside (saved : PolynomialCounterexample data coefficient a b) :
    a < saved.parameter ∧ saved.parameter < b := ⟨saved.1.property.1, saved.1.property.2.1⟩

/-- The retained failure parameter is in the original curve denominator domain. -/
theorem defined (saved : PolynomialCounterexample data coefficient a b) : curve.denominatorAt saved.parameter ≠ 0 :=
  saved.1.property.2.2

/-- Return the actual point cached by the same finite failure construction. -/
def value (saved : PolynomialCounterexample data coefficient a b) : Canonical := saved.2.val.1

/-- The supplied failure point retains its original curve and parameter index. -/
theorem value_eq (saved : PolynomialCounterexample data coefficient a b) : saved.value = curve.point saved.parameter :=
  saved.2.property.1

/-- Return the actual tangent cached by the same finite failure construction. -/
def tangent (saved : PolynomialCounterexample data coefficient a b) : Canonical := saved.2.val.2

/-- The supplied failure tangent retains its original differential and parameter index. -/
theorem tangent_eq (saved : PolynomialCounterexample data coefficient a b) :
    saved.tangent = data.tangent saved.parameter := saved.2.property.2.1

/-- The same two saved readings violate the actual supplied polynomial equation at their common retained parameter. -/
theorem failure (saved : PolynomialCounterexample data coefficient a b) :
    saved.tangent ≠ coefficient.eval (Gaussian.Cast.Path.ofCoordinate saved.parameter) * saved.value :=
  saved.2.property.2.2

/-- Compute a denominator-safe polynomial-equation failure through the original finite nonzero evaluation scan. -/
@[expose] def ofNonzero {curve : RationalCurve} (data : Differential curve)
    (coefficient : DensePolynomial Canonical) {a b : Rational} (less : a < b)
    (coefficientNonzero : coefficient.isZero = false) (numeratorNonzero : curve.numerator.isZero = false)
    (denominatorNonzero : curve.denominator.isZero = false) : PolynomialCounterexample data coefficient a b :=
  let residual := data.polynomialMultipleResidual coefficient
  let testPolynomial := curve.denominator * residual
  have residualNonzero := data.polynomialMultipleResidual_nonzero coefficient coefficientNonzero
    numeratorNonzero denominatorNonzero
  have testNonzero := DensePolynomial.isZero_mul_eq_false denominatorNonzero residualNonzero
  let parameter := Gaussian.NonzeroEvaluation.Interval.parameter testPolynomial testNonzero less
  have selected := Gaussian.NonzeroEvaluation.Interval.parameter_spec testPolynomial testNonzero less
  have productNonzero : curve.denominatorAt parameter *
      residual.eval (Gaussian.Cast.Path.ofCoordinate parameter) ≠ 0 := by
    change curve.denominator.eval (Gaussian.Cast.Path.ofCoordinate parameter) * residual.eval _ ≠ 0
    rewrite [← DensePolynomial.eval_mul]
    exact selected.1
  have defined : curve.denominatorAt parameter ≠ 0 := by
    intro zero
    apply productNonzero
    rewrite [zero, Gaussian.Basic.zero_mul]
    rfl
  have residualValueNonzero : residual.eval (Gaussian.Cast.Path.ofCoordinate parameter) ≠ 0 := by
    intro zero
    apply productNonzero
    rewrite [zero, Gaussian.Basic.mul_zero]
    rfl
  let value := curve.point parameter
  let tangent := data.tangent parameter
  ⟨⟨parameter, selected.2.1, selected.2.2, defined⟩, ⟨⟨value, tangent⟩, rfl, rfl,
    data.tangent_ne_polynomialMultiple coefficient parameter defined residualValueNonzero⟩⟩

/-- A nonzero original value constructs a genuine polynomial-equation failure in every proper supplied interval. -/
@[expose] def ofNonzeroValue {curve : RationalCurve} (data : Differential curve)
    (coefficient : DensePolynomial Canonical) {a b : Rational} (less : a < b)
    (coefficientNonzero : coefficient.isZero = false) (initial : Rational)
    (initialDomain : curve.denominatorAt initial ≠ 0) (initialNonzero : curve.point initial ≠ 0) :
    PolynomialCounterexample data coefficient a b :=
  have numeratorValueNonzero : curve.numeratorAt initial ≠ 0 := by
    intro zero
    apply initialNonzero
    change curve.numeratorAt initial * (curve.denominatorAt initial)⁻¹ = 0
    rewrite [zero, Gaussian.Basic.zero_mul]
    rfl
  ofNonzero data coefficient less coefficientNonzero
    (DensePolynomial.isZero_false_of_eval_ne numeratorValueNonzero)
    (DensePolynomial.isZero_false_of_eval_ne initialDomain)

end PolynomialCounterexample

end Purelib.RationalFunctions.Curve.RationalCurve.Differential
