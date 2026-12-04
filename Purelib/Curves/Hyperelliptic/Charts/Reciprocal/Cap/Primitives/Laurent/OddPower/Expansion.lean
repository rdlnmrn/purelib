module

public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives.Laurent.OddPower.Pullback
import Purelib.Algebra.Field.ExplicitField
public import Purelib.Algebra.Power.Gaussian.Secant
import Purelib.Data.Gaussian.Power
import Purelib.Tactic.Ring

/-! # Guarded finite Laurent expansion at the signed cap root -/

public section

namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives.OddPower

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Algebra.Power.Gaussian
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal
open Purelib.Curves.Hyperelliptic.Differentials.OddPower.Basic (OddPowerDifferential)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial
open Purelib.Polynomial.Ascending.Gaussian
open Purelib.Polynomial.Ascending.Gaussian.Coefficient (coefficient)
open Purelib.Polynomial.Dense.Basic.DensePolynomial
open Purelib.Polynomial.Dense.Gaussian

variable {genus : Nat} {curve : HyperellipticCurve genus}

/-- The scalar version of the original guarded inverse-root remainder formula. -/
private theorem inverse_remainder (root origin value tail orderPower : Canonical)
    (rootNonzero : root ≠ 0) (originNonzero : origin ≠ 0) (sameBranch : origin + root * value ≠ 0)
    (residual : origin ^ 2 - root ^ 2 * value ^ 2 = orderPower * tail) :
    root⁻¹ - value * origin⁻¹ = orderPower * (tail / ((origin + root * value) * root * origin)) := by
  let denominator := (origin + root * value) * root * origin
  have admitted : denominator ≠ 0 :=
    ExplicitField.mul_ne_zero (ExplicitField.mul_ne_zero sameBranch rootNonzero) originNonzero
  apply ExplicitField.eq_of_mul_eq_mul_right admitted
  calc
    (root⁻¹ - value * origin⁻¹) * denominator =
        (root * root⁻¹) * ((origin + root * value) * origin) -
          (origin * origin⁻¹) * ((origin + root * value) * root * value) := by
      change (root⁻¹ - value * origin⁻¹) * ((origin + root * value) * root * origin) = _
      ring1
    _ = origin ^ 2 - root ^ 2 * value ^ 2 := by
      rewrite [ExplicitField.mul_inv_cancel _ rootNonzero, ExplicitField.mul_inv_cancel _ originNonzero]
      ring1
    _ = orderPower * tail := residual
    _ = (orderPower * (tail / denominator)) * denominator := by
      rewrite [mul_assoc, ExplicitField.div_mul_cancel _ admitted]
      rfl

/-- The guarded correction after powering the original inverse-root jet.

The same finite residual tail and both original signed roots supply all
factors. Its expression only divides by the three regular-root factors,
including the rationalizing sum, so it requires no division by the cap
coordinate or its clearing power.
-/
@[expose] def regularCorrection (input : OddPowerDifferential curve.polynomial) (order : Nat)
    (jet tail : CoefficientPolynomial) (parameter root origin : Canonical) : Canonical :=
  let w := point curve parameter
  let value := Evaluation.eval jet w
  let error := Evaluation.eval tail w / ((origin + root * value) * root * origin)
  (degree curve : Canonical) *
    (-(Reciprocal.padded (input.numerator.scale input.scale) (clearingDegree input order)).eval w) *
      (error * Secant.powerKernel root⁻¹ (value * origin⁻¹) input.denominatorExponent)

/-- The actual signed cap coefficient splits into its finite Laurent polynomial and its exact regular correction.

The supplied roots belong to the original reversed radicand and its original
value at the origin. The exact finite inverse-root specification supplies
the original residual tail. The rationalizing sum guard identifies the
retained local branch at the point of evaluation.
-/
theorem pullback_expansion (input : OddPowerDifferential curve.polynomial) (order : Nat)
    (bound : (input.numerator.scale input.scale).natDegree ≤ clearingDegree input order)
    (jet : CoefficientPolynomial)
    (specification : InverseSquareRoot.Specification (InfinityCoefficients.radicand curve) (jetOrder input order) jet)
    (retained : InverseSquareRoot.ResidualFactor (InfinityCoefficients.radicand curve) (jetOrder input order) jet :=
      specification.remainder)
    (parameter root origin : Canonical) (nonzero : parameter ≠ 0) (rootNonzero : root ≠ 0)
    (originNonzero : origin ≠ 0)
    (square : root ^ 2 = Evaluation.eval (InfinityCoefficients.radicand curve) (point curve parameter))
    (originSquare : origin ^ 2 = Coefficient.coefficient (InfinityCoefficients.radicand curve) 0)
    (sameBranch : origin + root * Evaluation.eval jet (point curve parameter) ≠ 0) :
    pullback input parameter root =
      (Evaluation.eval (parameterTable input order jet) parameter *
        (parameter ^ parameterPole input order)⁻¹) * origin⁻¹ ^ input.denominatorExponent +
        regularCorrection input order jet retained.val parameter root origin := by
  let w := point curve parameter
  let value := Evaluation.eval jet w
  let power := parameter ^ parameterPole input order
  let padded := (Reciprocal.padded (input.numerator.scale input.scale) (clearingDegree input order)).eval w
  let scalar := (degree curve : Canonical) * -padded
  let e := input.denominatorExponent
  let error := Evaluation.eval retained.val w / ((origin + root * value) * root * origin)
  let kernel := Secant.powerKernel root⁻¹ (value * origin⁻¹) e
  have residual : origin ^ 2 - root ^ 2 * value ^ 2 =
      w ^ (jetOrder input order + 1) * Evaluation.eval retained.val w :=
    (congrArg₂ (fun head radicand => head - radicand * value ^ 2) originSquare square).trans (retained.property w)
  have inverse := inverse_remainder root origin value (Evaluation.eval retained.val w)
    (w ^ (jetOrder input order + 1)) rootNonzero originNonzero sameBranch residual
  have powerEq : w ^ (jetOrder input order + 1) = power := by
    change (parameter ^ degree curve) ^ (jetOrder input order + 1) = parameter ^ parameterPole input order
    rewrite [← pow_mul]
    rfl
  have powered := Secant.power_sub_power_factor root⁻¹ (value * origin⁻¹) e
  rewrite [inverse, powerEq] at powered
  have expanded : root⁻¹ ^ e = value ^ e * origin⁻¹ ^ e + power * (error * kernel) := by
    calc
      _ = (value * origin⁻¹) ^ e + (root⁻¹ ^ e - (value * origin⁻¹) ^ e) := by ring1
      _ = _ := by
        rewrite [powered, Purelib.Data.Gaussian.Power.mul_pow]
        change _ + (power * error) * kernel = _
        ring1
  have original := pullback_mul_parameterPole input order bound parameter root nonzero rootNonzero
  change pullback input parameter root * power = scalar * root⁻¹ ^ e at original
  have powerNonzero : power ≠ 0 := ExplicitField.pow_ne_zero_of_ne_zero nonzero _
  apply ExplicitField.eq_of_mul_eq_mul_right powerNonzero
  rewrite [original, expanded, parameterTable_eval]
  change scalar * _ = (scalar * value ^ e * power⁻¹ * origin⁻¹ ^ e + scalar * (error * kernel)) * power
  calc
    _ = scalar * value ^ e * origin⁻¹ ^ e * (power * power⁻¹) + scalar * (error * kernel) * power := by
      rewrite [ExplicitField.mul_inv_cancel _ powerNonzero]
      ring1
    _ = _ := by ring1

end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives.OddPower

end
