module

public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives.Laurent.OddPower
import Purelib.Algebra.Field.Inverse
import Purelib.Data.Gaussian.Power
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-! # The signed cap pullback at arbitrary retained affine pole order -/

public section

namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives.OddPower

open Purelib.Algebra.Field
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal
open Purelib.Curves.Hyperelliptic.Differentials.OddPower.Basic (OddPowerDifferential)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense.Basic.DensePolynomial
open Purelib.Polynomial.Dense.Gaussian

variable {genus : Nat} {curve : HyperellipticCurve genus}

/-- The original affine ordinate reconstructed from the same signed regular root on the cap overlap. -/
@[expose] def affineOrdinate (curve : HyperellipticCurve genus) (parameter root : Canonical) : Canonical :=
  (point curve parameter)⁻¹ ^ (genus + 1) * rootCoordinate curve parameter root

/-- The original affine odd-power coefficient pulled back by the actual inversion and cap-coordinate Jacobians. -/
@[expose] def pullback (input : OddPowerDifferential curve.polynomial) (parameter root : Canonical) : Canonical :=
  tangent curve parameter * (-((point curve parameter)⁻¹ ^ 2) *
    (input.scale * input.numerator.eval (point curve parameter)⁻¹ /
      affineOrdinate curve parameter root ^ input.denominatorExponent))

/-- The same exponents clear the original cap Jacobian, the original ordinate, and the padded numerator. -/
private theorem cancel_exponents (input : OddPowerDifferential curve.polynomial) (order : Nat) :
    HyperellipticReciprocal.originOrder curve + degree curve * ((genus + 1) * input.denominatorExponent) +
      parameterPole input order =
    degree curve * clearingDegree input order + degree curve * 2 +
      HyperellipticReciprocal.originOrder curve * input.denominatorExponent := by
  let height := (genus + 1) * input.denominatorExponent
  have positive : 0 < height := Nat.mul_pos (Nat.succ_pos _) (by
    rewrite [OddPowerDifferential.denominatorExponent]
    omega0)
  cases shape : curve.degreeShape with
  | odd _ =>
      rewrite [parameterPole, jetOrder, clearingDegree, degree, HyperellipticReciprocal.originOrder, shape]
      change 1 + 2 * height + 2 * (order + 1 * input.denominatorPairs + 1) =
        2 * (height - 1 + order) + 2 * 2 + 1 * input.denominatorExponent
      rewrite [OddPowerDifferential.denominatorExponent]
      omega0
  | even _ =>
      rewrite [parameterPole, jetOrder, clearingDegree, degree, HyperellipticReciprocal.originOrder, shape]
      change 0 + 1 * height + 1 * (order + 0 * input.denominatorPairs + 1) =
        1 * (height - 1 + order) + 1 * 2 + 0 * input.denominatorExponent
      omega0

/-- Clearing the actual pulled coefficient leaves the padded scaled numerator over the same signed regular root.

The original affine ordinate uses the exact overlap scaling. Both cap
parities share this equality. The padded degree may be chosen at any
retained order that contains the scaled numerator.
-/
theorem pullback_mul_parameterPole (input : OddPowerDifferential curve.polynomial) (order : Nat)
    (bound : (input.numerator.scale input.scale).natDegree ≤ clearingDegree input order)
    (parameter root : Canonical) (nonzero : parameter ≠ 0) (rootNonzero : root ≠ 0) :
    pullback input parameter root * parameter ^ parameterPole input order =
      (degree curve : Canonical) *
        (-(Reciprocal.padded (input.numerator.scale input.scale) (clearingDegree input order)).eval
          (point curve parameter)) * (root⁻¹ ^ input.denominatorExponent) := by
  let w := point curve parameter
  let r := HyperellipticReciprocal.originOrder curve
  let e := input.denominatorExponent
  let height := (genus + 1) * e
  let capPower := parameter ^ parameterPole input order
  let coordinatePower := w ^ clearingDegree input order
  let yPower := parameter ^ (r * e)
  let numerator := input.scale * input.numerator.eval w⁻¹
  have wNonzero : w ≠ 0 := ExplicitField.pow_ne_zero_of_ne_zero nonzero _
  have heightNonzero : w ^ height ≠ 0 := ExplicitField.pow_ne_zero_of_ne_zero wNonzero _
  have yNonzero : yPower ≠ 0 := ExplicitField.pow_ne_zero_of_ne_zero nonzero _
  have rootPowerNonzero : root ^ e ≠ 0 := ExplicitField.pow_ne_zero_of_ne_zero rootNonzero _
  have ordinate : affineOrdinate curve parameter root ^ e = (w ^ height)⁻¹ * (yPower * root ^ e) := by
    change (w⁻¹ ^ (genus + 1) * (parameter ^ r * root)) ^ e = _
    rewrite [Purelib.Data.Gaussian.Power.mul_pow, Purelib.Data.Gaussian.Power.mul_pow, ← pow_mul, ← pow_mul,
      ← ExplicitField.inverse_pow_nonzero wNonzero height]
    rfl
  have inverseOrdinate : (affineOrdinate curve parameter root ^ e)⁻¹ =
      w ^ height * (yPower⁻¹ * (root ^ e)⁻¹) := by
    rewrite [ordinate, Inverse.inverse_product (ExplicitField.inv_ne_zero heightNonzero)
        (ExplicitField.mul_ne_zero yNonzero rootPowerNonzero), ExplicitField.inverse_inverse_nonzero heightNonzero,
      Inverse.inverse_product yNonzero rootPowerNonzero]
    rfl
  have cancellation : parameter ^ r * w ^ height * capPower = coordinatePower * w ^ 2 * yPower := by
    change parameter ^ r * (parameter ^ degree curve) ^ height * parameter ^ parameterPole input order =
      (parameter ^ degree curve) ^ clearingDegree input order * (parameter ^ degree curve) ^ 2 * parameter ^ (r * e)
    rewrite [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
    exact congrArg (fun index : Nat => parameter ^ index) (cancel_exponents input order)
  have readback := Reciprocal.padded_identity (input.numerator.scale input.scale)
    (clearingDegree input order) bound w wNonzero
  rewrite [eval_scale] at readback
  change (degree curve : Canonical) * parameter ^ r * (-(w⁻¹ ^ 2) *
      (numerator / affineOrdinate curve parameter root ^ e)) * capPower =
    (degree curve : Canonical) *
      (-(Reciprocal.padded (input.numerator.scale input.scale) (clearingDegree input order)).eval w) * root⁻¹ ^ e
  rewrite [ExplicitField.div_eq_mul_inv, inverseOrdinate, ← ExplicitField.inverse_pow_nonzero wNonzero 2,
    ← ExplicitField.inverse_pow_nonzero rootNonzero e, readback]
  calc
    _ = -((degree curve : Canonical) * numerator * (root ^ e)⁻¹) *
        (parameter ^ r * w ^ height * capPower) * (w ^ 2)⁻¹ * yPower⁻¹ := by ring1
    _ = -((degree curve : Canonical) * numerator * (root ^ e)⁻¹) *
        (coordinatePower * (w ^ 2 * (w ^ 2)⁻¹) * (yPower * yPower⁻¹)) := by
          rewrite [cancellation]
          ring1
    _ = _ := by
          rewrite [ExplicitField.mul_inv_cancel _ (ExplicitField.pow_ne_zero_of_ne_zero wNonzero 2),
            ExplicitField.mul_inv_cancel _ yNonzero]
          change _ = _ * -(coordinatePower * numerator) * _
          ring1

end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives.OddPower

end
