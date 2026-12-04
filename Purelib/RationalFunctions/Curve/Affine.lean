module

public import Purelib.RationalFunctions.Curve.Differential
import Purelib.Polynomial.Dense.Derivative
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Data.Gaussian.Field
import Purelib.Algebra.Field.ExplicitField
import Purelib.Tactic.Ring

/-!
# Affine images of original rational curves

The original denominator is retained, while the numerator stores the actual
scaled original numerator plus a constant times that original denominator.
The genuine formal derivative law compares supplied original differential
caches. Position readback separately retains the original denominator domain.
-/

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Algebra.Field (ExplicitField)

/-- Form the original rational curve's affine image while retaining its exact denominator polynomial. -/
@[expose] def affine (curve : RationalCurve) (factor shift : Canonical) : RationalCurve :=
  ⟨DensePolynomial.scale factor curve.numerator + DensePolynomial.scale shift curve.denominator, curve.denominator⟩

/-- The actual affine image retains the literal same original denominator. -/
theorem affine_denominator (curve : RationalCurve) (factor shift : Canonical) :
    (curve.affine factor shift).denominator = curve.denominator := rfl

/-- The actual retained affine numerator reads its same two original polynomial contributions. -/
theorem affine_numerator (curve : RationalCurve) (factor shift : Canonical) (time : Rational) :
    (curve.affine factor shift).numeratorAt time =
      factor * curve.numeratorAt time + shift * curve.denominatorAt time := by
  dsimp only [affine, numeratorAt]
  rewrite [DensePolynomial.eval_add, DensePolynomial.eval_scale, DensePolynomial.eval_scale]
  rfl

/-- The affine image reads the actual scaled and translated original point on its original denominator domain. -/
theorem affine_point (curve : RationalCurve) (factor shift : Canonical) (time : Rational)
    (defined : curve.denominatorAt time ≠ 0) :
    (curve.affine factor shift).point time = factor * curve.point time + shift := by
  dsimp only [point, denominatorAt]
  rewrite [affine_numerator, affine_denominator]
  dsimp only [denominatorAt]
  have cancelled := ExplicitField.mul_inv_cancel (curve.denominatorAt time) defined
  change curve.denominator.eval (Gaussian.Cast.Path.ofCoordinate time) *
    (curve.denominator.eval (Gaussian.Cast.Path.ofCoordinate time))⁻¹ = 1 at cancelled
  calc
    _ = factor * (curve.numeratorAt time * (curve.denominator.eval (Gaussian.Cast.Path.ofCoordinate time))⁻¹) +
        shift * (curve.denominator.eval (Gaussian.Cast.Path.ofCoordinate time) *
          (curve.denominator.eval (Gaussian.Cast.Path.ofCoordinate time))⁻¹) := by ring1
    _ = _ := by rewrite [cancelled, Gaussian.Basic.mul_one]; rfl

/-- The original affine image retains the exact same checked denominator domain. -/
theorem affine_defined (curve : RationalCurve) (factor shift : Canonical) (time : Rational)
    (defined : curve.denominatorAt time ≠ 0) : (curve.affine factor shift).denominatorAt time ≠ 0 := defined

namespace Differential

/-- Genuine supplied affine-image and source derivative caches obey the actual constant-factor tangent rule. -/
theorem tangent_affine {curve : RationalCurve} (source : Differential curve) (factor shift : Canonical)
    (target : Differential (curve.affine factor shift)) (time : Rational) :
    target.tangent time = factor * source.tangent time := by
  rewrite [target.tangent_readback, source.tangent_readback]
  dsimp only [affine, numeratorAt, denominatorAt, Gaussian.Derivative.derivative]
  rewrite [Derivative.eval_derivative_add, Derivative.eval_derivative_scale, Derivative.eval_derivative_scale,
    DensePolynomial.eval_add, DensePolynomial.eval_scale, DensePolynomial.eval_scale]
  rewrite [ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv]
  ring1

end Differential

end Purelib.RationalFunctions.Curve.RationalCurve
