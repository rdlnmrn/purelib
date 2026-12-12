module

public import Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy.Triangle.Payment
public import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Geometry.Rational.Box.Square.Centered
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Tactic.Ring

/-! # Coefficient separation between a paid triangle and a nearby point -/

namespace Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy.PreparedTriangle

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (denseLipschitzBound normSq_eval_sub_eval_le_denseLipschitzBound)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)

variable {polynomial : CoefficientPolynomial} {box whole : Box} {primitive : DensePrimitive polynomial box}
  {center support anchor reading : Canonical} {radius epsilon lower : Rational}

/-- The two original local spatial budgets fit inside the same coefficient comparison margin. -/
private theorem spatial_sum (quadrance : Rational) :
    2 * (2 * (quadrance / 384) + quadrance / 384) = quadrance / 64 := by
  have depth : 0 < (384 : Rational) := Fraction.Cast.Order.natCast_pos_direct (by decide : 0 < (384 : Nat))
  have first := Fraction.Field.div_mul_cancel_of_ne quadrance 384 depth.ne'
  have second := Fraction.Field.div_mul_cancel_of_ne quadrance 64
    (Fraction.Cast.Order.natCast_pos_direct (by decide : 0 < (64 : Nat))).ne'
  apply Fraction.Field.mul_right_cancel_of_ne depth.ne'
  calc
    _ = 6 * ((quadrance / 384) * 384) := by ring1
    _ = 6 * quadrance := congrArg (fun value => 6 * value) first
    _ = 6 * ((quadrance / 64) * 64) := congrArg (fun value => 6 * value) second.symm
    _ = _ := by ring1

/-- A nearby point inherits the coarse coefficient bound from its actual protected support.

The original paid child covers the first increment. The supplied whole
box and the actual support-to-anchor budget cover the second increment.
-/
public theorem coefficient_gap_of_support (saved : PreparedTriangle primitive center radius epsilon reading)
    (radiusPositive : 0 < radius) (epsilonPositive : 0 < epsilon)
    (boxRead : box = Box.Square.Centered.Affine.centeredSquare center radius radiusPositive.le)
    (supportInWhole : whole.Contains support) (anchorInWhole : whole.Contains anchor)
    (distance : normSq (center - support) ≤ saved.step ^ 2)
    (readingPositive : 0 < normSq reading) (readingLower : lower ≤ normSq reading)
    (ordinary : epsilon * (2 * normSq reading + 3) < lower / 4)
    (charge : denseLipschitzBound polynomial whole * normSq (support - anchor) ≤ normSq reading / 384) :
    normSq (polynomial.eval center - polynomial.eval anchor) ≤ normSq reading / 64 := by
  have tolerancePositive : 0 < epsilon ^ 2 / 2 :=
    Field.div_pos_direct (Arithmetic.pow_pos_direct epsilonPositive 2) (by decide)
  have step := triangleStep_bounds radiusPositive primitive.remainderBound_nonnegative tolerancePositive
  have stepPositive : 0 < saved.step := step.1.trans_eq saved.1.property.symm
  have stepBound : saved.step ≤ radius := saved.1.property.trans_le step.2.1
  have radiusDistance : normSq (support - center) ≤ radius ^ 2 :=
    ((congrArg normSq (show support - center = -(center - support) by ring1)).trans
      (Gaussian.Norm.Basic.normSq_neg _)).trans_le
      (distance.trans (Arithmetic.pow_le_pow_direct stepPositive.le stepBound 2))
  have supportLocal : box.Contains support :=
    (congrArg (fun current : Box => current.Contains support) boxRead).mpr
      (Box.Square.Centered.centeredBox_contains_of_normSq_sub_le radiusPositive.le radiusDistance)
  have centerLocal : box.Contains center :=
    (congrArg (fun current : Box => current.Contains center) boxRead).mpr
      (Box.Square.Centered.centeredSquare_contains_center center radius radiusPositive.le)
  have localGap : normSq (polynomial.eval center - polynomial.eval support) ≤ 2 * (normSq reading / 384) :=
    (saved.coefficient_variation_le radiusPositive epsilonPositive centerLocal supportLocal distance).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (paid_epsilon_sq_le readingPositive readingLower epsilonPositive ordinary) (by decide))
  have targetGap := (normSq_eval_sub_eval_le_denseLipschitzBound polynomial supportInWhole anchorInWhole).trans charge
  exact (Gaussian.Norm.Bounds.normSq_sub_le_via (polynomial.eval center) (polynomial.eval support)
    (polynomial.eval anchor)).trans
    ((Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct localGap targetGap)
      (by decide : (0 : Rational) ≤ 2)).trans_eq (spatial_sum (normSq reading)))

end Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy.PreparedTriangle
