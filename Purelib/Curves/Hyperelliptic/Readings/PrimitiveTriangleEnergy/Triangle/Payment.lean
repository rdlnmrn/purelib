module

public import Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy.Triangle
import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate.Variation
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Coefficient variation paid by the original positive primitive triangle -/

namespace Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)

/-- The original energy payment bounds its squared approximation budget by the saved coefficient quadrance. -/
public theorem paid_epsilon_sq_le {quadrance lower epsilon : Rational} (positive : 0 < quadrance)
    (lowerRead : lower ≤ quadrance) (epsilonPositive : 0 < epsilon)
    (paid : epsilon * (2 * quadrance + 3) < lower / 4) :
    epsilon ^ 2 ≤ quadrance / 384 := by
  let factor := 2 * quadrance + 3
  have factorPositive : 0 < factor := Arithmetic.add_pos_of_nonneg_of_pos_direct
    (Arithmetic.mul_nonneg_direct (by decide) positive.le) (by decide)
  have sqBound := Arithmetic.pow_le_pow_direct
    (Arithmetic.mul_nonneg_direct epsilonPositive.le factorPositive.le)
    (paid.le.trans (Field.divide_mono lowerRead (by decide))) 2
  have squareFactor : 24 * quadrance ≤ factor ^ 2 := Arithmetic.le_of_sub_nonneg_direct (by
    have read : factor ^ 2 - 24 * quadrance = (2 * quadrance - 3) ^ 2 := by dsimp only [factor]; ring1
    exact read.symm ▸ Arithmetic.sq_nonneg_direct _)
  have quarterRead : (quadrance / 4) ^ 2 * 16 = quadrance * quadrance :=
    (show (quadrance / 4) ^ 2 * 16 = ((quadrance / 4) * 4) * ((quadrance / 4) * 4) by ring1).trans
      (congrArg₂ (· * ·) (Fraction.Field.div_mul_cancel_of_ne quadrance 4 (by decide))
        (Fraction.Field.div_mul_cancel_of_ne quadrance 4 (by decide)))
  have product : (epsilon ^ 2 * 384) * quadrance ≤ quadrance * quadrance :=
    calc
      _ = epsilon ^ 2 * (24 * quadrance) * 16 := by ring1
      _ ≤ epsilon ^ 2 * factor ^ 2 * 16 :=
        Arithmetic.mul_le_mul_of_nonneg_right_direct
          (Arithmetic.mul_le_mul_of_nonneg_left_direct squareFactor (Arithmetic.sq_nonneg_direct _))
          (by decide)
      _ = (epsilon * factor) ^ 2 * 16 := by ring1
      _ ≤ _ := (Arithmetic.mul_le_mul_of_nonneg_right_direct sqBound (by decide)).trans_eq quarterRead
  have divisor : 0 < (384 : Rational) := Fraction.Cast.Order.natCast_pos_direct (by decide : 0 < (384 : Nat))
  exact (Field.le_div_iff_pos divisor).mpr (Arithmetic.le_of_mul_le_mul_right_direct product positive)

namespace PreparedTriangle

variable {polynomial : CoefficientPolynomial} {box : Box} {primitive : DensePrimitive polynomial box}
  {center point reading : Canonical} {radius epsilon : Rational}

/-- The saved triangle's actual step already pays coefficient variation up to its edge.

The same restricted primitive supplies the forward and reverse increment
bounds. The triangle's exact step certificate supplies the quadratic
remainder allowance without a new polynomial or approximation.
-/
public theorem coefficient_variation_le (saved : PreparedTriangle primitive center radius epsilon reading)
    (radiusPositive : 0 < radius) (epsilonPositive : 0 < epsilon)
    (centerInside : box.Contains center) (pointInside : box.Contains point)
    (distance : normSq (center - point) ≤ saved.step ^ 2) :
    normSq (polynomial.eval center - polynomial.eval point) ≤ 2 * epsilon ^ 2 := by
  have positive : 0 < epsilon ^ 2 / 2 :=
    Field.div_pos_direct (Arithmetic.pow_pos_direct epsilonPositive 2) (by decide)
  have step := triangleStep_bounds radiusPositive primitive.remainderBound_nonnegative positive
  have remainder : primitive.remainderBound * saved.step ^ 2 ≤ epsilon ^ 2 / 2 :=
    (congrArg (fun step => primitive.remainderBound * step ^ 2) saved.1.property).trans_le step.2.2
  calc
    _ ≤ 4 * primitive.remainderBound * normSq (center - point) :=
      primitive.coefficient_variation_le pointInside centerInside
    _ ≤ 4 * primitive.remainderBound * saved.step ^ 2 :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct distance
        (Arithmetic.mul_nonneg_direct (by decide) primitive.remainderBound_nonnegative)
    _ = 4 * (primitive.remainderBound * saved.step ^ 2) := by ring1
    _ ≤ 4 * (epsilon ^ 2 / 2) := Arithmetic.mul_le_mul_of_nonneg_left_direct remainder (by decide)
    _ = _ := (show 4 * (epsilon ^ 2 / 2) = 2 * ((epsilon ^ 2 / 2) * 2) by ring1).trans
      (congrArg (fun value => 2 * value) (Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)))

end PreparedTriangle
end Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy
