module

import Purelib.Geometry.Plane.PolynomialForm.Pullback
public import Purelib.Geometry.Space.Sphere.Stereographic.Primitive.Polynomial.Pullback
public import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Geometry.Plane.Point.RationalMap.Polynomial
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Actual density-model difference bounds through original maps

Both differentiated polynomial models read the same original sphere density
at the same original image. Their proved residuals therefore control their
actual difference, with the same retained signed Jacobian squared. The
original geometric allowance owns each finite request scale.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Primitive.Polynomial.Pullback

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)

variable {map : RationalMap}

/-- The original doubled-depth density error scale is exactly the original scale-sixty-four quarter allowance. -/
theorem error_quarter (stage : Nat) :
    (8 * ((1 / 2 : Rational) ^ stage)) ^ 2 = quarterRadius 64 stage := by
  have power : ((1 / 2 : Rational) ^ stage) ^ 2 = ((1 / 2 : Rational) ^ 2) ^ stage := by
    rewrite [← pow_mul, Nat.mul_comm stage 2, pow_mul]
    rfl
  rewrite [quarterRadius_eq_mul_pow]
  calc
    _ = 64 * ((1 / 2 : Rational) ^ stage) ^ 2 := by ring1
    _ = _ := by rewrite [power, show (1 / 2 : Rational) ^ 2 = 1 / 4 by decide]; rfl

/-- Two actual scalar residuals around the same retained center bound their original squared difference. -/
private theorem difference_sq_le (center first second : Rational) :
    (second - first) ^ 2 ≤ 2 * ((center - first) ^ 2 + (center - second) ^ 2) := by
  have additional := Arithmetic.add_le_add_direct
    (Fraction.Order.Basic.le_refl ((second - first) ^ 2))
    (Arithmetic.sq_nonneg_direct (2 * center - first - second))
  calc
    _ = (second - first) ^ 2 + 0 := by ring1
    _ ≤ (second - first) ^ 2 + (2 * center - first - second) ^ 2 := additional
    _ = _ := by ring1

/-- Each actual pulled density model pays the same original scale-sixty-four quarter request and Jacobian squared. -/
theorem density_error_quarter (unit : map.UnitDenominators) (expressions : RationalMap.Expressions map)
    (stage : Nat) (point : Point Rational) (disk : InDisk (map.eval point)) :
    (density.eval (Point.environment (map.eval point)) * expressions.determinant.eval (Point.environment point) -
      (PolynomialForm.exterior (PolynomialForm.Pullback.coefficients expressions
        (Polynomial.coefficients (2 * stage)))).eval
        (Point.environment point)) ^ 2 ≤
      quarterRadius 64 stage * (expressions.determinant.eval (Point.environment point)) ^ 2 := by
  have paid := density_error_rate unit expressions stage point disk
  rewrite [error_quarter] at paid
  exact paid

/-- Two actual original differentiated models have a paid difference at the same original point and map image. -/
theorem difference_bound (unit : map.UnitDenominators) (expressions : RationalMap.Expressions map)
    (first second : Nat) (point : Point Rational) (disk : InDisk (map.eval point)) :
    ((PolynomialForm.exterior (PolynomialForm.Pullback.coefficients expressions
      (Polynomial.coefficients (2 * second)))).eval
        (Point.environment point) -
      (PolynomialForm.exterior (PolynomialForm.Pullback.coefficients expressions
        (Polynomial.coefficients (2 * first)))).eval
        (Point.environment point)) ^ 2 ≤
      2 * (quarterRadius 64 first + quarterRadius 64 second) *
        (expressions.determinant.eval (Point.environment point)) ^ 2 := by
  have originalFirst := density_error_quarter unit expressions first point disk
  have originalSecond := density_error_quarter unit expressions second point disk
  have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct originalFirst originalSecond) (by decide : (0 : Rational) ≤ 2)
  calc
    _ ≤ 2 * ((density.eval (Point.environment (map.eval point)) *
          expressions.determinant.eval (Point.environment point) -
        (PolynomialForm.exterior (PolynomialForm.Pullback.coefficients expressions
          (Polynomial.coefficients (2 * first)))).eval
          (Point.environment point)) ^ 2 +
      (density.eval (Point.environment (map.eval point)) * expressions.determinant.eval (Point.environment point) -
        (PolynomialForm.exterior (PolynomialForm.Pullback.coefficients expressions
          (Polynomial.coefficients (2 * second)))).eval
          (Point.environment point)) ^ 2) := difference_sq_le _ _ _
    _ ≤ _ := paid
    _ = _ := by ring1

/-- Later actual model differences obey the same original earlier scale-two-hundred-fifty-six quarter request. -/
theorem difference_later (unit : map.UnitDenominators) (expressions : RationalMap.Expressions map)
    {earlier later : Nat} (ordered : earlier ≤ later) (point : Point Rational) (disk : InDisk (map.eval point)) :
    ((PolynomialForm.exterior (PolynomialForm.Pullback.coefficients expressions
      (Polynomial.coefficients (2 * later)))).eval
        (Point.environment point) -
      (PolynomialForm.exterior (PolynomialForm.Pullback.coefficients expressions
        (Polynomial.coefficients (2 * earlier)))).eval
        (Point.environment point)) ^ 2 ≤
      quarterRadius 256 earlier * (expressions.determinant.eval (Point.environment point)) ^ 2 := by
  have paid := difference_bound unit expressions earlier later point disk
  have scaleNonnegative : (0 : Rational) ≤ 64 :=
    Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 64) (Nat.zero_le 64)
  have stageOrder := quarterRadius_antitone scaleNonnegative ordered
  have both := Arithmetic.add_le_add_direct
    (Fraction.Order.Basic.le_refl (quarterRadius 64 earlier)) stageOrder
  have twice := Arithmetic.mul_le_mul_of_nonneg_left_direct both (by decide : (0 : Rational) ≤ 2)
  have weighted := Arithmetic.mul_le_mul_of_nonneg_right_direct twice
    (Arithmetic.sq_nonneg_direct (expressions.determinant.eval (Point.environment point)))
  calc
    _ ≤ 2 * (quarterRadius 64 earlier + quarterRadius 64 later) *
        (expressions.determinant.eval (Point.environment point)) ^ 2 := paid
    _ ≤ 2 * (quarterRadius 64 earlier + quarterRadius 64 earlier) *
        (expressions.determinant.eval (Point.environment point)) ^ 2 := weighted
    _ = _ := by simp only [-eq_self, -iff_self, quarterRadius_eq_mul_pow]; ring1

end Purelib.Geometry.Space.Sphere.Stereographic.Primitive.Polynomial.Pullback
