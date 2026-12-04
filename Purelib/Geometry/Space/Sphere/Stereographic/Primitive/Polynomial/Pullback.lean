module

public import Purelib.Geometry.Space.Sphere.Stereographic.Primitive.Polynomial
public import Purelib.Geometry.Plane.PolynomialForm.Pullback
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Sphere density-model errors through retained polynomial maps

The original general polynomial-form pullback reads the same original sphere
model and signed Jacobian. Its differentiated error keeps the same disk and
map domain witnesses.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Primitive.Polynomial.Pullback

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)

variable {map : RationalMap}

/-- The actual pulled polynomial model pays the original density error with its same signed Jacobian reading. -/
theorem density_error_rate (unit : map.UnitDenominators) (expressions : RationalMap.Expressions map)
    (stage : Nat) (point : Point Rational) (disk : InDisk (map.eval point)) :
    (density.eval (Point.environment (map.eval point)) * expressions.determinant.eval (Point.environment point) -
      (PolynomialForm.exterior (PolynomialForm.Pullback.coefficients expressions
        (Polynomial.coefficients (2 * stage)))).eval
        (Point.environment point)) ^ 2 ≤
      (8 * ((1 / 2 : Rational) ^ stage)) ^ 2 *
        (expressions.determinant.eval (Point.environment point)) ^ 2 := by
  have paid := Polynomial.density_pullback_error_rate stage (map.eval point) disk
    (expressions.determinant.eval (Point.environment point))
  rewrite [PolynomialForm.Pullback.exterior_eval unit expressions]
  calc
    _ = ((density.eval (Point.environment (map.eval point)) -
        (PolynomialForm.exterior (Polynomial.coefficients (2 * stage))).eval (Point.environment (map.eval point))) *
          expressions.determinant.eval (Point.environment point)) ^ 2 := by ring1
    _ ≤ _ := paid

end Purelib.Geometry.Space.Sphere.Stereographic.Primitive.Polynomial.Pullback
