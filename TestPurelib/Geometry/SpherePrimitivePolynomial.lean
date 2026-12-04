module

import Purelib.Geometry.Plane.PolynomialForm
import Purelib.Geometry.Space.Sphere.Stereographic.Primitive.Polynomial
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap
import Purelib.Polynomial.Multivariate.Rational.Integral
import Purelib.Geometry.Rational.Box.Polynomial.Green

/-!
# Actual polynomial models and original four-side Green coefficients

The original sphere primitive and its original radius cache supply each
finite polynomial model. The exact remainder and actual disk payment refer
to those original readings. The same retained model bank feeds the original
four-side polynomial Green owner; no curvature integral is assigned here.
-/

namespace TestPurelib.Geometry.SpherePrimitivePolynomial

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Polynomial.Multivariate (Sparse)

/-- A retained actual model bank with one geometric refinement. -/
private def model := Primitive.Polynomial.coefficients 1

/-- The actual original rational source box retains its own coordinate order evidence. -/
private def box : Box := ⟨0, 1, 0, 1, by decide, by decide⟩

/-- The existing original four-side boundary owner adopts that exact supplied model coefficient bank. -/
private def boundary := Primitive.Polynomial.boundary box model

/-- Its actual original four ordered side integrals equal the original exact sparse curl moment. -/
example : boundary.integral =
    (⟨Sparse.rectangleIntegral box (PolynomialForm.exterior model), 0⟩ : Canonical) := boundary.green

/-- The same actual model bank is retained in the original bottom-side restriction cache. -/
example : boundary.bottom = Sparse.horizontal box.yLower (model 0) := boundary.bottom_eq

/-- The same actual model bank is retained in the original right-side restriction cache. -/
example : boundary.right = Sparse.vertical box.xUpper (model 1) := boundary.right_eq

/-- The original geometric parameter uses the actual original radius expression at every original point. -/
example (point : Point Rational) : Primitive.Polynomial.parameter.eval (Point.environment point) =
    (1 - radiusSquared.eval (Point.environment point)) / 2 := Primitive.Polynomial.parameter_eval point

/-- Original disk membership supplies the actual finite geometric parameter bounds. -/
example (point : Point Rational) (disk : InDisk point) :
    0 ≤ Primitive.Polynomial.parameter.eval (Point.environment point) ∧
      Primitive.Polynomial.parameter.eval (Point.environment point) ≤ 1 / 2 :=
  Primitive.Polynomial.parameter_bounds point disk

/-- Every original curved cap point supplies that same actual model domain through its original region certificate. -/
example (point : Point Rational) (inside : Sector.Cap.Contains 0 point) :
    0 ≤ Primitive.Polynomial.parameter.eval (Point.environment point) ∧
      Primitive.Polynomial.parameter.eval (Point.environment point) ≤ 1 / 2 :=
  Primitive.Polynomial.parameter_bounds point inside.1.1

/-- The actual finite model and original primitive have their exact original tangent-observation remainder. -/
example (depth : Nat) (point tangent : Point Rational) :
    Primitive.value point tangent - PolynomialForm.value (Primitive.Polynomial.coefficients depth) point tangent =
      (Primitive.Polynomial.parameter.eval (Point.environment point)) ^ (depth + 1) * Primitive.value point tangent :=
  Primitive.Polynomial.value_remainder depth point tangent

/-- The actual original disk supplies the finite squared-error payment for that same original tangent observation. -/
example (depth : Nat) (point tangent : Point Rational) (disk : InDisk point) :
    (Primitive.value point tangent -
      PolynomialForm.value (Primitive.Polynomial.coefficients depth) point tangent) ^ 2 ≤
      ((1 / 2 : Rational) ^ (depth + 1)) ^ 2 * (Primitive.value point tangent) ^ 2 :=
  Primitive.Polynomial.value_error_le depth point tangent disk

/-- The actual original parameter at the chart center is one half. -/
example : Primitive.Polynomial.parameter.eval (Point.environment (⟨0, 0⟩ : Point Rational)) = 1 / 2 := by
  rewrite [Primitive.Polynomial.parameter_eval, radiusSquared_eval]
  decide

/-- The actual original parameter at a retained unit-axis point is zero. -/
example : Primitive.Polynomial.parameter.eval (Point.environment (⟨1, 0⟩ : Point Rational)) = 0 := by
  rewrite [Primitive.Polynomial.parameter_eval, radiusSquared_eval]
  decide

/-- The first actual polynomial curl is computed from its original derivative tables and reads two at the center. -/
example : (PolynomialForm.exterior (Primitive.Polynomial.coefficients 0)).eval
    (Point.environment (⟨0, 0⟩ : Point Rational)) = 2 := by decide

/-- One genuine geometric refinement has its actual differentiated curl reading three at the same center. -/
example : (PolynomialForm.exterior model).eval (Point.environment (⟨0, 0⟩ : Point Rational)) = 3 := by decide

end TestPurelib.Geometry.SpherePrimitivePolynomial
