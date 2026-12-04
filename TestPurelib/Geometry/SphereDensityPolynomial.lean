module

import Purelib.Geometry.Plane.PolynomialForm
import Purelib.Geometry.Space.Sphere.Stereographic.Primitive.Polynomial
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Differential

/-!
# Actual differentiated sphere-density models and paid cap pullbacks

The original retained coefficient models are differentiated by the genuine
sparse calculus. Their exact error identity and uniform geometric payment
retain the original sphere density, original cap map and original supplied
arc derivative cache. These comparisons supply no region integral by fiat.
-/

namespace TestPurelib.Geometry.SphereDensityPolynomial

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Geometry.Plane
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Space.Sphere.Stereographic.Sector

/-- The same original stored boundary coefficients index every cap point and prepared arc below. -/
private def boundaries : Boundaries := Boundaries.ofQuadrants

/-- The original four stored derivative caches are adopted once in their actual original preparations. -/
private def differentials := Boundaries.Differentials.ofCurves boundaries

/-- These same original preparations retain the exact supplied derivative entries. -/
private def preparations := Boundaries.Preparations.ofDifferentials differentials

/-- The original radius numerator cache has its actual differentiated coordinate reading. -/
example (point : Point Rational) (direction : Fin 2) :
    (Sparse.derivative direction radiusSquared.numerator).eval (Point.environment point) =
      2 * Point.environment point direction := Primitive.Polynomial.radius_partial point direction

/-- The actual differentiated polynomial exterior has its exact original sphere-density remainder. -/
example (depth : Nat) (point : Point Rational) :
    (1 - Primitive.Polynomial.parameter.eval (Point.environment point)) ^ 2 *
        (density.eval (Point.environment point) -
          (PolynomialForm.exterior (Primitive.Polynomial.coefficients depth)).eval (Point.environment point)) =
      (Primitive.Polynomial.parameter.eval (Point.environment point)) ^ (depth + 1) -
        ((depth + 1 : Nat) : Rational) * (Primitive.Polynomial.parameter.eval (Point.environment point)) ^ depth *
          radiusSquared.eval (Point.environment point) *
            (1 - Primitive.Polynomial.parameter.eval (Point.environment point)) :=
  Primitive.Polynomial.density_remainder depth point

/-- Every actual original disk point pays the visible finite depth factor in its true density-model error. -/
example (depth : Nat) (point : Point Rational) (disk : InDisk point) :
    (density.eval (Point.environment point) -
      (PolynomialForm.exterior (Primitive.Polynomial.coefficients depth)).eval (Point.environment point)) ^ 2 ≤
      (4 * ((depth + 1 : Nat) : Rational) * ((1 / 2 : Rational) ^ depth)) ^ 2 :=
  Primitive.Polynomial.density_error_le depth point disk

/-- The exact doubled model depth gives the actual original disk a uniform geometric request scale. -/
example (stage : Nat) (point : Point Rational) (disk : InDisk point) :
    (density.eval (Point.environment point) -
      (PolynomialForm.exterior (Primitive.Polynomial.coefficients (2 * stage))).eval
        (Point.environment point)) ^ 2 ≤
      (8 * ((1 / 2 : Rational) ^ stage)) ^ 2 := Primitive.Polynomial.density_error_rate stage point disk

/-- The same stored chord-cap map and original derivative Jacobian pay their actual density pullback error. -/
example (stage : Nat) (index : Quadrant) (scale time : Rational)
    (scaleLower : 0 ≤ scale) (scaleUpper : scale ≤ 1) (timeLower : 0 ≤ time) (timeUpper : time ≤ 1) :
    ((density.eval (Point.environment (Cap.parameterize boundaries index scale time)) -
      (PolynomialForm.exterior (Primitive.Polynomial.coefficients (2 * stage))).eval
        (Point.environment (Cap.parameterize boundaries index scale time))) *
          (Cap.Differential.jacobian (preparations.get index) scale time).determinant) ^ 2 ≤
      (8 * ((1 / 2 : Rational) ^ stage)) ^ 2 *
        (Cap.Differential.jacobian (preparations.get index) scale time).determinant ^ 2 :=
  Primitive.Polynomial.density_pullback_error_rate stage _
    (Cap.parameterize_contains boundaries index scale time scaleLower scaleUpper timeLower timeUpper).1.1 _

/-- Every actual model curl has its derived original-center geometric reading, for all finite depths. -/
example (depth : Nat) : (PolynomialForm.exterior (Primitive.Polynomial.coefficients depth)).eval
    (Point.environment (⟨0, 0⟩ : Point Rational)) = 4 - 4 * (1 / 2 : Rational) ^ (depth + 1) :=
  Primitive.Polynomial.exterior_center depth

end TestPurelib.Geometry.SphereDensityPolynomial
