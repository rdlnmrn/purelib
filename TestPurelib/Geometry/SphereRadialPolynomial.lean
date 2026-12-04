module

import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Radial.Polynomial

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Original radial polynomial moments

The same constructed quadrant boundaries, derivative caches and arc
preparations supply the full-square and finite-moment estimates. The
collapsed center and outer endpoints remain part of the tested domain.
-/

namespace TestPurelib.Geometry.SphereRadialPolynomial

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Ascending.Rational
open Purelib.Approximation.Rational

/-- The actual original quadrant boundary coefficient bank. -/
private def boundaries : Sector.Boundaries := Sector.Boundaries.ofQuadrants

/-- Original quotient-rule arc derivative caches for the same boundaries. -/
private def differentials : Sector.Boundaries.Differentials boundaries :=
  Sector.Boundaries.Differentials.ofCurves boundaries

/-- Original arc preparations retaining the supplied derivative caches. -/
private def preparations : Sector.Boundaries.Preparations boundaries :=
  Sector.Boundaries.Preparations.ofDifferentials differentials

open Sector.Radial

/-- Every original prepared quadrant satisfies the full-square estimate at every stage. -/
example (index : Quadrant) (stage : Nat) (scale time : Rational)
    (scaleLower : 0 ≤ scale) (scaleUpper : scale ≤ 1) (timeLower : 0 ≤ time) (timeUpper : time ≤ 1) :
    (density.eval (Point.environment (parameterize (preparations.get index) scale time)) *
        (jacobian (preparations.get index) scale time).determinant -
      (Polynomial.density (2 * stage)).eval (Point.environment (⟨scale, time⟩ : Point Rational))) ^ 2 ≤
      quarterRadius 544 stage :=
  Polynomial.density_error (preparations.get index) stage scale time scaleLower scaleUpper timeLower timeUpper

/-- At the collapsed center the exact original residual vanishes, including both time endpoints. -/
example (index : Quadrant) (stage : Nat) (time : Rational) :
    density.eval (Point.environment (parameterize (preparations.get index) 0 time)) *
        (jacobian (preparations.get index) 0 time).determinant -
      (Polynomial.density stage).eval (Point.environment (⟨0, time⟩ : Point Rational)) = 0 :=
  Polynomial.center_residual (preparations.get index) stage time

/-- The actual outer corner belongs to the proved unit-square estimate. -/
example (index : Quadrant) (stage : Nat) :
    (density.eval (Point.environment (parameterize (preparations.get index) 1 1)) *
        (jacobian (preparations.get index) 1 1).determinant -
      (Polynomial.density (2 * stage)).eval (Point.environment (⟨1, 1⟩ : Point Rational))) ^ 2 ≤
      quarterRadius 544 stage :=
  Polynomial.density_error (preparations.get index) stage 1 1 (by decide) (by decide) (by decide) (by decide)

/-- The initial outer corner belongs to the same all-stage estimate. -/
example (index : Quadrant) (stage : Nat) :
    (density.eval (Point.environment (parameterize (preparations.get index) 1 0)) *
        (jacobian (preparations.get index) 1 0).determinant -
      (Polynomial.density (2 * stage)).eval (Point.environment (⟨1, 0⟩ : Point Rational))) ^ 2 ≤
      quarterRadius 544 stage :=
  Polynomial.density_error (preparations.get index) stage 1 0 (by decide) (by decide) (by decide) (by decide)

/-- Each actual prepared arc supplies the original moment comparison at every stage. -/
example (index : Quadrant) (stage : Nat) :
    (Sparse.rectangleIntegral Box.unit (Polynomial.density (2 * stage)) -
      (Integral.definiteIntegral (Polynomial.outer (2 * stage))
        (Cast.Path.ofCoordinate 0) (Cast.Path.ofCoordinate 1)).re) ^ 2 ≤
      quarterRadius 4356 stage :=
  Polynomial.moment_outer (preparations.get index) stage

/-- A positive request selects a finite stage for the same original moment comparison. -/
example (index : Quadrant) (tolerance : Rational) (positive : 0 < tolerance) :
    (Sparse.rectangleIntegral Box.unit (Polynomial.density (2 * Polynomial.momentStageFor tolerance)) -
      (Integral.definiteIntegral (Polynomial.outer (2 * Polynomial.momentStageFor tolerance))
        (Cast.Path.ofCoordinate 0) (Cast.Path.ofCoordinate 1)).re) ^ 2 < tolerance :=
  Polynomial.moment_outer_requested (preparations.get index) tolerance positive

end TestPurelib.Geometry.SphereRadialPolynomial
