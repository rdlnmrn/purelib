module

import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Radial.CapComparison

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Original radial and cap source comparison

The original quadrant preparations and cap boundary factory supply both
actual finite operands, including the retained right-source cache.
-/

namespace TestPurelib.Geometry.SphereRadialCapComparison

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Approximation.Rational

/-- The original quadrant boundary bank. -/
private def boundaries : Sector.Boundaries := Sector.Boundaries.ofQuadrants

/-- The original arc preparations retain their derivative caches. -/
private def preparations : Sector.Boundaries.Preparations boundaries :=
  Sector.Boundaries.Preparations.ofDifferentials (Sector.Boundaries.Differentials.ofCurves boundaries)

/-- The original cap boundary factory supplies the cache at each stage. -/
private def capBoundary (stage : Nat) : Sector.Cap.Boundary.Model stage := Sector.Cap.Integral.boundary stage

open Sector.Radial

/-- Each supplied quadrant and original cap boundary have the displayed finite bound. -/
example (index : Quadrant) (stage : Nat) :
    (Sparse.rectangleIntegral Box.unit (Polynomial.density (2 * stage)) -
      (capBoundary stage).rightSource.integralSample.re) ^ 2 ≤ quarterRadius 8728 stage :=
  CapComparison.moment_right boundaries (preparations.get index) stage (capBoundary stage)

/-- The same finite allowance decreases strictly at the next stage. -/
example (stage : Nat) :
    quarterRadius 8728 (stage + 1) < quarterRadius 8728 stage :=
  CapComparison.allowance_strict stage

/-- Every positive request selects a finite stage of the same original factory. -/
example (index : Quadrant) (tolerance : Rational) (positive : 0 < tolerance) :
    (Sparse.rectangleIntegral Box.unit (Polynomial.density (2 * CapComparison.stageFor tolerance)) -
      (capBoundary (CapComparison.stageFor tolerance)).rightSource.integralSample.re) ^ 2 < tolerance :=
  CapComparison.moment_right_requested boundaries (preparations.get index) tolerance positive
    (capBoundary (CapComparison.stageFor tolerance))

end TestPurelib.Geometry.SphereRadialCapComparison
