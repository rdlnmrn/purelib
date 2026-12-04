module

import Purelib.Geometry.Space.Sphere.Stereographic.Cells.Primitive
import Purelib.RationalFunctions.Curve.Differential
import Purelib.RationalFunctions.Curve.Turning
import Purelib.RationalFunctions.Curve.Canonical.Circle.Turning
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.Geometry.Plane.Point.Determinant
import Purelib.Data.Rat.Fraction.Cast

/-!
# Original radial-sector derivative and primitive construction chains

The actual retained quarter-arc preparation supplies the point and original
tangent cache to both genuine partials, the varying density and the existing
primitive certificate. Both original incidence occurrences are retained in
the radial seam cancellation, including their center endpoints.
-/

namespace TestPurelib.Geometry.SphereRadial

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Topology.Surface.Triangulation
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Geometry.Rational.Plane

/-- The original twelve stored coefficient pairs are supplied to all clients below. -/
private def boundaries : Sector.Boundaries := Sector.Boundaries.ofQuadrants

/-- The original four actual derivative caches are constructed once and adopted into the same preparations. -/
private def differentials : Sector.Boundaries.Differentials boundaries :=
  Sector.Boundaries.Differentials.ofCurves boundaries

/-- These original preparations retain those exact supplied derivatives and their cleared path caches. -/
private def preparations : Sector.Boundaries.Preparations boundaries :=
  Sector.Boundaries.Preparations.ofDifferentials differentials

/-- The retained radial curve differential is computed once at the supplied original angular parameter. -/
private def radial (index : Quadrant) (time : Rational) :=
  Differential.ofCurve (Sector.Radial.radialCurve (preparations.get index) time)

/-- The retained scaled-arc differential is computed once at the supplied original scale. -/
private def angular (index : Quadrant) (scale : Rational) :=
  Differential.ofCurve (Sector.Radial.angularCurve (preparations.get index) scale)

/-- Both genuine curve-family derivatives read the same original ordered radial-sector Jacobian. -/
example (index : Quadrant) (scale time : Rational) :
    Sector.Radial.jacobian (preparations.get index) scale time =
      ⟨((radial index time).tangent scale).re, ((angular index scale).tangent time).re,
        ((radial index time).tangent scale).im, ((angular index scale).tangent time).im⟩ :=
  Sector.Radial.jacobian_readback _ _ _ (radial index time) (angular index scale)

/-- The actual radial map stays in the same original curved sector on its supplied parameter square. -/
example (index : Quadrant) (scale time : Rational) (scaleLower : 0 ≤ scale) (scaleUpper : scale ≤ 1)
    (timeLower : 0 ≤ time) (timeUpper : time ≤ 1) :
    Sector.Contains index (Sector.Radial.parameterize (preparations.get index) scale time) :=
  Sector.Radial.parameterize_contains _ _ _ scaleLower scaleUpper timeLower timeUpper

/-- The genuine orientation is positive away from the center. -/
example (index : Quadrant) (scale time : Rational) (positive : 0 < scale) :
    0 < (Sector.Radial.jacobian (preparations.get index) scale time).determinant :=
  Sector.Radial.jacobian_positive _ _ _ positive

/-- The original Jacobian degenerates at the contracted center. -/
example (index : Quadrant) (time : Rational) :
    (Sector.Radial.jacobian (preparations.get index) 0 time).determinant = 0 :=
  Sector.Radial.jacobian_zero _ _

/-- The actual retained sphere density at the center reads four. -/
example (index : Quadrant) (time : Rational) :
    density.eval (Point.environment (Sector.Radial.parameterize (preparations.get index) 0 time)) = 4 := by
  rewrite [Sector.Radial.density_readback]
  decide

/-- The same actual varying density reads sixty-four twenty-fifths at half scale. -/
example (index : Quadrant) (time : Rational) :
    density.eval (Point.environment (Sector.Radial.parameterize (preparations.get index) (1 / 2) time)) =
      Cast.fromInt 64 / Cast.fromInt 25 := by
  rewrite [Sector.Radial.density_readback]
  decide

/-- The same actual varying density reads one at the original outer arc. -/
example (index : Quadrant) (time : Rational) :
    density.eval (Point.environment (Sector.Radial.parameterize (preparations.get index) 1 time)) = 1 := by
  rewrite [Sector.Radial.density_readback]
  decide

/-- The original homotopy certificate certifies the actual density/Jacobian pullback. -/
example (index : Quadrant) (scale time : Rational) :
    density.eval (Point.environment (Sector.Radial.parameterize (preparations.get index) scale time)) *
        (Sector.Radial.jacobian (preparations.get index) scale time).determinant =
      ((Sector.Radial.candidate (preparations.get index) time).derivative.eval
        (Gaussian.Cast.Path.ofCoordinate scale)).re *
        Determinant.positionDeterminant (Sector.Radial.arcPoint (preparations.get index) time)
          (Sector.Radial.arcTangent (preparations.get index) time) :=
  (Sector.Radial.Reduction.ofHomotopy _ time).density_pullback scale
    ((Sector.Radial.candidate _ time).derivative_defined _
      (Primitive.Homotopy.candidate_defined _ scale))

/-- Exact scale endpoint transgression reads the same original prepared arc turning differential. -/
example (index : Quadrant) (time : Rational) :
    ((Sector.Radial.candidate (preparations.get index) time).increment 0 1).re *
        Determinant.positionDeterminant (Sector.Radial.arcPoint (preparations.get index) time)
          (Sector.Radial.arcTangent (preparations.get index) time) =
      Turn.Differential.eta ((preparations.get index).position 1 time) ((preparations.get index).tangent 1 time) :=
  Sector.Radial.outer_transgression _ time

/-- The resulting outer primitive is the actual original circle expression evaluated at its same parameter. -/
example (index : Quadrant) (time : Rational) :
    Primitive.value (Sector.Radial.arcPoint (preparations.get index) time)
        (Sector.Radial.arcTangent (preparations.get index) time) =
      (Circle.kernel.eval (Gaussian.Cast.Path.ofCoordinate time)).re :=
  Sector.Radial.outer_kernel _ time

/-- Every original radial corner term vanishes with its own actual derivative cache, including center endpoints. -/
example (corner : Corner Octahedron.owner) (radial : corner.position.val ≠ 1) (time : Rational) :
    Cells.Primitive.value boundaries corner (Differential.ofCurve (Cells.boundaryCurve boundaries corner)) time = 0 :=
  Cells.Primitive.radial_value boundaries corner radial _ time

/-- The original radial internal pair retains both derivative caches and its full actual ambient seam. -/
example (cell : Fin Octahedron.owner.internalEdges.length)
    (radial : (Cells.seamCorner cell false).position.val ≠ 1) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    Cells.boundaryPosition boundaries (Cells.seamCorner cell false) time =
        Cells.boundaryPosition boundaries (Cells.seamCorner cell true) (Cells.seamParameter cell time) ∧
      Cells.Primitive.value boundaries (Cells.seamCorner cell false)
          (Differential.ofCurve (Cells.boundaryCurve boundaries (Cells.seamCorner cell false))) time +
        (-1) * Cells.Primitive.value boundaries (Cells.seamCorner cell true)
          (Differential.ofCurve (Cells.boundaryCurve boundaries (Cells.seamCorner cell true)))
          (Cells.seamParameter cell time) = 0 :=
  Cells.Primitive.seam_cancellation boundaries cell radial _ _ time lower upper

end TestPurelib.Geometry.SphereRadial
