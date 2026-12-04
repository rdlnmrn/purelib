module

import Purelib.Geometry.Space.Sphere.Stereographic.Cells
import Purelib.Geometry.Space.Sphere.Stereographic.Coverage
import Purelib.Topology.Surface.Triangulation.Octahedron
import Purelib.Topology.Surface.Triangulation.Corner
import Purelib.Geometry.Space.Face.Chart

/-!
# Actual curved cells over the original octahedron

The original eight face and twenty-four corner occurrences consume the
retained chart coverage and supplied rational boundary bank. Actual region
coverage, endpoints, cell intersections and paired seams are separate from
the independent finite Euler count and from any integral interpretation.
-/

namespace TestPurelib.Geometry.SphereCells

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Space
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Topology.Surface.Triangulation

/-- The original finite boundary coefficient bank is constructed once and supplied to the curved face clients. -/
private def boundaries : Sector.Boundaries := Sector.Boundaries.ofQuadrants

/-- Every supplied original chart coverage retains a selected actual original face over its same coordinate cache. -/
example {ambient : Vector3 Rational} (chart : Sphere.Stereographic.Coverage ambient) :
    Cells.Contains (Cells.Coverage.ofChart chart).val chart.coordinates := (Cells.Coverage.ofChart chart).contains

/-- That same retained chart point has the original ambient position in its selected original face. -/
example {ambient : Vector3 Rational} (chart : Sphere.Stereographic.Coverage ambient) :
    Cells.position (Cells.Coverage.ofChart chart).val chart.coordinates = ambient :=
  (Cells.Coverage.ofChart chart).position_eq

/-- The actual original equatorial axis supplies the independently checked ambient unit witness. -/
private def east : Vector3 Rational := ⟨1, 0, 0⟩

/-- The chart owner retains its actual inverse point and denominator evidence at this original ambient vertex. -/
private def chart : Sphere.Stereographic.Coverage east := Sphere.Stereographic.cover east (by decide)

/-- The original equatorial vertex selects its actual primary first-quarter face. -/
example : (Cells.Coverage.ofChart chart).val = Cells.primaryFace 0 := by decide

/-- Its retained original inverse coordinate is the actual first unit axis. -/
example : chart.coordinates = (⟨1, 0⟩ : Point Rational) := by decide

/-- The actual same original curved face reads its original ambient equatorial vertex. -/
example : Cells.position (Cells.Coverage.ofChart chart).val chart.coordinates = east :=
  (Cells.Coverage.ofChart chart).position_eq

/-- Every original curved face boundary occurrence has the actual ambient endpoints of its retained edge. -/
example (corner : Corner Octahedron.owner) :
    Cells.boundaryPosition boundaries corner 0 = Cells.vertexPosition corner.edge.start ∧
      Cells.boundaryPosition boundaries corner 1 = Cells.vertexPosition corner.edge.finish :=
  Cells.boundary_endpoints boundaries corner

/-- Consecutive same original boundary occurrences meet at their retained ambient vertex. -/
example (corner : Corner Octahedron.owner) :
    Cells.boundaryPosition boundaries corner 1 = Cells.boundaryPosition boundaries corner.next 0 :=
  Cells.boundary_meeting boundaries corner

/-- The original radial and circle denominator domains include the actual radial chart center. -/
example (corner : Corner Octahedron.owner) (parameter : Rational) :
    (Cells.boundaryCurve boundaries corner).denominatorAt parameter ≠ 0 :=
  Cells.boundary_defined boundaries corner parameter

/-- The whole original stored boundary occurrence belongs to its actual curved cell on the retained interval. -/
example (corner : Corner Octahedron.owner) (parameter : Rational) (lower : 0 ≤ parameter) (upper : parameter ≤ 1) :
    Cells.Contains corner.face (Cells.boundaryPoint boundaries corner parameter) :=
  Cells.boundary_contains boundaries corner parameter lower upper

/-- Every original internal edge cell identifies its two actual full curved boundary occurrences. -/
example (cell : Fin Octahedron.owner.internalEdges.length) (parameter : Rational)
    (lower : 0 ≤ parameter) (upper : parameter ≤ 1) :
    Cells.boundaryPosition boundaries (Cells.seamCorner cell false) parameter =
      Cells.boundaryPosition boundaries (Cells.seamCorner cell true) (Cells.seamParameter cell parameter) :=
  Cells.seam boundaries cell parameter lower upper

/-- The actual radial original cell uses affine parameter reversal. -/
example : Cells.seamParameter (Cells.edgeIndex 0) (1 / 2) = 1 / 2 := by
  change (1 : Rational) - 1 / 2 = 1 / 2
  decide

/-- The actual equatorial original cell uses the genuine fractional quarter reversal. -/
example : Cells.seamParameter (Cells.edgeIndex 1) (1 / 2) = 1 / 3 := by
  change (Purelib.RationalFunctions.Curve.Canonical.Circle.reverseQuarter (1 / 2)) = 1 / 3
  decide

/-- Each actual seam parameter remains within the original paired occurrence interval. -/
example (cell : Fin Octahedron.owner.internalEdges.length) (parameter : Rational)
    (lower : 0 ≤ parameter) (upper : parameter ≤ 1) :
    0 ≤ Cells.seamParameter cell parameter ∧ Cells.seamParameter cell parameter ≤ 1 :=
  Cells.seamParameter_bounds cell parameter lower upper

/-- The actual seam parameter strictly reverses the original interval direction. -/
example (cell : Fin Octahedron.owner.internalEdges.length) (first second : Rational)
    (firstLower : 0 ≤ first) (secondLower : 0 ≤ second) (less : first < second) :
    Cells.seamParameter cell second < Cells.seamParameter cell first :=
  Cells.seamParameter_decreasing cell first second firstLower secondLower less

/-- Actual same-chart cell intersections retain their original coordinate equality and both radial boundaries. -/
example (first second : Quadrant) (different : first ≠ second) (firstPoint secondPoint : Point Rational)
    (firstContains : Cells.Contains (Cells.primaryFace first) firstPoint)
    (secondContains : Cells.Contains (Cells.primaryFace second) secondPoint)
    (same : Cells.position (Cells.primaryFace first) firstPoint =
      Cells.position (Cells.primaryFace second) secondPoint) :
    firstPoint = secondPoint ∧ Sector.OnBoundary first firstPoint ∧ Sector.OnBoundary second secondPoint :=
  Cells.primary_intersection first second different firstPoint secondPoint firstContains secondContains same

/-- Cross-hemisphere intersections retain their actual equator, map relation and both original curved boundaries. -/
example (first second : Quadrant) (firstPoint secondPoint : Point Rational)
    (firstContains : Cells.Contains (Cells.primaryFace first) firstPoint)
    (secondContains : Cells.Contains (Cells.oppositeFace second) secondPoint)
    (same : Cells.position (Cells.primaryFace first) firstPoint =
      Cells.position (Cells.oppositeFace second) secondPoint) :
    radiusSquared.eval (Point.environment firstPoint) = 1 ∧
      radiusSquared.eval (Point.environment secondPoint) = 1 ∧ Transition.map.eval firstPoint = secondPoint ∧
      Sector.OnBoundary first firstPoint ∧ Sector.OnBoundary second secondPoint :=
  Cells.hemisphere_intersection first second firstPoint secondPoint firstContains secondContains same

/-- The original actual sphere metric is induced by the same selected face tangent bank. -/
example (face : Fin 8) (point : Point Rational) :
    Cells.metric.formAt point = Face.Chart.gram (Cells.tangent face point 0) (Cells.tangent face point 1) :=
  Cells.metric_induced face point

/-- The original varying density at the chart center reads four. -/
example : Cells.density.eval (Point.environment (⟨0, 0⟩ : Point Rational)) = 4 := by
  rewrite [Sphere.Stereographic.density_eval]
  decide

/-- The same original density at the equatorial axis reads one. -/
example : Cells.density.eval (Point.environment (⟨1, 0⟩ : Point Rational)) = 1 := by
  rewrite [Sphere.Stereographic.density_eval]
  decide

/-- The original curved density retains its denominator domain at every actual face coordinate. -/
example (point : Point Rational) : Cells.density.Defined (Point.environment point) := Cells.density_defined point

/-- The original curved density is positive at every actual face coordinate. -/
example (point : Point Rational) : 0 < Cells.density.eval (Point.environment point) := Cells.density_positive point

/-- The original independent topology still gives the separate finite Euler value two. -/
example : Octahedron.owner.eulerCharacteristic = 2 := Octahedron.euler

end TestPurelib.Geometry.SphereCells
