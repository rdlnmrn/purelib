module

public import Purelib.Geometry.Rational.Polygon.Vertical.Period.SourceBoundary.Clock.Geometry
-- Read the exact endpoints of the original affine ray stored by the half-side.
import Purelib.Geometry.Rational.Polygon.Vertical.Chart.Square.Side.Curve
import Purelib.Geometry.Plane.Point.Affine
import Purelib.Geometry.Plane.Point.Vector
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Intrinsic coefficient readback on the original exterior edge clock -/

namespace Purelib.Geometry.Rational.Polygon.Vertical.Triangles.Surface

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Field (div_eq_mul_inv_direct)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Vector (displacement scale)
open Purelib.Geometry.Triangles.Crossing
open Purelib.Topology.Surface.Triangulation (Corner)

variable {loops : List (List (Point Rational))} {saved : Prepared loops} {triangles : Triangles saved}

/-- The exact directed ray of either original midpoint half is half of the original whole-segment ray. -/
public theorem halfSide_direction (surface : triangles.Surface)
    (corner : Corner triangles.mesh.triangulation) (last : Bool) :
    let side := if last then SquareSide.lastHalf corner else SquareSide.firstHalf corner
    side.direction surface = scale (1 / 2 : Rational)
      (displacement (Chain.point (triangles.mesh.coordinate corner.vertex))
        (Chain.point (triangles.mesh.coordinate corner.next.vertex))) := by
  let origin := Chain.point (triangles.mesh.coordinate corner.vertex)
  let final := Chain.point (triangles.mesh.coordinate corner.next.vertex)
  let middle := Purelib.Geometry.Plane.Point.Affine.midpoint origin final
  have initialFinish : (SquareSide.firstHalf corner).finish surface = middle := by
    change (SquareSide.ofCorner corner 0).finish surface = _
    rw [squareFinish_eq]
    exact (surface.squareStarts corner).2.1
  have sideRay (side : SquareSide triangles) :
      side.direction surface = displacement (side.start surface) (side.finish surface) := by
    unfold SquareSide.direction
    rw [surface.squarePoint_eq side.1 side.nativeStart side.nativeStart_mem,
      surface.squarePoint_eq side.1 side.nativeFinish side.nativeFinish_mem]
    rfl
  have firstCoordinate (first final : Rational) :
      (first + final) / 2 - first = (1 / 2 : Rational) * (final - first) := by
    rw [div_eq_mul_inv_direct,
      div_eq_mul_inv_direct,
      show (1 : Rational) * (2 : Rational)⁻¹ = (2 : Rational)⁻¹ by ring1]
    have two : (2 : Rational) * (2 : Rational)⁻¹ = 1 := by decide +kernel
    calc
      _ = first * ((2 : Rational)⁻¹ + (2 : Rational)⁻¹ - 1) +
          (2 : Rational)⁻¹ * (final - first) := by ring1
      _ = _ := by
        rw [show (2 : Rational)⁻¹ + (2 : Rational)⁻¹ = 2 * (2 : Rational)⁻¹ by ring1, two]
        ring1
  have lastCoordinate (first final : Rational) :
      final - (first + final) / 2 = (1 / 2 : Rational) * (final - first) := by
    have complement : (1 : Rational) - 1 / 2 = 1 / 2 := by decide +kernel
    calc
      _ = (final - first) - ((first + final) / 2 - first) := by ring1
      _ = _ := by
        rw [firstCoordinate]
        calc
          _ = (1 - (1 / 2 : Rational)) * (final - first) := by ring1
          _ = _ := by rw [complement]
  cases last
  · change (SquareSide.firstHalf corner).direction surface = _
    rw [sideRay, surface.firstHalf_start, initialFinish]
    exact Point.ext (firstCoordinate origin.x final.x) (firstCoordinate origin.y final.y)
  · change (SquareSide.lastHalf corner).direction surface = _
    rw [sideRay, (surface.halfSides_join corner).trans initialFinish, surface.lastHalf_finish]
    exact Point.ext (lastCoordinate origin.x final.x) (lastCoordinate origin.y final.y)

/-- The actual saved half-side factor uses twice the same original whole-segment clock speed. -/
public theorem halfSide_clockFactor (corner : Corner triangles.mesh.triangulation) (last : Bool) (time : Rational) :
    let side := if last then SquareSide.lastHalf corner else SquareSide.firstHalf corner
    side.clockFactor time = 2 * halfClockSpeed last time := by
  cases last
  · change 1 * 2 / (((1 - time) * 1 + time * 2) * ((1 - time) * 1 + time * 2)) =
      2 * (1 / ((1 + time) * (1 + time)))
    rw [show (1 - time) * 1 + time * 2 = 1 + time by ring1,
      div_eq_mul_inv_direct,
      div_eq_mul_inv_direct]
    ring1
  · change 2 * 1 / (((1 - time) * 2 + time * 1) * ((1 - time) * 2 + time * 1)) =
      2 * (1 / ((2 - time) * (2 - time)))
    rw [show (1 - time) * 2 + time * 1 = 2 - time by ring1,
      div_eq_mul_inv_direct,
      div_eq_mul_inv_direct]
    ring1

end Purelib.Geometry.Rational.Polygon.Vertical.Triangles.Surface

namespace Purelib.Geometry.Rational.Polygon.Vertical.Region.PeriodSources

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Vector (displacement scale scale_scale)
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Plane.Metric.Connection.Geodesic
open Purelib.Geometry.Rational.Polygon.Vertical.Triangles.Surface (SquareSide halfSide_clockFactor)
open Purelib.Geometry.Triangles.BarycentricSquare (normalizer)
open Purelib.Geometry.Triangles.Crossing
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {loops : List (List (Point Rational))} {region : Region loops}
  {metric : Field} {metricDepth : Nat}

/-- Read the affine original edge coefficient with the very same metric, connection, and retained density. -/
@[expose] public def edgeTurningCoefficient (sources : PeriodSources region metric metricDepth)
    (grid : Quadrature) (edge : Edge) (time : Rational) : Rational :=
  let point := Chain.point (edge.point time)
  let ray := displacement edge.start edge.finish
  grid.density (metric.formAt point).determinant *
    covariantTurningExpression sources.connection point ray ray ⟨0, 0⟩

/-- The original intrinsic coefficient scales by the exact original half-side parameter speed. -/
private theorem weightedHalf_eq (sources : PeriodSources region metric metricDepth)
    (grid : Quadrature) (segment : SourceSegment) (last : Bool) {side : SquareSide region.triangles}
    (jets : side.Jets region.surface) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1)
    (position : Chain.point (jets.curve.point time) =
      Chain.point (segment.edge.point (segment.halfParameter last time)))
    (direction : side.direction region.surface = scale (1 / 2 : Rational) segment.ray)
    (factor : side.clockFactor time = 2 * halfClockSpeed last time) :
    weightedTurningCoefficient jets.first jets.second sources.connection grid.density time =
      ((segment.clock.upper - segment.clock.lower) * halfClockSpeed last time) *
        sources.edgeTurningCoefficient grid segment.edge (segment.halfParameter last time) := by
  let width := segment.clock.upper - segment.clock.lower
  let ray := displacement segment.edge.start segment.edge.finish
  let point := Chain.point (segment.edge.point (segment.halfParameter last time))
  let speed := width * halfClockSpeed last time
  let first := normalizer side.nativeStart
  let final := normalizer side.nativeFinish
  let q := (1 - time) * first + time * final
  let radial := (-(2 * (final - first)) / q) * side.clockFactor time
  let accel := radial * (1 / 2 : Rational) * width
  have widthPos : 0 < width := Arithmetic.sub_pos_direct segment.clock.ordered
  have denomPos := (show (0 : Rational) < 1 by decide +kernel).trans_le
    (halfClockDenominator_ge_one last lower upper)
  have halfPos : 0 < halfClockSpeed last time :=
    Field.div_pos_direct (by decide +kernel) (Arithmetic.mul_pos_direct denomPos denomPos)
  have speedPos := Arithmetic.mul_pos_direct widthPos halfPos
  have velocity := jets.tangent_direction time lower upper
  rw [direction, SourceSegment.ray_eq_scale, scale_scale, scale_scale, factor] at velocity
  have speedEq : (2 * halfClockSpeed last time) * (1 / 2 : Rational) * width = speed := by
    change (2 * halfClockSpeed last time) * (1 / 2 : Rational) * width = width * halfClockSpeed last time
    calc
      _ = (2 * (1 / 2 : Rational)) * (width * halfClockSpeed last time) := by ring1
      _ = _ := by rw [show (2 : Rational) * (1 / 2 : Rational) = 1 by decide +kernel, Fraction.Field.one_mul]
  rw [speedEq] at velocity
  have acceleration := jets.acceleration_direction time lower upper
  change Chain.point (jets.second.tangent time) = scale radial (side.direction region.surface) at acceleration
  rw [direction, SourceSegment.ray_eq_scale, scale_scale, scale_scale] at acceleration
  have scaled := covariantTurningExpression_reparameterization sources.connection point ray ⟨0, 0⟩
    speed accel speedPos.ne'
  simp only [Fraction.Field.mul_zero_direct, Fraction.Field.zero_add] at scaled
  change grid.density (metric.formAt (Chain.point (jets.curve.point time))).determinant *
      covariantTurningExpression sources.connection (Chain.point (jets.curve.point time))
        (Chain.point (jets.first.tangent time)) (Chain.point (jets.first.tangent time))
        (Chain.point (jets.second.tangent time)) =
    speed * (grid.density (metric.formAt point).determinant *
      covariantTurningExpression sources.connection point ray ray ⟨0, 0⟩)
  rw [position, velocity, acceleration]
  change grid.density (metric.formAt point).determinant *
    covariantTurningExpression sources.connection point ⟨speed * ray.x, speed * ray.y⟩
      ⟨speed * ray.x, speed * ray.y⟩ ⟨accel * ray.x, accel * ray.y⟩ = _
  rw [scaled]
  ring1

/-- Read the actual original native geodesic sample in the affine original edge clock.

This is the pointwise coefficient identity before finite integration.
The original observed weight remains the native dyadic weight times the
true projective clock speed at the original left tag.
-/
public theorem sourceHalfCoefficient (sources : PeriodSources region metric metricDepth)
    (grid : Quadrature) (index : Fin region.triangles.sourceTransitions.length)
    (last : Bool) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    let actual := (region.surface.exteriorTransitions.get (region.exteriorClockBijection.forward index)).1
    let segment := (region.triangles.sourceTransitions.get index).1
    sources.jets.smoothCoefficient sources.connection grid actual last time =
      ((segment.clock.upper - segment.clock.lower) * halfClockSpeed last time) *
        sources.edgeTurningCoefficient grid segment.edge (segment.halfParameter last time) := by
  let actual := (region.surface.exteriorTransitions.get (region.exteriorClockBijection.forward index)).1
  let corner := region.surface.exteriorCorner actual
  let segment := (region.triangles.sourceTransitions.get index).1
  have endpoints : region.triangles.boundaryEdge actual = segment.endpoints :=
    congrArg BoundaryStep.incoming (region.exteriorClockBijection_endpoints index)
  have actualEndpoints := (region.surface.boundaryEdge_corner actual).symm.trans endpoints
  have ray : displacement (Chain.point (region.triangles.mesh.coordinate corner.vertex))
      (Chain.point (region.triangles.mesh.coordinate corner.next.vertex)) = segment.ray :=
    congrArg (fun pair => displacement (Chain.point pair.1) (Chain.point pair.2)) actualEndpoints
  have direction := region.surface.halfSide_direction corner last
  rw [ray] at direction
  have factor := halfSide_clockFactor corner last time
  have position := sources.sourceHalfPoint index last time lower upper
  dsimp only at position
  change sources.jets.smoothCoefficient sources.connection grid actual last time = _
  rw [sources.jets.smoothCoefficient_eq]
  cases last
  · exact weightedHalf_eq sources grid segment false (sources.jets.first.get actual) time lower upper
      position direction factor
  · exact weightedHalf_eq sources grid segment true (sources.jets.last.get actual) time lower upper
      position direction factor

end Purelib.Geometry.Rational.Polygon.Vertical.Region.PeriodSources
