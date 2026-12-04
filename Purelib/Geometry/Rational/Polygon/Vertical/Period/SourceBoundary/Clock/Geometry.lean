module

public import Purelib.Geometry.Rational.Polygon.Vertical.Period.SourceBoundary.Clock
public import Purelib.Geometry.Rational.Polygon.Vertical.Chart.Square.Side.Curve
-- Read the actual interpolation body of the retained source segment.
import Purelib.Geometry.Rational.Polygon.Vertical.Exterior
import Purelib.Geometry.Rectangle.Partition.PreparedSegmentCuts
import Purelib.Geometry.Plane.Point.Affine
import Purelib.Geometry.Plane.Point.Vector
import Purelib.Tactic.Ring

/-! # Physical point readback for the actual original exterior half-side clocks -/

namespace Purelib.Geometry.Rational.Polygon.Vertical.Triangles.Surface

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Vector (scale)
open Purelib.Geometry.Triangles.BarycentricSquare (normalizer)
open Purelib.Geometry.Triangles.Crossing
open Purelib.Topology.Surface.Triangulation (Corner)

variable {loops : List (List (Point Rational))} {saved : Prepared loops} {triangles : Triangles saved}

/-- The two half-side point formulas share this exact doubling of an endpoint average. -/
private theorem twiceMidpoint (first last : Rational) : 2 * ((first + last) / 2) = first + last := by
  calc
    _ = ((first + last) / 2) * 2 := by ring1
    _ = _ := Fraction.Field.div_mul_cancel_of_ne _ _ (by decide +kernel)

/-- The first native half's exact coordinate is the original affine coordinate at its projective clock. -/
private theorem firstCoordinate (first last time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (1 + time)⁻¹ * ((1 - time) * 1 * first + time * 2 * ((first + last) / 2)) =
      first + halfClock false time * (last - first) := by
  have positive : 0 < 1 + time :=
    (show (0 : Rational) < 1 by decide +kernel).trans_le (halfClockDenominator_ge_one false lower upper)
  have numerator : (1 - time) * 1 * first + time * 2 * ((first + last) / 2) =
      (1 + time) * first + time * (last - first) := by
    calc
      _ = (1 - time) * first + time * (2 * ((first + last) / 2)) := by ring1
      _ = _ := by rw [twiceMidpoint]; ring1
  change _ = first + (time / (1 + time)) * (last - first)
  rw [numerator, Fraction.Field.div_eq_mul_inv_direct]
  calc
    _ = ((1 + time)⁻¹ * (1 + time)) * first + (time * (1 + time)⁻¹) * (last - first) := by ring1
    _ = _ := by rw [Fraction.Field.inv_mul_cancel _ positive.ne', Fraction.Field.one_mul]

/-- The final native half's exact coordinate is the original affine coordinate at its projective clock. -/
private theorem lastCoordinate (first last time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (2 - time)⁻¹ * ((1 - time) * 2 * ((first + last) / 2) + time * 1 * last) =
      first + halfClock true time * (last - first) := by
  have positive : 0 < 2 - time :=
    (show (0 : Rational) < 1 by decide +kernel).trans_le (halfClockDenominator_ge_one true lower upper)
  have numerator : (1 - time) * 2 * ((first + last) / 2) + time * 1 * last =
      (2 - time) * first + (last - first) := by
    calc
      _ = (1 - time) * (2 * ((first + last) / 2)) + time * last := by ring1
      _ = _ := by rw [twiceMidpoint]; ring1
  change _ = first + (1 / (2 - time)) * (last - first)
  rw [numerator, Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.one_mul]
  calc
    _ = ((2 - time)⁻¹ * (2 - time)) * first + (2 - time)⁻¹ * (last - first) := by ring1
    _ = _ := by rw [Fraction.Field.inv_mul_cancel _ positive.ne', Fraction.Field.one_mul]

/-- Both actual native curves visit the original affine edge at the retained projective parameter.

The original square starts and ends identify the true physical midpoint.
The two original endpoint weights give the two exact rational clocks.
-/
public theorem halfSide_physicalPoint (surface : triangles.Surface)
    (corner : Corner triangles.mesh.triangulation) (last : Bool) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    let first := Chain.point (triangles.mesh.coordinate corner.vertex)
    let final := Chain.point (triangles.mesh.coordinate corner.next.vertex)
    let side := if last then SquareSide.lastHalf corner else SquareSide.firstHalf corner
    side.physicalPoint surface time =
      ⟨first.x + halfClock last time * (final.x - first.x),
        first.y + halfClock last time * (final.y - first.y)⟩ := by
  dsimp only
  let first := Chain.point (triangles.mesh.coordinate corner.vertex)
  let final := Chain.point (triangles.mesh.coordinate corner.next.vertex)
  let middle := Purelib.Geometry.Plane.Point.Affine.midpoint first final
  have firstFinish : (SquareSide.firstHalf corner).finish surface = middle := by
    change (SquareSide.ofCorner corner 0).finish surface = _
    rw [squareFinish_eq]
    exact (surface.squareStarts corner).2.1
  cases last
  · let side := SquareSide.firstHalf corner
    have start : side.start surface = first := surface.firstHalf_start corner
    have finish : side.finish surface = middle := firstFinish
    have firstWeight : normalizer side.nativeStart = 1 := by
      change (1 : Rational) + 0 + 0 = 1
      decide +kernel
    have lastWeight : normalizer side.nativeFinish = 2 := by
      change (1 : Rational) + 1 + 0 = 2
      decide +kernel
    have position := (side.physicalPoint_eq surface time lower upper).trans
      (side.read surface (.ofMap (surface.squareMap side.1)) time lower upper).1
    rw [firstWeight, lastWeight, start, finish,
      show (1 - time) * 1 + time * 2 = 1 + time by ring1] at position
    exact position.trans (Point.ext (firstCoordinate first.x final.x time lower upper)
      (firstCoordinate first.y final.y time lower upper))
  · let side := SquareSide.lastHalf corner
    have start : side.start surface = middle := (surface.halfSides_join corner).trans firstFinish
    have finish : side.finish surface = final := surface.lastHalf_finish corner
    have firstWeight : normalizer side.nativeStart = 2 := by
      change (1 : Rational) + 0 + 1 = 2
      decide +kernel
    have lastWeight : normalizer side.nativeFinish = 1 := by
      change (1 : Rational) + 0 + 0 = 1
      decide +kernel
    have position := (side.physicalPoint_eq surface time lower upper).trans
      (side.read surface (.ofMap (surface.squareMap side.1)) time lower upper).1
    rw [firstWeight, lastWeight, start, finish,
      show (1 - time) * 2 + time * 1 = 2 - time by ring1] at position
    exact position.trans (Point.ext (lastCoordinate first.x final.x time lower upper)
      (lastCoordinate first.y final.y time lower upper))

end Purelib.Geometry.Rational.Polygon.Vertical.Triangles.Surface

namespace Purelib.Geometry.Rational.Polygon.Vertical.Region.PeriodSources

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Triangles.Crossing
open Purelib.Geometry.Rectangle.Partition

variable {loops : List (List (Point Rational))} {region : Region loops}
  {metric : Field} {metricDepth : Nat}

/-- The actual cached half-side jet reads the original whole-edge clock at each retained native time. -/
public theorem sourceHalfPoint (sources : PeriodSources region metric metricDepth)
    (index : Fin region.triangles.sourceTransitions.length) (last : Bool)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    let actual := (region.surface.exteriorTransitions.get (region.exteriorClockBijection.forward index)).1
    let segment := (region.triangles.sourceTransitions.get index).1
    let point := if last then (sources.jets.last.get actual).curve.point time
      else (sources.jets.first.get actual).curve.point time
    Chain.point point = Chain.point (segment.edge.point (segment.halfParameter last time)) := by
  let actual := (region.surface.exteriorTransitions.get (region.exteriorClockBijection.forward index)).1
  let corner := region.surface.exteriorCorner actual
  let segment := (region.triangles.sourceTransitions.get index).1
  let origin := Chain.point (region.triangles.mesh.coordinate corner.vertex)
  let finish := Chain.point (region.triangles.mesh.coordinate corner.next.vertex)
  have endpoints : region.triangles.boundaryEdge actual = segment.endpoints :=
    congrArg BoundaryStep.incoming (region.exteriorClockBijection_endpoints index)
  have actualEndpoints := (region.surface.boundaryEdge_corner actual).symm.trans endpoints
  have startEq : origin = Chain.point segment.endpoints.1 :=
    congrArg (fun pair => Chain.point pair.1) actualEndpoints
  have finishEq : finish = Chain.point segment.endpoints.2 :=
    congrArg (fun pair => Chain.point pair.2) actualEndpoints
  have parameter : segment.halfParameter last time =
      segment.clock.lower + halfClock last time * (segment.clock.upper - segment.clock.lower) := by
    unfold SourceSegment.halfParameter
    ring1
  have segmentPoint : Chain.point (segment.edge.point (segment.halfParameter last time)) =
      ⟨origin.x + halfClock last time * (finish.x - origin.x),
        origin.y + halfClock last time * (finish.y - origin.y)⟩ := by
    rw [parameter, segment.affine_clock, startEq, finishEq]
    unfold SourceSegment.point PreparedSegmentCuts.point Chain.point
    rfl
  have position := region.surface.halfSide_physicalPoint corner last time lower upper
  change _ = Chain.point (segment.edge.point (segment.halfParameter last time))
  rw [segmentPoint]
  cases last
  · exact ((sources.jets.first.get actual).point time lower upper).trans position
  · exact ((sources.jets.last.get actual).point time lower upper).trans position

end Purelib.Geometry.Rational.Polygon.Vertical.Region.PeriodSources
