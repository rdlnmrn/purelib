module

public import Purelib.Geometry.Rational.Polygon.Vertical.Period
-- Read the actual input-edge clock and its two original endpoints.
public import Purelib.Geometry.Rational.Polygon.Vertical.Exterior
import Purelib.Geometry.Rectangle.Partition.PreparedSegmentCuts
import Purelib.Topology.Surface.Triangulation.Boundary
import Purelib.Tactic.Ring
import Purelib.Geometry.Plane.Metric.Turning.Axis
import Purelib.Geometry.Plane.Point.Vector
public import Purelib.Geometry.Triangles.Crossing.Chain

/-! # The observed polygon exterior on its retained original source clocks -/

namespace Purelib.Geometry.Rational.Polygon.Vertical

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Vector (displacement scale)
open Purelib.Geometry.Triangles.Crossing
open Purelib.Geometry.Rectangle.Partition

/-- The source edge clock reads the actual affine point with its original displacement. -/
public theorem Edge.point_readback (edge : Edge) (time : Rational) :
    Chain.point (edge.point time) =
      ⟨edge.start.x + time * (displacement edge.start edge.finish).x,
        edge.start.y + time * (displacement edge.start edge.finish).y⟩ := by
  unfold Edge.point Chain.point PreparedSegmentCuts.point displacement
  rfl

/-- Both original subsegment endpoint positions retain the displayed edge and its actual clock bounds. -/
public theorem SourceSegment.endpoint_points (segment : SourceSegment) :
    Chain.point segment.endpoints.1 = Chain.point (segment.edge.point segment.clock.lower) ∧
      Chain.point segment.endpoints.2 = Chain.point (segment.edge.point segment.clock.upper) := by
  unfold SourceSegment.endpoints
  exact ⟨rfl, rfl⟩

/-- The genuine subsegment displacement retains its own actual positive clock width. -/
public theorem SourceSegment.ray_eq_scale (segment : SourceSegment) :
    segment.ray = scale (segment.clock.upper - segment.clock.lower)
      (displacement segment.edge.start segment.edge.finish) := by
  unfold SourceSegment.ray SourceSegment.endpoints
  rewrite [segment.edge.point_readback, segment.edge.point_readback]
  apply Point.ext <;> dsimp only [scale, displacement] <;> ring1

end Purelib.Geometry.Rational.Polygon.Vertical

namespace Purelib.Geometry.Rational.Polygon.Vertical.Region

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Triangles.Crossing

variable {loops : List (List (Point Rational))} {region : Region loops}
  {metric : Field} {metricDepth periodDepth nativeDepth : Nat}
  {sources : PeriodSources region metric metricDepth}

namespace PeriodObservation

/-- The original signed corner uses the affine clock on the exact retained incoming and outgoing rays. -/
public theorem cornerAtInTurns_eq_affine (observed : PeriodObservation sources periodDepth nativeDepth)
    (slot : Fin region.triangles.mesh.triangulation.boundary.length) :
    observed.cornerAtInTurns slot =
      (metric.formAt (sources.jets.cornerPoint slot)).affineCornerReading observed.grid observed.clock
        (sources.jets.incomingRay slot) (sources.jets.outgoingRay slot) := by
  rw [observed.cornerAtInTurns_eq slot, sources.jets.cornerAt_eq_tagged, observed.period_eq]
  rfl

end PeriodObservation

namespace PeriodSources

/-- Read the same checked corner point, joined edge endpoints, and actual source-clock rays.

The exterior permutation retains the identities of both input segments.
Their shared endpoint follows from the original checked boundary
successor, while the exact velocities follow from the original jets.
-/
public theorem sourceCornerGeometry (sources : PeriodSources region metric metricDepth)
    (index : Fin region.triangles.sourceTransitions.length) :
    let actual := region.surface.exteriorTransitions.get (region.exteriorClockBijection.forward index)
    let original := region.triangles.sourceTransitions.get index
    sources.jets.cornerPoint actual.1 = Chain.point original.1.endpoints.2 ∧
      original.1.endpoints.2 = original.2.endpoints.1 ∧
      sources.jets.incomingRay actual.1 = original.1.ray ∧
      sources.jets.outgoingRay actual.1 = original.2.ray := by
  let actualIndex := region.exteriorClockBijection.forward index
  let actual := region.surface.exteriorTransitions.get actualIndex
  let original := region.triangles.sourceTransitions.get index
  let jets := sources.jets
  let ray (pair : Canonical × Canonical) := displacement (Chain.point pair.1) (Chain.point pair.2)
  have matched := region.exteriorClockBijection_endpoints index
  change region.triangles.transitionEndpoints actual = SourceSegment.transitionEndpoints original at matched
  have successor : actual.2 = region.surface.boundary.traversal.forward actual.1 :=
    region.surface.exteriorTransition_forward actualIndex
  have geometry := jets.cornerGeometry_eq actual.1
  rw [← region.surface.boundary.traversal_forward actual.1, ← successor] at geometry
  have rayAt (slot : Fin region.triangles.mesh.triangulation.boundary.length) :
      let corner := region.surface.exteriorCorner slot
      displacement (Chain.point (region.triangles.mesh.coordinate corner.vertex))
        (Chain.point (region.triangles.mesh.coordinate corner.next.vertex)) =
        ray (region.triangles.boundaryEdge slot) :=
    (congrArg ray (region.surface.boundaryEdge_corner slot)).symm
  have incoming : jets.incomingRay actual.1 = original.1.ray := by
    rw [SourceSegment.ray]
    exact geometry.2.1.trans ((rayAt actual.1).trans (congrArg ray (congrArg BoundaryStep.incoming matched)))
  have outgoing : jets.outgoingRay actual.1 = original.2.ray := by
    rw [SourceSegment.ray]
    exact geometry.2.2.trans ((rayAt actual.2).trans (congrArg ray (congrArg BoundaryStep.outgoing matched)))
  have endpointRead :
      Chain.point (region.triangles.mesh.coordinate (region.surface.exteriorCorner actual.1).next.vertex) =
        Chain.point original.1.endpoints.2 :=
    congrArg Chain.point ((congrArg Prod.snd (region.surface.boundaryEdge_corner actual.1)).symm.trans
      (congrArg (fun step => step.incoming.2) matched))
  have nextBoundary : actual.2 = region.surface.manifold.nextBoundary actual.1 :=
    successor.trans (region.surface.boundary.traversal_forward actual.1)
  have endpointMeet : (region.triangles.boundaryEdge actual.1).2 =
      (region.triangles.boundaryEdge actual.2).1 := by
    rewrite [nextBoundary]
    unfold Triangles.boundaryEdge
    exact congrArg region.triangles.mesh.coordinate (region.surface.manifold.nextBoundary_endpoints actual.1).symm
  have originalMeet : original.1.endpoints.2 = original.2.endpoints.1 :=
    (congrArg (fun pair => pair.1.2) matched).symm.trans
      (endpointMeet.trans (congrArg (fun pair => pair.2.1) matched))
  exact ⟨geometry.1.trans endpointRead, originalMeet, incoming, outgoing⟩

end PeriodSources

namespace PeriodObservation

/-- The actual normalized corner at a split inside one original directed edge vanishes exactly.

The region's certified exterior permutation supplies the actual incoming and
outgoing slots. The original source clocks identify both physical affine
rays, so the same sampled corner coefficient is zero at every tag.
-/
public theorem cornerAtInTurns_eq_zero_of_sameEdge
    (observed : PeriodObservation sources periodDepth nativeDepth)
    (index : Fin region.triangles.sourceTransitions.length)
    (sameEdge : (region.triangles.sourceTransitions.get index).1.edge =
      (region.triangles.sourceTransitions.get index).2.edge) :
    observed.cornerAtInTurns
      (region.surface.exteriorTransitions.get (region.exteriorClockBijection.forward index)).1 = 0 := by
  let actual := region.surface.exteriorTransitions.get (region.exteriorClockBijection.forward index)
  let original := region.triangles.sourceTransitions.get index
  have geometry := sources.sourceCornerGeometry index
  change observed.cornerAtInTurns actual.1 = 0
  rw [cornerAtInTurns_eq_affine, geometry.2.2.1, geometry.2.2.2]
  exact (metric.formAt (sources.jets.cornerPoint actual.1)).affineCornerReading_collinear _ _ _ _
    (SourceSegment.ray_collinear original.1 original.2 sameEdge)

end PeriodObservation

end Purelib.Geometry.Rational.Polygon.Vertical.Region
