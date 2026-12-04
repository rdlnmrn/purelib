module

public import Purelib.Geometry.Space.Polytope.Boundary
public import Purelib.Geometry.Surfaces.Triangulation.Spatial
public import Purelib.Geometry.Plane.Point.Segment
import Purelib.Tactic.Ring

/-! # The spatial readback of a retained chart edge split -/

namespace Purelib.Geometry.Space.Polytope

open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)

/-- The retained chart split point realizes the same rational fraction of its original spatial edge.

The chart, its corner and the two endpoints come from the original spatial
triangulation. The cached local point is read using that chart's original
spatial triangle, for any of the three cyclic corner positions.
-/
public theorem trianglePoint_segment {vertexCount faceCount : Nat}
    {owner : Stokes.Triangulation vertexCount faceCount}
    {positions : VectorData (Vector3 Rational) vertexCount}
    (charts : Spatial.Charts owner positions) (corner : Corner owner)
    (segment : Point.SegmentPoint
      ((Spatial.inputs charts corner.face).points corner.position)
      ((Spatial.inputs charts corner.face).points corner.next.position)) :
    trianglePoint positions (owner.faces corner.face) segment.point.x segment.point.y =
      Vector3.add (positions corner.vertex) (Vector3.scale segment.fraction (Spatial.edge positions corner)) := by
  rewrite [segment.point_eq]
  generalize segment.fraction = fraction
  obtain ⟨face, position⟩ := corner
  have choices : ∀ index : Fin 3, index = 0 ∨ index = 1 ∨ index = 2 := by decide
  rcases choices position with equal | equal | equal <;> cases equal
  all_goals
    rewrite [Spatial.inputs_eq]
    dsimp only [FaceData.ofSpatial]
    rewrite [vectorOfFn_apply, vectorOfFn_apply]
  · change trianglePoint positions (owner.faces face)
      ((1 - fraction) * 0 + fraction * 1) ((1 - fraction) * 0 + fraction * 0) =
      Vector3.add (positions (owner.faces face).first)
        (Vector3.scale fraction (Vector3.displacement (positions (owner.faces face).first)
          (positions (owner.faces face).second)))
    apply Vector3.ext <;>
      unfold trianglePoint Space.Face.Chart.coordinates Vector3.displacement Vector3.add Vector3.scale <;>
      ring0
  · change trianglePoint positions (owner.faces face)
      ((1 - fraction) * 1 + fraction * 0) ((1 - fraction) * 0 + fraction * 1) =
      Vector3.add (positions (owner.faces face).second)
        (Vector3.scale fraction (Vector3.displacement (positions (owner.faces face).second)
          (positions (owner.faces face).third)))
    apply Vector3.ext <;>
      unfold trianglePoint Space.Face.Chart.coordinates Vector3.displacement Vector3.add Vector3.scale <;>
      ring0
  · change trianglePoint positions (owner.faces face)
      ((1 - fraction) * 0 + fraction * 0) ((1 - fraction) * 1 + fraction * 0) =
      Vector3.add (positions (owner.faces face).third)
        (Vector3.scale fraction (Vector3.displacement (positions (owner.faces face).third)
          (positions (owner.faces face).first)))
    apply Vector3.ext <;>
      unfold trianglePoint Space.Face.Chart.coordinates Vector3.displacement Vector3.add Vector3.scale <;>
      ring0

end Purelib.Geometry.Space.Polytope
