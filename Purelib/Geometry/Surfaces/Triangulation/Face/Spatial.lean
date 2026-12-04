module

public import Purelib.Geometry.Surfaces.Triangulation.Face
public import Purelib.Geometry.Space.Face.Chart
public import Purelib.LinearAlgebra.Coordinates3.Vector.Displacement
public import Purelib.Topology.Surface.Triangulation.Corner
import Purelib.Data.Vector.Basic
import Purelib.Topology.Polygon.Stokes
import Purelib.Geometry.Plane.Point.Vector
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Adopting original spatial face charts

The original two spatial edges supply the same positive Gram chart and unit
local coordinates. Adoption keeps a supplied dissection's actual caches;
the resulting edge-quadrance cache reads the original spatial realization.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation

open Purelib.Geometry
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space.Face (Chart)
open Purelib.Geometry.Triangles.Metric (Dissection)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector.Basic (vectorOfFn)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner)

namespace Spatial

/-- Read an original corner's actual outgoing displacement in the retained global spatial coordinate bank. -/
@[expose] def edge {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
    (positions : VectorData (Vector3 Rational) vertexCount) (corner : Corner owner) : Vector3 Rational :=
  Vector3.displacement (positions corner.vertex) (positions corner.next.vertex)

/-- Read the first original spatial edge at a face's original initial vertex. -/
@[expose] def firstEdge {vertexCount faceCount : Nat} (owner : Stokes.Triangulation vertexCount faceCount)
    (positions : VectorData (Vector3 Rational) vertexCount) (index : Fin faceCount) : Vector3 Rational :=
  edge positions (⟨index, 0⟩ : Corner owner)

/-- Read the second original spatial edge from that same initial vertex to the face's third original vertex. -/
@[expose] def secondEdge {vertexCount faceCount : Nat} (owner : Stokes.Triangulation vertexCount faceCount)
    (positions : VectorData (Vector3 Rational) vertexCount) (index : Fin faceCount) : Vector3 Rational :=
  Vector3.displacement (positions ((⟨index, 0⟩ : Corner owner).vertex))
    (positions ((⟨index, 2⟩ : Corner owner).vertex))

end Spatial

namespace FaceData

/-- Retain the original spatial chart's Gram cache and its ordered unit local coordinates. -/
@[expose] def ofSpatial {first second : Vector3 Rational} (chart : Chart first second) : FaceData :=
  ⟨chart.form, vectorOfFn fun position =>
    if position.val = 0 then ⟨0, 0⟩ else if position.val = 1 then ⟨1, 0⟩ else ⟨0, 1⟩⟩

/-- Spatial chart adoption keeps that same original computed Gram form literally. -/
theorem ofSpatial_form {first second : Vector3 Rational} (chart : Chart first second) :
    (ofSpatial chart).form = chart.form := rfl

/-- The original ordered unit coordinates have positive orientation in every admitted spatial chart. -/
theorem ofSpatial_oriented {first second : Vector3 Rational} (chart : Chart first second) :
    0 < (ofSpatial chart).area := by
  change (0 : Rational) < (1 - 0) * (1 - 0) - (0 - 0) * (0 - 0)
  decide

/-- Every actual local outgoing vector realizes the same original global spatial displacement.

The chart is indexed by the two original edges at the original initial vertex.
The supplied dissection and retained global coordinate bank remain unchanged. -/
theorem ofSpatial_edgeVector {vertexCount faceCount : Nat} (owner : Stokes.Triangulation vertexCount faceCount)
    (positions : VectorData (Vector3 Rational) vertexCount) (index : Fin faceCount)
    (chart : Chart (Spatial.firstEdge owner positions index) (Spatial.secondEdge owner positions index))
    (triangle : (ofSpatial chart).Triangle) (position : Fin 3) :
    Chart.coordinates (Spatial.firstEdge owner positions index) (Spatial.secondEdge owner positions index)
      (triangle.edgeVectorAt position) = Spatial.edge positions (⟨index, position⟩ : Corner owner) := by
  have cases : position = 0 ∨ position = 1 ∨ position = 2 := by
    have bound := position.isLt
    by_cases zero : position.val = 0
    · exact .inl (Fin.ext zero)
    · by_cases one : position.val = 1
      · exact .inr (.inl (Fin.ext one))
      · exact .inr (.inr (Fin.ext (by omega0)))
  rcases cases with positionEq | positionEq | positionEq <;> cases positionEq
  · have localVector : triangle.edgeVectorAt 0 = ⟨1, 0⟩ :=
      triangle.first.left_eq.trans (by
        change (⟨(1 : Rational) - 0, 0 - 0⟩ : Point Rational) = ⟨1, 0⟩
        decide)
    rewrite [localVector]
    exact Chart.coordinates_first _ _
  · have localVector : triangle.edgeVectorAt 1 = ⟨-1, 1⟩ :=
      triangle.second.left_eq.trans (by
        change (⟨(0 : Rational) - 1, 1 - 0⟩ : Point Rational) = ⟨-1, 1⟩
        decide)
    rewrite [localVector]
    change Chart.coordinates
      (Vector3.displacement (positions ((⟨index, 0⟩ : Corner owner).vertex))
        (positions ((⟨index, 1⟩ : Corner owner).vertex)))
      (Vector3.displacement (positions ((⟨index, 0⟩ : Corner owner).vertex))
        (positions ((⟨index, 2⟩ : Corner owner).vertex))) ⟨-1, 1⟩ =
      Vector3.displacement (positions ((⟨index, 1⟩ : Corner owner).vertex))
        (positions ((⟨index, 2⟩ : Corner owner).vertex))
    apply Vector3.ext <;> unfold Chart.coordinates Vector3.displacement Vector3.add Vector3.scale <;> ring1
  · have localVector : triangle.edgeVectorAt 2 = ⟨0, -1⟩ :=
      triangle.third.left_eq.trans (by
        change (⟨(0 : Rational) - 0, 0 - 1⟩ : Point Rational) = ⟨0, -1⟩
        decide)
    rewrite [localVector]
    change Chart.coordinates
      (Vector3.displacement (positions ((⟨index, 0⟩ : Corner owner).vertex))
        (positions ((⟨index, 1⟩ : Corner owner).vertex)))
      (Vector3.displacement (positions ((⟨index, 0⟩ : Corner owner).vertex))
        (positions ((⟨index, 2⟩ : Corner owner).vertex))) ⟨0, -1⟩ =
      Vector3.displacement (positions ((⟨index, 2⟩ : Corner owner).vertex))
        (positions ((⟨index, 0⟩ : Corner owner).vertex))
    apply Vector3.ext <;> unfold Chart.coordinates Vector3.displacement Vector3.add Vector3.scale <;> ring1

/-- The same retained spatial face input reads each quadrance at its actual original global edge endpoints. -/
theorem ofSpatial_quadrance {vertexCount faceCount : Nat} (owner : Stokes.Triangulation vertexCount faceCount)
    (positions : VectorData (Vector3 Rational) vertexCount) (index : Fin faceCount)
    (chart : Chart (Spatial.firstEdge owner positions index) (Spatial.secondEdge owner positions index))
    {data : FaceData} (same : data = ofSpatial chart) (triangle : data.Triangle) (position : Fin 3) :
    data.form.quadrance (triangle.edgeVectorAt position) =
      (Spatial.edge positions (⟨index, position⟩ : Corner owner)).quadrance := by
  cases same
  exact (chart.quadrance_readback (triangle.edgeVectorAt position)).trans
    (congrArg Vector3.quadrance (ofSpatial_edgeVector owner positions index chart triangle position))

end FaceData

namespace Face

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {index : Fin faceCount} {first second : Vector3 Rational}

/-- Adopt the original positive spatial chart and the supplied exact original local corner-dissection cache. -/
@[expose] def ofSpatial (chart : Chart first second)
    (triangle : Dissection chart.form ⟨0, 0⟩ ⟨1, 0⟩ ⟨0, 1⟩) : Face owner index (FaceData.ofSpatial chart) :=
  ofTriangle chart.positive (FaceData.ofSpatial_oriented chart) triangle

/-- Spatial adoption retains the same supplied original dissection rather than rebuilding its corner caches. -/
theorem ofSpatial_triangle (chart : Chart first second)
    (triangle : Dissection chart.form ⟨0, 0⟩ ⟨1, 0⟩ ⟨0, 1⟩) :
    (ofSpatial (owner := owner) (index := index) chart triangle).triangle = triangle := rfl

/-- Every adopted retained edge quadrance equals that same original vector's actual spatial quadrance. -/
theorem ofSpatial_quadrance (chart : Chart first second)
    (triangle : Dissection chart.form ⟨0, 0⟩ ⟨1, 0⟩ ⟨0, 1⟩) (position : Fin 3) :
    (ofSpatial (owner := owner) (index := index) chart triangle).quadrances position =
      (Chart.coordinates first second (triangle.edgeVectorAt position)).quadrance :=
  ((ofSpatial chart triangle).quadrance_eq position).trans
    (chart.quadrance_readback (triangle.edgeVectorAt position))

end Face

end Purelib.Geometry.Surfaces.Triangulation
