module

public import Purelib.Geometry.Surfaces.Triangulation.Face
public import Purelib.Topology.Surface.Triangulation.Corner
import Purelib.Data.Vector.Basic
import Purelib.Topology.Polygon.Stokes
import Purelib.Geometry.Plane.Point.Vector
import Purelib.Tactic.QuotientFreeOmega

/-!
# Original planar coordinate banks as intrinsic face inputs

Each local point is read at that same original face's retained global vertex
index. Materialization preserves the original three-corner order and supplied
Gram cache, without changing nominal vertices or identifying occurrences.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.FaceData

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)

/-- Materialize the original face's three global coordinate readbacks with the same supplied intrinsic Gram form.

The original triangulation, bounded face and global coordinate bank determine
the local point bank. Each retained corner uses its exact original vertex index. -/
@[expose] def ofPlanar {vertexCount faceCount : Nat} (owner : Stokes.Triangulation vertexCount faceCount)
    (positions : VectorData (Point Rational) vertexCount) (index : Fin faceCount) (form : Gram Rational) : FaceData :=
  ⟨form, vectorOfFn fun position => positions ((⟨index, position⟩ : Corner owner).vertex)⟩

/-- Every materialized face point reads its same original corner's actual global coordinate. -/
theorem ofPlanar_points {vertexCount faceCount : Nat} (owner : Stokes.Triangulation vertexCount faceCount)
    (positions : VectorData (Point Rational) vertexCount) (index : Fin faceCount) (form : Gram Rational)
    (position : Fin 3) :
    (ofPlanar owner positions index form).points position = positions ((⟨index, position⟩ : Corner owner).vertex) := by
  unfold ofPlanar
  exact vectorOfFn_apply (fun corner => positions ((⟨index, corner⟩ : Corner owner).vertex)) position

/-- The original planar face area reads the determinant of its same three global coordinates.

The ordered original face indices are unchanged. This readback concerns the
actual retained local point bank, independently of metric positivity or a
successful face preparation.
-/
theorem ofPlanar_area {vertexCount faceCount : Nat} (owner : Stokes.Triangulation vertexCount faceCount)
    (positions : VectorData (Point Rational) vertexCount) (index : Fin faceCount) (form : Gram Rational) :
    (ofPlanar owner positions index form).area =
      Point.Determinant.positionDeterminant
        (displacement (positions (owner.faces index).first) (positions (owner.faces index).second))
        (displacement (positions (owner.faces index).first) (positions (owner.faces index).third)) := by
  dsimp only [area]
  rewrite [ofPlanar_points, ofPlanar_points, ofPlanar_points]
  rfl

/-- Every supplied actual planar dissection cache reads the same original corner's outgoing global displacement. -/
theorem ofPlanar_edgeVector {vertexCount faceCount : Nat} (owner : Stokes.Triangulation vertexCount faceCount)
    (positions : VectorData (Point Rational) vertexCount) (index : Fin faceCount) (form : Gram Rational)
    (triangle : (ofPlanar owner positions index form).Triangle) (position : Fin 3) :
    triangle.edgeVectorAt position = displacement (positions ((⟨index, position⟩ : Corner owner).vertex))
      (positions ((⟨index, position⟩ : Corner owner).next.vertex)) := by
  have cases : position = 0 ∨ position = 1 ∨ position = 2 := by
    have bound := position.isLt
    by_cases zero : position.val = 0
    · exact .inl (Fin.ext zero)
    · by_cases one : position.val = 1
      · exact .inr (.inl (Fin.ext one))
      · exact .inr (.inr (Fin.ext (by omega0)))
  have firstPoint := ofPlanar_points owner positions index form 0
  have secondPoint := ofPlanar_points owner positions index form 1
  have thirdPoint := ofPlanar_points owner positions index form 2
  rcases cases with positionEq | positionEq | positionEq <;> cases positionEq
  · exact triangle.first.left_eq.trans (congrArg₂ displacement firstPoint secondPoint)
  · exact triangle.second.left_eq.trans (congrArg₂ displacement secondPoint thirdPoint)
  · exact triangle.third.left_eq.trans (congrArg₂ displacement thirdPoint firstPoint)

/-- An exact original planar-input equation transports cached edge quadrance to its actual global displacement.

The supplied dissection remains at the original input. Its exact data equation
identifies the same retained Gram form and original corner coordinate bank. -/
theorem ofPlanar_quadrance {vertexCount faceCount : Nat} (owner : Stokes.Triangulation vertexCount faceCount)
    (positions : VectorData (Point Rational) vertexCount) (index : Fin faceCount) (form : Gram Rational)
    {data : FaceData} (same : data = ofPlanar owner positions index form) (triangle : data.Triangle)
    (position : Fin 3) :
    data.form.quadrance (triangle.edgeVectorAt position) =
      form.quadrance (displacement (positions ((⟨index, position⟩ : Corner owner).vertex))
        (positions ((⟨index, position⟩ : Corner owner).next.vertex))) := by
  cases same
  rewrite [ofPlanar_edgeVector]
  rfl

end Purelib.Geometry.Surfaces.Triangulation.FaceData
