module

public import Purelib.Geometry.Surfaces.Triangulation.Face
public import Purelib.Geometry.Triangles.Metric.Reversal
public import Purelib.Topology.Polygon.Stokes.OrientedTriangle
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Data.Vector.Basic
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Reversal of original retained metric faces

An admitted positive reversal combines chart reflection with the reversed
cyclic vertex order. Its target topology face is supplied explicitly with
the exact original reversed-parent equation. Original normalized directions
and edge quadrances are adopted in their corresponding occurrence orders.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation

open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Metric
open Purelib.Geometry.Plane.Point.Vector (transform opposite displacement)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Triangles
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Topology.Polygon
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)

namespace FaceData

/-- Reflect the original chart and read its original coordinate bank in reversed cyclic order. -/
@[expose] def reflectedReverse (data : FaceData) : FaceData :=
  { form := data.form.reflected
    points := vectorOfFn (fun position =>
      transform Reflection.map.matrix (data.points (Metric.Dissection.reversedCorner position))) }

/-- The actual reversed coordinate bank is the reflected image of the same original selected vertex occurrence. -/
theorem reflectedReverse_point (data : FaceData) (position : Fin 3) :
    data.reflectedReverse.points position =
      transform Reflection.map.matrix (data.points (Metric.Dissection.reversedCorner position)) := by
  dsimp only [reflectedReverse]
  exact vectorOfFn_apply _ position

/-- Reflection combined with cyclic reversal preserves the original positive coordinate area. -/
theorem reflectedReverse_area (data : FaceData) : data.reflectedReverse.area = data.area := by
  unfold area
  rewrite [data.reflectedReverse_point 0, data.reflectedReverse_point 1, data.reflectedReverse_point 2]
  change positionDeterminant
    (displacement (transform Reflection.map.matrix (data.points 0)) (transform Reflection.map.matrix (data.points 2)))
    (displacement (transform Reflection.map.matrix (data.points 0))
      (transform Reflection.map.matrix (data.points 1))) = _
  rewrite [Point.Vector.transform_displacement, Point.Vector.transform_displacement,
    Reflection.determinant, Metric.determinant_reverse, neg_neg]
  rfl

end FaceData

namespace Face

variable {vertexCount faceCount targetFaceCount : Nat}
variable {owner : Stokes.Triangulation vertexCount faceCount} {index : Fin faceCount} {data : FaceData}

set_option genInjectivity false in
/-- An admitted reflected reversal retaining its original face and exact target topology-face relation.

The target uses the derived reflected chart and reversed coordinate bank.
Its actual directions and edge quadrances correspond to the retained original
corner and edge occurrences; no unchanged cyclic topology owner is asserted.
-/
structure Reversal (original : Face owner index data)
    (targetOwner : Stokes.Triangulation vertexCount targetFaceCount) (targetIndex : Fin targetFaceCount) where
  /-- The actual target topology face is the cyclic reversal of this same original topology face. -/
  parent_eq : targetOwner.faces targetIndex = (owner.faces index).reverse
  /-- The actual positively admitted target face in its derived reflected chart. -/
  face : Face targetOwner targetIndex data.reflectedReverse
  /-- Every target direction reads the original cache at the same reversed corner occurrence. -/
  direction_eq : ∀ position, face.directions position = original.directions (Metric.Dissection.reversedCorner position)
  /-- Every target edge quadrance reads the original cache at the same opposite boundary occurrence. -/
  quadrance_eq : ∀ position, face.quadrances position = original.quadrances (Metric.Dissection.reversedEdge position)

constructive_injectivity Reversal

namespace Reversal

/-- Adopt the original triangle and materialized face caches in an explicitly supplied reversed target topology face. -/
@[expose] def ofFace (original : Face owner index data)
    (targetOwner : Stokes.Triangulation vertexCount targetFaceCount) (targetIndex : Fin targetFaceCount)
    (parent_eq : targetOwner.faces targetIndex = (owner.faces index).reverse) :
    Reversal original targetOwner targetIndex :=
  let triangle : data.reflectedReverse.Triangle := original.triangle.reflectedReverse original.positive
  let directions := vectorOfFn (fun position => original.directions (Metric.Dissection.reversedCorner position))
  let quadrances := vectorOfFn (fun position => original.quadrances (Metric.Dissection.reversedEdge position))
  let face : Face targetOwner targetIndex data.reflectedReverse :=
    { positive := data.form.reflected_positive original.positive
      oriented := data.reflectedReverse_area.symm ▸ original.oriented
      triangle, directions
      direction_eq := fun position => (vectorOfFn_apply _ position).trans
        ((original.direction_eq (Metric.Dissection.reversedCorner position)).trans
          (original.triangle.reflectedReverse_directionAt original.positive position).symm)
      quadrances
      quadrance_eq := by
        intro position
        rewrite [vectorOfFn_apply]
        have old := original.quadrance_eq (Metric.Dissection.reversedEdge position)
        have edge := original.triangle.reflectedReverse_edgeVectorAt original.positive position
        change original.quadrances (Metric.Dissection.reversedEdge position) =
          data.form.reflected.quadrance ((original.triangle.reflectedReverse original.positive).edgeVectorAt position)
        have half := data.form.reflected.quadrance_halfTurn
          (transform Reflection.map.matrix (original.triangle.edgeVectorAt (Metric.Dissection.reversedEdge position)))
        change data.form.reflected.quadrance
            (opposite (transform Reflection.map.matrix
              (original.triangle.edgeVectorAt (Metric.Dissection.reversedEdge position)))) = _ at half
        exact old.trans ((data.form.reflected_quadrance _).symm.trans
          (half.symm.trans (congrArg data.form.reflected.quadrance edge.symm))) }
  ⟨parent_eq, face, fun position => by
    change directions position = original.directions (Metric.Dissection.reversedCorner position)
    exact vectorOfFn_apply _ position, fun position => by
    change quadrances position = original.quadrances (Metric.Dissection.reversedEdge position)
    exact vectorOfFn_apply _ position⟩

/-- The signed unchanged-chart view adopts the same original face's triangle and existing direction cache. -/
@[expose] def signed (original : Face owner index data) : Metric.Dissection.Reversal data.form original.positive
    (data.points 0) (data.points 1) (data.points 2) :=
  Metric.Dissection.Reversal.ofDirections original.positive original.triangle original.directions original.direction_eq

/-- The admitted reflected target's actual corner lift is the original cached lift at the reversed occurrence. -/
theorem cornerTurn {original : Face owner index data}
    {targetOwner : Stokes.Triangulation vertexCount targetFaceCount} {targetIndex : Fin targetFaceCount}
    (value : Reversal original targetOwner targetIndex) (position : Fin 3) :
    value.face.cornerTurn position = original.cornerTurn (Metric.Dissection.reversedCorner position) := by
  unfold Face.cornerTurn
  rewrite [value.direction_eq position]
  rfl

end Reversal

end Face

end Purelib.Geometry.Surfaces.Triangulation
