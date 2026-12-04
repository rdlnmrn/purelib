module

public import Purelib.Geometry.Surfaces.Triangulation.Face
public import Purelib.Geometry.Rational.Plane.Turn.Lifted.Parameter
import Purelib.Data.Vector.Basic
public import Purelib.Topology.Polygon.Stokes.Relabeling

/-!
# Adoption and original-parent transport of retained metric face caches

Exact cache readbacks uniquely determine a face's executable data. Adoption
keeps the supplied triangle, direction and quadrance banks. A certified
original-face transport changes nominal indices while executing those same
original caches.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Face

open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Triangles.Metric (Dissection)
open Purelib.Topology.Polygon
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vector_ext)
open Purelib.Data.Rat.Fraction (Rational)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {index : Fin faceCount} {data : FaceData}

/-- Adopt exact supplied triangle, direction and quadrance banks using their original readback certificates. -/
@[expose] def ofCaches (positive : data.form.Positive) (oriented : 0 < data.area) (triangle : data.Triangle)
    (directions : VectorData (Direction data.form.determinant) 3)
    (direction_eq : ∀ position, directions position = triangle.directionAt position)
    (quadrances : VectorData Rational 3)
    (quadrance_eq : ∀ position, quadrances position = data.form.quadrance (triangle.edgeVectorAt position)) :
    Face owner index data :=
  ⟨positive, oriented, triangle, directions, direction_eq, quadrances, quadrance_eq⟩

/-- Faces at the same exact nominal parent, index and supplied data have uniquely determined executable caches. -/
theorem unique (first second : Face owner index data) : first = second := by
  cases first with
  | mk positive oriented triangle directions direction_eq quadrances quadrance_eq =>
      cases second with
      | mk otherPositive otherOriented otherTriangle otherDirections otherDirection_eq
          otherQuadrances otherQuadrance_eq =>
          have triangleSame := Dissection.unique triangle otherTriangle
          cases triangleSame
          have directionsSame := vector_ext (fun position =>
            (direction_eq position).trans (otherDirection_eq position).symm)
          cases directionsSame
          have quadrancesSame := vector_ext (fun position =>
            (quadrance_eq position).trans (otherQuadrance_eq position).symm)
          cases quadrancesSame
          rfl

/-- The actual original face procedure returns the supplied retained face when its exact readbacks certify admission. -/
theorem prepare_of_face (face : Face owner index data) : prepare owner index data = .face face := by
  rewrite [prepare_of_conditions face.positive face.oriented]
  exact congrArg Preparation.face (unique _ face)

/-- Transport a retained face along equality of its same supplied input data.

The nominal owner and face index stay fixed. Equality transport executes the
same retained face and all of its original cached fields. -/
@[expose] def castData {targetData : FaceData} (same : data = targetData) (original : Face owner index data) :
    Face owner index targetData := same ▸ original

/-- Input-data transport executes the same original quadrance bank. -/
theorem castData_quadrances {targetData : FaceData} (same : data = targetData) (original : Face owner index data) :
    (castData same original).quadrances = original.quadrances := by
  cases same
  rfl

/-- Input-data transport retains the same actual dissection through its exact dependent data equality. -/
theorem castData_triangle {targetData : FaceData} (same : data = targetData) (original : Face owner index data) :
    HEq (castData same original).triangle original.triangle := by
  cases same
  rfl

/-- Input-data transport retains the same direction bank through its exact determinant equality. -/
theorem castData_directions {targetData : FaceData} (same : data = targetData) (original : Face owner index data) :
    HEq (castData same original).directions original.directions := by
  cases same
  rfl

/-- Input-data transport preserves the actual cached corner in its same common parameter.

The source determinant index is transported along the exact input equality;
the original parameter map and corner cache remain unchanged. -/
theorem castData_transport_corner {targetData : FaceData} {parameter : Rational}
    (same : data = targetData) (original : Face owner index data)
    (change : Pair.ParameterMap Rational data.form.determinant parameter)
    (factor_positive : 0 < change.factor) (parameter_positive : 0 < parameter) (position : Fin 3) :
    Lifted.transport (Pair.ParameterMap.castSource (congrArg (fun input => input.form.determinant) same) change)
        (by rewrite [Pair.ParameterMap.castSource_factor]; exact factor_positive) parameter_positive
        ((castData same original).cornerTurn position) =
      Lifted.transport change factor_positive parameter_positive (original.cornerTurn position) := by
  cases same
  rfl

/-- Transport a face through an actual certified original-face map, adopting all original executable caches.

The equality retains the original owner and bounded face index and the actual
ordered vertex map. Triangle, directions and quadrances are consumed directly
from that same original face; none is recomputed.
-/
@[expose] def reindex {targetVertexCount targetFaceCount : Nat}
    (target : Stokes.Triangulation targetVertexCount targetFaceCount) (targetIndex : Fin targetFaceCount)
    (vertices : Fin vertexCount → Fin targetVertexCount)
    (_face_eq : target.faces targetIndex = (owner.faces index).map vertices) (original : Face owner index data) :
    Face target targetIndex data :=
  ⟨original.positive, original.oriented, original.triangle, original.directions, original.direction_eq,
    original.quadrances, original.quadrance_eq⟩

/-- Original-parent transport executes the exact original dissection cache. -/
theorem reindex_triangle {targetVertexCount targetFaceCount : Nat}
    (target : Stokes.Triangulation targetVertexCount targetFaceCount) (targetIndex : Fin targetFaceCount)
    (vertices : Fin vertexCount → Fin targetVertexCount)
    (face_eq : target.faces targetIndex = (owner.faces index).map vertices) (original : Face owner index data) :
    (reindex target targetIndex vertices face_eq original).triangle = original.triangle := rfl

/-- Original-parent transport executes the exact original direction bank. -/
theorem reindex_directions {targetVertexCount targetFaceCount : Nat}
    (target : Stokes.Triangulation targetVertexCount targetFaceCount) (targetIndex : Fin targetFaceCount)
    (vertices : Fin vertexCount → Fin targetVertexCount)
    (face_eq : target.faces targetIndex = (owner.faces index).map vertices) (original : Face owner index data) :
    (reindex target targetIndex vertices face_eq original).directions = original.directions := rfl

/-- Original-parent transport executes the exact original quadrance bank. -/
theorem reindex_quadrances {targetVertexCount targetFaceCount : Nat}
    (target : Stokes.Triangulation targetVertexCount targetFaceCount) (targetIndex : Fin targetFaceCount)
    (vertices : Fin vertexCount → Fin targetVertexCount)
    (face_eq : target.faces targetIndex = (owner.faces index).map vertices) (original : Face owner index data) :
    (reindex target targetIndex vertices face_eq original).quadrances = original.quadrances := rfl

/-- Original-parent transport executes the same complete original cached lifted corner. -/
theorem reindex_cornerTurn {targetVertexCount targetFaceCount : Nat}
    (target : Stokes.Triangulation targetVertexCount targetFaceCount) (targetIndex : Fin targetFaceCount)
    (vertices : Fin vertexCount → Fin targetVertexCount)
    (face_eq : target.faces targetIndex = (owner.faces index).map vertices)
    (original : Face owner index data) (position : Fin 3) :
    (reindex target targetIndex vertices face_eq original).cornerTurn position = original.cornerTurn position := rfl

end Purelib.Geometry.Surfaces.Triangulation.Face
