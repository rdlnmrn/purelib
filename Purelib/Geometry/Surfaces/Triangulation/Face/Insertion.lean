module

import Purelib.Geometry.Triangles.InteriorPoint
import Purelib.Geometry.Triangles.Containment

public import Purelib.Geometry.Surfaces.Triangulation.Face.Cache
public import Purelib.Geometry.Triangles.Metric.Insertion
public import Purelib.Topology.Surface.Triangulation.Insertion
public import Purelib.Data.Fin.Cases
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Point.Vector
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Actual metric face insertion with retained old quadrances

Three children adopt one retained interior point and one computed local
triangle subdivision. Old outgoing quadrances execute the original face
cache. The three new radial quadrances are computed once and reused at their
two actual oriented occurrences.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation

open Purelib.Geometry
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.Geometry.Triangles (InteriorPoint)
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Topology
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner)
open Purelib.Topology.Surface.Triangulation.Insertion (children)
open Purelib.Data.Fin
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)

namespace FaceData

/-- Retain one child chart with the original form, its original outgoing edge and the same inserted point. -/
@[expose] def child (original : FaceData) (point : Point Rational) (position : Fin 3) : FaceData :=
  { form := original.form
    points := .cons (original.points position)
      (.cons (original.points (Corner.nextPosition position)) (.cons point .nil)) }

/-- Every child keeps the same exact original Gram form. -/
theorem child_form (original : FaceData) (point : Point Rational) (position : Fin 3) :
    (child original point position).form = original.form := rfl

/-- The first child coordinate is the same original outgoing endpoint at that source position. -/
theorem child_first (original : FaceData) (point : Point Rational) (position : Fin 3) :
    (child original point position).points 0 = original.points position := rfl

/-- The second child coordinate is the same original following endpoint. -/
theorem child_second (original : FaceData) (point : Point Rational) (position : Fin 3) :
    (child original point position).points 1 = original.points (Corner.nextPosition position) := rfl

/-- Every child's last coordinate is the same retained inserted point. -/
theorem child_third (original : FaceData) (point : Point Rational) (position : Fin 3) :
    (child original point position).points 2 = point := rfl

end FaceData

namespace Face

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {index : Fin faceCount} {data : FaceData}

set_option genInjectivity false in
/-- A retained actual face insertion keeps its original face and child triangles.

The three new radial quadrances have one shared retained bank. -/
structure Insertion (original : Face owner index data)
    (interior : InteriorPoint (data.points 0) (data.points 1) (data.points 2)) where
  /-- The three actual child corner banks keep the exact original dissection as their parent. -/
  triangles : Triangles.Metric.Insertion original.triangle interior
  /-- The three new radial quadrances are retained once in their appended cell order. -/
  radialQuadrances : VectorData Rational 3
  /-- Every shared radial value reads its actual outgoing original endpoint and the same retained point. -/
  radial_eq : ∀ position, radialQuadrances position = data.form.quadrance
    (displacement (data.points (Corner.nextPosition position)) interior.point)

constructive_injectivity Insertion

namespace Insertion

variable {original : Face owner index data}
  {interior : InteriorPoint (data.points 0) (data.points 1) (data.points 2)}

/-- Compute the actual child triangle banks and three radial quadrances once from the original cached face. -/
@[expose] def ofInterior (original : Face owner index data)
    (interior : InteriorPoint (data.points 0) (data.points 1) (data.points 2)) : Insertion original interior :=
  let triangles := Triangles.Metric.Insertion.ofInterior original.positive original.triangle interior
  let radialQuadrances := vectorOfFn (fun position => data.form.quadrance
    (displacement (data.points (Corner.nextPosition position)) interior.point))
  ⟨triangles, radialQuadrances, vectorOfFn_apply (fun position => data.form.quadrance
    (displacement (data.points (Corner.nextPosition position)) interior.point))⟩

/-- Read the actual retained child triangle at its same bounded original-edge position. -/
@[expose] def triangle (value : Insertion original interior) (position : Fin 3) :
    (data.child interior.point position).Triangle :=
  if zero : position = 0 then by cases zero; exact value.triangles.first
  else if one : position = 1 then by cases one; exact value.triangles.second
  else by
    have two : position = 2 := by
      rcases Cases.three position with first | second | third
      · exact False.elim (zero first)
      · exact False.elim (one second)
      · exact third
    cases two
    exact value.triangles.third

/-- Every actual retained child chart has positive orientation derived from its own cached first corner. -/
theorem oriented (value : Insertion original interior) (position : Fin 3) :
    0 < (data.child interior.point position).area := by
  have orientation := (value.triangle position).first.oriented
  rewrite [(value.triangle position).first.turn_readback] at orientation
  exact orientation

/-- Each child bank adopts the original cached outgoing quadrance and the same shared two radial values. -/
@[expose] def quadrances (value : Insertion original interior) (position : Fin 3) : VectorData Rational 3 :=
  .cons (original.quadrances position) (.cons (value.radialQuadrances position)
    (.cons (value.radialQuadrances (Corner.previousPosition position)) .nil))

/-- The adopted child quadrances read their actual coordinate edges, including reversal of the incoming radial cell. -/
theorem quadrances_readback (value : Insertion original interior) (position edge : Fin 3) :
    value.quadrances position edge = (data.child interior.point position).form.quadrance
      (displacement ((data.child interior.point position).points edge)
        ((data.child interior.point position).points (Corner.nextPosition edge))) := by
  rcases Cases.three edge with edge | edge | edge <;> cases edge
  · change original.quadrances position = data.form.quadrance
      (displacement (data.points position) (data.points (Corner.nextPosition position)))
    exact original.quadrance_readback position
  · change value.radialQuadrances position = data.form.quadrance
      (displacement (data.points (Corner.nextPosition position)) interior.point)
    exact value.radial_eq position
  · change value.radialQuadrances (Corner.previousPosition position) = data.form.quadrance
      (displacement interior.point (data.points position))
    rewrite [value.radial_eq, Corner.next_previous_position]
    exact data.form.quadrance_displacement_comm _ _

/-- The adopted child quadrances agree with the actual same retained child triangle vectors. -/
theorem quadrance_eq (value : Insertion original interior) (position edge : Fin 3) :
    value.quadrances position edge =
      (data.child interior.point position).form.quadrance ((value.triangle position).edgeVectorAt edge) := by
  let child : Face owner index (data.child interior.point position) :=
    Face.ofTriangle original.positive (value.oriented position) (value.triangle position)
  exact (value.quadrances_readback position edge).trans
    ((child.quadrance_readback edge).symm.trans (child.quadrance_eq edge))

/-- Construct an actual certified child face using its retained triangle, original edge cache and shared radial caches.

The target face equality binds the target's ordered vertex occurrences to
this exact original face and child position. Its new direction bank consumes
the retained child triangle; no quadrance is recomputed.
-/
@[expose] def face {targetFaceCount : Nat} (value : Insertion original interior)
    (target : Stokes.Triangulation (vertexCount + 1) targetFaceCount) (targetIndex : Fin targetFaceCount)
    (position : Fin 3)
    (_face_eq : target.faces targetIndex = children (owner.faces index) position) :
    Face target targetIndex (data.child interior.point position) :=
  let triangle := value.triangle position
  let directions := vectorOfFn triangle.directionAt
  Face.ofCaches original.positive (value.oriented position) triangle directions
    (vectorOfFn_apply triangle.directionAt) (value.quadrances position) (value.quadrance_eq position)

/-- Read one actual cached child corner in the exact original Gram parameter. -/
@[expose] def cornerTurn (value : Insertion original interior) (position corner : Fin 3) :
    Lifted data.form.determinant :=
  Lifted.positiveTurn original.positive.2 ((value.triangle position).directionAt corner)

/-- Every constructed child face evaluates its same actual retained child corner. -/
theorem face_cornerTurn {targetFaceCount : Nat} (value : Insertion original interior)
    (target : Stokes.Triangulation (vertexCount + 1) targetFaceCount) (targetIndex : Fin targetFaceCount)
    (position : Fin 3)
    (face_eq : target.faces targetIndex = children (owner.faces index) position)
    (corner : Fin 3) :
    (value.face target targetIndex position face_eq).cornerTurn corner = value.cornerTurn position corner := by
  unfold Face.cornerTurn
  rewrite [(value.face target targetIndex position face_eq).direction_eq]
  rfl

/-- Two actual child sectors preserve the exact original cached corner and its complete winding. -/
theorem corner_split (value : Insertion original interior) (position : Fin 3) :
    Lifted.compose (value.cornerTurn position 0)
      (value.cornerTurn (Corner.previousPosition position) 1) = original.cornerTurn position := by
  rcases Cases.three position with position | position | position <;> cases position
  · rewrite [original.cornerTurn_first]
    exact value.triangles.first_corner original.positive
  · rewrite [original.cornerTurn_second]
    exact value.triangles.second_corner original.positive
  · rewrite [original.cornerTurn_third]
    exact value.triangles.third_corner original.positive

/-- The three actual cached child sectors at the inserted point sum to one full turn. -/
theorem interior_sum (value : Insertion original interior) :
    Lifted.compose
      (Lifted.compose (value.cornerTurn 0 2) (value.cornerTurn 1 2))
      (value.cornerTurn 2 2) = Lifted.fullTurn original.positive.2 :=
  value.triangles.interiorSum_eq_fullTurn original.positive

/-- The actual child's old outgoing edge executes the exact retained original quadrance at its original position. -/
theorem face_original_quadrance {targetFaceCount : Nat} (value : Insertion original interior)
    (target : Stokes.Triangulation (vertexCount + 1) targetFaceCount) (targetIndex : Fin targetFaceCount)
    (position : Fin 3)
    (face_eq : target.faces targetIndex = children (owner.faces index) position) :
    (value.face target targetIndex position face_eq).quadrances 0 = original.quadrances position := rfl

/-- The actual child's outgoing radial edge executes its same retained appended-cell quadrance. -/
theorem face_radial_quadrance {targetFaceCount : Nat} (value : Insertion original interior)
    (target : Stokes.Triangulation (vertexCount + 1) targetFaceCount) (targetIndex : Fin targetFaceCount)
    (position : Fin 3)
    (face_eq : target.faces targetIndex = children (owner.faces index) position) :
    (value.face target targetIndex position face_eq).quadrances 1 = value.radialQuadrances position := rfl

/-- The actual child's incoming radial edge executes the same retained opposite radial-cell quadrance. -/
theorem face_previous_radial_quadrance {targetFaceCount : Nat} (value : Insertion original interior)
    (target : Stokes.Triangulation (vertexCount + 1) targetFaceCount) (targetIndex : Fin targetFaceCount)
    (position : Fin 3)
    (face_eq : target.faces targetIndex = children (owner.faces index) position) :
    (value.face target targetIndex position face_eq).quadrances 2 =
      value.radialQuadrances (Corner.previousPosition position) := rfl

end Insertion

end Face

end Purelib.Geometry.Surfaces.Triangulation

namespace Purelib.Geometry.Surfaces.Triangulation.FaceData

open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Triangles (InteriorPoint LiesOnTriangle)
open Purelib.Data.Rat.Fraction (Rational)

/-- Actual child FaceData containment is the same original numbered interior-point child membership.

Both ordered endpoints and the inserted point remain the original values.
This transports only the membership proposition; it constructs no triangle,
metric, chart or prepared face.
-/
theorem child_contains_iff (original : FaceData)
    (interior : InteriorPoint (original.points 0) (original.points 1) (original.points 2))
    (point : Point Rational) (position : Fin 3) :
    LiesOnTriangle point ((original.child interior.point position).points 0)
      ((original.child interior.point position).points 1) ((original.child interior.point position).points 2) ↔
        interior.ChildContains point position := by
  rcases (by decide : ∀ position : Fin 3, position = 0 ∨ position = 1 ∨ position = 2) position with
    rfl | rfl | rfl <;> rfl

end Purelib.Geometry.Surfaces.Triangulation.FaceData

namespace Purelib.Geometry.Surfaces.Triangulation.FaceData

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Triangles (InteriorPoint)

/-- A positive actual child witness supplies the same original closed-child selection. -/
theorem child_strict_closed (original : FaceData)
    (interior : InteriorPoint (original.points 0) (original.points 1) (original.points 2))
    (position : Fin 3) (child : InteriorPoint ((original.child interior.point position).points 0)
      ((original.child interior.point position).points 1) ((original.child interior.point position).points 2)) :
    interior.ChildContains child.point position :=
  (original.child_contains_iff interior child.point position).mp child.contains

/-- A positive actual child point has an original strict parent witness with the same point cache. -/
theorem child_strict_contains (original : FaceData)
    (interior : InteriorPoint (original.points 0) (original.points 1) (original.points 2))
    (position : Fin 3) (child : InteriorPoint ((original.child interior.point position).points 0)
      ((original.child interior.point position).points 1) ((original.child interior.point position).points 2)) :
    ∃ parent : InteriorPoint (original.points 0) (original.points 1) (original.points 2),
      parent.point = child.point := by
  rcases (by decide : ∀ position : Fin 3, position = 0 ∨ position = 1 ∨ position = 2) position with
    rfl | rfl | rfl
  · exact interior.strict_child_contains 0 child
  · exact interior.strict_child_contains 1 child
  · exact interior.strict_child_contains 2 child

/-- True parent coordinates of an actual strict child select its same original numbered occurrence. -/
theorem child_strict_index (original : FaceData)
    (interior : InteriorPoint (original.points 0) (original.points 1) (original.points 2))
    (position : Fin 3) (child : InteriorPoint ((original.child interior.point position).points 0)
      ((original.child interior.point position).points 1) ((original.child interior.point position).points 2))
    (first second third : Rational) (nonzero : original.area ≠ 0)
    (normalized : first + second + third = 1)
    (coordinatesOriginal : Point.Affine.affineCombinationThree first (original.points 0)
      second (original.points 1) third (original.points 2) = child.point) :
    interior.childIndex first second third = position := by
  rcases (by decide : ∀ position : Fin 3, position = 0 ∨ position = 1 ∨ position = 2) position with
    rfl | rfl | rfl
  · exact interior.strict_child_index 0 child first second third nonzero normalized coordinatesOriginal
  · exact interior.strict_child_index 1 child first second third nonzero normalized coordinatesOriginal
  · exact interior.strict_child_index 2 child first second third nonzero normalized coordinatesOriginal

/-- Equal actual strict-child points have the same original numbered occurrence in a nondegenerate parent. -/
theorem child_strict_unique (original : FaceData)
    (interior : InteriorPoint (original.points 0) (original.points 1) (original.points 2))
    (firstPosition lastPosition : Fin 3)
    (first : InteriorPoint ((original.child interior.point firstPosition).points 0)
      ((original.child interior.point firstPosition).points 1)
      ((original.child interior.point firstPosition).points 2))
    (last : InteriorPoint ((original.child interior.point lastPosition).points 0)
      ((original.child interior.point lastPosition).points 1)
      ((original.child interior.point lastPosition).points 2))
    (nonzero : original.area ≠ 0) (same : first.point = last.point) : firstPosition = lastPosition := by
  obtain ⟨parent, pointOriginal⟩ := original.child_strict_contains interior firstPosition first
  have coordinatesOriginal := parent.point_eq.symm.trans pointOriginal
  have initial := original.child_strict_index interior firstPosition first parent.firstWeight
    parent.secondWeight parent.thirdWeight nonzero parent.normalized coordinatesOriginal
  have terminal := original.child_strict_index interior lastPosition last parent.firstWeight
    parent.secondWeight parent.thirdWeight nonzero parent.normalized (coordinatesOriginal.trans same)
  exact initial.symm.trans terminal

end Purelib.Geometry.Surfaces.Triangulation.FaceData
