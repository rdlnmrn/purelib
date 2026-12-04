module

import Purelib.Geometry.Triangles.InteriorPoint

import Purelib.Geometry.Plane.Point.Segment
import Purelib.Geometry.Triangles.Containment

public import Purelib.Geometry.Surfaces.Triangulation.Face.Cache
public import Purelib.Geometry.Surfaces.Triangulation.Face.Sector
public import Purelib.Geometry.Triangles.Metric.EdgeSplit
public import Purelib.Geometry.Triangles.Metric.Reversal
public import Purelib.Topology.Surface.Triangulation.EdgeSplit.Incidence
public import Purelib.Data.Fin.Cases
import Purelib.Data.Vector.Basic
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Actual metric face-edge splitting at original corner positions

The requested original corner selects a cyclic view of the unchanged original
triangle caches. Its two children share one retained radial quadrance. Their
boundary quadrances use the exact original edge cache and the two squared
interpolation factors; the other original edge caches are adopted directly.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation

open Purelib.Geometry
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner)
open Purelib.Topology.Surface.Triangulation.EdgeSplit (children)
open Purelib.Data.Fin
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)

namespace FaceData

/-- A child chart retains the original selected edge endpoints, opposite coordinate, metric and interpolation point. -/
@[expose] def edgeChild (original : FaceData) (position : Fin 3) (point : Point Rational)
    (half : Fin 2) : FaceData :=
  { form := original.form
    points := if half.val = 0 then
      .cons (original.points position) (.cons point (.cons (original.points (Corner.previousPosition position)) .nil))
    else .cons point (.cons (original.points (Corner.nextPosition position))
      (.cons (original.points (Corner.previousPosition position)) .nil)) }

end FaceData

namespace Face

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount (faceCount + 1)}
  {index : Fin (faceCount + 1)} {data : FaceData}

/-- Read the unchanged original corner banks in cyclic order beginning at the requested original position. -/
@[expose] def edgeTriangle (original : Face owner index data) (position : Fin 3) :
    Triangles.Metric.Dissection data.form (data.points position)
      (data.points (Corner.nextPosition position)) (data.points (Corner.previousPosition position)) :=
  if zero : position = 0 then by cases zero; exact original.triangle
  else if one : position = 1 then by cases one; exact original.triangle.cycle original.positive
  else by
    have two : position = 2 := by
      rcases Cases.three position with first | second | third
      · exact False.elim (zero first)
      · exact False.elim (one second)
      · exact third
    cases two
    exact (original.triangle.cycle original.positive).cycle original.positive

/-- Each cyclic view consumes the same exact original cached corner direction at the corresponding original position. -/
theorem edgeTriangle_cornerTurn (original : Face owner index data) (position corner : Fin 3) :
    Lifted.positiveTurn original.positive.2 ((original.edgeTriangle position).directionAt corner) =
      original.cornerTurn (if corner.val = 0 then position else if corner.val = 1 then
        Corner.nextPosition position else Corner.previousPosition position) := by
  unfold cornerTurn
  rewrite [original.direction_eq]
  rcases Cases.three position with position | position | position <;> cases position
  all_goals rcases Cases.three corner with corner | corner | corner <;> cases corner <;> rfl

/-- A cyclic triangle view retains the exact original cached sector at its corresponding original position. -/
theorem edgeTriangle_sector (original : Face owner index data) (position corner : Fin 3) :
    (original.edgeTriangle position).sector corner =
      original.sector (if corner.val = 0 then position else if corner.val = 1 then
        Corner.nextPosition position else Corner.previousPosition position) := by
  rcases Cases.three position with position | position | position <;> cases position
  all_goals rcases Cases.three corner with corner | corner | corner <;> cases corner <;> rfl

set_option genInjectivity false in
/-- An actual face-edge split retains its unchanged original face, requested corner and shared new quadrances.

Its children adopt a cyclic view of the original triangle caches and use the
same original edge quadrance with the two retained interpolation factors.
-/
structure EdgeSplit (original : Face owner index data) (position : Fin 3)
    (edge : Point.SegmentPoint (data.points position) (data.points (Corner.nextPosition position))) where
  /-- The actual two child banks retain the original cyclic dissection as their parent. -/
  triangles : Triangles.Metric.EdgeSplit (original.edgeTriangle position) edge
  /-- Both boundary portions retain their quadrances once. -/
  halfQuadrances : VectorData Rational 2
  /-- Each boundary portion is the same original cached quadrance times its squared interpolation factor. -/
  half_eq : ∀ half, halfQuadrances half =
    (if half.val = 0 then edge.fraction else 1 - edge.fraction) ^ 2 * original.quadrances position
  /-- The radial quadrance is shared by its two actual oriented occurrences. -/
  radialQuadrance : Rational
  /-- The shared radial value reads the retained interpolation point and original opposite coordinate. -/
  radial_eq : radialQuadrance = data.form.quadrance
    (displacement edge.point (data.points (Corner.previousPosition position)))

constructive_injectivity EdgeSplit

namespace EdgeSplit

variable {original : Face owner index data} {position : Fin 3}
  {edge : Point.SegmentPoint (data.points position) (data.points (Corner.nextPosition position))}

/-- Compute both actual child banks and shared new quadrances once while adopting the original edge cache. -/
@[expose] def ofSegment (original : Face owner index data) (position : Fin 3)
    (edge : Point.SegmentPoint (data.points position) (data.points (Corner.nextPosition position))) :
    EdgeSplit original position edge :=
  let triangles := Triangles.Metric.EdgeSplit.ofSegment original.positive (original.edgeTriangle position) edge
  let halfQuadrances := vectorOfFn (fun half : Fin 2 =>
    (if half.val = 0 then edge.fraction else 1 - edge.fraction) ^ 2 * original.quadrances position)
  let radialQuadrance := data.form.quadrance
    (displacement edge.point (data.points (Corner.previousPosition position)))
  ⟨triangles, halfQuadrances, vectorOfFn_apply _, radialQuadrance, rfl⟩

/-- Select an actual retained child dissection at its same bounded boundary-half position. -/
@[expose] def triangle (value : EdgeSplit original position edge) (half : Fin 2) :
    (data.edgeChild position edge.point half).Triangle :=
  if zero : half = 0 then by cases zero; exact value.triangles.first
  else by
    have one : half = 1 := by
      rcases (by decide : ∀ selected : Fin 2, selected = 0 ∨ selected = 1) half with first | second
      · exact False.elim (zero first)
      · exact second
    cases one
    exact value.triangles.second

/-- Every actual child chart has positive orientation from its retained first corner. -/
theorem oriented (value : EdgeSplit original position edge) (half : Fin 2) :
    0 < (data.edgeChild position edge.point half).area := by
  have orientation := (value.triangle half).first.oriented
  rewrite [(value.triangle half).first.turn_readback] at orientation
  exact orientation

/-- Each actual child adopts its original unsplit edge cache and the same shared new edge caches. -/
@[expose] def quadrances (value : EdgeSplit original position edge) (half : Fin 2) : VectorData Rational 3 :=
  if half.val = 0 then .cons (value.halfQuadrances 0)
    (.cons value.radialQuadrance (.cons (original.quadrances (Corner.previousPosition position)) .nil))
  else .cons (value.halfQuadrances 1)
    (.cons (original.quadrances (Corner.nextPosition position)) (.cons value.radialQuadrance .nil))

/-- The retained boundary portion quadrances read the actual coordinate displacements in the original metric. -/
theorem half_readback (value : EdgeSplit original position edge) (half : Fin 2) :
    value.halfQuadrances half = data.form.quadrance
      (displacement ((data.edgeChild position edge.point half).points 0)
        ((data.edgeChild position edge.point half).points 1)) := by
  rewrite [value.half_eq half, original.quadrance_readback position]
  rcases (by decide : ∀ selected : Fin 2, selected = 0 ∨ selected = 1) half with first | second
  · cases first
    change edge.fraction ^ 2 * data.form.quadrance
      (displacement (data.points position) (data.points (Corner.nextPosition position))) =
        data.form.quadrance (displacement (data.points position) edge.point)
    rewrite [edge.first_displacement, data.form.quadrance_scale]
    rfl
  · cases second
    change (1 - edge.fraction) ^ 2 * data.form.quadrance
      (displacement (data.points position) (data.points (Corner.nextPosition position))) =
        data.form.quadrance (displacement edge.point (data.points (Corner.nextPosition position)))
    rewrite [data.form.quadrance_displacement_comm edge.point, edge.second_displacement,
      data.form.quadrance_scale, data.form.quadrance_displacement_comm
        (data.points (Corner.nextPosition position)) (data.points position)]
    rfl

/-- Each adopted quadrance reads the actual child edge, including both occurrences of the shared radial cell. -/
theorem quadrances_readback (value : EdgeSplit original position edge) (half : Fin 2) (corner : Fin 3) :
    value.quadrances half corner = (data.edgeChild position edge.point half).form.quadrance
      (displacement ((data.edgeChild position edge.point half).points corner)
        ((data.edgeChild position edge.point half).points (Corner.nextPosition corner))) := by
  rcases (by decide : ∀ selected : Fin 2, selected = 0 ∨ selected = 1) half with half | half <;> cases half
  · rcases Cases.three corner with corner | corner | corner <;> cases corner
    · exact value.half_readback 0
    · exact value.radial_eq
    · change original.quadrances (Corner.previousPosition position) = data.form.quadrance
        (displacement (data.points (Corner.previousPosition position)) (data.points position))
      rewrite [original.quadrance_readback, Corner.next_previous_position]
      rfl
  · rcases Cases.three corner with corner | corner | corner <;> cases corner
    · exact value.half_readback 1
    · change original.quadrances (Corner.nextPosition position) = data.form.quadrance
        (displacement (data.points (Corner.nextPosition position)) (data.points (Corner.previousPosition position)))
      rewrite [original.quadrance_readback, Corner.next_next_position]
      rfl
    · change value.radialQuadrance = data.form.quadrance
        (displacement (data.points (Corner.previousPosition position)) edge.point)
      exact value.radial_eq.trans (data.form.quadrance_displacement_comm _ _)

/-- The adopted quadrances agree with the actual retained child vectors. -/
theorem quadrance_eq (value : EdgeSplit original position edge) (half : Fin 2) (corner : Fin 3) :
    value.quadrances half corner = (data.edgeChild position edge.point half).form.quadrance
      ((value.triangle half).edgeVectorAt corner) := by
  let child : Face owner index (data.edgeChild position edge.point half) :=
    Face.ofTriangle original.positive (value.oriented half) (value.triangle half)
  exact (value.quadrances_readback half corner).trans
    ((child.quadrance_readback corner).symm.trans (child.quadrance_eq corner))

/-- Each actual child half-edge vector scales the same original cached axis.

The coefficient is its retained positive interpolation fraction or complement. -/
theorem triangle_halfVector (value : EdgeSplit original position edge) (half : Fin 2) :
    (value.triangle half).edgeVectorAt 0 =
      ⟨(if half.val = 0 then edge.fraction else 1 - edge.fraction) * (original.triangle.edgeVectorAt position).x,
        (if half.val = 0 then edge.fraction else 1 - edge.fraction) * (original.triangle.edgeVectorAt position).y⟩ := by
  let child : Face owner index (data.edgeChild position edge.point half) :=
    Face.ofTriangle original.positive (value.oriented half) (value.triangle half)
  have childVector := child.edgeVector_readback 0
  change (value.triangle half).edgeVectorAt 0 =
    displacement ((data.edgeChild position edge.point half).points 0)
      ((data.edgeChild position edge.point half).points 1) at childVector
  rewrite [childVector, original.edgeVector_readback]
  rcases (by decide : ∀ half : Fin 2, half = 0 ∨ half = 1) half with zero | one
  · cases zero
    change displacement (data.points position) edge.point =
      ⟨edge.fraction * (displacement (data.points position) (data.points (Corner.nextPosition position))).x,
        edge.fraction * (displacement (data.points position) (data.points (Corner.nextPosition position))).y⟩
    exact edge.first_displacement
  · cases one
    change displacement edge.point (data.points (Corner.nextPosition position)) =
      ⟨(1 - edge.fraction) * (displacement (data.points position) (data.points (Corner.nextPosition position))).x,
        (1 - edge.fraction) * (displacement (data.points position) (data.points (Corner.nextPosition position))).y⟩
    rewrite [edge.point_eq]
    apply Point.ext <;> unfold displacement Point.Affine.affineCombination <;> ring1

/-- Read the actual retained child corner in the unchanged original Gram parameter. -/
@[expose] def cornerTurn (value : EdgeSplit original position edge) (half : Fin 2) (corner : Fin 3) :
    Lifted data.form.determinant :=
  Lifted.positiveTurn original.positive.2 ((value.triangle half).directionAt corner)

/-- The first old endpoint preserves its same complete original cached lifted corner. -/
theorem first_corner (value : EdgeSplit original position edge) :
    value.cornerTurn 0 0 = original.cornerTurn position :=
  (value.triangles.first_corner original.positive).trans (original.edgeTriangle_cornerTurn position 0)

/-- The second old endpoint preserves its same complete original cached lifted corner. -/
theorem second_corner (value : EdgeSplit original position edge) :
    value.cornerTurn 1 1 = original.cornerTurn (Corner.nextPosition position) :=
  (value.triangles.second_corner original.positive).trans (original.edgeTriangle_cornerTurn position 1)

/-- The opposite old corner splits into two actual cached sectors while preserving its full lift and carry. -/
theorem opposite_corner (value : EdgeSplit original position edge) :
    Lifted.compose (value.cornerTurn 0 2) (value.cornerTurn 1 2) =
      original.cornerTurn (Corner.previousPosition position) :=
  (value.triangles.third_corner original.positive).trans (original.edgeTriangle_cornerTurn position 2)

/-- The two actual child sectors at the interpolated boundary point sum to one lifted half turn. -/
theorem boundary_sum (value : EdgeSplit original position edge) :
    Lifted.compose (value.cornerTurn 0 1) (value.cornerTurn 1 0) = Lifted.halfTurn original.positive.2 :=
  value.triangles.edgeSum_eq_halfTurn original.positive

/-- Adopt unchanged original endpoint directions and compute only the actual new child sectors. -/
@[expose] def directions (value : EdgeSplit original position edge) (half : Fin 2) :
    VectorData (Direction data.form.determinant) 3 :=
  vectorOfFn (fun corner : Fin 3 =>
    if half.val = 0 ∧ corner.val = 0 then original.directions position
    else if half.val = 1 ∧ corner.val = 1 then original.directions (Corner.nextPosition position)
    else (value.triangle half).directionAt corner)

/-- The adopted direction bank agrees with the actual retained child sectors, including both unchanged endpoints. -/
theorem directions_readback (value : EdgeSplit original position edge) (half : Fin 2) (corner : Fin 3) :
    value.directions half corner = (value.triangle half).directionAt corner := by
  unfold directions
  rewrite [vectorOfFn_apply]
  rcases (by decide : ∀ selected : Fin 2, selected = 0 ∨ selected = 1) half with half | half <;> cases half
  · rcases Cases.three corner with corner | corner | corner <;> cases corner
    · change original.directions position = (value.triangle 0).directionAt 0
      exact (congrArg Lifted.direction value.first_corner).symm
    · rfl
    · rfl
  · rcases Cases.three corner with corner | corner | corner <;> cases corner
    · rfl
    · change original.directions (Corner.nextPosition position) = (value.triangle 1).directionAt 1
      exact (congrArg Lifted.direction value.second_corner).symm
    · rfl

/-- The first endpoint direction executes its same original cached entry directly. -/
theorem directions_first (value : EdgeSplit original position edge) :
    value.directions 0 0 = original.directions position := by
  unfold directions
  rewrite [vectorOfFn_apply]
  rfl

/-- The second endpoint direction executes its same original next-position cache directly. -/
theorem directions_second (value : EdgeSplit original position edge) :
    value.directions 1 1 = original.directions (Corner.nextPosition position) := by
  unfold directions
  rewrite [vectorOfFn_apply]
  rfl

/-- Construct an actual target child using its retained dissection and adopted quadrance bank. -/
@[expose] def face {targetFaceCount : Nat} (value : EdgeSplit original position edge)
    (target : Stokes.Triangulation (vertexCount + 1) targetFaceCount) (targetIndex : Fin targetFaceCount)
    (half : Fin 2)
    (_face_eq : target.faces targetIndex = children (⟨index, position⟩ : Corner owner) half) :
    Face target targetIndex (data.edgeChild position edge.point half) :=
  let triangle := value.triangle half
  let directions := value.directions half
  Face.ofCaches original.positive (value.oriented half) triangle directions
    (value.directions_readback half) (value.quadrances half) (value.quadrance_eq half)

/-- Every actual child face consumes the retained direction bank, including its original endpoint cache. -/
theorem face_directions {targetFaceCount : Nat} (value : EdgeSplit original position edge)
    (target : Stokes.Triangulation (vertexCount + 1) targetFaceCount) (targetIndex : Fin targetFaceCount)
    (half : Fin 2) (face_eq : target.faces targetIndex = children (⟨index, position⟩ : Corner owner) half) :
    (value.face target targetIndex half face_eq).directions = value.directions half := rfl

/-- Every constructed actual child executes the exact supplied shared quadrance bank. -/
theorem face_quadrances {targetFaceCount : Nat} (value : EdgeSplit original position edge)
    (target : Stokes.Triangulation (vertexCount + 1) targetFaceCount) (targetIndex : Fin targetFaceCount)
    (half : Fin 2) (face_eq : target.faces targetIndex = children (⟨index, position⟩ : Corner owner) half) :
    (value.face target targetIndex half face_eq).quadrances = value.quadrances half := rfl

/-- Each constructed child face reads the same actual retained child corner. -/
theorem face_cornerTurn {targetFaceCount : Nat} (value : EdgeSplit original position edge)
    (target : Stokes.Triangulation (vertexCount + 1) targetFaceCount) (targetIndex : Fin targetFaceCount)
    (half : Fin 2) (face_eq : target.faces targetIndex = children (⟨index, position⟩ : Corner owner) half)
    (corner : Fin 3) :
    (value.face target targetIndex half face_eq).cornerTurn corner = value.cornerTurn half corner := by
  unfold Face.cornerTurn
  rewrite [(value.face target targetIndex half face_eq).direction_eq]
  rfl

end EdgeSplit

end Face

end Purelib.Geometry.Surfaces.Triangulation

namespace Purelib.Geometry.Surfaces.Triangulation.FaceData

open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (SegmentPoint)
open Purelib.Geometry.Triangles (LiesOnTriangle)
open Purelib.Topology.Surface.Triangulation (Corner)
open Purelib.Data.Rat.Fraction (Rational)

/-- Actual edge-child FaceData containment is the same original ordered segment-child membership.

The cyclic source position, cached interpolation point and opposite source
vertex remain unchanged. Both original numbered children retain all three
of their actual chart coordinates.
-/
theorem edgeChild_contains_iff (original : FaceData) (position : Fin 3)
    (edge : SegmentPoint (original.points position) (original.points (Corner.nextPosition position)))
    (point : Point Rational) (half : Fin 2) :
    LiesOnTriangle point ((original.edgeChild position edge.point half).points 0)
      ((original.edgeChild position edge.point half).points 1)
      ((original.edgeChild position edge.point half).points 2) ↔
        edge.ChildContains (original.points (Corner.previousPosition position)) point half := by
  rcases (by decide : ∀ half : Fin 2, half = 0 ∨ half = 1) half with rfl | rfl <;> rfl

end Purelib.Geometry.Surfaces.Triangulation.FaceData

namespace Purelib.Geometry.Surfaces.Triangulation.FaceData

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (SegmentPoint)
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Triangles (InteriorPoint)
open Purelib.Topology.Surface.Triangulation (Corner)

/-- A positive actual edge child retains the same original closed half membership. -/
theorem edge_strict_closed (original : FaceData) (position : Fin 3)
    (edge : SegmentPoint (original.points position) (original.points (Corner.nextPosition position)))
    (half : Fin 2) (child : InteriorPoint ((original.edgeChild position edge.point half).points 0)
      ((original.edgeChild position edge.point half).points 1)
      ((original.edgeChild position edge.point half).points 2)) :
    edge.ChildContains (original.points (Corner.previousPosition position)) child.point half :=
  (original.edgeChild_contains_iff position edge child.point half).mp child.contains

/-- Actual strict edge children have strict parent coordinates in their retained cyclic source order. -/
private theorem edge_strict_cyclic (original : FaceData) (position : Fin 3)
    (edge : SegmentPoint (original.points position) (original.points (Corner.nextPosition position)))
    (half : Fin 2) (child : InteriorPoint ((original.edgeChild position edge.point half).points 0)
      ((original.edgeChild position edge.point half).points 1)
      ((original.edgeChild position edge.point half).points 2)) :
    ∃ parent : InteriorPoint (original.points position) (original.points (Corner.nextPosition position))
      (original.points (Corner.previousPosition position)), parent.point = child.point := by
  rcases (by decide : ∀ half : Fin 2, half = 0 ∨ half = 1) half with rfl | rfl
  · exact edge.strict_child_contains _ 0 child
  · exact edge.strict_child_contains _ 1 child

/-- Actual positive edge-child data gives the same point in the original canonical parent interior.

The original cyclic source position is retained. Positive parent coordinates
rotate back through the existing point operation; no chart or point is
changed to identify the original face's canonical vertex order.
-/
theorem edge_strict_contains (original : FaceData) (position : Fin 3)
    (edge : SegmentPoint (original.points position) (original.points (Corner.nextPosition position)))
    (half : Fin 2) (child : InteriorPoint ((original.edgeChild position edge.point half).points 0)
      ((original.edgeChild position edge.point half).points 1)
      ((original.edgeChild position edge.point half).points 2)) :
    ∃ parent : InteriorPoint (original.points 0) (original.points 1) (original.points 2),
      parent.point = child.point := by
  obtain ⟨parent, pointOriginal⟩ := edge_strict_cyclic original position edge half child
  rcases (by decide : ∀ position : Fin 3, position = 0 ∨ position = 1 ∨ position = 2) position with
    rfl | rfl | rfl
  · exact ⟨parent, pointOriginal⟩
  · exact ⟨parent.rotate.rotate, pointOriginal⟩
  · exact ⟨parent.rotate, pointOriginal⟩

/-- Retained cyclic parent coordinates select the same actual strict edge-child half. -/
theorem edge_strict_index (original : FaceData) (position : Fin 3)
    (edge : SegmentPoint (original.points position) (original.points (Corner.nextPosition position)))
    (half : Fin 2) (child : InteriorPoint ((original.edgeChild position edge.point half).points 0)
      ((original.edgeChild position edge.point half).points 1)
      ((original.edgeChild position edge.point half).points 2))
    (first second third : Rational)
    (nonzero : positionDeterminant
      (displacement (original.points position) (original.points (Corner.nextPosition position)))
      (displacement (original.points position) (original.points (Corner.previousPosition position))) ≠ 0)
    (normalized : first + second + third = 1)
    (coordinatesOriginal : Point.Affine.affineCombinationThree first (original.points position)
      second (original.points (Corner.nextPosition position))
      third (original.points (Corner.previousPosition position)) = child.point) :
    edge.childIndex first second = half := by
  rcases (by decide : ∀ half : Fin 2, half = 0 ∨ half = 1) half with rfl | rfl
  · exact edge.strict_child_index _ 0 child first second third nonzero normalized coordinatesOriginal
  · exact edge.strict_child_index _ 1 child first second third nonzero normalized coordinatesOriginal

/-- Equal strict child points force the same actual half under the original nonzero cyclic parent determinant. -/
theorem edge_strict_unique (original : FaceData) (position : Fin 3)
    (edge : SegmentPoint (original.points position) (original.points (Corner.nextPosition position)))
    (firstHalf lastHalf : Fin 2)
    (first : InteriorPoint ((original.edgeChild position edge.point firstHalf).points 0)
      ((original.edgeChild position edge.point firstHalf).points 1)
      ((original.edgeChild position edge.point firstHalf).points 2))
    (last : InteriorPoint ((original.edgeChild position edge.point lastHalf).points 0)
      ((original.edgeChild position edge.point lastHalf).points 1)
      ((original.edgeChild position edge.point lastHalf).points 2))
    (nonzero : positionDeterminant
      (displacement (original.points position) (original.points (Corner.nextPosition position)))
      (displacement (original.points position) (original.points (Corner.previousPosition position))) ≠ 0)
    (same : first.point = last.point) : firstHalf = lastHalf := by
  obtain ⟨parent, pointOriginal⟩ := edge_strict_cyclic original position edge firstHalf first
  have coordinatesOriginal := parent.point_eq.symm.trans pointOriginal
  have initial := original.edge_strict_index position edge firstHalf first parent.firstWeight
    parent.secondWeight parent.thirdWeight nonzero parent.normalized coordinatesOriginal
  have terminal := original.edge_strict_index position edge lastHalf last parent.firstWeight
    parent.secondWeight parent.thirdWeight nonzero parent.normalized (coordinatesOriginal.trans same)
  exact initial.symm.trans terminal

end Purelib.Geometry.Surfaces.Triangulation.FaceData
