module

public import Purelib.Geometry.Rational.Polygon.Vertical.Chart.Square.Side
public import Purelib.Topology.Surface.Triangulation.Boundary.Components
public import Purelib.Topology.Surface.Triangulation.Link
import Purelib.Topology.Mesh.CoordinateTriangulation
import Purelib.Data.List.Flatten
import Purelib.Data.List.Membership
import Purelib.Data.List.Nodup
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-! # Paired directed square sides over the original polygon surface mesh -/

public section

namespace Purelib.Geometry.Rational.Polygon.Vertical.Triangles.Surface

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Data.List
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.Affine (affineCombination)
open Purelib.Geometry.Plane.Point.Vector (displacement scale opposite)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Triangles
open Purelib.Geometry.Triangles.Crossing
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner)

variable {loops : List (List (Point Rational))} {saved : Prepared loops} {triangles : Triangles saved}

/-- The selected square occurrence over the same original cyclic triangle corner. -/
@[expose] def SquareSide.ofCorner (corner : Corner triangles.mesh.triangulation) (side : Fin 4) :
    SquareSide triangles := ((corner.face, corner.position), side)

/-- Recover the actual original corner whose barycentric square contains this side. -/
@[expose] def SquareSide.corner (side : SquareSide triangles) : Corner triangles.mesh.triangulation :=
  ⟨side.1.1, side.1.2⟩

/-- The first half of the directed original triangle edge follows its initial vertex's square. -/
@[expose] def SquareSide.firstHalf (corner : Corner triangles.mesh.triangulation) : SquareSide triangles :=
  ofCorner corner 0

/-- The final half of the directed original triangle edge enters its terminal vertex's square. -/
@[expose] def SquareSide.lastHalf (corner : Corner triangles.mesh.triangulation) : SquareSide triangles :=
  ofCorner corner.next 3

/-- The three exact positions in the normalized affine triangle's original counterclockwise order. -/
private def standardCorner (vertex : Fin 3) : Point Rational :=
  if vertex.val = 0 then ⟨0, 0⟩ else if vertex.val = 1 then ⟨1, 0⟩ else ⟨0, 1⟩

/-- The unit box's same lower-left, lower-right, upper-right and upper-left corner projections. -/
private theorem cyclicChartCorners : ∀ vertex : Fin 3,
    let map := BarycentricSquare.vertexMap vertex
    let native (index : Fin 4) := Chain.point (Corners.sideStart Box.unit index)
    map.eval (native 0) = standardCorner vertex ∧
    map.eval (native 1) = Point.Affine.midpoint (standardCorner vertex) (standardCorner (Corner.nextPosition vertex)) ∧
    map.eval (native 2) = (⟨1 / 3, 1 / 3⟩ : Point Rational) ∧
    map.eval (native 3) =
      Point.Affine.midpoint (standardCorner (Corner.previousPosition vertex)) (standardCorner vertex) := by
  intro vertex
  dsimp only
  have domain (index : Fin 4) : BarycentricSquare.Domain (Chain.point (Corners.sideStart Box.unit index)) :=
    Corners.sideStart_inside Box.unit index
  simp only [BarycentricSquare.vertexMap_eval vertex _ (domain 0), BarycentricSquare.vertexMap_eval vertex _ (domain 1),
    BarycentricSquare.vertexMap_eval vertex _ (domain 2), BarycentricSquare.vertexMap_eval vertex _ (domain 3),
    BarycentricSquare.map_eval]
  rcases (by decide : ∀ index : Fin 3, index = 0 ∨ index = 1 ∨ index = 2) vertex with rfl | rfl | rfl <;>
    decide +kernel

/-- A square side's terminal native corner is the subsequent start in the same four-side box order. -/
private theorem finishNative : ∀ index : Fin 4,
    Corners.sideFinish Box.unit index = Corners.sideStart Box.unit (index + 1) := by
  decide +kernel

/-- Midpoint division is the normalized affine combination with its two equal numerator weights. -/
private theorem midpoint_eq (first last : Point Rational) :
    Point.Affine.midpoint first last = scale ((1 : Rational) + 1)⁻¹ (affineCombination 1 first 1 last) := by
  rw [show (1 : Rational) + 1 = 2 by decide]
  apply Point.ext <;>
    simp only [Point.Affine.midpoint, scale, affineCombination, Fraction.Field.div_eq_mul_inv_direct] <;> ring1

/-- The original affine face sends the normalized midpoint to the actual physical midpoint. -/
private theorem face_midpoint (surface : triangles.Surface) (face : Fin triangles.faces.length)
    (first last : Point Rational) :
    (surface.facePosition face).eval (Point.Affine.midpoint first last) =
      Point.Affine.midpoint ((surface.facePosition face).eval first) ((surface.facePosition face).eval last) := by
  obtain ⟨matrix, offset, affine⟩ := surface.facePosition_affine face
  rw [affine, midpoint_eq first last, midpoint_eq ((RationalMap.Affine.ofMatrix matrix offset).eval first)]
  exact RationalMap.Affine.eval_scaleCombination matrix offset first last 1 1 (by decide)

/-- The original affine face reads the mesh vertex at its own cyclic coordinate. -/
private theorem face_corner (surface : triangles.Surface) (corner : Corner triangles.mesh.triangulation) :
    (surface.facePosition corner.face).eval (standardCorner corner.position) =
      Chain.point (triangles.mesh.coordinate corner.vertex) := by
  obtain ⟨face, vertex⟩ := corner
  have vertices := surface.face_vertices face
  have coordinates := triangles.mesh.face_coordinates face
  rcases (by decide : ∀ position : Fin 3, position = 0 ∨ position = 1 ∨ position = 2) vertex with
    rfl | rfl | rfl
  · exact vertices.1.trans (congrArg Chain.point coordinates.1).symm
  · exact vertices.2.1.trans (congrArg Chain.point coordinates.2.1).symm
  · exact vertices.2.2.trans (congrArg Chain.point coordinates.2.2).symm

/-- The four literal physical starts read the original vertex, two original edge midpoints and common face center. -/
theorem squareStarts (surface : triangles.Surface) (corner : Corner triangles.mesh.triangulation) :
    let vertex := Chain.point (triangles.mesh.coordinate corner.vertex)
    let previous := Chain.point (triangles.mesh.coordinate corner.previous.vertex)
    let next := Chain.point (triangles.mesh.coordinate corner.next.vertex)
    (SquareSide.ofCorner corner 0).start surface = vertex ∧
    (SquareSide.ofCorner corner 1).start surface = Point.Affine.midpoint vertex next ∧
    (SquareSide.ofCorner corner 2).start surface = (surface.facePosition corner.face).eval ⟨1 / 3, 1 / 3⟩ ∧
    (SquareSide.ofCorner corner 3).start surface = Point.Affine.midpoint previous vertex := by
  let map := surface.facePosition corner.face
  let start (index : Fin 4) := SquareSide.ofCorner corner index
  have read (index : Fin 4) : (start index).start surface =
      map.eval ((BarycentricSquare.vertexMap corner.position).eval (start index).nativeStart) :=
    surface.squareMap_eval (start index).1 (start index).nativeStart (start index).nativeStart_mem
  have actual := cyclicChartCorners corner.position
  have first : map.eval (standardCorner corner.position) = Chain.point (triangles.mesh.coordinate corner.vertex) :=
    face_corner surface corner
  have next : map.eval (standardCorner (Corner.nextPosition corner.position)) =
      Chain.point (triangles.mesh.coordinate corner.next.vertex) := face_corner surface corner.next
  have previous : map.eval (standardCorner (Corner.previousPosition corner.position)) =
      Chain.point (triangles.mesh.coordinate corner.previous.vertex) := face_corner surface corner.previous
  have advance (index : Fin 4) :
      (start index).nativeStart = Chain.point (Corners.sideStart Box.unit index) := rfl
  refine ⟨(read 0).trans ((congrArg map.eval actual.1).trans first), ?_, ?_, ?_⟩
  · rw [read, advance, actual.2.1, face_midpoint, first, next]
  · exact (read 2).trans (congrArg map.eval actual.2.2.1)
  · rw [read, advance, actual.2.2.2, face_midpoint, previous, first]

/-- The original directed terminal point is the start of the next side of its same square. -/
theorem squareFinish_eq (surface : triangles.Surface) (corner : Corner triangles.mesh.triangulation)
    (index : Fin 4) :
    (SquareSide.ofCorner corner index).finish surface = (SquareSide.ofCorner corner (index + 1)).start surface :=
  congrArg (fun point => (surface.squareMap (corner.face, corner.position)).eval (Chain.point point))
    (finishNative index)

/-- Pair each original directed square side with its exact opposite occurrence when present.

The two internal sides stay in the same original triangle. Each outer
half uses the actual retained triangle mate, and original boundary halves
retain their absent mate.
-/
def squareMate (surface : triangles.Surface) (side : SquareSide triangles) : Option (SquareSide triangles) :=
  let corner := side.corner
  let source := surface.manifold.incidence
  if side.2.val = 0 then (source.mate corner).map SquareSide.lastHalf
  else if side.2.val = 1 then some (SquareSide.ofCorner corner.next 2)
  else if side.2.val = 2 then some (SquareSide.ofCorner corner.previous 1)
  else (source.mate corner.previous).map SquareSide.firstHalf

/-- The original initial half pairs with the terminal half of its actual opposite triangle side. -/
theorem squareMate_firstHalf (surface : triangles.Surface) (corner : Corner triangles.mesh.triangulation) :
    surface.squareMate (SquareSide.firstHalf corner) =
      (surface.manifold.incidence.mate corner).map SquareSide.lastHalf := by
  cases corner
  unfold squareMate SquareSide.firstHalf
  rfl

/-- The original terminal half pairs with the initial half of its actual opposite triangle side. -/
theorem squareMate_lastHalf (surface : triangles.Surface) (corner : Corner triangles.mesh.triangulation) :
    surface.squareMate (SquareSide.lastHalf corner) =
      (surface.manifold.incidence.mate corner).map SquareSide.firstHalf := by
  unfold squareMate SquareSide.lastHalf
  change (surface.manifold.incidence.mate corner.next.previous).map SquareSide.firstHalf = _
  rw [corner.previous_next]

/-- The first internal triangular radial side pairs with the next original square's top side. -/
theorem squareMate_right (surface : triangles.Surface) (corner : Corner triangles.mesh.triangulation) :
    surface.squareMate (SquareSide.ofCorner corner 1) = some (SquareSide.ofCorner corner.next 2) :=
  (rfl)

/-- The second internal triangular radial side pairs with the preceding original square's right side. -/
theorem squareMate_top (surface : triangles.Surface) (corner : Corner triangles.mesh.triangulation) :
    surface.squareMate (SquareSide.ofCorner corner 2) = some (SquareSide.ofCorner corner.previous 1) :=
  (rfl)

/-- Every directed occurrence is a first half, a radial side, or a final half of the original face. -/
private theorem side_cases (side : SquareSide triangles) :
    (∃ corner, side = SquareSide.firstHalf corner) ∨
    (∃ corner, side = SquareSide.ofCorner corner 1) ∨
    (∃ corner, side = SquareSide.ofCorner corner 2) ∨
    (∃ corner, side = SquareSide.lastHalf corner) := by
  obtain ⟨⟨face, vertex⟩, index⟩ := side
  rcases (by decide : ∀ index : Fin 4, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3) index with
    rfl | rfl | rfl | rfl
  · exact .inl ⟨⟨face, vertex⟩, rfl⟩
  · exact .inr (.inl ⟨⟨face, vertex⟩, rfl⟩)
  · exact .inr (.inr (.inl ⟨⟨face, vertex⟩, rfl⟩))
  · refine .inr (.inr (.inr ⟨(⟨face, vertex⟩ : Corner triangles.mesh.triangulation).previous, ?_⟩))
    rw [SquareSide.lastHalf, Corner.next_previous]
    rfl

/-- A square mate returns to the same first original directed occurrence when crossed again. -/
theorem squareMate_twice (surface : triangles.Surface) (first last : SquareSide triangles)
    (paired : surface.squareMate first = some last) : surface.squareMate last = some first := by
  rcases side_cases first with ⟨corner, rfl⟩ | ⟨corner, rfl⟩ | ⟨corner, rfl⟩ | ⟨corner, rfl⟩
  · rw [squareMate_firstHalf] at paired
    cases original : surface.manifold.incidence.mate corner with
    | none => rw [original] at paired; cases paired
    | some other =>
      rw [original] at paired
      change some (SquareSide.lastHalf other) = some last at paired
      rw [← Option.some.inj paired, squareMate_lastHalf, surface.manifold.incidence.mate_twice _ _ original]
      rfl
  · rw [squareMate_right] at paired
    rw [← Option.some.inj paired, squareMate_top, Corner.previous_next]
  · rw [squareMate_top] at paired
    rw [← Option.some.inj paired, squareMate_right, Corner.next_previous]
  · rw [squareMate_lastHalf] at paired
    cases original : surface.manifold.incidence.mate corner with
    | none => rw [original] at paired; cases paired
    | some other =>
      rw [original] at paired
      change some (SquareSide.firstHalf other) = some last at paired
      rw [← Option.some.inj paired, squareMate_firstHalf, surface.manifold.incidence.mate_twice _ _ original]
      rfl

/-- The two halves of an original directed edge join at its same original midpoint. -/
theorem halfSides_join (surface : triangles.Surface) (corner : Corner triangles.mesh.triangulation) :
    (SquareSide.lastHalf corner).start surface = (SquareSide.firstHalf corner).finish surface := by
  change (SquareSide.ofCorner corner.next 3).start surface = (SquareSide.ofCorner corner 0).finish surface
  rw [squareFinish_eq]
  have first := surface.squareStarts corner
  have last := surface.squareStarts corner.next
  change _ = (SquareSide.ofCorner corner 1).start surface
  rw [last.2.2.2, first.2.1, Corner.previous_next]

/-- The first half begins at the same indexed original vertex. -/
theorem firstHalf_start (surface : triangles.Surface) (corner : Corner triangles.mesh.triangulation) :
    (SquareSide.firstHalf corner).start surface = Chain.point (triangles.mesh.coordinate corner.vertex) :=
  (surface.squareStarts corner).1

/-- The final half ends at the same indexed original successor vertex. -/
theorem lastHalf_finish (surface : triangles.Surface) (corner : Corner triangles.mesh.triangulation) :
    (SquareSide.lastHalf corner).finish surface = Chain.point (triangles.mesh.coordinate corner.next.vertex) := by
  change (SquareSide.ofCorner corner.next 3).finish surface = _
  rw [squareFinish_eq]
  exact (surface.squareStarts corner.next).1

/-- The same stored boundary successor joins the original square halves at their original shared vertex. -/
theorem squareExterior_join (surface : triangles.Surface)
    (slot : Fin triangles.mesh.triangulation.boundary.length) :
    let incidence := surface.manifold.incidence
    let current := incidence.corner (.boundary slot)
    let next := incidence.corner (.boundary (surface.boundary.traversal.forward slot))
    (SquareSide.firstHalf next).start surface = (SquareSide.lastHalf current).finish surface := by
  let incidence := surface.manifold.incidence
  let nextSlot := surface.boundary.traversal.forward slot
  have first := incidence.corner_edge (.boundary slot)
  have next := incidence.corner_edge (.boundary nextSlot)
  have same : (incidence.corner (.boundary nextSlot)).vertex = (incidence.corner (.boundary slot)).next.vertex :=
    (congrArg Stokes.OrientedEdge.start next).trans
      ((surface.boundary.traversal_endpoints slot).trans (congrArg Stokes.OrientedEdge.finish first).symm)
  dsimp only
  rw [firstHalf_start, lastHalf_finish, same]

/-- The actual original boundary cell has its first and terminal square half sides in traversal order. -/
@[expose] def squareExteriorAt (surface : triangles.Surface) (slot : Fin triangles.mesh.triangulation.boundary.length) :
    List (SquareSide triangles) :=
  let corner := surface.manifold.incidence.corner (.boundary slot)
  [SquareSide.firstHalf corner, SquareSide.lastHalf corner]

/-- The original exterior components retain the same traversal with each directed edge split at its midpoint. -/
@[expose] def squareExterior (surface : triangles.Surface) : List (List (SquareSide triangles)) :=
  surface.boundary.decomposition.components.map
    (fun component => component.nodes.flatMap surface.squareExteriorAt)

/-- The original triangle edge of either exterior half is recovered from its local side position. -/
private def exteriorCorner (side : SquareSide triangles) : Corner triangles.mesh.triangulation :=
  if side.2.val = 0 then side.corner else side.corner.previous

/-- The two ordered exterior occurrences each recover their exact original boundary slot. -/
private theorem exteriorCorner_eq (surface : triangles.Surface)
    (slot : Fin triangles.mesh.triangulation.boundary.length) (side : SquareSide triangles)
    (member : side ∈ surface.squareExteriorAt slot) :
    exteriorCorner side = surface.manifold.incidence.corner (.boundary slot) := by
  let corner := surface.manifold.incidence.corner (.boundary slot)
  change side ∈ [SquareSide.firstHalf corner, SquareSide.lastHalf corner] at member
  rcases Membership.mem_cons.mp member with rfl | member
  · rfl
  · rcases Membership.mem_cons.mp member with rfl | impossible
    · change corner.next.previous = corner
      exact corner.previous_next
    · cases impossible

/-- Each actual exterior half occurs exactly once across the original retained component cycles. -/
theorem squareExterior_nodup (surface : triangles.Surface) : surface.squareExterior.flatten.Nodup := by
  let fiber := surface.squareExteriorAt
  unfold squareExterior
  rw [← Flatten.flatMap_eq, ← Flatten.flatMap_assoc_direct]
  apply Nodup.flatMap fiber surface.boundary.unique
  · intro slot _
    let corner := surface.manifold.incidence.corner (.boundary slot)
    change [SquareSide.firstHalf corner, SquareSide.lastHalf corner].Nodup
    refine List.pairwise_cons.mpr ⟨?_, Nodup.nodup_singleton _⟩
    intro side member same
    rcases Membership.mem_cons.mp member with rfl | impossible
    · exact (by decide : (0 : Fin 4) ≠ 3) (congrArg Prod.snd same)
    · cases impossible
  · intro first _ last _ different side firstMember lastMember
    have equal := (exteriorCorner_eq surface first side firstMember).symm.trans
      (exteriorCorner_eq surface last side lastMember)
    let incidence := surface.manifold.incidence
    have slotEq := ((incidence.slot_corner (.boundary first)).symm.trans
      (congrArg incidence.slot equal)).trans (incidence.slot_corner (.boundary last))
    cases slotEq
    exact different rfl

/-- An original triangle corner has no mate just when it is the original corner of a boundary cell. -/
private theorem triangleMate_none (surface : triangles.Surface) (corner : Corner triangles.mesh.triangulation) :
    surface.manifold.incidence.mate corner = none ↔
      ∃ slot, surface.manifold.incidence.corner (.boundary slot) = corner := by
  let incidence := surface.manifold.incidence
  constructor
  · intro absent
    cases slotEq : incidence.slot corner with
    | boundary index =>
      exact ⟨index, slotEq ▸ incidence.corner_slot corner⟩
    | interior edge reversed =>
      have actual := incidence.mate_of_internal corner edge reversed slotEq
      rw [actual] at absent
      cases absent
  · intro existsSlot
    obtain ⟨slot, actual⟩ := existsSlot
    have slotEq := (congrArg incidence.slot actual).symm.trans (incidence.slot_corner (.boundary slot))
    exact incidence.mate_of_boundary corner slot slotEq

/-- Every unpaired square side occurs on precisely the original ordered exterior inventory.

The two halves of each boundary cell are kept in their original component
and cyclic position. The criterion uses the actual square mate, including
both kinds of internal original triangular seams.
-/
theorem squareMate_none_iff (surface : triangles.Surface) (side : SquareSide triangles) :
    surface.squareMate side = none ↔ side ∈ surface.squareExterior.flatten := by
  have boundary :
      side ∈ surface.squareExterior.flatten ↔
        ∃ slot : Fin triangles.mesh.triangulation.boundary.length, side ∈ surface.squareExteriorAt slot := by
    unfold squareExterior
    rw [← Flatten.flatMap_eq]
    constructor
    · intro present
      obtain ⟨component, _, part⟩ := Flatten.mem_flatMap.mp present
      obtain ⟨slot, _, original⟩ := Flatten.mem_flatMap.mp part
      exact ⟨slot, original⟩
    · intro retains
      obtain ⟨slot, original⟩ := retains
      obtain ⟨component, member, contains⟩ := Flatten.mem_flatMap.mp (surface.boundary.exhaustive slot)
      exact Flatten.mem_flatMap.mpr ⟨component, member, Flatten.mem_flatMap.mpr ⟨slot, contains, original⟩⟩
  constructor
  · intro absent
    apply boundary.mpr
    rcases side_cases side with ⟨corner, rfl⟩ | ⟨corner, rfl⟩ | ⟨corner, rfl⟩ | ⟨corner, rfl⟩
    · rw [squareMate_firstHalf] at absent
      have empty : surface.manifold.incidence.mate corner = none := by
        cases actual : surface.manifold.incidence.mate corner with
        | none => rfl
        | some other => rw [actual] at absent; cases absent
      obtain ⟨slot, returned⟩ := (triangleMate_none surface corner).mp empty
      exact ⟨slot, by unfold squareExteriorAt; rw [returned]; exact List.mem_cons_self⟩
    · rw [squareMate_right] at absent
      cases absent
    · rw [squareMate_top] at absent
      cases absent
    · rw [squareMate_lastHalf] at absent
      have empty : surface.manifold.incidence.mate corner = none := by
        cases actual : surface.manifold.incidence.mate corner with
        | none => rfl
        | some other => rw [actual] at absent; cases absent
      obtain ⟨slot, returned⟩ := (triangleMate_none surface corner).mp empty
      exact ⟨slot, by unfold squareExteriorAt; rw [returned]; exact List.mem_cons_of_mem _ List.mem_cons_self⟩
  · intro retains
    obtain ⟨slot, original⟩ := boundary.mp retains
    let corner := surface.manifold.incidence.corner (.boundary slot)
    have absent := (triangleMate_none surface corner).mpr ⟨slot, rfl⟩
    change side ∈ [SquareSide.firstHalf corner, SquareSide.lastHalf corner] at original
    rcases Membership.mem_cons.mp original with same | original
    · rw [same, squareMate_firstHalf, absent]
      rfl
    · rcases Membership.mem_cons.mp original with same | impossible
      · rw [same, squareMate_lastHalf, absent]
        rfl
      · cases impossible

set_option genInjectivity false in
/-- Reversed physical endpoints match the exact square charts' native projective weights. -/
structure SquareSide.Reversed (surface : triangles.Surface) (first last : SquareSide triangles) : Prop where
  /-- The last side starts at the first side's actual terminal point. -/
  start : last.start surface = first.finish surface
  /-- The last side finishes at the first side's actual starting point. -/
  finish : last.finish surface = first.start surface
  /-- The original native starting normalizer reads the first terminal normalizer. -/
  startWeight : BarycentricSquare.normalizer last.nativeStart = BarycentricSquare.normalizer first.nativeFinish
  /-- The original native terminal normalizer reads the first starting normalizer. -/
  finishWeight : BarycentricSquare.normalizer last.nativeFinish = BarycentricSquare.normalizer first.nativeStart

/-- Reversal can be read from either of the same two directed occurrences. -/
theorem SquareSide.Reversed.symm {surface : triangles.Surface} {first last : SquareSide triangles}
    (reversed : SquareSide.Reversed surface first last) : SquareSide.Reversed surface last first :=
  ⟨reversed.finish.symm, reversed.start.symm, reversed.finishWeight.symm, reversed.startWeight.symm⟩

/-- Separately prepared triangle edges with opposite endpoints have opposite first and last half-side clocks. -/
theorem SquareSide.firstHalf_reverse_of_endpoints {otherLoops : List (List (Point Rational))}
    {otherSaved : Prepared otherLoops} {otherTriangles : Triangles otherSaved}
    (surface : triangles.Surface) (other : otherTriangles.Surface)
    (first : Corner triangles.mesh.triangulation) (last : Corner otherTriangles.mesh.triangulation)
    (initial : Chain.point (otherTriangles.mesh.coordinate last.vertex) =
      Chain.point (triangles.mesh.coordinate first.next.vertex))
    (terminal : Chain.point (otherTriangles.mesh.coordinate last.next.vertex) =
      Chain.point (triangles.mesh.coordinate first.vertex)) :
    let left := SquareSide.firstHalf first
    let right := SquareSide.lastHalf last
    right.start other = left.finish surface ∧ right.finish other = left.start surface ∧
      BarycentricSquare.normalizer right.nativeStart = BarycentricSquare.normalizer left.nativeFinish ∧
      BarycentricSquare.normalizer right.nativeFinish = BarycentricSquare.normalizer left.nativeStart := by
  dsimp only
  have source := surface.squareStarts first
  have target := other.squareStarts last.next
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (SquareSide.ofCorner last.next 3).start other = (SquareSide.ofCorner first 0).finish surface
    rw [squareFinish_eq]
    change _ = (SquareSide.ofCorner first 1).start surface
    rw [target.2.2.2, source.2.1, Corner.previous_next, initial, terminal, Point.Affine.midpoint_symm]
  · change (SquareSide.ofCorner last.next 3).finish other = (SquareSide.ofCorner first 0).start surface
    rw [squareFinish_eq]
    change (SquareSide.ofCorner last.next 0).start other = _
    exact target.1.trans (terminal.trans source.1.symm)
  · change BarycentricSquare.normalizer (Chain.point (Corners.sideStart Box.unit 3)) =
      BarycentricSquare.normalizer (Chain.point (Corners.sideFinish Box.unit 0))
    decide +kernel
  · change BarycentricSquare.normalizer (Chain.point (Corners.sideFinish Box.unit 3)) =
      BarycentricSquare.normalizer (Chain.point (Corners.sideStart Box.unit 0))
    decide +kernel

/-- Opposite triangle occurrences give opposite half-side endpoints of the same affine edge. -/
private theorem firstHalf_reversed (surface : triangles.Surface) (first last : Corner triangles.mesh.triangulation)
    (paired : surface.manifold.incidence.mate first = some last) :
    SquareSide.Reversed surface (SquareSide.firstHalf first) (SquareSide.lastHalf last) := by
  let vertex (index : Fin triangles.mesh.vertices.length) := Chain.point (triangles.mesh.coordinate index)
  have matched := surface.manifold.incidence.mate_edge first last paired
  have initial : vertex last.vertex = vertex first.next.vertex :=
    congrArg vertex (congrArg Stokes.OrientedEdge.start matched)
  have terminal : vertex last.next.vertex = vertex first.vertex :=
    congrArg vertex (surface.manifold.incidence.mate_next_vertex first last paired)
  obtain ⟨start, finish, startWeight, finishWeight⟩ :=
    SquareSide.firstHalf_reverse_of_endpoints surface surface first last initial terminal
  exact ⟨start, finish, startWeight, finishWeight⟩

/-- The same face's right and next top side have opposite endpoint and normalizer readings. -/
private theorem right_reversed (surface : triangles.Surface) (corner : Corner triangles.mesh.triangulation) :
    SquareSide.Reversed surface (SquareSide.ofCorner corner 1) (SquareSide.ofCorner corner.next 2) := by
  have source := surface.squareStarts corner
  have other := surface.squareStarts corner.next
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [squareFinish_eq]
    change (SquareSide.ofCorner corner.next 2).start surface = (SquareSide.ofCorner corner 2).start surface
    exact other.2.2.1.trans source.2.2.1.symm
  · rw [squareFinish_eq]
    change (SquareSide.ofCorner corner.next 3).start surface = (SquareSide.ofCorner corner 1).start surface
    rw [other.2.2.2, source.2.1, Corner.previous_next]
  · change BarycentricSquare.normalizer (Chain.point (Corners.sideStart Box.unit 2)) =
      BarycentricSquare.normalizer (Chain.point (Corners.sideFinish Box.unit 1))
    decide +kernel
  · change BarycentricSquare.normalizer (Chain.point (Corners.sideFinish Box.unit 2)) =
      BarycentricSquare.normalizer (Chain.point (Corners.sideStart Box.unit 1))
    decide +kernel

/-- Every actual square mate has the opposite signed geometry and the reversed original projective clock. -/
theorem squareMate_reversed (surface : triangles.Surface) (first last : SquareSide triangles)
    (paired : surface.squareMate first = some last) : SquareSide.Reversed surface first last := by
  rcases side_cases first with ⟨corner, rfl⟩ | ⟨corner, rfl⟩ | ⟨corner, rfl⟩ | ⟨corner, rfl⟩
  · rw [squareMate_firstHalf] at paired
    cases actual : surface.manifold.incidence.mate corner with
    | none => rw [actual] at paired; cases paired
    | some other =>
      rw [actual] at paired
      change some (SquareSide.lastHalf other) = some last at paired
      rw [← Option.some.inj paired]
      exact firstHalf_reversed surface corner other actual
  · rw [squareMate_right] at paired
    rw [← Option.some.inj paired]
    exact right_reversed surface corner
  · rw [squareMate_top] at paired
    rw [← Option.some.inj paired]
    have reversed := (right_reversed surface corner.previous).symm
    rwa [Corner.next_previous] at reversed
  · rw [squareMate_lastHalf] at paired
    cases actual : surface.manifold.incidence.mate corner with
    | none => rw [actual] at paired; cases paired
    | some other =>
      rw [actual] at paired
      change some (SquareSide.firstHalf other) = some last at paired
      rw [← Option.some.inj paired]
      exact (firstHalf_reversed surface other corner (surface.manifold.incidence.mate_twice _ _ actual)).symm

/-- Opposite physical endpoints and normalizers reverse the actual native chart clock.

The two occurrences may come from independently prepared polygons. The
same projective interpolation gives the pointwise unit-clock reflection.
-/
theorem SquareSide.point_reverse_of_endpoints {otherLoops : List (List (Point Rational))}
    {otherSaved : Prepared otherLoops} {otherTriangles : Triangles otherSaved}
    (surface : triangles.Surface) (other : otherTriangles.Surface)
    {first : SquareSide triangles} {last : SquareSide otherTriangles}
    (start : last.start other = first.finish surface) (finish : last.finish other = first.start surface)
    (startWeight : BarycentricSquare.normalizer last.nativeStart = BarycentricSquare.normalizer first.nativeFinish)
    (finishWeight : BarycentricSquare.normalizer last.nativeFinish = BarycentricSquare.normalizer first.nativeStart)
    (time : Rational) (low : 0 ≤ time) (high : time ≤ 1) :
    last.point other time = first.point surface (1 - time) := by
  have nonnegative := Arithmetic.sub_nonneg_direct high
  have bounded : 1 - time ≤ 1 := (Arithmetic.sub_le_sub_left_direct low 1).trans_eq (by ring1)
  have left := first.read surface (.ofMap (surface.squareMap first.1)) (1 - time) nonnegative bounded
  have right := last.read other (.ofMap (other.squareMap last.1)) time low high
  dsimp only at left right
  let a := BarycentricSquare.normalizer first.nativeStart
  let b := BarycentricSquare.normalizer first.nativeFinish
  have complement : 1 - (1 - time) = time := by ring1
  have equal : (1 - time) * b + time * a = time * a + (1 - time) * b := by ring1
  rw [left.1, right.1, start, finish, startWeight, finishWeight, complement]
  change scale (((1 - time) * b + time * a)⁻¹)
      (affineCombination ((1 - time) * b) (first.finish surface) (time * a) (first.start surface)) = _
  rw [equal]
  apply Point.ext <;> dsimp only [scale, affineCombination] <;> ring1

/-- The exact physical native-clock position and Jacobian velocity of matched sides reverse together. -/
theorem SquareSide.Reversed.read {surface : triangles.Surface} {first last : SquareSide triangles}
    (reversed : SquareSide.Reversed surface first last)
    (firstExpr : RationalMap.Expressions (surface.squareMap first.1))
    (lastExpr : RationalMap.Expressions (surface.squareMap last.1))
    (time : Rational) (low : 0 ≤ time) (high : time ≤ 1) :
    last.point surface time = first.point surface (1 - time) ∧
    last.velocity lastExpr time = opposite (first.velocity firstExpr (1 - time)) := by
  have nonnegative := Arithmetic.sub_nonneg_direct high
  have bounded : 1 - time ≤ 1 := (Arithmetic.sub_le_sub_left_direct low 1).trans_eq (by ring1)
  have left := first.read surface firstExpr (1 - time) nonnegative bounded
  have right := last.read surface lastExpr time low high
  dsimp only at left right
  let a := BarycentricSquare.normalizer first.nativeStart
  let b := BarycentricSquare.normalizer first.nativeFinish
  have complement : 1 - (1 - time) = time := by ring1
  have equal : (1 - time) * b + time * a = time * a + (1 - time) * b := by ring1
  refine ⟨SquareSide.point_reverse_of_endpoints surface surface reversed.start reversed.finish
    reversed.startWeight reversed.finishWeight time low high, ?_⟩
  rw [left.2, right.2, reversed.start, reversed.finish, reversed.startWeight, reversed.finishWeight, complement]
  change scale (b * a / (((1 - time) * b + time * a) * ((1 - time) * b + time * a)))
    (displacement (first.finish surface) (first.start surface)) = _
  rw [equal, show b * a = a * b by ring1]
  apply Point.ext <;> dsimp only [scale, displacement, opposite] <;> ring1

/-- Distinct original square sides are paired, since a nonzero actual midpoint velocity cannot reverse itself. -/
theorem squareMate_ne (surface : triangles.Surface) (first last : SquareSide triangles)
    (paired : surface.squareMate first = some last) : first ≠ last := by
  intro same
  cases same
  let chart := RationalMap.Expressions.ofMap (surface.squareMap first.1)
  let time : Rational := 1 / 2
  have nonnegative : 0 ≤ time := by dsimp only [time]; decide +kernel
  have bounded : time ≤ 1 := by dsimp only [time]; decide +kernel
  have complement : 1 - time = time := by dsimp only [time]; decide +kernel
  have read := (surface.squareMate_reversed first first paired).read chart chart time nonnegative bounded
  rw [complement] at read
  have cancels (value : Rational) (opposed : value = -value) : value = 0 := by
    apply Fraction.Field.mul_right_cancel_of_ne (by decide +kernel : (2 : Rational) ≠ 0)
    calc
      value * 2 = value + value := by ring1
      _ = value + -value := congrArg (value + ·) opposed
      _ = 0 * 2 := by ring1
  exact first.velocity_nonzero surface chart time nonnegative bounded
    (Point.ext (cancels _ (congrArg Point.x read.2)) (cancels _ (congrArg Point.y read.2)))

end Purelib.Geometry.Rational.Polygon.Vertical.Triangles.Surface

end
