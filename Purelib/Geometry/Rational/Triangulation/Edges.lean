module

public import Purelib.Geometry.Rational.Triangulation
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Geometry.Rational.Affine.Triangle
import Purelib.Data.Fin.Cases
import Purelib.Data.Gaussian.Basic
import Purelib.Data.List.Membership
import Purelib.Data.Rat.Fraction.Field
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Polygon.Stokes.Occurrences
import Purelib.Tactic.Ring

/-!
# Boundary-edge contacts within one positive indexed triangle

The original three indexed sides meet only through their common indexed
corners. Positive area separates the three coordinate corners, so these
laws need no injectivity assumption on the surrounding coordinate bank.
-/

namespace Purelib.Geometry.Rational.Triangulation

open Purelib.Data.Gaussian.Basic (Canonical gaussian_eq_of_sub_eq_zero)
open Purelib.Data.Fin
open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.Topology.Mesh
open Purelib.Topology.Polygon

variable {vertexCount faceCount : Nat}

/-- Every point on a supporting side has zero reading on that side. -/
private theorem side_reading_zero (first last : Canonical) (time : Fraction.Rational) :
    Affine.Triangle.determinant first last (Affine.line first (last - first) time) = 0 := by
  rewrite [Affine.Triangle.determinant_line]
  unfold Affine.Triangle.determinant
  ring1

/-- The opposite corner of a positive triangle is off its first supporting side. -/
private theorem third_not_on_first (first second third : Canonical)
    (positive : 0 < Affine.Triangle.determinant first second third) (time : Fraction.Rational) :
    Affine.line first (second - first) time ≠ third := by
  intro same
  exact positive.ne' ((congrArg (Affine.Triangle.determinant first second) same).symm.trans
    (side_reading_zero first second time))

/-- Consecutive supporting sides of a positive triangle meet only at their common corner. -/
private theorem adjacent_sides_meeting (first second third : Canonical)
    (positive : 0 < Affine.Triangle.determinant first second third)
    (firstTime lastTime : Fraction.Rational)
    (meeting : Affine.line first (second - first) firstTime =
      Affine.line second (third - second) lastTime) :
    Affine.line first (second - first) firstTime = second := by
  have product : lastTime * Affine.Triangle.determinant first second third =
      0 * Affine.Triangle.determinant first second third := by
    calc
      _ = Affine.Triangle.determinant first second
          (Affine.line second (third - second) lastTime) := by
        rewrite [Affine.Triangle.determinant_line]
        unfold Affine.Triangle.determinant
        ring1
      _ = Affine.Triangle.determinant first second
          (Affine.line first (second - first) firstTime) :=
        congrArg (Affine.Triangle.determinant first second) meeting.symm
      _ = 0 * Affine.Triangle.determinant first second third :=
        (side_reading_zero first second firstTime).trans (by ring1)
  have lastZero := Fraction.Field.mul_right_cancel_of_ne positive.ne' product
  exact meeting.trans ((congrArg (Affine.line second (third - second)) lastZero).trans
    (Affine.line_zero second (third - second)))

/-- A corner on an original boundary side of a positive indexed triangle is one of its endpoints.

The parameter may lie anywhere on the supporting line. Positive area
excludes the opposite indexed corner without requiring the coordinate
bank to be injective away from this original triangle.
-/
public theorem boundary_edge_vertex_meeting (coordinates : Fin vertexCount → Canonical)
    (triangle : Stokes.OrientedTriangle vertexCount)
    (positive : 0 < Affine.Triangle.determinant (coordinates triangle.first)
      (coordinates triangle.second) (coordinates triangle.third))
    (edge : Stokes.OrientedEdge vertexCount) (member : edge ∈ triangle.boundary)
    (vertex : Fin vertexCount)
    (corner : CornerWalks.OrientedTriangle.ContainsVertex triangle vertex)
    (time : Fraction.Rational)
    (meeting : Affine.line (coordinates edge.start)
      (coordinates edge.finish - coordinates edge.start) time = coordinates vertex) :
    vertex = edge.start ∨ vertex = edge.finish := by
  rcases Membership.mem_cons.mp member with same | member
  · cases same
    rcases corner with atFirst | atSecond | atThird
    · exact Or.inl atFirst
    · exact Or.inr atSecond
    · exact (third_not_on_first _ _ _ positive time
        (meeting.trans (congrArg coordinates atThird))).elim
  · rcases Membership.mem_cons.mp member with same | member
    · cases same
      rcases corner with atFirst | atSecond | atThird
      · have rotated := positive.trans_eq (Affine.Triangle.determinant_rotate
          (coordinates triangle.second) (coordinates triangle.third) (coordinates triangle.first))
        exact (third_not_on_first _ _ _ rotated time
          (meeting.trans (congrArg coordinates atFirst))).elim
      · exact Or.inl atSecond
      · exact Or.inr atThird
    · have same := Membership.mem_singleton.mp member
      cases same
      rcases corner with atFirst | atSecond | atThird
      · exact Or.inr atFirst
      · have rotated := positive.trans_eq (Affine.Triangle.determinant_rotate
          (coordinates triangle.first) (coordinates triangle.second) (coordinates triangle.third)).symm
        exact (third_not_on_first _ _ _ rotated time
          (meeting.trans (congrArg coordinates atSecond))).elim
      · exact Or.inl atThird

/-- Two original boundary sides of one positive indexed triangle coincide or meet at a shared indexed endpoint.

Both original directed edge memberships are retained. The two parameters
may be arbitrary: distinct supporting sides already meet only at their
common corner, whose original coordinate is the supplied point.
-/
public theorem boundary_edges_meeting (coordinates : Fin vertexCount → Canonical)
    (triangle : Stokes.OrientedTriangle vertexCount)
    (positive : 0 < Affine.Triangle.determinant (coordinates triangle.first)
      (coordinates triangle.second) (coordinates triangle.third))
    (first last : Stokes.OrientedEdge vertexCount)
    (firstMember : first ∈ triangle.boundary) (lastMember : last ∈ triangle.boundary)
    (point : Canonical) (firstTime lastTime : Fraction.Rational)
    (firstMeeting : Affine.line (coordinates first.start)
      (coordinates first.finish - coordinates first.start) firstTime = point)
    (lastMeeting : Affine.line (coordinates last.start)
      (coordinates last.finish - coordinates last.start) lastTime = point) :
    first = last ∨ ∃ vertex : Fin vertexCount,
      (vertex = first.start ∨ vertex = first.finish) ∧
        (vertex = last.start ∨ vertex = last.finish) ∧ coordinates vertex = point := by
  have secondPositive := positive.trans_eq (Affine.Triangle.determinant_rotate
    (coordinates triangle.second) (coordinates triangle.third) (coordinates triangle.first))
  have thirdPositive := positive.trans_eq (Affine.Triangle.determinant_rotate
    (coordinates triangle.first) (coordinates triangle.second) (coordinates triangle.third)).symm
  rcases Membership.mem_cons.mp firstMember with same | firstMember
  · cases same
    rcases Membership.mem_cons.mp lastMember with same | lastMember
    · cases same
      exact Or.inl rfl
    · rcases Membership.mem_cons.mp lastMember with same | lastMember
      · cases same
        exact Or.inr ⟨triangle.second, Or.inr rfl, Or.inl rfl,
          (adjacent_sides_meeting _ _ _ positive firstTime lastTime
            (firstMeeting.trans lastMeeting.symm)).symm.trans firstMeeting⟩
      · have same := Membership.mem_singleton.mp lastMember
        cases same
        exact Or.inr ⟨triangle.first, Or.inl rfl, Or.inr rfl,
          (adjacent_sides_meeting _ _ _ thirdPositive lastTime firstTime
            (lastMeeting.trans firstMeeting.symm)).symm.trans lastMeeting⟩
  · rcases Membership.mem_cons.mp firstMember with same | firstMember
    · cases same
      rcases Membership.mem_cons.mp lastMember with same | lastMember
      · cases same
        exact Or.inr ⟨triangle.second, Or.inl rfl, Or.inr rfl,
          (adjacent_sides_meeting _ _ _ positive lastTime firstTime
            (lastMeeting.trans firstMeeting.symm)).symm.trans lastMeeting⟩
      · rcases Membership.mem_cons.mp lastMember with same | lastMember
        · cases same
          exact Or.inl rfl
        · have same := Membership.mem_singleton.mp lastMember
          cases same
          exact Or.inr ⟨triangle.third, Or.inr rfl, Or.inl rfl,
            (adjacent_sides_meeting _ _ _ secondPositive firstTime lastTime
              (firstMeeting.trans lastMeeting.symm)).symm.trans firstMeeting⟩
    · have same := Membership.mem_singleton.mp firstMember
      cases same
      rcases Membership.mem_cons.mp lastMember with same | lastMember
      · cases same
        exact Or.inr ⟨triangle.first, Or.inr rfl, Or.inl rfl,
          (adjacent_sides_meeting _ _ _ thirdPositive firstTime lastTime
            (firstMeeting.trans lastMeeting.symm)).symm.trans firstMeeting⟩
      · rcases Membership.mem_cons.mp lastMember with same | lastMember
        · cases same
          exact Or.inr ⟨triangle.third, Or.inl rfl, Or.inr rfl,
            (adjacent_sides_meeting _ _ _ secondPositive lastTime firstTime
              (lastMeeting.trans firstMeeting.symm)).symm.trans lastMeeting⟩
        · have same := Membership.mem_singleton.mp lastMember
          cases same
          exact Or.inl rfl

/-- The first two coordinate corners of a positive triangle are distinct. -/
private theorem first_ne_second (first second third : Canonical)
    (positive : 0 < Affine.Triangle.determinant first second third) : first ≠ second := by
  intro same
  have zero : Affine.Triangle.determinant first second third = 0 := by
    rewrite [same]
    unfold Affine.Triangle.determinant
    ring1
  exact positive.ne' zero

/-- Every original boundary side of a positive triangle has distinct coordinate endpoints.

The original directed boundary membership selects the two retained
coordinate corners. Positive area excludes their coincidence in each of
the triangle's three cyclic side positions.
-/
public theorem boundary_edge_coordinates_ne (coordinates : Fin vertexCount → Canonical)
    (triangle : Stokes.OrientedTriangle vertexCount)
    (positive : 0 < Affine.Triangle.determinant (coordinates triangle.first)
      (coordinates triangle.second) (coordinates triangle.third))
    (edge : Stokes.OrientedEdge vertexCount) (member : edge ∈ triangle.boundary) :
    coordinates edge.start ≠ coordinates edge.finish := by
  rcases Membership.mem_cons.mp member with same | member
  · cases same
    exact first_ne_second _ _ _ positive
  · rcases Membership.mem_cons.mp member with same | member
    · cases same
      exact first_ne_second _ _ _ (positive.trans_eq (Affine.Triangle.determinant_rotate
        (coordinates triangle.second) (coordinates triangle.third) (coordinates triangle.first)))
    · have same := Membership.mem_singleton.mp member
      cases same
      exact first_ne_second _ _ _ (positive.trans_eq (Affine.Triangle.determinant_rotate
        (coordinates triangle.first) (coordinates triangle.second) (coordinates triangle.third)).symm)

/-- A positive triangle's original boundary side has an injective supporting-line reading. -/
private theorem boundary_edge_line_injective (coordinates : Fin vertexCount → Canonical)
    (triangle : Stokes.OrientedTriangle vertexCount)
    (positive : 0 < Affine.Triangle.determinant (coordinates triangle.first)
      (coordinates triangle.second) (coordinates triangle.third))
    (edge : Stokes.OrientedEdge vertexCount) (member : edge ∈ triangle.boundary) :
    Function.Injective (Affine.line (coordinates edge.start)
      (coordinates edge.finish - coordinates edge.start)) := by
  apply Affine.line_injective
  intro zero
  exact boundary_edge_coordinates_ne coordinates triangle positive edge member
    (gaussian_eq_of_sub_eq_zero zero).symm

/-- The midpoint of an original positive boundary side differs from both coordinate endpoints. -/
private theorem boundary_edge_midpoint_ne (coordinates : Fin vertexCount → Canonical)
    (triangle : Stokes.OrientedTriangle vertexCount)
    (positive : 0 < Affine.Triangle.determinant (coordinates triangle.first)
      (coordinates triangle.second) (coordinates triangle.third))
    (edge : Stokes.OrientedEdge vertexCount) (member : edge ∈ triangle.boundary) :
    let midpoint := Affine.line (coordinates edge.start)
      (coordinates edge.finish - coordinates edge.start) (1 / 2)
    midpoint ≠ coordinates edge.start ∧ midpoint ≠ coordinates edge.finish := by
  have injective := boundary_edge_line_injective coordinates triangle positive edge member
  constructor
  · intro same
    exact (by decide : (1 / 2 : Fraction.Rational) ≠ 0)
      (injective (same.trans (Affine.line_zero _ _).symm))
  · intro same
    exact (by decide : (1 / 2 : Fraction.Rational) ≠ 1)
      (injective (same.trans (Affine.line_one _ _).symm))

/-- A positive triangle's three original directed side readings have distinct bounded side positions.

Equality of two side occurrences identifies their starting coordinates.
The three positive cyclic area readings distinguish those coordinates,
leaving only equality of the original bounded side positions.
-/
private theorem triangle_edge_injective (coordinates : Fin vertexCount → Canonical)
    (triangle : Stokes.OrientedTriangle vertexCount)
    (positive : 0 < Affine.Triangle.determinant (coordinates triangle.first)
      (coordinates triangle.second) (coordinates triangle.third)) :
    Function.Injective triangle.edge := by
  have firstSecond := first_ne_second _ _ _ positive
  have secondThird := first_ne_second _ _ _ (positive.trans_eq (Affine.Triangle.determinant_rotate
    (coordinates triangle.second) (coordinates triangle.third) (coordinates triangle.first)))
  have thirdFirst := first_ne_second _ _ _ (positive.trans_eq (Affine.Triangle.determinant_rotate
    (coordinates triangle.first) (coordinates triangle.second) (coordinates triangle.third)).symm)
  intro first last same
  have starts := congrArg (fun edge => coordinates edge.start) same
  rcases Cases.three first with firstZero | firstOne | firstTwo
  · cases firstZero
    rcases Cases.three last with lastZero | lastOne | lastTwo
    · cases lastZero
      rfl
    · cases lastOne
      exact (firstSecond starts).elim
    · cases lastTwo
      exact (thirdFirst starts.symm).elim
  · cases firstOne
    rcases Cases.three last with lastZero | lastOne | lastTwo
    · cases lastZero
      exact (firstSecond starts.symm).elim
    · cases lastOne
      rfl
    · cases lastTwo
      exact (secondThird starts).elim
  · cases firstTwo
    rcases Cases.three last with lastZero | lastOne | lastTwo
    · cases lastZero
      exact (thirdFirst starts).elim
    · cases lastOne
      exact (secondThird starts.symm).elim
    · cases lastTwo
      rfl

/-- Equal original directed face sides identify both their retained face and bounded side occurrence.

The face contact law is tested at the common side's midpoint. A corner
contact is impossible there. A distinct shared side would also force an
endpoint, while a reversed occurrence in the same positive face contradicts
its distinct coordinate endpoints.
-/
public theorem face_edge_injective (coordinates : Fin vertexCount → Canonical)
    (mesh : Stokes.Triangulation vertexCount faceCount)
    (positive : ∀ face : Fin faceCount,
      0 < Affine.Triangle.determinant (coordinates (mesh.faces face).first)
        (coordinates (mesh.faces face).second) (coordinates (mesh.faces face).third))
    (intersections : FaceIntersections coordinates mesh)
    (first : Fin faceCount) (firstSide : Fin 3) (last : Fin faceCount) (lastSide : Fin 3)
    (same : (mesh.faces first).edge firstSide = (mesh.faces last).edge lastSide) :
    first = last ∧ firstSide = lastSide := by
  let edge := (mesh.faces first).edge firstSide
  have firstMember : edge ∈ (mesh.faces first).boundary :=
    (Stokes.OrientedTriangle.boundary_mem_iff _ _).mpr ⟨firstSide, rfl⟩
  have lastMember : edge ∈ (mesh.faces last).boundary :=
    (Stokes.OrientedTriangle.boundary_mem_iff _ _).mpr ⟨lastSide, same.symm⟩
  let midpoint := Affine.line (coordinates edge.start)
    (coordinates edge.finish - coordinates edge.start) (1 / 2)
  have midpointNe := boundary_edge_midpoint_ne coordinates (mesh.faces first)
    (positive first) edge firstMember
  have unit : (0 : Fraction.Rational) ≤ 1 / 2 ∧ (1 / 2 : Fraction.Rational) ≤ 1 := by
    constructor <;> decide
  have firstContains : FaceContains coordinates mesh first midpoint :=
    face_contains_edge coordinates mesh first edge firstMember unit
  have lastContains : FaceContains coordinates mesh last midpoint :=
    face_contains_edge coordinates mesh last edge lastMember unit
  have faceSame : first = last := by
    rcases (intersections first last midpoint).mp ⟨firstContains, lastContains⟩ with
      ⟨faceSame, _⟩ | ⟨vertex, firstCorner, _, vertexMeeting⟩ |
      ⟨shared, firstShared, lastShared, time, _, sharedMeeting⟩
    · exact faceSame
    · have endpoint := boundary_edge_vertex_meeting coordinates (mesh.faces first) (positive first)
        edge firstMember vertex firstCorner (1 / 2) vertexMeeting.symm
      exact endpoint.elim
        (fun atStart => (midpointNe.1 (vertexMeeting.symm.trans (congrArg coordinates atStart))).elim)
        (fun atFinish => (midpointNe.2 (vertexMeeting.symm.trans (congrArg coordinates atFinish))).elim)
    · rcases boundary_edges_meeting coordinates (mesh.faces first) (positive first) edge shared
        firstMember firstShared midpoint (1 / 2) time rfl sharedMeeting with edgeSame |
        ⟨vertex, endpoint, _, vertexMeeting⟩
      · have reversedMember : edge.reverse ∈ (mesh.faces last).boundary :=
          Eq.mpr (congrArg (fun current => current.reverse ∈ (mesh.faces last).boundary) edgeSame) lastShared
        have reverseMeeting : Affine.line (coordinates edge.reverse.start)
            (coordinates edge.reverse.finish - coordinates edge.reverse.start) (1 / 2) = midpoint := by
          have reverse := Affine.Segment.line_reverse (coordinates edge.start) (coordinates edge.finish)
            (1 / 2)
          have complement : (1 : Fraction.Rational) - 1 / 2 = 1 / 2 := by decide
          rewrite [complement] at reverse
          exact reverse
        rcases boundary_edges_meeting coordinates (mesh.faces last) (positive last) edge edge.reverse
            lastMember reversedMember midpoint (1 / 2) (1 / 2) rfl reverseMeeting with reversed |
            ⟨vertex, endpoint, _, vertexMeeting⟩
        · have endpoints := (congrArg Stokes.OrientedEdge.start reversed).trans
            (Stokes.OrientedEdge.reverse_start edge)
          exact (boundary_edge_coordinates_ne coordinates (mesh.faces first) (positive first) edge firstMember
            (congrArg coordinates endpoints)).elim
        · exact endpoint.elim
            (fun atStart => (midpointNe.1 (vertexMeeting.symm.trans (congrArg coordinates atStart))).elim)
            (fun atFinish => (midpointNe.2 (vertexMeeting.symm.trans (congrArg coordinates atFinish))).elim)
      · exact endpoint.elim
          (fun atStart => (midpointNe.1 (vertexMeeting.symm.trans (congrArg coordinates atStart))).elim)
          (fun atFinish => (midpointNe.2 (vertexMeeting.symm.trans (congrArg coordinates atFinish))).elim)
  refine ⟨faceSame, ?_⟩
  exact triangle_edge_injective coordinates (mesh.faces first) (positive first)
    (same.trans (congrArg (fun face => (mesh.faces face).edge lastSide) faceSame.symm))

/-- Positive faces with exact indexed contacts have no duplicate original directed edge occurrences.

The complete original ordered edge spine remains unchanged. Equality of
any two original side readings identifies both their bounded face and
side positions, giving duplicate-freeness through the retained Stokes law.
-/
public theorem edgeOccurrences_nodup (coordinates : Fin vertexCount → Canonical)
    (mesh : Stokes.Triangulation vertexCount faceCount)
    (positive : ∀ face : Fin faceCount,
      0 < Affine.Triangle.determinant (coordinates (mesh.faces face).first)
        (coordinates (mesh.faces face).second) (coordinates (mesh.faces face).third))
    (intersections : FaceIntersections coordinates mesh) :
    (Stokes.triangleEdgeOccurrences mesh.faces).Nodup :=
  Stokes.triangleEdgeOccurrences_nodup mesh.faces
    (face_edge_injective coordinates mesh positive intersections)

end Purelib.Geometry.Rational.Triangulation
