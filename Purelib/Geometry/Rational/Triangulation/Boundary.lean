module

public import Purelib.Geometry.Rational.Triangulation.Edges
import Purelib.Data.List.Membership
import Purelib.Data.Rat.Fraction
import Purelib.Topology.Mesh.CornerWalks
import Purelib.Topology.Mesh.EdgeCancellation.Boundary
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Polygon.Stokes.Occurrences
import Purelib.Tactic.Ring

/-!
# Contacts on original exposed mesh edges

A retained boundary edge identifies an actual supporting face. Exact face
contacts then identify every other face meeting that edge, keeping its
original endpoint labels and excluding an opposite interior occurrence.
-/

public section

namespace Purelib.Geometry.Rational.Triangulation

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Topology.Mesh
open Purelib.Topology.Polygon

variable {vertexCount faceCount : Nat}

/-- Three strict side readings exclude every original indexed corner of the same triangle. -/
private theorem strict_not_corner (coordinates : Fin vertexCount → Canonical)
    (triangle : Stokes.OrientedTriangle vertexCount) (point : Canonical)
    (strict : 0 < Affine.Triangle.determinant (coordinates triangle.first) (coordinates triangle.second) point ∧
      0 < Affine.Triangle.determinant (coordinates triangle.second) (coordinates triangle.third) point ∧
      0 < Affine.Triangle.determinant (coordinates triangle.third) (coordinates triangle.first) point)
    (corner : Fin vertexCount) (member : CornerWalks.OrientedTriangle.ContainsVertex triangle corner) :
    coordinates corner ≠ point := by
  intro same
  rcases member with rfl | rfl | rfl
  · apply strict.1.ne'
    rewrite [← same]
    unfold Affine.Triangle.determinant
    ring1
  · apply strict.1.ne'
    rewrite [← same]
    unfold Affine.Triangle.determinant
    ring1
  · apply strict.2.1.ne'
    rewrite [← same]
    unfold Affine.Triangle.determinant
    ring1

/-- Every original boundary occurrence has a positive reading at a strict point of its triangle. -/
private theorem strict_boundary_reading (coordinates : Fin vertexCount → Canonical)
    (triangle : Stokes.OrientedTriangle vertexCount) (point : Canonical)
    (strict : 0 < Affine.Triangle.determinant (coordinates triangle.first) (coordinates triangle.second) point ∧
      0 < Affine.Triangle.determinant (coordinates triangle.second) (coordinates triangle.third) point ∧
      0 < Affine.Triangle.determinant (coordinates triangle.third) (coordinates triangle.first) point)
    (edge : Stokes.OrientedEdge vertexCount) (member : edge ∈ triangle.boundary) :
    0 < Affine.Triangle.determinant (coordinates edge.start) (coordinates edge.finish) point := by
  rcases Membership.mem_cons.mp member with same | remaining
  · cases same
    exact strict.1
  · rcases Membership.mem_cons.mp remaining with same | remaining
    · cases same
      exact strict.2.1
    · have same := Membership.mem_singleton.mp remaining
      cases same
      exact strict.2.2

/-- A face meeting an exposed edge contains its actual edge or one of the edge's indexed endpoints.

The incidence certificate supplies an original supporting face. Its exact
contacts with the supplied face exclude transverse crossings and partial
overlaps. Absence of the edge's reverse rules out an opposite interior
face occurrence, retaining the original exposed orientation.
-/
theorem FaceIntersections.boundary_contact (coordinates : Fin vertexCount → Canonical)
    (mesh : Stokes.Triangulation vertexCount faceCount)
    (positive : ∀ face : Fin faceCount,
      0 < Affine.Triangle.determinant (coordinates (mesh.faces face).first)
        (coordinates (mesh.faces face).second) (coordinates (mesh.faces face).third))
    (intersections : FaceIntersections coordinates mesh)
    (edge : Stokes.OrientedEdge vertexCount) (boundary : edge ∈ mesh.boundary)
    (reverseAbsent : edge.reverse ∉ Stokes.triangleEdgeOccurrences mesh.faces)
    (face : Fin faceCount) (point : Canonical) (time : Fraction.Rational)
    (unit : 0 ≤ time ∧ time ≤ 1)
    (meeting : Affine.line (coordinates edge.start)
      (coordinates edge.finish - coordinates edge.start) time = point)
    (member : FaceContains coordinates mesh face point) :
    (∃ vertex : Fin vertexCount, (vertex = edge.start ∨ vertex = edge.finish) ∧
      CornerWalks.OrientedTriangle.ContainsVertex (mesh.faces face) vertex ∧ coordinates vertex = point) ∨
      edge ∈ (mesh.faces face).boundary := by
  obtain ⟨host, side, hostRead⟩ := mesh.boundary_edge_occurs edge boundary
  have hostMember : edge ∈ (mesh.faces host).boundary :=
    (Stokes.OrientedTriangle.boundary_mem_iff _ _).mpr ⟨side, hostRead⟩
  have hostPoint : FaceContains coordinates mesh host point :=
    Eq.mp (congrArg (FaceContains coordinates mesh host) meeting)
      (face_contains_edge coordinates mesh host edge hostMember unit)
  rcases (intersections host face point).mp ⟨hostPoint, member⟩ with
    ⟨same, _⟩ | ⟨vertex, hostCorner, faceCorner, same⟩ |
    ⟨shared, hostShared, faceShared, sharedTime, _sharedUnit, sharedPoint⟩
  · exact Or.inr (Eq.mp (congrArg (fun index => edge ∈ (mesh.faces index).boundary) same) hostMember)
  · exact Or.inl ⟨vertex, boundary_edge_vertex_meeting coordinates (mesh.faces host) (positive host)
      edge hostMember vertex hostCorner time (meeting.trans same.symm), faceCorner, same⟩
  · rcases boundary_edges_meeting coordinates (mesh.faces host) (positive host) edge shared
      hostMember hostShared point time sharedTime meeting sharedPoint with same |
      ⟨vertex, edgeEndpoint, sharedEndpoint, same⟩
    · cases same
      obtain ⟨sharedSide, sharedRead⟩ :=
        (Stokes.OrientedTriangle.boundary_mem_iff _ _).mp faceShared
      exact (reverseAbsent ((Stokes.triangleEdgeOccurrences_mem_iff _ _).mpr
        ⟨face, sharedSide, sharedRead⟩)).elim
    · have corner := CornerWalks.OrientedTriangle.edge_contains faceShared
        (sharedEndpoint.elim Or.inr Or.inl)
      exact Or.inl ⟨vertex, edgeEndpoint, corner, same⟩

/-- A reduced boundary of the same positive contact-certified mesh has no reversed interior occurrence. -/
theorem FaceIntersections.boundary_reverse_absent (coordinates : Fin vertexCount → Canonical)
    (mesh : Stokes.Triangulation vertexCount faceCount)
    (positive : ∀ face : Fin faceCount,
      0 < Affine.Triangle.determinant (coordinates (mesh.faces face).first)
        (coordinates (mesh.faces face).second) (coordinates (mesh.faces face).third))
    (intersections : FaceIntersections coordinates mesh)
    (reduced : mesh.boundary.Pairwise (fun first last => first ≠ last.reverse))
    (edge : Stokes.OrientedEdge vertexCount) (boundary : edge ∈ mesh.boundary) :
    edge.reverse ∉ Stokes.triangleEdgeOccurrences mesh.faces := by
  have unique := edgeOccurrences_nodup coordinates mesh positive intersections
  have nonloop (current : Stokes.OrientedEdge vertexCount)
      (member : current ∈ Stokes.triangleEdgeOccurrences mesh.faces) : current.start ≠ current.finish := by
    obtain ⟨face, side, same⟩ := (Stokes.triangleEdgeOccurrences_mem_iff _ _).mp member
    have atFace : current ∈ (mesh.faces face).boundary :=
      (Stokes.OrientedTriangle.boundary_mem_iff _ _).mpr ⟨side, same⟩
    intro sameEndpoints
    exact boundary_edge_coordinates_ne coordinates (mesh.faces face) (positive face) current atFace
      (congrArg coordinates sameEndpoints)
  exact ((mesh.boundary_mem_iff unique nonloop reduced edge).mp boundary).2

/-- A face containing an original exposed edge's starting coordinate retains that same indexed corner.

Exact contacts identify an endpoint or the whole original directed edge.
Positive area in the edge's retained supporting face separates its two
coordinate endpoints, so the endpoint case keeps the original start label.
-/
theorem FaceIntersections.boundary_start_in_face (coordinates : Fin vertexCount → Canonical)
    (mesh : Stokes.Triangulation vertexCount faceCount)
    (positive : ∀ face : Fin faceCount,
      0 < Affine.Triangle.determinant (coordinates (mesh.faces face).first)
        (coordinates (mesh.faces face).second) (coordinates (mesh.faces face).third))
    (intersections : FaceIntersections coordinates mesh)
    (edge : Stokes.OrientedEdge vertexCount) (boundary : edge ∈ mesh.boundary)
    (reverseAbsent : edge.reverse ∉ Stokes.triangleEdgeOccurrences mesh.faces)
    (face : Fin faceCount) (member : FaceContains coordinates mesh face (coordinates edge.start)) :
    CornerWalks.OrientedTriangle.ContainsVertex (mesh.faces face) edge.start := by
  obtain ⟨host, side, hostRead⟩ := mesh.boundary_edge_occurs edge boundary
  have atHost : edge ∈ (mesh.faces host).boundary :=
    (Stokes.OrientedTriangle.boundary_mem_iff _ _).mpr ⟨side, hostRead⟩
  have apart := boundary_edge_coordinates_ne coordinates (mesh.faces host) (positive host) edge atHost
  rcases intersections.boundary_contact coordinates mesh positive edge boundary reverseAbsent
      face (coordinates edge.start) 0 (by decide) (Affine.line_zero _ _) member with
    ⟨corner, endpoint, atFace, same⟩ | atFace
  · rcases endpoint with start | finish
    · exact Eq.mp (congrArg (CornerWalks.OrientedTriangle.ContainsVertex (mesh.faces face)) start) atFace
    · have impossible := (congrArg coordinates finish).symm.trans same
      exact (apart impossible.symm).elim
  · exact CornerWalks.OrientedTriangle.edge_contains atFace (Or.inl rfl)

/-- An original exposed mesh edge misses the strict interior of every original positive face.

The same incidence and contact certificates place every possible meeting
on an indexed face corner or its original directed boundary. Three strict
side readings exclude both cases, including the exposed edge's endpoints.
-/
theorem FaceIntersections.boundary_avoids_strict (coordinates : Fin vertexCount → Canonical)
    (mesh : Stokes.Triangulation vertexCount faceCount)
    (positive : ∀ face : Fin faceCount,
      0 < Affine.Triangle.determinant (coordinates (mesh.faces face).first)
        (coordinates (mesh.faces face).second) (coordinates (mesh.faces face).third))
    (intersections : FaceIntersections coordinates mesh)
    (edge : Stokes.OrientedEdge vertexCount) (boundary : edge ∈ mesh.boundary)
    (reverseAbsent : edge.reverse ∉ Stokes.triangleEdgeOccurrences mesh.faces)
    (face : Fin faceCount) (point : Canonical)
    (strict :
      0 < Affine.Triangle.determinant (coordinates (mesh.faces face).first)
        (coordinates (mesh.faces face).second) point ∧
      0 < Affine.Triangle.determinant (coordinates (mesh.faces face).second)
        (coordinates (mesh.faces face).third) point ∧
      0 < Affine.Triangle.determinant (coordinates (mesh.faces face).third)
        (coordinates (mesh.faces face).first) point)
    (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1) :
    Affine.line (coordinates edge.start) (coordinates edge.finish - coordinates edge.start) time ≠ point := by
  have member : FaceContains coordinates mesh face point :=
    Affine.Triangle.contains_of_determinants_nonnegative _ _ _ _ (positive face)
      strict.1.1 strict.2.1.1 strict.2.2.1
  intro meeting
  rcases intersections.boundary_contact coordinates mesh positive edge boundary reverseAbsent
      face point time unit meeting member with ⟨corner, _endpoint, atFace, same⟩ | atFace
  · exact strict_not_corner coordinates (mesh.faces face) point strict corner atFace same
  · apply (strict_boundary_reading coordinates (mesh.faces face) point strict edge atFace).ne'
    rewrite [← meeting, Affine.Triangle.determinant_line]
    unfold Affine.Triangle.determinant
    ring1

end Purelib.Geometry.Rational.Triangulation
