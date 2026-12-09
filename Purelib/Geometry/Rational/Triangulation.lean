module

public import Purelib.Geometry.Rational.Affine.Triangle
public import Purelib.Topology.Mesh.CornerWalks
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Data.Gaussian.Basic
import Purelib.Data.List.Membership
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Topology.Polygon.Stokes
import Purelib.Tactic.Ring

/-!
# Rational realizations of indexed triangle meshes

Filled faces read one original coordinate bank. Their contacts retain the
same bounded face occurrences, shared vertex labels and opposite directed
edge occurrences, including an explicit parameter on each shared edge.
-/

public section

namespace Purelib.Geometry.Rational.Triangulation

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational
open Purelib.Topology.Mesh
open Purelib.Topology.Polygon

variable {vertexCount faceCount : Nat}

/-- Membership in an original indexed face retains its two unit affine parameters. -/
@[expose] def FaceContains (coordinates : Fin vertexCount → Canonical)
    (mesh : Stokes.Triangulation vertexCount faceCount) (face : Fin faceCount) (point : Canonical) : Prop :=
  Affine.Triangle.Contains (coordinates (mesh.faces face).first)
    (coordinates (mesh.faces face).second) (coordinates (mesh.faces face).third) point

/-- An indexed corner belongs to the same original filled face. -/
theorem face_contains_vertex (coordinates : Fin vertexCount → Canonical)
    (mesh : Stokes.Triangulation vertexCount faceCount) (face : Fin faceCount) (corner : Fin vertexCount)
    (member : CornerWalks.OrientedTriangle.ContainsVertex (mesh.faces face) corner) :
    FaceContains coordinates mesh face (coordinates corner) := by
  rcases member with same | same | same
  · rewrite [same]
    exact Affine.Triangle.contains_first _ _ _
  · rewrite [same]
    exact Affine.Triangle.contains_second _ _ _
  · rewrite [same]
    exact Affine.Triangle.contains_third _ _ _

/-- Each unit point of an original directed boundary edge belongs to its retained face.

The bounded boundary occurrence selects its original endpoint labels. The
closing side uses the same coordinates with the complementary parameter.
-/
theorem face_contains_edge (coordinates : Fin vertexCount → Canonical)
    (mesh : Stokes.Triangulation vertexCount faceCount) (face : Fin faceCount)
    (edge : Stokes.OrientedEdge vertexCount) (member : edge ∈ (mesh.faces face).boundary)
    {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    FaceContains coordinates mesh face
      (Affine.line (coordinates edge.start) (coordinates edge.finish - coordinates edge.start) time) := by
  rcases Membership.mem_cons.mp member with same | remaining
  · cases same
    exact Affine.Triangle.contains_firstSide _ _ _ unit
  · rcases Membership.mem_cons.mp remaining with same | remaining
    · cases same
      exact Affine.Triangle.contains_middleSide _ _ _ unit
    · have same := Membership.mem_singleton.mp remaining
      cases same
      have complement : 0 ≤ 1 - time ∧ 1 - time ≤ 1 :=
        ⟨Arithmetic.sub_nonneg_direct unit.2,
          (Arithmetic.sub_le_sub_left_direct unit.1 1).trans_eq (by ring1)⟩
      have contained := Affine.Triangle.contains_lastSide
        (coordinates (mesh.faces face).first) (coordinates (mesh.faces face).second)
        (coordinates (mesh.faces face).third) complement
      exact Eq.mp (congrArg (Affine.Triangle.Contains _ _ _)
        (Affine.Segment.line_reverse
          (coordinates (mesh.faces face).third) (coordinates (mesh.faces face).first) time)) contained

/-- Two faces meet through their identical occurrence, an indexed corner or an opposite shared edge.

Every branch retains the original mesh and coordinate bank. A shared edge
keeps both directed boundary memberships and an explicit unit parameter
on its original endpoints.
-/
@[expose] def FaceContact (coordinates : Fin vertexCount → Canonical)
    (mesh : Stokes.Triangulation vertexCount faceCount) (first last : Fin faceCount)
    (point : Canonical) : Prop :=
  (first = last ∧ FaceContains coordinates mesh first point) ∨
    (∃ corner : Fin vertexCount,
      CornerWalks.OrientedTriangle.ContainsVertex (mesh.faces first) corner ∧
        CornerWalks.OrientedTriangle.ContainsVertex (mesh.faces last) corner ∧ coordinates corner = point) ∨
    (∃ edge : Stokes.OrientedEdge vertexCount,
      edge ∈ (mesh.faces first).boundary ∧ edge.reverse ∈ (mesh.faces last).boundary ∧
        ∃ time : Fraction.Rational, (0 ≤ time ∧ time ≤ 1) ∧
          Affine.line (coordinates edge.start) (coordinates edge.finish - coordinates edge.start) time = point)

/-- Swapping the original faces reverses the same shared directed edge and its parameter. -/
theorem FaceContact.symm {coordinates : Fin vertexCount → Canonical}
    {mesh : Stokes.Triangulation vertexCount faceCount} {first last : Fin faceCount} {point : Canonical}
    (contact : FaceContact coordinates mesh first last point) :
    FaceContact coordinates mesh last first point := by
  rcases contact with ⟨same, member⟩ | ⟨corner, firstAt, lastAt, same⟩ |
    ⟨edge, firstAt, lastAt, time, unit, same⟩
  · exact Or.inl ⟨same.symm,
      Eq.mp (congrArg (fun index => FaceContains coordinates mesh index point) same) member⟩
  · exact Or.inr (Or.inl ⟨corner, lastAt, firstAt, same⟩)
  · refine Or.inr (Or.inr ⟨edge.reverse, lastAt, ?_, 1 - time, ?_, ?_⟩)
    · rewrite [Stokes.OrientedEdge.reverse_reverse]
      exact firstAt
    · exact ⟨Arithmetic.sub_nonneg_direct unit.2,
        (Arithmetic.sub_le_sub_left_direct unit.1 1).trans_eq (by ring1)⟩
    · exact (Affine.Segment.line_reverse (coordinates edge.start) (coordinates edge.finish) time).trans same

/-- A retained common indexed corner or opposite edge belongs to both original filled faces. -/
theorem FaceContact.members {coordinates : Fin vertexCount → Canonical}
    {mesh : Stokes.Triangulation vertexCount faceCount} {first last : Fin faceCount} {point : Canonical}
    (contact : FaceContact coordinates mesh first last point) :
    FaceContains coordinates mesh first point ∧ FaceContains coordinates mesh last point := by
  rcases contact with ⟨same, member⟩ | ⟨corner, firstAt, lastAt, same⟩ |
    ⟨edge, firstAt, lastAt, time, unit, same⟩
  · exact ⟨member, Eq.mp (congrArg (fun index => FaceContains coordinates mesh index point) same) member⟩
  · exact ⟨Eq.mp (congrArg (FaceContains coordinates mesh first) same)
        (face_contains_vertex coordinates mesh first corner firstAt),
      Eq.mp (congrArg (FaceContains coordinates mesh last) same)
        (face_contains_vertex coordinates mesh last corner lastAt)⟩
  · have complement : 0 ≤ 1 - time ∧ 1 - time ≤ 1 :=
      ⟨Arithmetic.sub_nonneg_direct unit.2,
        (Arithmetic.sub_le_sub_left_direct unit.1 1).trans_eq (by ring1)⟩
    have reverseEq := (Affine.Segment.line_reverse (coordinates edge.start) (coordinates edge.finish) time).trans same
    exact ⟨Eq.mp (congrArg (FaceContains coordinates mesh first) same)
        (face_contains_edge coordinates mesh first edge firstAt unit),
      Eq.mp (congrArg (FaceContains coordinates mesh last) reverseEq)
        (face_contains_edge coordinates mesh last edge.reverse lastAt complement)⟩

/-- Exact face readbacks carry a retained contact into the same faces of another indexed mesh.

The coordinate bank and vertex labels remain fixed. Only the bounded face
occurrences change, through the supplied map and its original face equations.
-/
theorem FaceContact.map_faces {sourceCount targetCount : Nat}
    {coordinates : Fin vertexCount → Canonical}
    {source : Stokes.Triangulation vertexCount sourceCount}
    {target : Stokes.Triangulation vertexCount targetCount}
    (map : Fin sourceCount → Fin targetCount)
    (readback : ∀ face, target.faces (map face) = source.faces face)
    {first last : Fin sourceCount} {point : Canonical}
    (contact : FaceContact coordinates source first last point) :
    FaceContact coordinates target (map first) (map last) point := by
  rcases contact with ⟨same, member⟩ | ⟨corner, firstAt, lastAt, same⟩ |
    ⟨edge, firstAt, lastAt, time, unit, same⟩
  · refine Or.inl ⟨congrArg map same, ?_⟩
    change Affine.Triangle.Contains _ _ _ _
    rewrite [readback]
    exact member
  · refine Or.inr (Or.inl ⟨corner, ?_, ?_, same⟩)
    · rewrite [readback]
      exact firstAt
    · rewrite [readback]
      exact lastAt
  · refine Or.inr (Or.inr ⟨edge, ?_, ?_, time, unit, same⟩)
    · rewrite [readback]
      exact firstAt
    · rewrite [readback]
      exact lastAt

/-- Filled face intersections agree exactly with the original indexed face, corner and edge contacts. -/
@[expose] def FaceIntersections (coordinates : Fin vertexCount → Canonical)
    (mesh : Stokes.Triangulation vertexCount faceCount) : Prop :=
  ∀ (first last : Fin faceCount) (point : Canonical),
    FaceContains coordinates mesh first point ∧ FaceContains coordinates mesh last point ↔
      FaceContact coordinates mesh first last point

end Purelib.Geometry.Rational.Triangulation
