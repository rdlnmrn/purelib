module

public import Purelib.Geometry.Rational.Triangulation
public import Purelib.Topology.Polygon.Stokes.Map
import Purelib.Data.List.Map
import Purelib.Topology.Surface.Sewing.VertexSewing

/-!
# Coordinate-preserving maps of original indexed meshes

The existing vertex-map operation retains every original bounded face.
Exact coordinate readbacks carry filled membership and indexed contacts
through that operation without replacing either coordinate bank.
-/

public section

namespace Purelib.Geometry.Rational.Triangulation

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Topology.Mesh
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing

variable {sourceCount targetCount faceCount : Nat}

/-- Exact original face readbacks transport a complete contact certificate to the same bounded face bank. -/
theorem FaceIntersections.of_faces_eq (coordinates : Fin sourceCount → Canonical)
    (source target : Stokes.Triangulation sourceCount faceCount)
    (reading : ∀ face, target.faces face = source.faces face)
    (intersections : FaceIntersections coordinates source) : FaceIntersections coordinates target := by
  intro first last point
  constructor
  · intro members
    have firstMember : FaceContains coordinates source first point := by
      have original := members.1
      change Affine.Triangle.Contains _ _ _ _ at original
      rewrite [reading first] at original
      exact original
    have lastMember : FaceContains coordinates source last point := by
      have original := members.2
      change Affine.Triangle.Contains _ _ _ _ at original
      rewrite [reading last] at original
      exact original
    exact ((intersections first last point).mp ⟨firstMember, lastMember⟩).map_faces
      (fun face => face) reading
  · exact FaceContact.members

/-- Mapping original vertex labels with exact coordinate readback preserves and reflects filled-face membership. -/
theorem faceContains_map_iff (source : Fin sourceCount → Canonical) (target : Fin targetCount → Canonical)
    (vertex : Fin sourceCount → Fin targetCount) (reading : ∀ index, target (vertex index) = source index)
    (mesh : Stokes.Triangulation sourceCount faceCount) (face : Fin faceCount) (point : Canonical) :
    FaceContains target (mesh.map vertex) face point ↔ FaceContains source mesh face point := by
  change Affine.Triangle.Contains _ _ _ _ ↔ Affine.Triangle.Contains _ _ _ _
  rewrite [Stokes.Triangulation.map_faces]
  change Affine.Triangle.Contains (target (vertex (mesh.faces face).first))
      (target (vertex (mesh.faces face).second)) (target (vertex (mesh.faces face).third)) point ↔ _
  rewrite [reading, reading, reading]
  exact Iff.rfl

/-- Mapping original triangle labels preserves each original indexed corner witness. -/
private theorem corner_map (vertex : Fin sourceCount → Fin targetCount)
    (triangle : Stokes.OrientedTriangle sourceCount) (corner : Fin sourceCount)
    (member : CornerWalks.OrientedTriangle.ContainsVertex triangle corner) :
    CornerWalks.OrientedTriangle.ContainsVertex (VertexSewing.OrientedTriangle.map vertex triangle)
      (vertex corner) := by
  rcases member with same | same | same
  · exact Or.inl (congrArg vertex same)
  · exact Or.inr (Or.inl (congrArg vertex same))
  · exact Or.inr (Or.inr (congrArg vertex same))

/-- Original indexed face contacts survive a vertex map with the same exact coordinate readings.

Both face positions remain unchanged. A shared indexed corner retains its
mapped label; a shared edge retains both mapped directed occurrences and
the same unit parameter on its original coordinate segment.
-/
theorem FaceContact.map_vertices (source : Fin sourceCount → Canonical) (target : Fin targetCount → Canonical)
    (vertex : Fin sourceCount → Fin targetCount) (reading : ∀ index, target (vertex index) = source index)
    (mesh : Stokes.Triangulation sourceCount faceCount) {first last : Fin faceCount} {point : Canonical}
    (contact : FaceContact source mesh first last point) : FaceContact target (mesh.map vertex) first last point := by
  rcases contact with ⟨same, member⟩ | ⟨corner, firstAt, lastAt, same⟩ |
    ⟨edge, firstAt, lastAt, time, unit, same⟩
  · exact Or.inl ⟨same, (faceContains_map_iff source target vertex reading mesh first point).mpr member⟩
  · refine Or.inr (Or.inl ⟨vertex corner, ?_, ?_, (reading corner).trans same⟩)
    · rewrite [Stokes.Triangulation.map_faces]
      exact corner_map vertex (mesh.faces first) corner firstAt
    · rewrite [Stokes.Triangulation.map_faces]
      exact corner_map vertex (mesh.faces last) corner lastAt
  · refine Or.inr (Or.inr ⟨VertexSewing.OrientedEdge.map vertex edge, ?_, ?_, time, unit, ?_⟩)
    · rewrite [Stokes.Triangulation.map_faces, VertexSewing.OrientedTriangle.boundary_map]
      exact Map.mem_map_of_mem firstAt
    · rewrite [Stokes.Triangulation.map_faces, VertexSewing.OrientedTriangle.boundary_map,
        ← VertexSewing.OrientedEdge.map_reverse]
      exact Map.mem_map_of_mem lastAt
    · change Affine.line (target (vertex edge.start))
        (target (vertex edge.finish) - target (vertex edge.start)) time = point
      rewrite [reading, reading]
      exact same

/-- Exact original face-intersection certificates transport through the same coordinate-preserving vertex map. -/
theorem FaceIntersections.map_vertices (source : Fin sourceCount → Canonical)
    (target : Fin targetCount → Canonical) (vertex : Fin sourceCount → Fin targetCount)
    (reading : ∀ index, target (vertex index) = source index)
    (mesh : Stokes.Triangulation sourceCount faceCount) (intersections : FaceIntersections source mesh) :
    FaceIntersections target (mesh.map vertex) := by
  intro first last point
  constructor
  · intro members
    have original := (intersections first last point).mp
      ⟨(faceContains_map_iff source target vertex reading mesh first point).mp members.1,
        (faceContains_map_iff source target vertex reading mesh last point).mp members.2⟩
    exact original.map_vertices source target vertex reading mesh
  · exact FaceContact.members

end Purelib.Geometry.Rational.Triangulation
