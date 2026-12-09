module

public import Purelib.Topology.Surface.Boundary.BoundaryCaps
public import Purelib.Data.Vector.Basic
import Purelib.Topology.Polygon.Stokes.Append
import Purelib.Topology.Polygon.Stokes.Family
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic

/-! # Indexing a retained triangulation after a vertex dimension transport -/

namespace Purelib.Topology.Surface.Boundary.BoundaryCaps.Indexed

open Purelib.Data
open Purelib.Data.List
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Surface.Sewing

/-- The original indexed mesh and its signed incidence survive the given label dimension transport. -/
@[expose] public def Reindexed {source target faceCount : Nat}
    (same : source = target) (mesh : Triangulation source faceCount) : Type :=
  {packed : (triangles : List (OrientedTriangle target)) × Indexed triangles //
    packed.2.triangulation.boundary = mesh.boundary.map (VertexSewing.OrientedEdge.map (Fin.cast same)) ∧
    packed.2.triangulation.internalEdges = mesh.internalEdges.map (VertexSewing.OrientedEdge.map (Fin.cast same)) ∧
    ∃ size : faceCount = packed.1.length, ∀ face : Fin faceCount,
      packed.2.triangulation.faces (Fin.cast size face) =
        VertexSewing.OrientedTriangle.map (Fin.cast same) (mesh.faces face)}

/-- Index the supplied mesh and same structural face vector under just the dimension transport.

The original bounded faces supply the triangle list. The retained face
vector and triangulation use only equality elimination, and neither
incidence nor the vector is rebuilt.
-/
public def reindex {source target faceCount : Nat} (same : source = target)
    (faces : Data.Vector (OrientedTriangle source) faceCount) (mesh : Triangulation source faceCount)
    (read : ∀ face, mesh.faces face = faces face) : Reindexed same mesh := by
  cases same
  let triangles := List.ofFn (fun index => faces index)
  let size : faceCount = triangles.length :=
    (OfFn.Basic.length_ofFn (function := fun index => faces index)).symm
  let indexed := ofTriangulation triangles size faces rfl mesh read
  have retained := ofTriangulation_mesh triangles size faces rfl mesh read
  have edgeRead (edges : List (OrientedEdge source)) :
      edges = edges.map (VertexSewing.OrientedEdge.map (Fin.cast rfl)) :=
    ((Map.map_congr_left (fun edge _ => by cases edge; rfl)).trans (Map.map_id edges)).symm
  refine ⟨⟨triangles, indexed⟩, ?_, ?_, size, ?_⟩
  · exact (congrArg Triangulation.boundary retained).trans
      ((Triangulation.cast_boundary size mesh).trans (edgeRead mesh.boundary))
  · exact (congrArg Triangulation.internalEdges retained).trans
      ((Triangulation.cast_internalEdges size mesh).trans (edgeRead mesh.internalEdges))
  · intro face
    have restored : Fin.cast size.symm (Fin.cast size face) = face := Fin.ext rfl
    have mapped : mesh.faces face = VertexSewing.OrientedTriangle.map (Fin.cast rfl) (mesh.faces face) := by
      cases mesh.faces face
      rfl
    exact (congrArg (fun triangulation => triangulation.faces (Fin.cast size face)) retained).trans
      ((Triangulation.cast_faces size mesh (Fin.cast size face)).trans
        ((congrArg mesh.faces restored).trans mapped))

end Purelib.Topology.Surface.Boundary.BoundaryCaps.Indexed
