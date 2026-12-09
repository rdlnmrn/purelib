module

public import Purelib.Topology.Surface.Sewing.VertexSewing
public import Purelib.Topology.Polygon.Stokes.Relabeling
import Purelib.Data.Vector.Basic
public import Purelib.Data.List.OfFn.Basic
public import Purelib.Data.List.Map

/-! A vertex map transports the original retained finite triangulation.
Mapped faces, boundary occurrences and internal occurrences are materialized
without repeating incidence cancellation or replacing any source face. -/

public section

namespace Purelib.Topology.Polygon.Stokes

open Purelib.Data
open Purelib.Data.List
open Purelib.Topology.Surface.Sewing

namespace Triangulation

/-- Map a retained triangulation using the supplied original mapped structural face vector.

The scalar face equations identify that SAME vector with the original
vertex map. Boundary and internal words are mapped once; incidence is
transported directly without another face table or cancellation.
-/
@[expose] def mapWithFaces {source target faceCount : Nat} (triangulation : Triangulation source faceCount)
    (vertex : Fin source → Fin target) (faces : Data.Vector (OrientedTriangle target) faceCount)
    (faces_eq : ∀ index, faces index = VertexSewing.OrientedTriangle.map vertex (triangulation.faces index)) :
    Triangulation target faceCount :=
  let boundary := triangulation.boundary.map (VertexSewing.OrientedEdge.map vertex)
  let internalEdges := triangulation.internalEdges.map (VertexSewing.OrientedEdge.map vertex)
  have left : triangleEdgeOccurrences (fun index => faces index) =
      (triangleEdgeOccurrences triangulation.faces).map (VertexSewing.OrientedEdge.map vertex) :=
    (congrArg (fun triangles : List (OrientedTriangle target) => triangles.flatMap OrientedTriangle.boundary)
      (OfFn.Basic.ofFn_congr faces_eq)).trans
        (triangleEdgeOccurrences_map vertex triangulation.faces)
  have right :
      (triangulation.boundary ++ pairedEdgeOccurrences triangulation.internalEdges).map
        (VertexSewing.OrientedEdge.map vertex) = boundary ++ pairedEdgeOccurrences internalEdges :=
    (Map.map_append _ _ _).trans
      (congrArg (List.append boundary) (VertexSewing.pairedEdgeOccurrences_map vertex triangulation.internalEdges))
  let incidence := Eq.ndrec (motive := fun edges => EdgeReordering edges
      (boundary ++ pairedEdgeOccurrences internalEdges))
    (Eq.ndrec (motive := fun edges => EdgeReordering
        ((triangleEdgeOccurrences triangulation.faces).map (VertexSewing.OrientedEdge.map vertex)) edges)
      (VertexSewing.EdgeReordering.map vertex triangulation.incidence) right) left.symm
  ⟨(fun index => faces index), boundary, internalEdges, incidence⟩

/-- Mapping with a supplied face cache reads that same original structural vector. -/
theorem mapWithFaces_faces {source target faceCount : Nat} (triangulation : Triangulation source faceCount)
    (vertex : Fin source → Fin target) (faces : Data.Vector (OrientedTriangle target) faceCount)
    (faces_eq : ∀ index, faces index = VertexSewing.OrientedTriangle.map vertex (triangulation.faces index))
    (index : Fin faceCount) :
    (triangulation.mapWithFaces vertex faces faces_eq).faces index = faces index := rfl

/-- Mapping with a supplied face cache retains the original mapped boundary word in order. -/
theorem mapWithFaces_boundary {source target faceCount : Nat} (triangulation : Triangulation source faceCount)
    (vertex : Fin source → Fin target) (faces : Data.Vector (OrientedTriangle target) faceCount)
    (faces_eq : ∀ index, faces index = VertexSewing.OrientedTriangle.map vertex (triangulation.faces index)) :
    (triangulation.mapWithFaces vertex faces faces_eq).boundary =
      triangulation.boundary.map (VertexSewing.OrientedEdge.map vertex) := rfl

/-- Mapping with a supplied face cache retains the original mapped signed internal representatives in order. -/
theorem mapWithFaces_internalEdges {source target faceCount : Nat} (triangulation : Triangulation source faceCount)
    (vertex : Fin source → Fin target) (faces : Data.Vector (OrientedTriangle target) faceCount)
    (faces_eq : ∀ index, faces index = VertexSewing.OrientedTriangle.map vertex (triangulation.faces index)) :
    (triangulation.mapWithFaces vertex faces faces_eq).internalEdges =
      triangulation.internalEdges.map (VertexSewing.OrientedEdge.map vertex) := rfl

/-- Materialize the original triangulation through a vertex map, retaining its exact same occurrence incidence.

The face vector is computed once. Boundary and internal edge lists preserve
their original order and signs. The original incidence witness is mapped
directly, so this construction performs no new edge cancellation.
-/
@[expose] def map {source target faceCount : Nat} (triangulation : Triangulation source faceCount)
    (vertex : Fin source → Fin target) : Triangulation target faceCount :=
  let faces : Data.Vector (OrientedTriangle target) faceCount := Vector.Basic.vectorOfFn fun index =>
    VertexSewing.OrientedTriangle.map vertex (triangulation.faces index)
  triangulation.mapWithFaces vertex faces
    (fun index => Vector.Basic.vectorOfFn_apply
      (fun index => VertexSewing.OrientedTriangle.map vertex (triangulation.faces index)) index)

/-- Every mapped face is the same original bounded face with its three vertices mapped. -/
theorem map_faces {source target faceCount : Nat} (triangulation : Triangulation source faceCount)
    (vertex : Fin source → Fin target) (index : Fin faceCount) :
    (triangulation.map vertex).faces index = VertexSewing.OrientedTriangle.map vertex (triangulation.faces index) :=
  Vector.Basic.vectorOfFn_apply
    (fun index => VertexSewing.OrientedTriangle.map vertex (triangulation.faces index)) index

/-- The mapped boundary retains precisely the same original edge occurrences and order. -/
theorem map_boundary {source target faceCount : Nat} (triangulation : Triangulation source faceCount)
    (vertex : Fin source → Fin target) :
    (triangulation.map vertex).boundary = triangulation.boundary.map (VertexSewing.OrientedEdge.map vertex) := rfl

/-- The mapped internal-edge list retains precisely the same original signed pair representatives and order. -/
theorem map_internalEdges {source target faceCount : Nat} (triangulation : Triangulation source faceCount)
    (vertex : Fin source → Fin target) :
    (triangulation.map vertex).internalEdges =
      triangulation.internalEdges.map (VertexSewing.OrientedEdge.map vertex) := rfl

end Triangulation

end Purelib.Topology.Polygon.Stokes
