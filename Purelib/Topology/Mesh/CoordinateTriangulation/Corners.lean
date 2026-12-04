module

public import Purelib.Topology.Mesh.CoordinateTriangulation
public import Purelib.Topology.Surface.Triangulation.Corner
import Purelib.Data.List.Nodup

/-!
# Actual corners of coordinate-mesh vertices

A coordinate retained in the raw face-vertex bank identifies a genuine
bounded original corner. Uniqueness of the active coordinate bank then
recovers the exact original vertex label, without a manifold premise.
-/

public section

namespace Purelib.Topology.Mesh.CoordinateTriangulation

open Purelib.Data.List
open Purelib.Topology.Surface.Triangulation (Corner)

/-- A vertex of a duplicate-free coordinate mesh is incident when its actual coordinate belongs to the raw face bank.

The original raw membership identifies an actual bounded face and one
of its three coordinate readbacks. Uniqueness of the same retained
vertex bank identifies that original corner's vertex with the supplied
bounded label; unused extra labels are not silently treated as active.
-/
theorem vertex_incident_of_mem {triangles : List CoordinateTriangle} (mesh : CoordinateTriangulation triangles)
    (unique : mesh.vertices.Nodup) (vertex : Fin mesh.vertices.length)
    (member : mesh.coordinate vertex ∈ triangleVertices triangles) :
    ∃ corner : Corner mesh.triangulation, corner.vertex = vertex := by
  obtain ⟨face, first | second | third⟩ := triangleVertices_cases triangles (mesh.coordinate vertex) member
  · let corner : Corner mesh.triangulation := ⟨face, 0⟩
    refine ⟨corner, Fin.ext (Nodup.getElem_index_injective unique corner.vertex.isLt vertex.isLt ?_)⟩
    change mesh.coordinate (mesh.triangulation.faces face).first = mesh.coordinate vertex
    exact (mesh.face_coordinates face).1.trans first.symm
  · let corner : Corner mesh.triangulation := ⟨face, 1⟩
    refine ⟨corner, Fin.ext (Nodup.getElem_index_injective unique corner.vertex.isLt vertex.isLt ?_)⟩
    change mesh.coordinate (mesh.triangulation.faces face).second = mesh.coordinate vertex
    exact (mesh.face_coordinates face).2.1.trans second.symm
  · let corner : Corner mesh.triangulation := ⟨face, 2⟩
    refine ⟨corner, Fin.ext (Nodup.getElem_index_injective unique corner.vertex.isLt vertex.isLt ?_)⟩
    change mesh.coordinate (mesh.triangulation.faces face).third = mesh.coordinate vertex
    exact (mesh.face_coordinates face).2.2.trans third.symm

end Purelib.Topology.Mesh.CoordinateTriangulation

end
