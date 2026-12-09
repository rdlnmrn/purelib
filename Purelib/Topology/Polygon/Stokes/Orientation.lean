module

public import Purelib.Topology.Polygon.Stokes.OrientedTriangle
import Purelib.Topology.Polygon.Stokes.EdgeReordering.Reverse
import Purelib.Topology.Mesh.EdgeCancellation
import Purelib.Data.List.Append
import Purelib.Data.List.Flatten
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Reverse

/-! # Reversing the orientation of a retained triangulation -/

namespace Purelib.Topology.Polygon.Stokes.Triangulation

open Purelib.Data.List
open Purelib.Topology.Mesh (EdgeCancellation)

variable {vertexCount faceCount : Nat}

/-- Reversing the expanded paired word leaves the same original edge pairs. -/
private theorem opposite_internal (edges : List (OrientedEdge vertexCount)) :
    Stokes.EdgeReordering ((pairedEdgeOccurrences edges).reverse.map OrientedEdge.reverse)
      (pairedEdgeOccurrences edges) := by
  induction edges with
  | nil => exact .nil
  | cons head tail previous =>
      let pair : List (OrientedEdge vertexCount) := [head, head.reverse]
      change Stokes.EdgeReordering ((pair ++ pairedEdgeOccurrences tail).reverse.map OrientedEdge.reverse)
        (pair ++ pairedEdgeOccurrences tail)
      have opposite : pair.reverse.map OrientedEdge.reverse = pair := by
        cases head
        rfl
      rewrite [Reverse.reverse_append, Map.map_append, opposite]
      exact (EdgeCancellation.EdgeReordering.append_right previous pair).trans
        (by simpa only [Append.append_nil] using
          EdgeCancellation.EdgeReordering.append_swap (pairedEdgeOccurrences tail) pair [])

/-- Read the same bounded faces in the opposite orientation.

Each face reverses its cyclic labels at its original index. The boundary
traverses the same occurrences in the opposite direction and all original
internal pair representatives are retained in their existing order.
-/
public def reverseOrientation (mesh : Triangulation vertexCount faceCount) :
    Triangulation vertexCount faceCount := by
  let faces := fun index => (mesh.faces index).reverse
  let boundary := mesh.boundary.reverse.map OrientedEdge.reverse
  let internal := mesh.internalEdges
  have faceRead : triangleEdgeOccurrences faces =
      (List.ofFn (fun index => (mesh.faces index).boundary.reverse.map OrientedEdge.reverse)).flatten :=
    (Flatten.flatMap_eq (List.ofFn faces) OrientedTriangle.boundary).trans
      (congrArg List.flatten ((OfFn.Basic.map_ofFn (function := faces)
        (transform := OrientedTriangle.boundary)).trans
        (OfFn.Basic.ofFn_congr (fun index => (mesh.faces index).reverse_boundary))))
  have original : (List.ofFn (fun index => (mesh.faces index).boundary)).flatten =
      triangleEdgeOccurrences mesh.faces :=
    (congrArg List.flatten (OfFn.Basic.map_ofFn (function := mesh.faces)
      (transform := OrientedTriangle.boundary)).symm).trans
      (Flatten.flatMap_eq (List.ofFn mesh.faces) OrientedTriangle.boundary).symm
  have facesOpposite := (Stokes.EdgeReordering.opposite_family (fun index => (mesh.faces index).boundary))
  have sourceOrder : Stokes.EdgeReordering (triangleEdgeOccurrences faces)
      ((triangleEdgeOccurrences mesh.faces).reverse.map OrientedEdge.reverse) :=
    Eq.mp (congrArg₂ Stokes.EdgeReordering faceRead.symm
      (congrArg (fun edges => edges.reverse.map OrientedEdge.reverse) original)) facesOpposite
  have joined : (mesh.boundary ++ pairedEdgeOccurrences internal).reverse.map OrientedEdge.reverse =
      (pairedEdgeOccurrences internal).reverse.map OrientedEdge.reverse ++ boundary := by
    rewrite [Reverse.reverse_append, Map.map_append]
    rfl
  have reversed := Eq.mp (congrArg (Stokes.EdgeReordering _) joined) mesh.incidence.opposite
  have pairs := EdgeCancellation.EdgeReordering.append_right (opposite_internal internal) boundary
  have moved : Stokes.EdgeReordering (pairedEdgeOccurrences internal ++ boundary)
      (boundary ++ pairedEdgeOccurrences internal) := by
    simpa only [Append.append_nil] using
      EdgeCancellation.EdgeReordering.append_swap (pairedEdgeOccurrences internal) boundary []
  exact ⟨faces, boundary, internal, sourceOrder.trans (reversed.trans (pairs.trans moved))⟩

/-- Each original numbered face retains its index and reverses the same triangle. -/
public theorem reverseOrientation_faces (mesh : Triangulation vertexCount faceCount) (index : Fin faceCount) :
    mesh.reverseOrientation.faces index = (mesh.faces index).reverse := (rfl)

/-- The boundary is the opposite traversal of the original signed occurrences. -/
public theorem reverseOrientation_boundary (mesh : Triangulation vertexCount faceCount) :
    mesh.reverseOrientation.boundary = mesh.boundary.reverse.map OrientedEdge.reverse := (rfl)

/-- Every original internal edge representative retains its index and sign. -/
public theorem reverseOrientation_internalEdges (mesh : Triangulation vertexCount faceCount) :
    mesh.reverseOrientation.internalEdges = mesh.internalEdges := (rfl)

end Purelib.Topology.Polygon.Stokes.Triangulation
