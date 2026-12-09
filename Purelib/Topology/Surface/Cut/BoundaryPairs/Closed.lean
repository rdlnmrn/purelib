module

public import Purelib.Topology.Surface.Cut.BoundaryPairs
import Purelib.Topology.Polygon.Stokes.EdgeReordering
import Purelib.Topology.Mesh.EdgeCancellation.Boundary
import Purelib.Data.List.Map
import Purelib.Data.List.Membership

/-! # The complete pairing of the same cut of a closed oriented incidence -/

public section

namespace Purelib.Topology.Surface.Cut.BoundaryPairs.SewingForest.SinglePolygon

open Purelib.Data.List
open Purelib.Topology.Mesh
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Surface.Sewing.SewingConnected
open Purelib.Topology.Surface.Word.ProjectedEdgePairs

/-- A duplicate-free internal pair word has no self-reversing occurrence. -/
private theorem paired_nonloop {vertices : Nat} (pairs : List (OrientedEdge vertices))
    (unique : (pairedEdgeOccurrences pairs).Nodup) (edge : OrientedEdge vertices)
    (member : edge ∈ pairedEdgeOccurrences pairs) : edge.start ≠ edge.finish := by
  induction pairs with
  | nil => exact (List.not_mem_nil member).elim
  | cons head rest previous =>
    obtain ⟨excluded, tail⟩ := List.pairwise_cons.mp unique
    have nonloop : head.start ≠ head.finish := by
      intro equal
      exact excluded head.reverse (List.Mem.head _)
        (congrArg₂ OrientedEdge.mk equal equal.symm)
    rcases Membership.mem_cons.mp member with same | inside
    · exact Eq.mpr (congrArg (fun side : OrientedEdge vertices => side.start ≠ side.finish) same) nonloop
    · rcases Membership.mem_cons.mp inside with same | remaining
      · exact Eq.mpr (congrArg (fun side : OrientedEdge vertices => side.start ≠ side.finish) same)
          (fun equal => nonloop equal.symm)
      · exact previous (List.pairwise_cons.mp tail).2 remaining

variable {vertices faces : Nat}

/-- An oriented closed incidence pairs every original direction with its reverse. -/
private theorem reverse_occurs (mesh : Triangulation vertices faces) (closed : mesh.boundary = [])
    (edge : OrientedEdge vertices) (member : edge ∈ triangleEdgeOccurrences mesh.faces) :
    edge.reverse ∈ triangleEdgeOccurrences mesh.faces := by
  have order := mesh.incidence
  rw [closed] at order
  have retained : EdgeReordering (triangleEdgeOccurrences mesh.faces)
      (pairedEdgeOccurrences mesh.internalEdges) := order
  exact (EdgeReordering.mem_iff retained _).mpr (EdgeCancellation.paired_reverse_mem mesh.internalEdges edge
    ((EdgeReordering.mem_iff retained _).mp member))

/-- Every occurrence in the original closed duplicate-free face bank has distinct endpoints. -/
theorem occurrence_nonloop (mesh : Triangulation vertices faces) (closed : mesh.boundary = [])
    (unique : (triangleEdgeOccurrences mesh.faces).Nodup)
    (edge : OrientedEdge vertices) (member : edge ∈ triangleEdgeOccurrences mesh.faces) :
    edge.start ≠ edge.finish := by
  have order := mesh.incidence
  rw [closed] at order
  have retained : EdgeReordering (triangleEdgeOccurrences mesh.faces)
      (pairedEdgeOccurrences mesh.internalEdges) := order
  exact paired_nonloop mesh.internalEdges (EdgeReordering.nodup retained unique) edge
    ((EdgeReordering.mem_iff retained _).mp member)

/-- The actual cut polygon of a closed mesh has no unpaired boundary occurrences.

The supplied sole polygon is kept. Its same ordered cut boundary is
paired once, using endpoint nondegeneracy from the complete closed
duplicate-free directed incidence.
-/
def prepareClosedPairing (mesh : Triangulation vertices faces) (closed : mesh.boundary = [])
    (unique : (triangleEdgeOccurrences mesh.faces).Nodup) {forest : SewingForest mesh.faces}
    (polygon : SewingForest.SinglePolygon forest) :
    {pairing : ProjectedEdgePairing polygon.patch.cut.vertexLabels polygon.patch.cut.boundary //
      pairing.boundary = []} := by
  let patch := polygon.patch
  let pairing := edgePairing polygon (occurrence_nonloop mesh closed unique)
  have empty : pairing.boundary = [] := by
    cases found : pairing.boundary with
    | nil => rfl
    | cons edge rest =>
      let projected := VertexSewing.OrientedEdge.map patch.cut.vertexLabels edge
      have positive : edge ∈ pairing.boundary :=
        Eq.mpr (congrArg (fun boundary => edge ∈ boundary) found) (List.Mem.head _)
      have onCut : projected ∈ pairing.boundary.map
          (VertexSewing.OrientedEdge.map patch.cut.vertexLabels) := Map.mem_map_of_mem positive
      have classified := (boundary_iff polygon unique pairing projected).mp onCut
      exact (classified.2 (reverse_occurs mesh closed projected classified.1)).elim
  exact ⟨pairing, empty⟩

end Purelib.Topology.Surface.Cut.BoundaryPairs.SewingForest.SinglePolygon

end
