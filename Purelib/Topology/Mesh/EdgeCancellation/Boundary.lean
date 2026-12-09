module

public import Purelib.Topology.Mesh.EdgeCancellation
import Purelib.Topology.Polygon.Stokes.EdgeReordering
import Purelib.Data.List.Permutation
import Purelib.Data.List.Membership

/-! Exact occurrence cancellation characterizes its retained boundary when
the original directed edges have no duplicates. A nonloop direction survives
precisely when its reverse is absent from the original input.
-/

public section

namespace Purelib.Topology.Mesh.EdgeCancellation

open Purelib.Data.List
open Purelib.Topology.Polygon.Stokes

variable {count : Nat} {edges : List (OrientedEdge count)}

/-- Every occurrence in a complete internal-pair word retains its reverse in that same word. -/
theorem paired_reverse_mem (internal : List (OrientedEdge count)) (edge : OrientedEdge count)
    (member : edge ∈ pairedEdgeOccurrences internal) : edge.reverse ∈ pairedEdgeOccurrences internal := by
  induction internal with
  | nil => cases member
  | cons head tail ih =>
      rcases Membership.mem_cons.mp member with same | member
      · cases same
        exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases Membership.mem_cons.mp member with same | member
        · cases same
          rewrite [OrientedEdge.reverse_reverse]
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih member))

/-- A reduced occurrence list cannot also contain the reverse of one of its nonloop edges. -/
private theorem reduced_reverse_absent (original : List (OrientedEdge count))
    (reduced : original.Pairwise (fun first last => first ≠ last.reverse))
    (edge : OrientedEdge count) (nonloop : edge.start ≠ edge.finish) (member : edge ∈ original) :
    edge.reverse ∉ original := by
  induction original with
  | nil => cases member
  | cons head tail ih =>
      rcases List.pairwise_cons.mp reduced with ⟨fresh, remaining⟩
      rcases Membership.mem_cons.mp member with same | member
      · cases same
        intro reversed
        rcases Membership.mem_cons.mp reversed with same | member
        · exact nonloop (congrArg OrientedEdge.start same).symm
        · exact fresh edge.reverse member (OrientedEdge.reverse_reverse edge).symm
      · intro reversed
        rcases Membership.mem_cons.mp reversed with same | reversed
        · exact fresh edge member same.symm
        · exact ih remaining member reversed

/-- A duplicate-free original edge spine has a duplicate-free retained cancellation boundary. -/
theorem boundary_nodup (cancellation : EdgeCancellation edges) (unique : edges.Nodup) :
    cancellation.boundary.Nodup :=
  (Permutation.nodup_append_parts (cancellation.incidence.nodup unique)).1

/-- Boundary occurrences and cancelled internal occurrences are disjoint when the original spine is duplicate-free. -/
theorem boundary_internal_disjoint (cancellation : EdgeCancellation edges) (unique : edges.Nodup)
    (edge : OrientedEdge count) (boundary : edge ∈ cancellation.boundary) :
    edge ∉ pairedEdgeOccurrences cancellation.internalEdges := by
  intro internal
  exact (Permutation.nodup_append_parts (cancellation.incidence.nodup unique)).2.2
    edge boundary edge internal rfl

/-- A nonloop original edge survives exactly when its reverse is absent from the duplicate-free original spine.

The incidence certificate preserves every occurrence. A cancelled direction
has its reverse in the same retained internal-pair word; duplicate-freeness
prevents that word from also containing a surviving boundary occurrence.
-/
theorem boundary_mem_iff (cancellation : EdgeCancellation edges) (unique : edges.Nodup)
    (edge : OrientedEdge count) (nonloop : edge.start ≠ edge.finish) :
    edge ∈ cancellation.boundary ↔ edge ∈ edges ∧ edge.reverse ∉ edges := by
  constructor
  · intro member
    refine ⟨cancellation.boundary_subset edge member, ?_⟩
    intro reversed
    have retained := (cancellation.incidence.mem_iff edge.reverse).mp reversed
    rcases Membership.mem_append.mp retained with boundary | internal
    · exact reduced_reverse_absent cancellation.boundary cancellation.noReversePair edge nonloop member boundary
    · have original := paired_reverse_mem cancellation.internalEdges edge.reverse internal
      rewrite [OrientedEdge.reverse_reverse] at original
      exact cancellation.boundary_internal_disjoint unique edge member original
  · rintro ⟨member, absent⟩
    have retained := (cancellation.incidence.mem_iff edge).mp member
    rcases Membership.mem_append.mp retained with boundary | internal
    · exact boundary
    · exact (absent ((cancellation.incidence.mem_iff edge.reverse).mpr
        (Membership.mem_append.mpr (.inr (paired_reverse_mem cancellation.internalEdges edge internal))))).elim

/-- Vanishing of every primitive-pair reading leaves no boundary in a loop-free cancellation.

The retained incidence first transports the readings to the reduced
boundary. Endpoint indicators distinguish its original occurrences, so
their agreement with the empty word proves that no occurrence remains.
Repeated same-direction input occurrences are allowed.
-/
theorem boundary_eq_nil_of_area_zero (cancellation : EdgeCancellation edges)
    (nonloop : ∀ edge ∈ edges, edge.start ≠ edge.finish)
    (vanishes : ∀ points : Fin count → PrimitivePoint, edgeListArea points edges = 0) :
    cancellation.boundary = [] := by
  have readings (points : Fin count → PrimitivePoint) :
      edgeListArea points cancellation.boundary = edgeListArea points [] := by
    have total := (edgeListArea_reordering points cancellation.incidence).symm.trans (vanishes points)
    rewrite [edgeListArea_append, pairedEdgeOccurrences_area_zero, add_zero] at total
    exact total
  have ordering := EdgeReordering.of_readings cancellation.boundary []
    (fun edge member => nonloop edge (cancellation.boundary_subset edge member))
    (fun _ member => (List.not_mem_nil member).elim) cancellation.noReversePair .nil readings
  have length := ordering.length_eq
  cases same : cancellation.boundary with
  | nil => rfl
  | cons head tail =>
      rewrite [same] at length
      exact Nat.noConfusion length

/-- A loop-free triangle bank with zero total wedge for every primitive pair has empty computed boundary.

The original automatic cancellation supplies the exact ordered incidence.
Finite Stokes transports the universal wedge identity to its edge readings;
the original endpoint-indicator argument then removes the reduced boundary.
-/
theorem triangulateFaces_boundary_eq_nil {vertexCount faceCount : Nat}
    (faces : Fin faceCount → OrientedTriangle vertexCount)
    (nonloop : ∀ edge ∈ triangleEdgeOccurrences faces, edge.start ≠ edge.finish)
    (vanishes : ∀ points : Fin vertexCount → PrimitivePoint, triangleWedgeSum points faces = 0) :
    (triangulateFaces faces).boundary = [] :=
  (cancelEdges (triangleEdgeOccurrences faces)).boundary_eq_nil_of_area_zero nonloop
    (fun points => (triangleWedgeSum_eq_edgeListArea points faces).symm.trans (vanishes points))

end Purelib.Topology.Mesh.EdgeCancellation

namespace Purelib.Topology.Polygon.Stokes.Triangulation

open Purelib.Data.List
open Purelib.Topology.Mesh

/-- A reduced triangulation boundary contains exactly the original nonloop edges without an opposite occurrence.

The same incidence witness preserves every actual face-side occurrence.
Duplicate-free input and the retained boundary's absence of opposite pairs
identify precisely which original directions survive, independently of
the order in which the existing cancellation procedure paired them.
-/
theorem boundary_mem_iff {vertexCount faceCount : Nat} (mesh : Triangulation vertexCount faceCount)
    (unique : (triangleEdgeOccurrences mesh.faces).Nodup)
    (nonloop : ∀ edge ∈ triangleEdgeOccurrences mesh.faces, edge.start ≠ edge.finish)
    (reduced : mesh.boundary.Pairwise (fun first last => first ≠ last.reverse))
    (edge : OrientedEdge vertexCount) :
    edge ∈ mesh.boundary ↔
      edge ∈ triangleEdgeOccurrences mesh.faces ∧ edge.reverse ∉ triangleEdgeOccurrences mesh.faces := by
  let cancellation : EdgeCancellation (triangleEdgeOccurrences mesh.faces) :=
    ⟨mesh.boundary, mesh.internalEdges, mesh.incidence,
      fun current member => (mesh.incidence.mem_iff current).mpr (Membership.mem_append.mpr (.inl member)),
      reduced⟩
  constructor
  · intro retained
    exact (cancellation.boundary_mem_iff unique edge
      (nonloop edge (cancellation.boundary_subset edge retained))).mp retained
  · intro original
    exact (cancellation.boundary_mem_iff unique edge (nonloop edge original.1)).mpr original

end Purelib.Topology.Polygon.Stokes.Triangulation
