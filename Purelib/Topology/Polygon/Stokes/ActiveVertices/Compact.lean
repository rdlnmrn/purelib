module

public import Purelib.Topology.Polygon.Stokes.ActiveVertices
public import Purelib.Topology.Surface.Triangulation.Euler
public import Purelib.Topology.Polygon.Stokes.Relabeling
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Tactic.QuotientFreeOmega

/-! # Compact vertex indices for retained face and edge occurrences -/

public section

namespace Purelib.Topology.Polygon.Stokes.Triangulation.ActiveVertices

open Purelib.Data.List

variable {vertexCount faceCount : Nat} {mesh : Triangulation vertexCount faceCount}
  (active : ActiveVertices mesh)

/-- Locate an original active label, with a fallback for unused ambient labels. -/
private def denseIndex (fallback : Fin active.labels.length) (vertex : Fin vertexCount) : Fin active.labels.length :=
  letI := Membership.decideEq vertex active.labels
  if found : vertex ∈ active.labels then active.index vertex found else fallback

/-- Every used vertex recovers its own original label under the dense indexing. -/
private theorem denseIndex_original (fallback : Fin active.labels.length) (vertex : Fin vertexCount)
    (member : vertex ∈ active.labels) : active.original (active.denseIndex fallback vertex) = vertex := by
  unfold denseIndex
  rewrite [dite_eq_left member]
  exact active.original_index vertex member

/-- Read the first vertex of an original face as an available compact index. -/
private def anchorIndex (face : Fin faceCount) : Fin active.labels.length :=
  active.index (mesh.faces face).first ((active.mem_iff _).mpr ⟨face, 0, rfl⟩)

/-- Compact the retained incidences to the labels actually used by the original faces.

An original face supplies a default index for the total relabeling of the
ambient vertex set. Every face and edge uses its actual active index.
-/
def compact (anchor : Fin faceCount) : Triangulation active.labels.length faceCount :=
  mesh.mapVertices (active.denseIndex (active.anchorIndex anchor))

/-- Each compact face recovers the same original ordered triangle. -/
theorem compact_face (anchor face : Fin faceCount) :
    ((active.compact anchor).faces face).map active.original = mesh.faces face := by
  let f := mesh.faces face
  let default := active.anchorIndex anchor
  have first : f.first ∈ active.labels := (active.mem_iff _).mpr ⟨face, 0, rfl⟩
  have second : f.second ∈ active.labels := (active.mem_iff _).mpr ⟨face, 1, rfl⟩
  have third : f.third ∈ active.labels := (active.mem_iff _).mpr ⟨face, 2, rfl⟩
  change (⟨active.original (active.denseIndex default f.first), active.original (active.denseIndex default f.second),
    active.original (active.denseIndex default f.third)⟩ : OrientedTriangle vertexCount) = f
  rewrite [active.denseIndex_original default f.first first, active.denseIndex_original default f.second second,
    active.denseIndex_original default f.third third]
  rfl

/-- Every compact index is the start of an actual compact face side. -/
theorem compact_vertex_occurs (anchor : Fin faceCount) (vertex : Fin active.labels.length) :
    ∃ face : Fin faceCount, ∃ side : Fin 3, (((active.compact anchor).faces face).edge side).start = vertex := by
  obtain ⟨face, side, occurs⟩ := (active.mem_iff (active.original vertex)).mp (active.original_mem vertex)
  let dense := (active.compact anchor).faces face
  have starts : (dense.edge side).map active.original = (dense.map active.original).edge side := by
    unfold OrientedTriangle.edge OrientedTriangle.map OrientedEdge.map
    split
    · rfl
    · split <;> rfl
  have original := starts.trans (congrArg (fun triangle => triangle.edge side) (active.compact_face anchor face))
  exact ⟨face, side, active.original_injective ((congrArg OrientedEdge.start original).trans occurs)⟩

/-- The original internal representative occurs in the corresponding expanded pair word. -/
private theorem mem_paired (edge : OrientedEdge vertexCount) :
    ∀ edges, edge ∈ edges → edge ∈ pairedEdgeOccurrences edges
  | [], member => (List.not_mem_nil member).elim
  | head :: tail, member => by
    rcases Membership.mem_cons.mp member with same | rest
    · cases same
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_paired edge tail rest))

/-- Recover the original signed edge from the dense endpoints of one used occurrence. -/
private theorem compact_edge (anchor : Fin faceCount) (edge : OrientedEdge vertexCount)
    (member : edge ∈ mesh.boundary ++ pairedEdgeOccurrences mesh.internalEdges) :
    (edge.map (active.denseIndex (active.anchorIndex anchor))).map active.original = edge := by
  have endpoints := active.endpoints_mem edge member
  change (⟨active.original (active.denseIndex (active.anchorIndex anchor) edge.start),
    active.original (active.denseIndex (active.anchorIndex anchor) edge.finish)⟩ : OrientedEdge vertexCount) = edge
  rewrite [active.denseIndex_original _ _ endpoints.1, active.denseIndex_original _ _ endpoints.2]
  rfl

/-- The round trip preserves every retained occurrence in a selected edge word. -/
private theorem compact_edges (anchor : Fin faceCount) (word : List (OrientedEdge vertexCount))
    (members : ∀ edge ∈ word, edge ∈ mesh.boundary ++ pairedEdgeOccurrences mesh.internalEdges) :
    (word.map (OrientedEdge.map (active.denseIndex (active.anchorIndex anchor)))).map
      (OrientedEdge.map active.original) = word := by
  let encode := OrientedEdge.map (active.denseIndex (active.anchorIndex anchor))
  let decode := OrientedEdge.map active.original
  calc
    _ = word.map (decode ∘ encode) := Map.map_map decode encode word
    _ = word.map id := Map.map_congr_left (fun edge member => active.compact_edge anchor edge (members edge member))
    _ = word := Map.map_id word

/-- Mapping compact boundary endpoints back recovers the entire original boundary word. -/
theorem compact_boundary (anchor : Fin faceCount) :
    (active.compact anchor).boundary.map (OrientedEdge.map active.original) = mesh.boundary :=
  active.compact_edges anchor mesh.boundary (fun _ member => Membership.mem_append.mpr (.inl member))

/-- Mapping compact internal endpoints back recovers the original representatives in order. -/
theorem compact_internalEdges (anchor : Fin faceCount) :
    (active.compact anchor).internalEdges.map (OrientedEdge.map active.original) = mesh.internalEdges :=
  active.compact_edges anchor mesh.internalEdges
    (fun edge member => Membership.mem_append.mpr (.inr (mem_paired edge _ member)))

/-- The compact Euler count uses exactly the active vertex list and the original edge and face counts. -/
theorem compact_euler_eq_counts (anchor : Fin faceCount) :
    (active.compact anchor).eulerCharacteristic =
      (active.labels.length : Int) -
        ((mesh.boundary.length + mesh.internalEdges.length : Nat) : Int) + (faceCount : Int) := by
  have boundary := (Map.length_map (OrientedEdge.map active.original) (active.compact anchor).boundary).symm.trans
    (congrArg List.length (active.compact_boundary anchor))
  have internal := (Map.length_map (OrientedEdge.map active.original) (active.compact anchor).internalEdges).symm.trans
    (congrArg List.length (active.compact_internalEdges anchor))
  unfold eulerCharacteristic
  rw [boundary, internal]

/-- The compact Euler count replaces the ambient vertex cardinality by the number of active labels. -/
theorem compact_eulerCharacteristic (anchor : Fin faceCount) :
    (active.compact anchor).eulerCharacteristic + (vertexCount : Int) =
      mesh.eulerCharacteristic + (active.labels.length : Int) := by
  rw [active.compact_euler_eq_counts anchor]
  unfold eulerCharacteristic
  omega0

end Purelib.Topology.Polygon.Stokes.Triangulation.ActiveVertices
