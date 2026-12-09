module

public import Purelib.Topology.Mesh.CornerWalks
public import Purelib.Topology.Mesh.DualWalks.Map

/-!
# Relabeling vertex-preserving face walks

The original shared-edge occurrences transport with their retained vertex.
An injective vertex map transports complete vertex-star connections, with
each requested target vertex recovered from an actual incident triangle.
-/

public section

namespace Purelib.Topology.Mesh.CornerWalks

open Purelib.Data.Fin (Bijection)
open Purelib.Topology.Polygon.Stokes (OrientedTriangle)
open Purelib.Topology.Mesh.DualWalks (DualWalk)
open Purelib.Topology.Surface.Sewing

namespace DualWalk.AtVertex

/-- Relabeling a retained walk preserves its incidence to the same mapped vertex.

Each original endpoint equality passes through the supplied vertex map.
The resulting walk keeps its original shared-edge occurrences and face
positions under the same pointwise face readbacks.
-/
theorem map {vertexCount faceCount targetVertexCount targetFaceCount : Nat}
    {faces : Fin faceCount → OrientedTriangle vertexCount} {originalVertex : Fin vertexCount}
    {first last : Fin faceCount} {path : DualWalk faces first last}
    (atVertex : AtVertex originalVertex path)
    (targetFaces : Fin targetFaceCount → OrientedTriangle targetVertexCount)
    (vertex : Fin vertexCount → Fin targetVertexCount) (index : Fin faceCount → Fin targetFaceCount)
    (equations : ∀ old, targetFaces (index old) = VertexSewing.OrientedTriangle.map vertex (faces old)) :
    AtVertex (vertex originalVertex) (path.map targetFaces vertex index equations) := by
  induction path with
  | nil => trivial
  | cons edge firstMember nextMember tail previous =>
      exact ⟨atVertex.1.elim (fun same => Or.inl (congrArg vertex same))
        (fun same => Or.inr (congrArg vertex same)), previous atVertex.2⟩

end DualWalk.AtVertex

namespace OrientedTriangle.ContainsVertex

/-- Recover an original corner of a mapped triangle containing the supplied vertex.

Three finite endpoint comparisons select the original corner. Its
membership and mapped label are retained with that same original vertex;
no inverse of the complete target vertex bank is assumed or selected.
-/
def preimage {source target : Nat} (labels : Fin source → Fin target)
    (triangle : OrientedTriangle source) (vertex : Fin target)
    (inside : ContainsVertex (VertexSewing.OrientedTriangle.map labels triangle) vertex) :
    (original : Fin source) × {_reading : labels original = vertex // ContainsVertex triangle original} :=
  if first : vertex = labels triangle.first then
    ⟨triangle.first, ⟨first.symm, Or.inl rfl⟩⟩
  else if second : vertex = labels triangle.second then
    ⟨triangle.second, ⟨second.symm, Or.inr (Or.inl rfl)⟩⟩
  else
    have third : vertex = labels triangle.third := (inside.resolve_left first).resolve_left second
    ⟨triangle.third, ⟨third.symm, Or.inr (Or.inr rfl)⟩⟩

end OrientedTriangle.ContainsVertex

namespace VertexConnection

/-- Transport complete vertex-star routes through injective vertex labels and a face bijection.

An incident target triangle supplies the actual original corner to query.
Injectivity recovers its membership in the other original triangle. The
original vertex-preserving route then transports through the supplied
face and vertex maps, without rebuilding either face bank.
-/
def map {vertexCount faceCount targetVertexCount targetFaceCount : Nat}
    {faces : Fin faceCount → OrientedTriangle vertexCount} (connection : VertexConnection faces)
    (targetFaces : Fin targetFaceCount → OrientedTriangle targetVertexCount)
    (vertex : Fin vertexCount → Fin targetVertexCount) (matching : Bijection faceCount targetFaceCount)
    (equations : ∀ old,
      targetFaces (matching.forward old) = VertexSewing.OrientedTriangle.map vertex (faces old))
    (injective : Function.Injective vertex) : VertexConnection targetFaces := by
  intro requested first last firstMember lastMember
  let originalFirst := matching.backward first
  let originalLast := matching.backward last
  have firstRead : targetFaces first = VertexSewing.OrientedTriangle.map vertex (faces originalFirst) :=
    (congrArg targetFaces (matching.forward_backward first)).symm.trans (equations originalFirst)
  have lastRead : targetFaces last = VertexSewing.OrientedTriangle.map vertex (faces originalLast) :=
    (congrArg targetFaces (matching.forward_backward last)).symm.trans (equations originalLast)
  have originalMember : OrientedTriangle.ContainsVertex
      (VertexSewing.OrientedTriangle.map vertex (faces originalFirst)) requested := by
    rewrite [← firstRead]
    exact firstMember
  let selected := OrientedTriangle.ContainsVertex.preimage vertex (faces originalFirst) requested originalMember
  have lastAt : OrientedTriangle.ContainsVertex (faces originalLast) selected.1 := by
    have mapped : OrientedTriangle.ContainsVertex
        (VertexSewing.OrientedTriangle.map vertex (faces originalLast)) (vertex selected.1) := by
      rewrite [selected.2.val, ← lastRead]
      exact lastMember
    exact mapped.elim (fun same => Or.inl (injective same)) (fun other => other.elim
      (fun same => Or.inr (Or.inl (injective same))) (fun same => Or.inr (Or.inr (injective same))))
  let original := connection selected.1 originalFirst originalLast selected.2.property lastAt
  let retained : {path : DualWalk targetFaces (matching.forward originalFirst) (matching.forward originalLast) //
      DualWalk.AtVertex (vertex selected.1) path} :=
    ⟨original.val.map targetFaces vertex matching.forward equations,
      original.property.map targetFaces vertex matching.forward equations⟩
  exact (selected.2.val) ▸ (matching.forward_backward first) ▸ (matching.forward_backward last) ▸ retained

end VertexConnection

end Purelib.Topology.Mesh.CornerWalks
