module

public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Topology.Polygon.Stokes

/-! # Directed face-side ownership on the original source prefix -/

namespace Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment.FamilyPreparation

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing

variable {original target sourceCount count : Nat}
  {source : Stokes.Triangulation original sourceCount} {vertex : Fin original → Fin target}
  {selected remaining : List (List (Stokes.OrientedEdge original))}
  {triangles : Fin count → List (Stokes.OrientedTriangle target)}

/-- The same vertex inclusion carries a directed side at its original native index. -/
private theorem edge_map (triangle : Stokes.OrientedTriangle original) (side : Fin 3) :
    (VertexSewing.OrientedTriangle.map vertex triangle).edge side =
      VertexSewing.OrientedEdge.map vertex (triangle.edge side) := by
  unfold Stokes.OrientedTriangle.edge VertexSewing.OrientedTriangle.map VertexSewing.OrientedEdge.map
  split
  · rfl
  · split <;> rfl

/-- Two strict source-prefix faces retain the original directed-side uniqueness of the source mesh.

The original bounded prefix indices preserve both triangle corner order
and native side positions. Injectivity of the actual vertex inclusion
reflects the directed edge equality from the same attached face bank.
-/
public theorem source_face_edge_injective (family : FamilyPreparation source vertex selected remaining count triangles)
    (indexed : (row : Fin count) → BoundaryCaps.Indexed (triangles row))
    (vertexInjective : Function.Injective vertex)
    (unique : ∀ (first last : Fin sourceCount) (firstSide lastSide : Fin 3),
      (source.faces first).edge firstSide = (source.faces last).edge lastSide →
      first = last ∧ firstSide = lastSide)
    (first last : Fin family.attachment.triangles.length) (firstSide lastSide : Fin 3)
    (firstSource : first.val < sourceCount) (lastSource : last.val < sourceCount)
    (same : (family.attachment.indexed.faces first).edge firstSide =
      (family.attachment.indexed.faces last).edge lastSide) :
    first = last ∧ firstSide = lastSide := by
  let left : Fin sourceCount := ⟨first.val, firstSource⟩
  let right : Fin sourceCount := ⟨last.val, lastSource⟩
  let embed := sourceIndex sourceCount count family
  have leftIndex : first = embed left := Fin.ext rfl
  have rightIndex : last = embed right := Fin.ext rfl
  let read (side : Fin 3) (triangle : Stokes.OrientedTriangle target) := triangle.edge side
  have leftRead := (congrArg (read firstSide) ((congrArg family.attachment.indexed.faces leftIndex).trans
    (source_face sourceCount count family indexed left))).trans (edge_map (source.faces left) firstSide)
  have rightRead := (congrArg (read lastSide) ((congrArg family.attachment.indexed.faces rightIndex).trans
    (source_face sourceCount count family indexed right))).trans (edge_map (source.faces right) lastSide)
  have original := VertexSewing.OrientedEdge.map_injective vertex vertexInjective
    (leftRead.symm.trans (same.trans rightRead))
  have owner := unique left right firstSide lastSide original
  exact ⟨leftIndex.trans ((congrArg embed owner.1).trans rightIndex.symm), owner.2⟩

end Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment.FamilyPreparation
