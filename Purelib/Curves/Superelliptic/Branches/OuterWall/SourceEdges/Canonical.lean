module

public import Purelib.Curves.Superelliptic.Branches.OuterWall.SourceEdges

/-! The original attached source indices at an outer cap edge and its ordinary side. -/

public section

namespace Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment.FamilyPreparation

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceEdge)

variable {original target sourceFaceCount count : Nat}
  {source : Stokes.Triangulation original sourceFaceCount} {vertex : Fin original → Fin target}
  {selected remaining : List (List (Stokes.OrientedEdge original))}
  {triangles : Fin count → List (Stokes.OrientedTriangle target)}

/-- The original two attached outer edges and their exact face and corner readbacks.

Each edge is retained once. Its equality records the original assembly
embedding, while both source readbacks are stated on the retained edges.
-/
@[expose] def OuterSources (family : FamilyPreparation source vertex selected remaining count triangles)
    (row : Fin count) (face : Fin (triangles row).length) (native : SourceEdge sourceFaceCount) : Type :=
  {edge : SourceEdge family.attachment.triangles.length //
    edge = family.capOuterSource row face ∧ family.CapSourceReadbacks row face edge} ×
  {edge : SourceEdge family.attachment.triangles.length //
    edge = family.attachSource native ∧ family.OrdinarySourceReadbacks native edge}

/-- Retain both exact attached source edges and their original bounded readbacks. -/
def prepareOuterSources (family : FamilyPreparation source vertex selected remaining count triangles)
    (row : Fin count) (face : Fin (triangles row).length) (native : SourceEdge sourceFaceCount) :
    family.OuterSources row face native :=
  let cap := family.capOuterSource row face
  let ordinary := family.attachSource native
  ⟨⟨cap, rfl, family.capOuterSource_readbacks row face⟩,
    ⟨ordinary, rfl, family.attachSource_readbacks native⟩⟩

end Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment.FamilyPreparation

end
