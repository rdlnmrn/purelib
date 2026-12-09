module

public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.NativeSources
import Purelib.Data.Fin.Cyclic.Successor

/-! The original attached source indices at an outer cap edge and its ordinary side. -/

public section

namespace Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment.FamilyPreparation

open Purelib.Topology.Polygon
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceEdge)

variable {original target sourceFaceCount count : Nat}
  {source : Stokes.Triangulation original sourceFaceCount} {vertex : Fin original → Fin target}
  {selected remaining : List (List (Stokes.OrientedEdge original))}
  {triangles : Fin count → List (Stokes.OrientedTriangle target)}

/-- Select the zero-to-one edge of the original cap face at its bounded native index. -/
@[expose] def capOuterSource (family : FamilyPreparation source vertex selected remaining count triangles)
    (row : Fin count) (face : Fin (triangles row).length) : SourceEdge family.attachment.triangles.length :=
  ⟨capIndex sourceFaceCount count family row (Fin.cast (family.size_eq row).symm face), 0, 1⟩

/-- Read the original cap face scalar and the zero-to-one corner scalars. -/
theorem capOuterSource_readbacks (family : FamilyPreparation source vertex selected remaining count triangles)
    (row : Fin count) (face : Fin (triangles row).length) :
    let edge := family.capOuterSource row face
    edge.source.val = (capIndex sourceFaceCount count family row (Fin.cast (family.size_eq row).symm face)).val ∧
      edge.first.val = 0 ∧ edge.last.val = 1 :=
  ⟨rfl, rfl, rfl⟩

/-- The selected cap source reads the same native face and the zero-to-one corners. -/
@[expose] def CapSourceReadbacks (family : FamilyPreparation source vertex selected remaining count triangles)
    (row : Fin count) (face : Fin (triangles row).length)
    (edge : SourceEdge family.attachment.triangles.length) : Prop :=
  edge.source.val = (family.capOuterSource row face).source.val ∧
    edge.first.val = 0 ∧ edge.last.val = 1

/-- Re-embed an original positive cap side with first corner zero at its exact face index. -/
theorem embedSource_capOuterSource (family : FamilyPreparation source vertex selected remaining count triangles)
    (row : Fin count) (edge : SourceEdge (triangles row).length) (face : Fin (triangles row).length)
    (faceRead : edge.source = face) (sideRead : edge.first = 0)
    (order : edge.last = cyclicSuccessor (by decide) edge.first) :
    family.embedSource (.inr ⟨row, edge⟩) = family.capOuterSource row face := by
  have last : edge.last = 1 := order.trans (congrArg (cyclicSuccessor (by decide)) sideRead)
  cases edge
  cases faceRead
  cases sideRead
  cases last
  rfl

end Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment.FamilyPreparation

end
