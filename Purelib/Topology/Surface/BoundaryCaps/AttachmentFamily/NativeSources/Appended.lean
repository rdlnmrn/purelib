module

public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.NativeSources
public import Purelib.Data.Fin.Cyclic.Successor

/-! # Recover native signed sources in the appended cap rows -/

namespace Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment.FamilyPreparation

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceEdge)
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)

variable {original target sourceCount count : Nat}
  {source : Stokes.Triangulation original sourceCount} {vertex : Fin original → Fin target}
  {selected remaining : List (List (Stokes.OrientedEdge original))}
  {triangles : Fin count → List (Stokes.OrientedTriangle target)}
  (family : FamilyPreparation source vertex selected remaining count triangles)

/-- Decode a source outside the ordinary prefix to its original appended cap row and edge.

The existing native source decoder reads both ordered corners. The
ordinary prefix inequality rules out its ordinary case, and embedding
the returned occurrence recovers the complete supplied edge.
-/
public def readAppendedSource (edge : SourceEdge family.attachment.triangles.length)
    (outside : sourceCount ≤ edge.source.val) :
    {native : (row : Fin count) × SourceEdge (triangles row).length //
      family.embedSource (.inr native) = edge} := by
  let retained := family.readSource edge
  cases found : retained.val with
  | inl originalEdge =>
      have same := (congrArg family.embedSource found).symm.trans retained.property
      have below : edge.source.val < sourceCount :=
        (congrArg (fun side : SourceEdge family.attachment.triangles.length => side.source.val) same) ▸
          originalEdge.source.isLt
      exact False.elim ((Nat.not_lt_of_ge outside) below)
  | inr position =>
      exact ⟨position, (congrArg family.embedSource found).symm.trans retained.property⟩

/-- The original appended edge has the same cyclic order as its attached occurrence. -/
public theorem readAppendedSource_cyclic (edge : SourceEdge family.attachment.triangles.length)
    (outside : sourceCount ≤ edge.source.val)
    (order : edge.last = cyclicSuccessor (by decide) edge.first) :
    let native := (family.readAppendedSource edge outside).val.2
    native.last = cyclicSuccessor (by decide) native.first := by
  let retained := family.readAppendedSource edge outside
  have first : retained.val.2.first = edge.first := congrArg SourceEdge.first retained.property
  have last : retained.val.2.last = edge.last := congrArg SourceEdge.last retained.property
  exact last.trans (order.trans (congrArg (cyclicSuccessor (by decide)) first).symm)

end Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment.FamilyPreparation
