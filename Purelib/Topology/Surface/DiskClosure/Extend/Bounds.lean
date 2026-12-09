module

public import Purelib.Topology.Surface.DiskClosure.Extend
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive

/-! # Transport a common finite-contact allowance to the retained disk closure -/

namespace Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Topology.Polygon.Stokes (OrientedEdge Triangulation)
open Purelib.Topology.Surface.Sewing
open PrimitiveSewing (PrimitiveValues)
open SewnPrimitiveContacts (SourceContact sourceContacts)

variable {original sourceCount count : Nat} {source : Triangulation original sourceCount}
  {word : Fin count → List (OrientedEdge original)}

/-- A contact between two original sources keeps their common paid tolerance after closing the disks.

The original finite cut identifies the signed source occurrence. The
actual closed corner table reads the unchanged finite values at both
ends, and the original disk rows retain their separate supplied values.
-/
public theorem finiteContact_mismatch_le (closed : DiskClosure source word) {forest : SewingForest source.faces}
    (finite : SewingConnected.SewingForest.SinglePolygon forest)
    (whole : SewingConnected.SewingForest.SinglePolygon (closed.extendForest finite))
    (finiteValues : Fin sourceCount → PrimitiveValues 3)
    (diskValues : (component : Fin count) → Fin (closed.1.get component).1.length → PrimitiveValues 3)
    {tolerance : Rational}
    (paid : ∀ contact ∈ sourceContacts finite.patch.assembly, contact.mismatch finiteValues ≤ tolerance)
    (contact : SourceContact closed.2.val.attachment.indexed.triangulation.faces)
    (member : contact ∈ sourceContacts whole.patch.assembly)
    (finiteSources : contact.left.source.val < sourceCount ∧ contact.right.source.val < sourceCount) :
    contact.mismatch (closed.2.val.cornerValues finiteValues diskValues) ≤ tolerance := by
  obtain ⟨native, included, same⟩ := (closed.finiteContact_iff_extendForest finite whole contact member).mp
    finiteSources
  let value := closed.2.val.cornerValues finiteValues diskValues
  have read : (closed.embedContact native).mismatch value = contact.mismatch value :=
    congrArg (fun contact => contact.mismatch value) same
  exact (read.symm.trans (closed.embedContact_cornerValues_mismatch native finiteValues diskValues)).trans_le
    (paid native included)

end Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure
