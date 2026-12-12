module

public import Purelib.Topology.Surface.Sewing.Bilinear.Samples
public import Purelib.Topology.Surface.Boundary.PrimitiveAreaBounds
public import Purelib.Topology.Surface.Boundary.BoundaryContactErrors
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.Totals
import Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples.BoundaryContact

/-! # Source payments for both components of the original exposed cut pairs -/

namespace Purelib.Topology.Surface.Sewing.Bilinear.Samples

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_eq_canonical)
open Purelib.Topology.Surface.Boundary.PrimitiveAreaBounds
open Purelib.Topology.Polygon.Stokes (OrientedTriangle PrimitivePoint)
open Purelib.Topology.Surface.Boundary
open BoundaryContactErrors (BoundaryContactRequest)
open BoundaryContactSources (BoundaryContactBank)
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Surface.Word.ProjectedEdgePairs (ProjectedEdgePair ProjectedEdgePairing)

variable {vertexCount faceCount : Nat} {faces : Fin faceCount → OrientedTriangle vertexCount}
  {patch : SewingTree.SewnPatch faces}
  {leftLocal rightLocal : Fin faceCount → PrimitiveSewing.PrimitiveValues 3}
  {left : SewnPrimitiveSamples.CachedSample patch leftLocal}
  {right : SewnPrimitiveSamples.CachedSample patch rightLocal}

/-- A paid original source pair controls the same cut-pair mismatch in both samples.

The geometry identifies the same two original sides for both primitive
rows. Each sewing total pays that sample's inherited face errors.
-/
private theorem pairedMismatch_le_of_sourceTotals (sample : Samples left right)
    {pair : ProjectedEdgePair patch.cut.vertexLabels}
    (source : BoundaryContactSources patch.cut pair)
    (bank : SewnPrimitiveContacts.ContactBank patch.assembly)
    {target : AreaCoordinate} (request : BoundaryContactRequest patch.assembly target)
    (leftPaid : bank.totalMismatch leftLocal ≤ request.tolerance)
    (rightPaid : bank.totalMismatch rightLocal ≤ request.tolerance)
    (leftMatched : source.contact.mismatch leftLocal ≤ request.tolerance)
    (rightMatched : source.contact.mismatch rightLocal ≤ request.tolerance) :
    PrimitivePoint.Bounded (((sample.values pair.first.finish).sub (sample.values pair.first.start)).add
      ((sample.values pair.second.finish).sub (sample.values pair.second.start))) target := by
  have first := left.boundaryContact_accurate source bank request leftPaid leftMatched
  have last := right.boundaryContact_accurate source bank request rightPaid rightMatched
  let add (first last : Canonical) := first + last
  let combined :=
    ((sample.values pair.first.finish).sub (sample.values pair.first.start)).add
      ((sample.values pair.second.finish).sub (sample.values pair.second.start))
  have firstRead := congrArg normSq (congrArg₂ add
    (sample.increment_left pair.first) (sample.increment_left pair.second))
  have lastRead := congrArg normSq (congrArg₂ add
    (sample.increment_right pair.first) (sample.increment_right pair.second))
  have firstNorm : normSq combined.left ≤ target := firstRead.trans_le first.le
  have lastNorm : normSq combined.right ≤ target := lastRead.trans_le last.le
  exact ⟨(normSq_eq_canonical combined.left).symm.trans_le firstNorm,
    (normSq_eq_canonical combined.right).symm.trans_le lastNorm⟩

/-- The same assembly and source-pair payments bound every original exposed pair.

Each pair uses the original dependent contact-bank readback for both
cached primitive rows, preserving its ordered cut edges.
-/
public theorem pairedMismatches_le_of_contactTotals (sample : Samples left right)
    {pairing : ProjectedEdgePairing patch.cut.vertexLabels patch.cut.boundary}
    (contacts : BoundaryContactBank patch.cut pairing)
    (bank : SewnPrimitiveContacts.ContactBank patch.assembly)
    {target : AreaCoordinate} (request : BoundaryContactRequest patch.assembly target)
    (leftPaid : bank.totalMismatch leftLocal ≤ request.tolerance)
    (rightPaid : bank.totalMismatch rightLocal ≤ request.tolerance)
    (leftMatched : ∀ index, (contacts.entries.get index).contact.mismatch leftLocal ≤ request.tolerance)
    (rightMatched : ∀ index, (contacts.entries.get index).contact.mismatch rightLocal ≤ request.tolerance)
    (pair : ProjectedEdgePair patch.cut.vertexLabels) (member : pair ∈ pairing.pairs) :
    PrimitivePoint.Bounded (((sample.values pair.first.finish).sub (sample.values pair.first.start)).add
      ((sample.values pair.second.finish).sub (sample.values pair.second.start))) target := by
  let reading (pair : ProjectedEdgePair patch.cut.vertexLabels) :=
    ((sample.values pair.first.finish).sub (sample.values pair.first.start)).add
      ((sample.values pair.second.finish).sub (sample.values pair.second.start))
  obtain ⟨position, bound, same⟩ := List.mem_iff_getElem.mp member
  let index : Fin pairing.pairs.length := ⟨position, bound⟩
  have paid := pairedMismatch_le_of_sourceTotals sample (contacts.entries.get index) bank request
    leftPaid rightPaid (leftMatched index) (rightMatched index)
  exact (congrArg (fun edge => PrimitivePoint.Bounded (reading edge) target) same).mp paid

end Purelib.Topology.Surface.Sewing.Bilinear.Samples
