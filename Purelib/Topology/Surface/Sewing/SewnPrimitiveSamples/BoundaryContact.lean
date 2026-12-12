module

public import Purelib.Topology.Surface.Boundary.BoundaryContactErrors
public import Purelib.Topology.Surface.Boundary.PrimitiveAreaBounds
import Purelib.Topology.Surface.Cut.WordErrors
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples.ContactAccounting

/-! # Exposed cut requests using the retained total of the original sewing contacts -/

namespace Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples.CachedSample

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_eq_canonical)
open Purelib.Topology.Surface.Boundary.PrimitiveAreaBounds
open Purelib.Topology.Polygon.Stokes (OrientedTriangle PrimitivePoint)
open Purelib.Topology.Surface.Boundary
open BoundaryContactErrors (BoundaryContactRequest)
open BoundaryContactSources (BoundaryContactBank)
open Purelib.Topology.Surface.Word.ProjectedEdgePairs (ProjectedEdgePair ProjectedEdgePairing)

variable {vertexCount faceCount : Nat} {faces : Fin faceCount → OrientedTriangle vertexCount}
  {patch : SewingTree.SewnPatch faces} {localValues : Fin faceCount → PrimitiveSewing.PrimitiveValues 3}

/-- The cached sample pays its exposed cut pair from the original local mismatch and retained assembly total.

The exposed pair retains its two actual face sources. The sum over the
original assembly contacts pays the inherited errors without replaying
either corner reading.
-/
public theorem boundaryContact_accurate (sample : CachedSample patch localValues)
    {pair : ProjectedEdgePair patch.cut.vertexLabels}
    (source : BoundaryContactSources patch.cut pair)
    (bank : SewnPrimitiveContacts.ContactBank patch.assembly)
    {target : SewnPrimitiveFaces.Coordinate} (request : BoundaryContactRequest patch.assembly target)
    (paid : bank.totalMismatch localValues ≤ request.tolerance)
    (matched : source.contact.mismatch localValues ≤ request.tolerance) :
    BoundaryContactErrors.BoundaryContactSources.mismatch source sample.sewn.values < target :=
  request.accurate source sample.sewn.readings (sample.localAccuracy_of_contactTotal bank paid) matched

/-- Original exposed source payments bound every paired increment of the retained energy primitive.

The cached energy values supply both conjugate components. The same
original source pair and its inherited sewing errors pay their common
quadrance bound.
-/
public theorem energyPairedMismatches_le_of_contactTotals (sample : CachedSample patch localValues)
    {pairing : ProjectedEdgePairing patch.cut.vertexLabels patch.cut.boundary}
    (contacts : BoundaryContactBank patch.cut pairing)
    (bank : SewnPrimitiveContacts.ContactBank patch.assembly)
    {target : AreaCoordinate} (request : BoundaryContactRequest patch.assembly target)
    (paid : bank.totalMismatch localValues ≤ request.tolerance)
    (matched : ∀ index, (contacts.entries.get index).contact.mismatch localValues ≤ request.tolerance)
    (pair : ProjectedEdgePair patch.cut.vertexLabels) (member : pair ∈ pairing.pairs) :
    PrimitivePoint.Bounded (((sample.energyValues pair.first.finish).sub (sample.energyValues pair.first.start)).add
      ((sample.energyValues pair.second.finish).sub (sample.energyValues pair.second.start))) target := by
  let reading (pair : ProjectedEdgePair patch.cut.vertexLabels) :=
    ((sample.energyValues pair.first.finish).sub (sample.energyValues pair.first.start)).add
      ((sample.energyValues pair.second.finish).sub (sample.energyValues pair.second.start))
  have conjugate (vertex) : PrimitivePoint.Conjugate (sample.energyValues vertex) := by
    rw [sample.energyValues_eq vertex]
    rfl
  have right (vertex) : (sample.energyValues vertex).right = sample.sewn.values vertex :=
    congrArg PrimitivePoint.right (sample.energyValues_eq vertex)
  obtain ⟨position, bound, same⟩ := List.mem_iff_getElem.mp member
  let index : Fin pairing.pairs.length := ⟨position, bound⟩
  let original := pairing.pairs[index.val]'index.isLt
  let first := original.first
  let last := original.second
  have originalPaid := sample.boundaryContact_accurate (contacts.entries.get index) bank request paid (matched index)
  have both : PrimitivePoint.Conjugate (reading original) :=
    Cut.WordErrors.PrimitivePoint.add_conjugate
      (PrimitivePoint.sub_conjugate (conjugate first.finish) (conjugate first.start))
      (PrimitivePoint.sub_conjugate (conjugate last.finish) (conjugate last.start))
  let difference (first last : Canonical) := first - last
  let add (first last : Canonical) := first + last
  have equality := congrArg normSq (congrArg₂ add
    (congrArg₂ difference (right first.finish) (right first.start))
    (congrArg₂ difference (right last.finish) (right last.start)))
  have actual : normSq (reading original).right ≤ target := equality.trans_le originalPaid.le
  have result := PrimitivePoint.bounded_of_conjugate both ((normSq_eq_canonical _).symm.trans_le actual)
  exact (congrArg (fun edge => PrimitivePoint.Bounded (reading edge) target) same).mp result

end Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples.CachedSample
