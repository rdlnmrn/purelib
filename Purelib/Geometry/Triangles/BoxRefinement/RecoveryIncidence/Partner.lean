module

public import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.Iteration
-- Read the original seam side projections in the face-order proof.

/-! # Selected original seam partner obstruction -/

public section

namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- Face uniqueness for the selected forward directed edge.

Every indexed side with the selected forward coordinates must be in the actual
selected later face. This is a local geometric condition on the original leaves;
it is not supplied by coordinate matching or by the ready decision.
-/
def RecoverySelection.ForwardFaceUnique {faces : List CoordinateTriangle} {first last : Canonical}
    (selection : RecoverySelection (recoveryCandidates faces first last)) : Prop :=
  ∀ side : IndexedSide faces,
    sourceCoordinates faces side.val =
      (selection.selected.candidate.first, selection.selected.candidate.last) →
    side.val.source = selection.selected.candidate.pair.rightFaceIndex

/-- The selected local face condition matches an indexed seam containing the tracked side.

The seam's own opposite-coordinate law supplies the forward reading; the
condition supplies its face identity. The original indexed occurrences are kept.
-/
theorem RecoverySelection.match_of_forwardFaceUnique {faces : List CoordinateTriangle}
    {first last : Canonical} (selection : RecoverySelection (recoveryCandidates faces first last))
    (unique : selection.ForwardFaceUnique) (seam : CyclicIndexedSeam faces) (direction : Bool)
    (tracked : (if direction then seam.second else seam.first) = selection.trackedSide) :
    selection.SeamMatch seam direction := by
  cases direction with
  | false =>
    change seam.first = selection.trackedSide at tracked
    change seam.first = selection.trackedSide ∧
      seam.second.val.source = selection.selected.candidate.pair.rightFaceIndex ∧
      sourceCoordinates faces seam.second.val =
        (selection.selected.candidate.first, selection.selected.candidate.last)
    have forward := seam.val.property.1
    change sourceCoordinates faces seam.second.val = (sourceCoordinates faces seam.first.val).swap at forward
    rw [tracked, selection.trackedSide_spec.2.2.1] at forward
    exact ⟨tracked, unique seam.second forward, forward⟩
  | true =>
    change seam.second = selection.trackedSide at tracked
    change seam.second = selection.trackedSide ∧
      seam.first.val.source = selection.selected.candidate.pair.rightFaceIndex ∧
      sourceCoordinates faces seam.first.val =
        (selection.selected.candidate.first, selection.selected.candidate.last)
    have opposite := seam.val.property.1
    change sourceCoordinates faces seam.second.val = (sourceCoordinates faces seam.first.val).swap at opposite
    rw [tracked, selection.trackedSide_spec.2.2.1] at opposite
    have forward := congrArg Prod.swap opposite
    rw [Prod.swap_swap] at forward
    exact ⟨tracked, unique seam.first forward.symm, forward.symm⟩

/-- A selected tracked forward seam side has an earlier original partner face.

Both the retained seam pair and selected candidate order their earlier face
before their later face. If the selected tracked side is the seam's later,
forward occurrence, its original reverse occurrence is strictly before the
selected later face, so those two faces cannot be the same.
-/
theorem RecoverySelection.tracked_forward_partner_lt {faces : List CoordinateTriangle}
    {first last : Canonical} (selection : RecoverySelection (recoveryCandidates faces first last))
    (seam : IndexedSeamPair faces) (tracked : seam.forwardSide = selection.trackedSide) :
    seam.reverseSide.val.source.val < selection.selected.candidate.pair.rightFaceIndex.val := by
  have seamOrder := seam.pair.faceIndices_lt
  have candidateOrder := selection.selected.candidate.pair.faceIndices_lt
  have seamEarlier : seam.pair.left.faceIndex.val = seam.reverseSide.val.source.val :=
    congrArg Fin.val seam.leftIndex
  have seamLater : seam.pair.rightFaceIndex.val = seam.forwardSide.val.source.val :=
    congrArg Fin.val seam.rightIndex
  have sameTracked : seam.forwardSide.val.source.val = selection.trackedSide.val.source.val :=
    congrArg (fun side : IndexedSide faces => side.val.source.val) tracked
  have selectedEarlier : selection.trackedSide.val.source.val =
      selection.selected.candidate.pair.left.faceIndex.val := congrArg Fin.val selection.trackedSide_spec.1
  rw [seamEarlier, seamLater, sameTracked, selectedEarlier] at seamOrder
  exact seamOrder.trans candidateOrder

/-- The forward-side ordering obstruction applies to the original retained seam bank.

The index names the original cut-transport seam and the selected side is the
actual ready recovery occurrence. The strict inequality rules out the desired
partner face identity for this occurrence without asserting a global no-match.
-/
theorem LineSequence.OriginalIncidenceWork.selected_forward_partner_lt
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    {first last : Canonical}
    (selection : RecoverySelection (recoveryCandidates work.leaves first last))
    (index : Fin retained.indexedSeams.1.length)
    (tracked : (retained.indexedSeams.1[index.val]'index.isLt).forwardSide = selection.trackedSide) :
    (retained.indexedSeams.1[index.val]'index.isLt).reverseSide.val.source.val <
      selection.selected.candidate.pair.rightFaceIndex.val :=
  selection.tracked_forward_partner_lt _ tracked

/-- A correct selected partner cannot be the opposite of a tracked forward seam side.

The retained original seam index is unchanged. This necessary orientation
condition does not assert that any reverse-side selection has a matching partner.
-/
theorem LineSequence.OriginalIncidenceWork.selected_partner_not_forward
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    {first last : Canonical}
    (selection : RecoverySelection (recoveryCandidates work.leaves first last))
    (index : Fin retained.indexedSeams.1.length)
    (partner : (retained.indexedSeams.1[index.val]'index.isLt).reverseSide.val.source =
      selection.selected.candidate.pair.rightFaceIndex) :
    selection.trackedSide ≠ (retained.indexedSeams.1[index.val]'index.isLt).forwardSide := by
  intro tracked
  exact Nat.ne_of_lt (retained.selected_forward_partner_lt selection index tracked.symm)
    (congrArg Fin.val partner)

/-- Later-face uniqueness for one original indexed seam and its directed edge.

Any ordered pair with the same directed endpoints and the seam's earlier face
must use the seam's own later face. This is a local condition on the original
occurrences; it does not identify side slots by their coordinates.
-/
def IndexedSeamPair.LaterFaceUnique {faces : List CoordinateTriangle} (seam : IndexedSeamPair faces) : Prop :=
  ∀ {first last : Canonical} (pair : EdgePair first last faces),
    (first, last) = (seam.first, seam.last) →
    pair.left.faceIndex = seam.pair.left.faceIndex → pair.rightFaceIndex = seam.pair.rightFaceIndex

/-- A tracked reverse occurrence has its original partner under local later-face uniqueness.

The selected pair supplies the same directed edge and the exact same earlier
face. The local condition compares its later face to the retained original
seam pair, without identifying occurrences merely by their coordinate values.
-/
theorem RecoverySelection.reverse_partner_of_laterFaceUnique {faces : List CoordinateTriangle}
    {first last : Canonical} (selection : RecoverySelection (recoveryCandidates faces first last))
    (seam : IndexedSeamPair faces) (tracked : seam.reverseSide = selection.trackedSide)
    (unique : seam.LaterFaceUnique) :
    seam.forwardSide.val.source = selection.selected.candidate.pair.rightFaceIndex := by
  have reverseCoordinates : sourceCoordinates faces seam.reverseSide.val = (seam.last, seam.first) :=
    seam.seam.property.1.trans (congrArg Prod.swap seam.coordinates)
  have selectedCoordinates := selection.trackedSide_spec.2.2.1
  rw [← tracked] at selectedCoordinates
  have ends : (selection.selected.candidate.first, selection.selected.candidate.last) =
      (seam.first, seam.last) :=
    congrArg Prod.swap (selectedCoordinates.symm.trans reverseCoordinates)
  have earlier : selection.selected.candidate.pair.left.faceIndex = seam.pair.left.faceIndex :=
    selection.trackedSide_spec.1.symm.trans
      ((congrArg (fun side : IndexedSide faces => side.val.source) tracked).symm.trans seam.leftIndex.symm)
  exact seam.rightIndex.symm.trans (unique selection.selected.candidate.pair ends earlier).symm

/-- Apply the reverse-side local uniqueness condition to the actual original seam bank. -/
theorem LineSequence.OriginalIncidenceWork.selected_reverse_partner_of_laterFaceUnique
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    {first last : Canonical}
    (selection : RecoverySelection (recoveryCandidates work.leaves first last))
    (index : Fin retained.indexedSeams.1.length)
    (tracked : (retained.indexedSeams.1[index.val]'index.isLt).reverseSide = selection.trackedSide)
    (unique : (retained.indexedSeams.1[index.val]'index.isLt).LaterFaceUnique) :
    (retained.indexedSeams.1[index.val]'index.isLt).forwardSide.val.source =
      selection.selected.candidate.pair.rightFaceIndex :=
  selection.reverse_partner_of_laterFaceUnique _ tracked unique

/-- Search the original current seam bank and retain a precise local obstruction.

A supplied original bank index and orientation identify the tracked side. The
actual finite seam search either returns its first matching occurrence, or keeps
its complete absence proof together with failure of selected forward-face
uniqueness. Failure proves no global obstruction to recovery.
-/
def LineSequence.OriginalIncidenceWork.checkSelectedPartner
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    {first last : Canonical}
    (selection : RecoverySelection (recoveryCandidates work.leaves first last))
    (index : Fin retained.currentBank.seams.length) (direction : Bool)
    (tracked : (if direction then (retained.currentBank.seams[index.val]'index.isLt).second
      else (retained.currentBank.seams[index.val]'index.isLt).first) = selection.trackedSide) :
    {found : Fin retained.currentBank.seams.length × Bool //
      selection.SeamMatch (retained.currentBank.seams[found.1.val]'found.1.isLt) found.2} ⊕
    {_unit : Unit // (∀ index : Fin retained.currentBank.seams.length, ∀ direction : Bool,
      ¬ selection.SeamMatch (retained.currentBank.seams[index.val]'index.isLt) direction) ∧
      ¬ selection.ForwardFaceUnique} :=
  match selection.findCurrentSeam retained.currentBank.seams with
  | .inl found => .inl found
  | .inr absent => .inr ⟨(), absent.property, fun unique =>
      absent.property index direction (selection.match_of_forwardFaceUnique unique _ direction tracked)⟩

end Purelib.Geometry.Triangles.BoxRefinement
