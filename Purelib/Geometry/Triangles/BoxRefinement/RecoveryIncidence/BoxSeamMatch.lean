module

public import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.BoxMatching
public import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.Partner

/-! # The selected original seam's opposite occurrence -/

public section

namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- A tracked seam matches exactly when its opposite occurrence is in the selected later face.

The selected occurrence and orientation are fixed. The seam supplies the opposite
coordinate reading, so the only remaining condition is the face identity. This
statement does not infer that identity from equal coordinates. -/
theorem RecoverySelection.seamMatch_iff_opposite_face {faces : List CoordinateTriangle}
    {first last : Canonical} (selection : RecoverySelection (recoveryCandidates faces first last))
    (seam : CyclicIndexedSeam faces) (direction : Bool)
    (tracked : (if direction then seam.second else seam.first) = selection.trackedSide) :
    selection.SeamMatch seam direction ↔
      (if direction then seam.first else seam.second).val.source =
        selection.selected.candidate.pair.rightFaceIndex := by
  cases direction with
  | false =>
    change seam.first = selection.trackedSide at tracked
    change (seam.first = selection.trackedSide ∧
      seam.second.val.source = selection.selected.candidate.pair.rightFaceIndex ∧
      sourceCoordinates faces seam.second.val =
        (selection.selected.candidate.first, selection.selected.candidate.last)) ↔ _
    constructor
    · intro matched
      exact matched.2.1
    · intro face
      have opposite := seam.val.property.1
      change sourceCoordinates faces seam.second.val =
        (sourceCoordinates faces seam.first.val).swap at opposite
      rw [tracked, selection.trackedSide_spec.2.2.1] at opposite
      exact ⟨tracked, face, opposite⟩
  | true =>
    change seam.second = selection.trackedSide at tracked
    change (seam.second = selection.trackedSide ∧
      seam.first.val.source = selection.selected.candidate.pair.rightFaceIndex ∧
      sourceCoordinates faces seam.first.val =
        (selection.selected.candidate.first, selection.selected.candidate.last)) ↔ _
    constructor
    · intro matched
      exact matched.2.1
    · intro face
      have opposite := seam.val.property.1
      change sourceCoordinates faces seam.second.val =
        (sourceCoordinates faces seam.first.val).swap at opposite
      rw [tracked, selection.trackedSide_spec.2.2.1] at opposite
      have forward := congrArg Prod.swap opposite
      rw [Prod.swap_swap] at forward
      exact ⟨tracked, face, forward.symm⟩

end Purelib.Geometry.Triangles.BoxRefinement
