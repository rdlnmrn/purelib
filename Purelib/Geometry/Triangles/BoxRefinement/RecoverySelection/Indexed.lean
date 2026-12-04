module

public import Purelib.Geometry.Triangles.BoxRefinement.RecoverySelection.Occurrence
-- Identify the original traversal and the candidate retained by its attempt.
import Purelib.Geometry.Triangles.BoxRefinement.RecoverySelection
import Purelib.Geometry.Triangles.BoxRefinement.FlipIndexed

/-! # Indexed recovery candidates

Read an arbitrary original recovery candidate together with its original cyclic
side, independently of the ordered selection procedure.
-/

public section

namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- The recovery and side-tagged traversals have the same length. -/
theorem recoveryCandidates_length_withSide (faces : List CoordinateTriangle) (first last : Canonical) :
    (recoveryCandidates faces first last).length = (edgeCandidatesWithSide faces).length := by
  have a := Purelib.Data.List.Map.length_map
    (fun candidate : RecoveryCandidate faces first last =>
      (⟨candidate.first, candidate.last, candidate.pair⟩ : EdgeCandidate faces))
    (recoveryCandidates faces first last)
  have b := Purelib.Data.List.Map.length_map Prod.snd (edgeCandidatesWithSide faces)
  exact a.symm.trans ((congrArg List.length (recoveryCandidates_edges faces first last)).trans
    ((congrArg List.length (edgeCandidatesWithSide_erase faces)).symm.trans b))

/-- The corresponding position in the original side-tagged traversal. -/
@[expose] def recoveryCandidateSideIndex {faces : List CoordinateTriangle} {first last : Canonical}
    (index : Fin (recoveryCandidates faces first last).length) :
    Fin (edgeCandidatesWithSide faces).length :=
  ⟨index.val, recoveryCandidates_length_withSide faces first last ▸ index.isLt⟩

/-- The side traversal index has the original recovery position. -/
theorem recoveryCandidateSideIndex_val {faces : List CoordinateTriangle} {first last : Canonical}
    (index : Fin (recoveryCandidates faces first last).length) :
    (recoveryCandidateSideIndex index).val = index.val := (rfl)

/-- At the same position, the tagged traversal retains the candidate's exact pair. -/
theorem recoveryCandidateSideIndex_candidate {faces : List CoordinateTriangle} {first last : Canonical}
    (index : Fin (recoveryCandidates faces first last).length) :
    let candidate := (recoveryCandidates faces first last)[index.val]'index.isLt
    ((edgeCandidatesWithSide faces)[(recoveryCandidateSideIndex index).val]'
      (recoveryCandidateSideIndex index).isLt).2 =
      (⟨candidate.first, candidate.last, candidate.pair⟩ : EdgeCandidate faces) := by
  let original := recoveryCandidates faces first last
  let tracked := edgeCandidatesWithSide faces
  let toEdge := fun candidate : RecoveryCandidate faces first last =>
    (⟨candidate.first, candidate.last, candidate.pair⟩ : EdgeCandidate faces)
  let trackedIndex := recoveryCandidateSideIndex index
  have originalBound : index.val < (original.map toEdge).length :=
    (Purelib.Data.List.Map.length_map toEdge original).symm ▸ index.isLt
  have trackedBound : index.val < (tracked.map Prod.snd).length :=
    (Purelib.Data.List.Map.length_map Prod.snd tracked).symm ▸ trackedIndex.isLt
  have trackedRead := Purelib.Data.List.Map.getElem_map Prod.snd tracked index.val trackedIndex.isLt trackedBound
  have originalRead := Purelib.Data.List.Map.getElem_map toEdge original index.val index.isLt originalBound
  have trackedEq := getElem_congr (edgeCandidatesWithSide_erase faces)
    (rfl : index.val = index.val) trackedBound
  have originalEq := getElem_congr (recoveryCandidates_edges faces first last)
    (rfl : index.val = index.val) originalBound
  exact trackedRead.symm.trans (trackedEq.trans (originalEq.symm.trans originalRead))

/-- The original indexed side at an arbitrary recovery candidate's cyclic slot. -/
@[expose] def recoveryCandidateSide {faces : List CoordinateTriangle} {first last : Canonical}
    (index : Fin (recoveryCandidates faces first last).length) : IndexedSide faces :=
  let tracked := recoveryCandidateSideIndex index
  let item := (edgeCandidatesWithSide faces)[tracked.val]'tracked.isLt
  indexedSideAt item.2.pair.left.faceIndex item.1

/-- The side retains the original face occurrence, slot and reversed coordinates. -/
theorem recoveryCandidateSide_spec {faces : List CoordinateTriangle} {first last : Canonical}
    (index : Fin (recoveryCandidates faces first last).length) :
    let candidate := (recoveryCandidates faces first last)[index.val]'index.isLt
    let tracked := recoveryCandidateSideIndex index
    let item := (edgeCandidatesWithSide faces)[tracked.val]'tracked.isLt
    (recoveryCandidateSide index).val.source = candidate.pair.left.faceIndex ∧
    (recoveryCandidateSide index).val.first = item.1 ∧
    sourceCoordinates faces (recoveryCandidateSide index).val = (candidate.last, candidate.first) := by
  let tracked := recoveryCandidateSideIndex index
  let item := (edgeCandidatesWithSide faces)[tracked.val]'tracked.isLt
  have member : item ∈ edgeCandidatesWithSideFrom faces [] faces rfl :=
    List.getElem_mem tracked.isLt
  obtain ⟨side, source, slot, coordinates⟩ :=
    edgeCandidatesWithSideFrom_side (faces := faces) (before := []) (remaining := faces) rfl item member
  have sideEq : side = recoveryCandidateSide index :=
    Subtype.ext (indexedSide_eq_of_indices side (recoveryCandidateSide index) source slot)
  have same := recoveryCandidateSideIndex_candidate index
  rw [same] at source coordinates
  exact ⟨sideEq ▸ source, sideEq ▸ slot, sideEq ▸ coordinates⟩

/-- Read the strict reversed crossing from this candidate's own readiness proof. -/
theorem recoveryCandidateSide_strictCrossing {faces : List CoordinateTriangle} {first last : Canonical}
    (index : Fin (recoveryCandidates faces first last).length)
    (ready : (recoveryCandidates faces first last)[index.val]'index.isLt |>.attempt.complete.Ready) :
    StrictEdgeCrossing first last (sourceCoordinates faces (recoveryCandidateSide index).val).1
      (sourceCoordinates faces (recoveryCandidateSide index).val).2 := by
  have coordinates := (recoveryCandidateSide_spec index).2.2
  rw [coordinates]
  obtain ⟨crossing, strict⟩ :=
    (recoveryCandidates faces first last)[index.val]'index.isLt |>.attempt.complete.strictCrossing ready
  exact ⟨crossing.reverseSecond, crossing.reverseSecond_strict strict⟩

end Purelib.Geometry.Triangles.BoxRefinement
