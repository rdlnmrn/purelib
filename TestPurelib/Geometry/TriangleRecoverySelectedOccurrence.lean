module

import Purelib.Geometry.Triangles.BoxRefinement.RecoverySelection.Occurrence
-- Reduce the seam search for the fixed kernel-checked obstruction.
-- Reduce the concrete search and original cut data for the kernel regression.
import Purelib.Geometry.Triangles.BoxRefinement
import Purelib.Geometry.Triangles.BoxRefinement.RecoverySelection
import Purelib.Geometry.Triangles.BoxRefinement.ProgressDecision
-- Reduce the original affine classification and strict crossing decision.
import Purelib.Geometry.Triangles.AffineCut
import Purelib.Geometry.Triangles.BoxRefinement.StrictCrossing
-- Reduce the degenerate segment membership used by strict crossing.
import Purelib.Geometry.Triangles.Containment.Decision
meta import Purelib.Geometry.Triangles.BoxRefinement.RecoverySelection.Occurrence
meta import Purelib.Data.Rat.Fraction.Arithmetic
meta import Purelib.Data.Rat.Fraction.Field

/-! Ordinary-import consumer of the actual selected crossing. -/

namespace TestPurelib.Geometry.TriangleRecoverySelectedOccurrence

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- A found original-bank selection retains its own crossing. -/
example {faces : List CoordinateTriangle} {first last : Canonical}
    (selection : RecoverySelection (recoveryCandidates faces first last)) :
    StrictEdgeCrossing first last selection.selected.candidate.first selection.selected.candidate.last :=
  selection.strictCrossing

/-- The selected earlier face has a classified original crossing side. -/
example {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    {first last : Canonical}
    (selection : RecoverySelection (recoveryCandidates work.leaves first last)) :
    ∃ side : IndexedSide work.leaves,
      side.val.source = selection.selected.candidate.pair.left.faceIndex ∧
      sourceCoordinates work.leaves side.val =
        (selection.selected.candidate.last, selection.selected.candidate.first) ∧
      StrictEdgeCrossing first last (sourceCoordinates work.leaves side.val).1
        (sourceCoordinates work.leaves side.val).2 ∧
      ((∃ original : Fin 3, side ∈ retained.boundarySides original) ∨
        (∃ index : Fin retained.indexedSeams.1.length,
          let seam := retained.indexedSeams.1[index.val]'index.isLt
          side = seam.reverseSide ∨ side = seam.forwardSide) ∨
        ∃ index : Fin retained.indexedSeams.2.length,
          side = (retained.indexedSeams.2[index.val]'index.isLt).side) :=
  retained.selected_reverse_cover selection

/-- The selected original attempt has the exact tagged traversal position. -/
example {faces : List CoordinateTriangle} {first last : Canonical}
    (selection : RecoverySelection (recoveryCandidates faces first last)) :
    ∃ index : Fin (edgeCandidatesWithSide faces).length,
      index.val = selection.before.length ∧
        ((edgeCandidatesWithSide faces)[index.val]'index.isLt).2 =
          (⟨selection.selected.candidate.first, selection.selected.candidate.last,
            selection.selected.candidate.pair⟩ : EdgeCandidate faces) :=
  selection.tracked_position

/-- A cut of a collapsed triangle retains repeated coordinate-pair attempts. -/
private def collapsedWork :=
  LineSequence.build [(⟨1, -1⟩, ⟨1, 1⟩)]
    [⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩]

/-- info: [(0, 0, 2), (1, 0, 2), (2, 0, 1)] -/
#guard_msgs in
#eval (edgeCandidatesWithSide collapsedWork.leaves).map fun (side, candidate) =>
  (side.val, candidate.pair.left.faceIndex.val, candidate.pair.rightFaceIndex.val)

/-- A selected traversal slot retains its own original incidence classification. -/
example {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    {first last : Canonical}
    (selection : RecoverySelection (recoveryCandidates work.leaves first last)) :
    ∃ index : Fin (edgeCandidatesWithSide work.leaves).length,
      let item := (edgeCandidatesWithSide work.leaves)[index.val]'index.isLt
      index.val = selection.before.length ∧
      item.2 = (⟨selection.selected.candidate.first, selection.selected.candidate.last,
        selection.selected.candidate.pair⟩ : EdgeCandidate work.leaves) ∧
      ∃ side : IndexedSide work.leaves,
        side.val.source = selection.selected.candidate.pair.left.faceIndex ∧
        side.val.first = item.1 ∧
        sourceCoordinates work.leaves side.val =
          (selection.selected.candidate.last, selection.selected.candidate.first) ∧
        StrictEdgeCrossing first last (sourceCoordinates work.leaves side.val).1
          (sourceCoordinates work.leaves side.val).2 ∧
        ((∃ original : Fin 3, side ∈ retained.boundarySides original) ∨
          (∃ seamIndex : Fin retained.indexedSeams.1.length,
            let seam := retained.indexedSeams.1[seamIndex.val]'seamIndex.isLt
            side = seam.reverseSide ∨ side = seam.forwardSide) ∨
          ∃ loopIndex : Fin retained.indexedSeams.2.length,
            side = (retained.indexedSeams.2[loopIndex.val]'loopIndex.isLt).side) :=
  retained.selected_tracked_cover selection

/-- The selected actual cyclic side has a seam slot or a certified absence. -/
example {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    {first last : Canonical}
    (selection : RecoverySelection (recoveryCandidates work.leaves first last)) :
    ∃ side : IndexedSide work.leaves,
      side.val.source = selection.selected.candidate.pair.left.faceIndex ∧
      sourceCoordinates work.leaves side.val =
        (selection.selected.candidate.last, selection.selected.candidate.first) ∧
      ((∃ index : Fin retained.indexedSeams.1.length,
        let seam := retained.indexedSeams.1[index.val]'index.isLt
        side = seam.reverseSide ∨ side = seam.forwardSide) ∨
      ∀ index : Fin retained.indexedSeams.1.length,
        let seam := retained.indexedSeams.1[index.val]'index.isLt
        side ≠ seam.reverseSide ∧ side ≠ seam.forwardSide) := by
  obtain ⟨_, _, _, side, source, _, coordinates, _, outcome⟩ :=
    retained.selected_tracked_seam_or_absent selection
  exact ⟨side, source, coordinates, outcome⟩

/-- The two-cut endpoint example has an original collapsed loop. -/
private def endpointWork :=
  LineSequence.build [(⟨1, -1⟩, ⟨1, 3⟩), (⟨-1, 1⟩, ⟨3, 1⟩)]
    [⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩]

/-- The actual endpoint loop is distinct from both slots of every retained seam. -/
example : ∃ index : Fin endpointWork.originalIncidenceWork.indexedSeams.2.length,
    let retained := endpointWork.originalIncidenceWork
    let loop := retained.indexedSeams.2[index.val]'index.isLt
    loop.side.val.source.val = 4 ∧ loop.side.val.first.val = 0 ∧
    ∀ seam ∈ retained.indexedSeams.1, ∀ reverse : Bool, loop.side ≠ seam.side reverse := by
  obtain ⟨index, source, slot, _, _⟩ := LineSequence.endpointCut_indexedLoopObstruction
  exact ⟨index, source, slot, (endpointWork.originalIncidenceWork.indexedLoop_classification index).2⟩

/-- Compare a selected candidate with a retained seam without assuming equality. -/
example {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    {first last : Canonical}
    (selection : RecoverySelection (recoveryCandidates work.leaves first last))
    (index : Fin retained.indexedSeams.1.length) :
    Decidable ((retained.indexedSeams.1[index.val]'index.isLt).candidate =
      (⟨selection.selected.candidate.first, selection.selected.candidate.last,
        selection.selected.candidate.pair⟩ : EdgeCandidate work.leaves)) :=
  EdgeCandidate.eqDecision _ _

/-- Read the finite equality decision for a pair of original edge candidates. -/
private def edgeEqual {faces : List CoordinateTriangle} (left right : EdgeCandidate faces) : Bool :=
  match EdgeCandidate.eqDecision left right with
  | .isTrue _ => true
  | .isFalse _ => false

/-- Compare the first two candidates of the original collapsed-face traversal. -/
private def collapsedEquality : Option (Bool × Bool) :=
  match edgeCandidatesWithSide collapsedWork.leaves with
  | (_, first) :: (_, second) :: _ => some (edgeEqual first first, edgeEqual first second)
  | _ => none

/-- info: some (true, false) -/
#guard_msgs in
#eval collapsedEquality

/-- Search the actual retained seam bank for the selected candidate. -/
example {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    {first last : Canonical}
    (selection : RecoverySelection (recoveryCandidates work.leaves first last)) :
    let candidate : EdgeCandidate work.leaves :=
      ⟨selection.selected.candidate.first, selection.selected.candidate.last, selection.selected.candidate.pair⟩
    {index : Fin retained.indexedSeams.1.length //
      (retained.indexedSeams.1[index.val]'index.isLt).candidate = candidate} ⊕
    {_unit : Unit // ∀ index : Fin retained.indexedSeams.1.length,
      (retained.indexedSeams.1[index.val]'index.isLt).candidate ≠ candidate} :=
  retained.selectedSeamPairSearch selection

/-- Read the exact seam search result of the original endpoint-cut recovery. -/
private def endpointSelectionSearch : Option (Option Nat) :=
  match selectRecovery (recoveryCandidates endpointWork.leaves ⟨0, 1⟩ ⟨1, 0⟩) with
  | .exhausted .. => none
  | .found selection =>
    match endpointWork.originalIncidenceWork.selectedSeamPairSearch selection with
    | .inl result => some (some result.val.val)
    | .inr _ => some none

/-- info: some (some 1) -/
#guard_msgs in
#eval endpointSelectionSearch

/-- A cut with a degenerate parent can generate coordinate-matched edge pairs. -/
private def degenerateWork :=
  LineSequence.build [(⟨1, -1⟩, ⟨1, 1⟩)] [⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩⟩]

/-- Inspect the original seam-bank result for its second candidate occurrence. -/
private def degenerateSecondSearch : Option (Option Nat) :=
  match edgeCandidatesWithSide degenerateWork.leaves with
  | _ :: (_, candidate) :: _ =>
    match findSeamCandidate candidate degenerateWork.originalIncidenceWork.indexedSeams.1 with
    | .inl result => some (some result.val.val)
    | .inr _ => some none
  | _ => none

/-- The second candidate's finite seam search returns the certified absence branch. -/
example : degenerateSecondSearch = some none := by decide +kernel

/-- The first original candidate in the fixed degenerate recovery bank. -/
private def degenerateFirst : RecoveryCandidate degenerateWork.leaves ⟨1 / 2, -1⟩ ⟨1 / 2, 1⟩ :=
  (recoveryCandidates degenerateWork.leaves ⟨1 / 2, -1⟩ ⟨1 / 2, 1⟩)[0]'(by decide +kernel)

/-- The second original candidate in the fixed degenerate recovery bank. -/
private def degenerateSecond : RecoveryCandidate degenerateWork.leaves ⟨1 / 2, -1⟩ ⟨1 / 2, 1⟩ :=
  (recoveryCandidates degenerateWork.leaves ⟨1 / 2, -1⟩ ⟨1 / 2, 1⟩)[1]'(by decide +kernel)

/-- Read the complete readiness decision for one original candidate. -/
private def candidateReadyFlag {faces : List CoordinateTriangle} {first last : Canonical}
    (candidate : RecoveryCandidate faces first last) : Bool :=
  match candidate.attempt.complete.readyDecision with
  | .isTrue _ => true
  | .isFalse _ => false

/-- A positive readiness flag retains the original complete readiness proof. -/
private theorem candidateReadyFlag_sound {faces : List CoordinateTriangle} {first last : Canonical}
    (candidate : RecoveryCandidate faces first last) (flag : candidateReadyFlag candidate = true) :
    candidate.attempt.complete.Ready := by
  unfold candidateReadyFlag at flag
  cases decision : candidate.attempt.complete.readyDecision with
  | isTrue ready => exact ready
  | isFalse rejected =>
    rw [decision] at flag
    cases flag

/-- Read whether a candidate search exhausted an original seam bank. -/
private def candidateAbsentFlag {faces : List CoordinateTriangle} (candidate : EdgeCandidate faces)
    (seams : List (IndexedSeamPair faces)) : Bool :=
  match findSeamCandidate candidate seams with
  | .inl _ => false
  | .inr _ => true

/-- A positive absence flag retains the search's proof for every seam position. -/
private theorem candidateAbsentFlag_sound {faces : List CoordinateTriangle} (candidate : EdgeCandidate faces)
    (seams : List (IndexedSeamPair faces)) (flag : candidateAbsentFlag candidate seams = true) :
    ∀ index : Fin seams.length, (seams[index.val]'index.isLt).candidate ≠ candidate := by
  unfold candidateAbsentFlag at flag
  cases decision : findSeamCandidate candidate seams with
  | inl found =>
    rw [decision] at flag
    cases flag
  | inr absent => exact absent.property

/-- Kernel-check the actual finite readiness and absence branch decisions. -/
private theorem degenerateSecondFlags :
    candidateReadyFlag degenerateSecond = true ∧
    candidateAbsentFlag ⟨degenerateSecond.first, degenerateSecond.last, degenerateSecond.pair⟩
      degenerateWork.originalIncidenceWork.indexedSeams.1 = true := by
  constructor <;> decide +kernel

/-- Positive branch readings provide readiness and exact seam absence. -/
example {faces : List CoordinateTriangle} {first last : Canonical}
    (candidate : RecoveryCandidate faces first last) (seams : List (IndexedSeamPair faces))
    (ready : candidateReadyFlag candidate = true)
    (absent : candidateAbsentFlag ⟨candidate.first, candidate.last, candidate.pair⟩ seams = true) :
    candidate.attempt.complete.Ready ∧
      ∀ index : Fin seams.length, (seams[index.val]'index.isLt).candidate ≠
        (⟨candidate.first, candidate.last, candidate.pair⟩ : EdgeCandidate faces) :=
  ⟨candidateReadyFlag_sound candidate ready, candidateAbsentFlag_sound _ seams absent⟩

/-- The fixed second candidate's checked readiness and seam-absence flags. -/
example : candidateReadyFlag degenerateSecond = true ∧
    candidateAbsentFlag ⟨degenerateSecond.first, degenerateSecond.last, degenerateSecond.pair⟩
      degenerateWork.originalIncidenceWork.indexedSeams.1 = true :=
  degenerateSecondFlags

/-- The actual selected slot admits an exact seam match or an indexed obstruction. -/
example {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    {first last : Canonical}
    (selection : RecoverySelection (recoveryCandidates work.leaves first last)) :
    ∃ index : Fin (edgeCandidatesWithSide work.leaves).length,
      let item := (edgeCandidatesWithSide work.leaves)[index.val]'index.isLt
      index.val = selection.before.length ∧
      item.2 = (⟨selection.selected.candidate.first, selection.selected.candidate.last,
        selection.selected.candidate.pair⟩ : EdgeCandidate work.leaves) ∧
      ∃ side : IndexedSide work.leaves,
        side.val.source = selection.selected.candidate.pair.left.faceIndex ∧
        side.val.first = item.1 ∧
        sourceCoordinates work.leaves side.val =
          (selection.selected.candidate.last, selection.selected.candidate.first) ∧
        StrictEdgeCrossing first last (sourceCoordinates work.leaves side.val).1
          (sourceCoordinates work.leaves side.val).2 ∧
        ((∃ seamIndex : Fin retained.indexedSeams.1.length,
          let seam := retained.indexedSeams.1[seamIndex.val]'seamIndex.isLt
          seam.candidate = item.2 ∧ (side = seam.reverseSide ∨ side = seam.forwardSide)) ∨
        ∀ seamIndex : Fin retained.indexedSeams.1.length,
          let seam := retained.indexedSeams.1[seamIndex.val]'seamIndex.isLt
          ¬ (seam.candidate = item.2 ∧ (side = seam.reverseSide ∨ side = seam.forwardSide))) :=
  retained.selected_tracked_pair_or_obstruction selection

/-- The ready second degenerate candidate obstructs an exact pair match at every slot. -/
example (side : IndexedSide degenerateWork.leaves) :
    ∀ index : Fin degenerateWork.originalIncidenceWork.indexedSeams.1.length,
      let seam := degenerateWork.originalIncidenceWork.indexedSeams.1[index.val]'index.isLt
      ¬ (seam.candidate = ⟨degenerateSecond.first, degenerateSecond.last, degenerateSecond.pair⟩ ∧
        (side = seam.reverseSide ∨ side = seam.forwardSide)) := by
  intro index
  dsimp only
  intro matched
  exact candidateAbsentFlag_sound _ _ degenerateSecondFlags.2 index matched.1

/-- Projecting a tracked run preserves the complete original selection result. -/
example {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    (first last : Canonical) :
    (retained.selectRecoveryTracked first last).1 = selectRecovery (recoveryCandidates work.leaves first last) :=
  retained.selectRecoveryTracked_result first last

/-- The executable selected side preserves its face, cyclic slot and strict crossing. -/
example {faces : List CoordinateTriangle} {first last : Canonical}
    (selection : RecoverySelection (recoveryCandidates faces first last)) :
    let item := (edgeCandidatesWithSide faces)[selection.trackedIndex.val]'selection.trackedIndex.isLt
    selection.trackedSide.val.source = selection.selected.candidate.pair.left.faceIndex ∧
    selection.trackedSide.val.first = item.1 ∧
    sourceCoordinates faces selection.trackedSide.val =
      (selection.selected.candidate.last, selection.selected.candidate.first) ∧
    StrictEdgeCrossing first last (sourceCoordinates faces selection.trackedSide.val).1
      (sourceCoordinates faces selection.trackedSide.val).2 :=
  selection.trackedSide_spec

/-- Read a tracked search's attempted prefix and matching seam index. -/
private def trackedReadback {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    (first last : Canonical) : Option (Nat × Option Nat) :=
  match retained.selectRecoveryTracked first last with
  | ⟨.found selection, .inl seam⟩ => some (selection.before.length, some seam.val.val)
  | ⟨.found selection, .inr _⟩ => some (selection.before.length, none)
  | ⟨.exhausted .., _⟩ => none

/-- The endpoint-cut search selects its first attempt and its original seam at index one. -/
example : trackedReadback endpointWork.originalIncidenceWork ⟨0, 1⟩ ⟨1, 0⟩ =
    some (0, some 1) := by decide +kernel

/-- The degenerate example preserves the exhausted outcome for a disjoint target. -/
example : trackedReadback degenerateWork.originalIncidenceWork ⟨3 / 2, -1⟩ ⟨3 / 2, 1⟩ = none := by
  decide +kernel

/-- The first candidate is ready before the second candidate is inspected. -/
private theorem degenerateFirstReady : degenerateFirst.attempt.complete.Ready := by
  have accepted : candidateReadyFlag degenerateFirst = true := by decide +kernel
  revert accepted
  generalize degenerateFirst = candidate
  exact candidateReadyFlag_sound candidate

/-- The first original attempt retains its checked readiness witness. -/
example : degenerateFirst.attempt.complete.Ready := by
  with_reducible exact degenerateFirstReady

/-- Read the selected original attempt's position, retaining exhaustion distinctly. -/
private def degenerateSelectionPosition : Option Nat :=
  match selectRecovery (recoveryCandidates degenerateWork.leaves ⟨1 / 2, -1⟩ ⟨1 / 2, 1⟩) with
  | .found selection => some selection.before.length
  | .exhausted .. => none

/-- The original search selects position zero, before the ready second candidate. -/
example : degenerateSelectionPosition = some 0 := by decide +kernel

/-- The actual tracked first selection matches the retained seam at index one. -/
example : trackedReadback degenerateWork.originalIncidenceWork ⟨1 / 2, -1⟩ ⟨1 / 2, 1⟩ =
    some (0, some 1) := by decide +kernel

end TestPurelib.Geometry.TriangleRecoverySelectedOccurrence
