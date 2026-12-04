module

import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.BoxSeamMatch
-- Reduce the actual cuts, original bank, selected occurrence and readiness decisions.
import Purelib.Geometry.Triangles.BoxRefinement
import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.Iteration
import Purelib.Geometry.Triangles.BoxRefinement.RecoverySelection.Occurrence
import Purelib.Geometry.Triangles.BoxRefinement.RecoverySelection
import Purelib.Geometry.Triangles.BoxRefinement.ProgressDecision
import Purelib.Geometry.Triangles.BoxRefinement.StrictCrossing
import Purelib.Geometry.Triangles.AffineCut
import Purelib.Geometry.Triangles.Containment.Decision
meta import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.BoxSeamMatch
meta import Purelib.Data.Rat.Fraction.Arithmetic
meta import Purelib.Data.Rat.Fraction.Field

/-! A four-cut counterexample to automatic selected-seam matching. -/

namespace TestPurelib.Geometry.TriangleRecoveryBoxSeamMatch

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- The collinear original triangle, with three distinct vertices. -/
private def triangle : CoordinateTriangle := ⟨⟨-1, 1 / 2⟩, ⟨3, 1 / 2⟩, ⟨1, 1 / 2⟩⟩

/-- The actual four unit-box cuts of the original triangle. -/
private def work := boxLineSequence Box.unit triangle

/-- Exact selected-search and original seam evidence, including indexed face mismatch. -/
private abbrev Witness {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    (work : LineSequence lines [triangle]) (first last : Canonical) (direction : Bool)
    (position skipped trackedFace oppositeFace selectedFace : Nat) :=
  Σ selection : RecoverySelection (recoveryCandidates work.leaves first last),
    {index : Fin work.originalIncidenceWork.currentBank.seams.length //
      let bank := work.originalIncidenceWork.currentBank
      selectRecovery (recoveryCandidates work.leaves first last) = .found selection ∧
      index.val = position ∧ selection.before.length = skipped ∧
      selection.trackedSide.val.source.val = trackedFace ∧
      (if direction then (bank.seams[index.val]'index.isLt).first
        else (bank.seams[index.val]'index.isLt).second).val.source.val = oppositeFace ∧
      selection.selected.candidate.pair.rightFaceIndex.val = selectedFace ∧
      (if direction then (bank.seams[index.val]'index.isLt).second
        else (bank.seams[index.val]'index.isLt).first) = selection.trackedSide ∧
      (if direction then (bank.seams[index.val]'index.isLt).first
        else (bank.seams[index.val]'index.isLt).second).val.source ≠
          selection.selected.candidate.pair.rightFaceIndex ∧
      (∀ i : Fin bank.seams.length, ∀ direction : Bool,
        ¬ selection.SeamMatch (bank.seams[i.val]'i.isLt) direction)}

/-- Search for the exact indexed mismatch while retaining the original no-match proof. -/
private def witnessAttempt {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    (work : LineSequence lines [triangle]) (first last : Canonical) (direction : Bool)
    (position skipped trackedFace oppositeFace selectedFace : Nat) :
    Option (Witness work first last direction position skipped trackedFace oppositeFace selectedFace) :=
  let retained := work.originalIncidenceWork
  match h : selectRecovery (recoveryCandidates work.leaves first last) with
  | .exhausted .. => none
  | .found selection =>
    match selection.findCurrentSeam retained.currentBank.seams with
    | .inl _ => none
    | .inr absent =>
      if bound : position < retained.currentBank.seams.length then
        let index : Fin retained.currentBank.seams.length := ⟨position, bound⟩
        let seam := retained.currentBank.seams[index.val]'index.isLt
        let chosen := if direction then seam.second else seam.first
        let opposite := if direction then seam.first else seam.second
        letI := IndexedSide.eqDecision chosen selection.trackedSide
        if tracked : chosen = selection.trackedSide then
          if different : opposite.val.source ≠ selection.selected.candidate.pair.rightFaceIndex then
            if beforeEq : selection.before.length = skipped then
              if trackedEq : selection.trackedSide.val.source.val = trackedFace then
                if oppositeEq : opposite.val.source.val = oppositeFace then
                  if selectedEq : selection.selected.candidate.pair.rightFaceIndex.val = selectedFace then
                    some ⟨selection, ⟨index, h, rfl, beforeEq, trackedEq, oppositeEq, selectedEq,
                      tracked, different, absent.property⟩⟩
                  else none
                else none
              else none
            else none
          else none
        else none
      else none

/-- The selected unit-box diagonal attempt and its actual original seam. -/
private def sample := witnessAttempt work (Corners.lowerLeft Box.unit)
  (Corners.upperRight Box.unit) true 4 1 0 2 4

/-- The proper box and collapsed parent are checked independently of the search. -/
example : Box.unit.Proper ∧
    Purelib.Geometry.Triangles.AffineCut.level triangle.first triangle.second triangle.third = 0 :=
  ⟨⟨by decide, by decide⟩, by decide +kernel⟩

/-- The finite search really finds the retained mismatch. -/
private theorem witnessFound : sample.isSome = true := by decide +kernel

/-- The original four-cut search has no bank match despite its tracked indexed seam. -/
example : Nonempty (Witness work (Corners.lowerLeft Box.unit) (Corners.upperRight Box.unit) true 4 1 0 2 4) :=
  ⟨sample.get witnessFound⟩

/-- Both orientations reduce matching to the exact opposite-face condition. -/
example {faces : List CoordinateTriangle} {first last : Canonical}
    (selection : RecoverySelection (recoveryCandidates faces first last))
    (seam : CyclicIndexedSeam faces) (direction : Bool)
    (tracked : (if direction then seam.second else seam.first) = selection.trackedSide) :
    selection.SeamMatch seam direction ↔
      (if direction then seam.first else seam.second).val.source =
        selection.selected.candidate.pair.rightFaceIndex :=
  selection.seamMatch_iff_opposite_face seam direction tracked

/-- A positively oriented original triangle with an edge on a box corner. -/
private def positiveTriangle : CoordinateTriangle := ⟨⟨-1, -1⟩, ⟨1, 0⟩, ⟨-1, 1 / 2⟩⟩

/-- Its actual four unit-box side-line cuts. -/
private def positiveWork := boxLineSequence Box.unit positiveTriangle

/-- The actual selected attempt mismatches its original indexed seam partner. -/
private def positiveSample := witnessAttempt positiveWork (Corners.lowerLeft Box.unit)
  (Corners.upperRight Box.unit) true 2 3 1 8 6

/-- The original triangle has strictly positive oriented area. -/
example : 0 < Purelib.Geometry.Triangles.AffineCut.level
    positiveTriangle.first positiveTriangle.second positiveTriangle.third := by
  decide +kernel

/-- The original four-cut mismatch and full failed seam search are kernel checked. -/
private theorem positiveWitnessFound : positiveSample.isSome = true := by decide +kernel

/-- The selected diagonal attempt retains its indexed positive-parent counterexample. -/
example : Nonempty (Witness positiveWork (Corners.lowerLeft Box.unit)
    (Corners.upperRight Box.unit) true 2 3 1 8 6) :=
  ⟨positiveSample.get positiveWitnessFound⟩

/-- Read the original ordered candidates against their own indexed seam occurrences. -/
private def candidateTrace {faces : List CoordinateTriangle} {first last : Canonical}
    (seams : List (IndexedSeamPair faces)) (position : Nat) :
    List (RecoveryCandidate faces first last × (Fin 3 × EdgeCandidate faces)) →
      List (Nat × Nat × Nat × Nat × Bool × Option Nat)
  | [] => []
  | (candidate, item) :: rest =>
    let side := indexedSideAt item.2.pair.left.faceIndex item.1
    let matched := match findSeamOccurrence ⟨candidate.first, candidate.last, candidate.pair⟩ side seams with
      | .inl found => some found.val.val
      | .inr _ => none
    let ready := match candidate.attempt.complete.readyDecision with
      | .isTrue _ => true
      | .isFalse _ => false
    (position, candidate.pair.left.faceIndex.val, candidate.pair.rightFaceIndex.val, item.1.val,
      ready, matched) :: candidateTrace seams (position + 1) rest

/-- info: [(0, 0, 2, 0, false, some 5), (1, 0, 5, 1, false, some 0), (2, 0, 1, 2, false, some 4), (3, 1, 6, 0, true, none),
  (4, 1, 8, 0, true, some 2), (5, 1, 4, 2, false, some 1), (6, 2, 7, 0, false, some 3), (7, 3, 5, 0, false, some 7),
  (8, 3, 4, 2, false, some 6), (9, 6, 8, 0, false, some 9), (10, 6, 8, 1, false, none), (11, 6, 7, 2, false, some 8)] -/
#guard_msgs in
#eval candidateTrace positiveWork.originalIncidenceWork.indexedSeams.1 0
  ((recoveryCandidates positiveWork.leaves (Corners.lowerLeft Box.unit) (Corners.upperRight Box.unit)).zip
    (edgeCandidatesWithSide positiveWork.leaves))

/-- The fifth occurrence of the actual ordered candidate list. -/
private def positiveCandidate : RecoveryCandidate positiveWork.leaves
    (Corners.lowerLeft Box.unit) (Corners.upperRight Box.unit) :=
  (recoveryCandidates positiveWork.leaves (Corners.lowerLeft Box.unit)
    (Corners.upperRight Box.unit))[4]'(by decide +kernel)

/-- The fifth occurrence of the corresponding side-tagged traversal. -/
private def positiveTagged : Fin 3 × EdgeCandidate positiveWork.leaves :=
  (edgeCandidatesWithSide positiveWork.leaves)[4]'(by decide +kernel)

/-- Retain a ready candidate, its exact side tag and the named original seam. -/
private def readySeamAttempt {faces : List CoordinateTriangle} {first last : Canonical}
    (candidate : RecoveryCandidate faces first last) (tagged : Fin 3 × EdgeCandidate faces)
    (seams : List (IndexedSeamPair faces)) (position : Nat) :
    Option {index : Fin seams.length //
      tagged.2 = (⟨candidate.first, candidate.last, candidate.pair⟩ : EdgeCandidate faces) ∧
      candidate.attempt.complete.Ready ∧ index.val = position ∧
      let seam := seams[index.val]'index.isLt
      seam.candidate = tagged.2 ∧
      (indexedSideAt candidate.pair.left.faceIndex tagged.1 = seam.reverseSide ∨
        indexedSideAt candidate.pair.left.faceIndex tagged.1 = seam.forwardSide)} := by
  let edge : EdgeCandidate faces := ⟨candidate.first, candidate.last, candidate.pair⟩
  letI := tagged.2.eqDecision edge
  if same : tagged.2 = edge then
    let attempt := candidate.attempt
    letI := attempt.complete.readyDecision
    if ready : attempt.complete.Ready then
      let side := indexedSideAt candidate.pair.left.faceIndex tagged.1
      match findSeamOccurrence edge side seams with
      | .inl found =>
        if positionEq : found.val.val = position then
          exact some ⟨found.val, same, ready, positionEq, found.property.1.trans same.symm, found.property.2⟩
        else exact none
      | .inr _ => exact none
    else exact none
  else exact none

/-- The named actual candidate retains its own readiness and seam comparison. -/
private def positiveReadySeam :=
  readySeamAttempt positiveCandidate positiveTagged positiveWork.originalIncidenceWork.indexedSeams.1 2

/-- The fifth original candidate is ready and matches original seam two. -/
private theorem positiveReadySeamFound : positiveReadySeam.isSome = true := by decide +kernel

/-- The exact ordered candidate and its tagged original seam are constructively retained. -/
example : Nonempty {index : Fin positiveWork.originalIncidenceWork.indexedSeams.1.length //
    positiveTagged.2 = (⟨positiveCandidate.first, positiveCandidate.last, positiveCandidate.pair⟩ :
      EdgeCandidate positiveWork.leaves) ∧
    positiveCandidate.attempt.complete.Ready ∧ index.val = 2 ∧
    let seam := positiveWork.originalIncidenceWork.indexedSeams.1[index.val]'index.isLt
    seam.candidate = positiveTagged.2 ∧
    (indexedSideAt positiveCandidate.pair.left.faceIndex positiveTagged.1 = seam.reverseSide ∨
      indexedSideAt positiveCandidate.pair.left.faceIndex positiveTagged.1 = seam.forwardSide)} :=
  ⟨positiveReadySeam.get positiveReadySeamFound⟩

/-- A retained ready seam candidate crosses the target of its own checked attempt. -/
private theorem readySeamAttempt_crossing {faces : List CoordinateTriangle} {first last : Canonical}
    (candidate : RecoveryCandidate faces first last) (tagged : Fin 3 × EdgeCandidate faces)
    (seams : List (IndexedSeamPair faces)) (position : Nat)
    (found : (readySeamAttempt candidate tagged seams position).isSome = true) :
    StrictEdgeCrossing first last candidate.first candidate.last :=
  candidate.attempt.complete.strictCrossing ((readySeamAttempt candidate tagged seams position).get found).property.2.1

/-- The later ready candidate strictly crosses the original target diagonal. -/
example : StrictEdgeCrossing (Corners.lowerLeft Box.unit) (Corners.upperRight Box.unit)
    positiveCandidate.first positiveCandidate.last :=
  readySeamAttempt_crossing positiveCandidate positiveTagged positiveWork.originalIncidenceWork.indexedSeams.1 2
    positiveReadySeamFound

end TestPurelib.Geometry.TriangleRecoveryBoxSeamMatch
