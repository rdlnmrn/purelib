module

import Purelib.Geometry.Triangles.BoxRefinement.RecoverySelection
meta import Purelib.Geometry.Triangles.BoxRefinement.RecoverySelection
meta import Purelib.Data.Rat.Fraction.Arithmetic
meta import Purelib.Data.Rat.Fraction.Field
meta import Purelib.Tactic.Ring

/-! Ordinary-import regression for ordered complete recovery selection. -/

namespace TestPurelib.Geometry.TriangleRecoverySelection

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- The selected decision reuses the retained preparation and admits its original flip. -/
example {faces : List CoordinateTriangle} {first last : Canonical}
    {candidates : List (RecoveryCandidate faces first last)}
    (selection : RecoverySelection candidates) {original : CoordinateTriangle}
    (previous : Refinement original faces) :
    Refinement original selection.selected.candidate.pair.flippedFaces :=
  selection.selected.complete.refine selection.ready previous

/-- A pair of faces sharing a diagonal. -/
private def square : List CoordinateTriangle :=
  [⟨⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩, ⟨⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩⟩]

/-- Leaves of a two-cut triangle. -/
private def cut : List CoordinateTriangle :=
  [⟨⟨1 / 2, 0⟩, ⟨0, 1⟩, ⟨0, 1 / 2⟩⟩,
   ⟨⟨0, 0⟩, ⟨1 / 2, 0⟩, ⟨0, 1 / 2⟩⟩,
   ⟨⟨1 / 2, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩⟩]

/-- Inspect the retained complete decision without recomputing it. -/
private def tag {faces : List CoordinateTriangle} {first last : Canonical}
    (attempt : RecoveryAttempt (faces := faces) (first := first) (last := last)) : Nat :=
  match attempt.complete with
  | .initialIncomplete _ => 0
  | .recovered _ _ => 1
  | .crossed _ _ _ => 2
  | .clear _ _ => 3

/-- Read the ordered attempted tags and original suffix length. -/
private def read (faces : List CoordinateTriangle) (first last : Canonical) : List Nat × Option Nat × Nat :=
  match selectRecovery (recoveryCandidates faces first last) with
  | .found selection => (selection.before.map tag, some (tag selection.selected), selection.after.length)
  | .exhausted attempts _ _ => (attempts.map tag, none, 0)

/- Recovered, clear, crossed exhaustion, skipped incomplete then clear, and
repeated face occurrences with three original candidates left in the suffix. -/
/-- info: [([], some 1, 0), ([], some 3, 0), ([2], none, 0), ([0], some 3, 0), ([], some 1, 3)] -/
#guard_msgs in
#eval [read square ⟨0, 0⟩ ⟨1, 1⟩,
  read square ⟨0, 3 / 5⟩ ⟨2 / 5, 1⟩,
  read square ⟨1 / 4, 1 / 4⟩ ⟨3 / 4, 3 / 4⟩,
  read cut ⟨1 / 10, 1 / 8⟩ ⟨2 / 5, 1 / 8⟩,
  read (square ++ square) ⟨0, 0⟩ ⟨1, 1⟩]

/-- A ready entry in the actual two-cut bank forces a found result, even if an earlier entry is selected. -/
example (candidate : RecoveryCandidate cut ⟨1 / 10, 1 / 8⟩ ⟨2 / 5, 1 / 8⟩)
    (member : candidate ∈ recoveryCandidates cut ⟨1 / 10, 1 / 8⟩ ⟨2 / 5, 1 / 8⟩)
    (ready : candidate.attempt.complete.Ready) :
    ∃ selection, selectRecovery (recoveryCandidates cut ⟨1 / 10, 1 / 8⟩ ⟨2 / 5, 1 / 8⟩) =
      .found selection :=
  selectRecovery_found_of_ready candidate member ready

/-- Exhaustion of the actual square bank retains the given original entry's unready attempt. -/
example (attempts : List (RecoveryAttempt (faces := square) (first := ⟨1 / 4, 1 / 4⟩)
      (last := ⟨3 / 4, 3 / 4⟩)))
    (original : attempts.map RecoveryAttempt.candidate =
      recoveryCandidates square ⟨1 / 4, 1 / 4⟩ ⟨3 / 4, 3 / 4⟩)
    (unready : ∀ attempt ∈ attempts, ¬ attempt.complete.Ready)
    (candidate : RecoveryCandidate square ⟨1 / 4, 1 / 4⟩ ⟨3 / 4, 3 / 4⟩)
    (member : candidate ∈ recoveryCandidates square ⟨1 / 4, 1 / 4⟩ ⟨3 / 4, 3 / 4⟩) :
    ∃ attempt ∈ attempts, attempt.candidate = candidate ∧
      attempt = candidate.attempt ∧ ¬ attempt.complete.Ready :=
  RecoverySelectionResult.exhausted_attempt attempts original unready candidate member

/-- The two-cut output used to exercise a retained collapsed occurrence. -/
private def endpointWork :=
  LineSequence.build [(⟨1, -1⟩, ⟨1, 3⟩), (⟨-1, 1⟩, ⟨3, 1⟩)]
    [⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩]

/-- info: 1 -/
#guard_msgs in
#eval strictCrossingCount ⟨1, 1⟩ ⟨1, 1⟩ endpointWork.leaves

/-- A collapsed coordinate crosses itself with strict interior parameters. -/
private theorem point_crossing (vertex : Canonical) : StrictEdgeCrossing vertex vertex vertex vertex := by
  let reading : Purelib.Geometry.Triangles.Crossing.Chain.point vertex =
      Purelib.Geometry.Plane.Point.Affine.affineCombination (1 - (1 / 2))
        (Purelib.Geometry.Triangles.Crossing.Chain.point vertex) (1 / 2)
        (Purelib.Geometry.Triangles.Crossing.Chain.point vertex) := by
    apply Purelib.Geometry.Plane.Point.ext <;>
      dsimp only [Purelib.Geometry.Plane.Point.Affine.affineCombination] <;> ring1
  let value : DiagonalCrossing vertex vertex vertex vertex :=
    ⟨vertex, ⟨1 / 2, by decide, by decide, reading.symm⟩, ⟨1 / 2, by decide, by decide, reading.symm⟩⟩
  refine ⟨value, ?_⟩
  change (0 : Purelib.Data.Rat.Fraction.Rational) < 1 / 2 ∧ (1 / 2 : Purelib.Data.Rat.Fraction.Rational) < 1 ∧
    (0 : Purelib.Data.Rat.Fraction.Rational) < 1 / 2 ∧ (1 / 2 : Purelib.Data.Rat.Fraction.Rational) < 1
  exact ⟨by decide, by decide, by decide, by decide⟩

/-- The retained collapsed loop supplies a nonzero count on its actual coordinate. -/
example : ∃ index : Fin endpointWork.originalIncidenceWork.indexedSeams.2.length,
    let loop := endpointWork.originalIncidenceWork.indexedSeams.2[index.val]'index.isLt
    loop.side.val.source.val = 4 ∧ loop.side.val.first.val = 0 ∧
    strictCrossingCount loop.vertex loop.vertex endpointWork.leaves ≠ 0 := by
  obtain ⟨index, face, side, _, _⟩ := LineSequence.endpointCut_indexedLoopObstruction
  refine ⟨index, face, side, ?_⟩
  intro zero
  let loop := endpointWork.originalIncidenceWork.indexedSeams.2[index.val]'index.isLt
  have clear := (strictCrossingCount_eq_zero_iff loop.vertex loop.vertex endpointWork.leaves).mp zero loop.side
  apply clear
  rw [loop.coordinates]
  exact point_crossing loop.vertex

/-- The same actual loop yields a nonzero count usable by the crossing classification. -/
example (index : Fin endpointWork.originalIncidenceWork.indexedSeams.2.length) :
    let loop := endpointWork.originalIncidenceWork.indexedSeams.2[index.val]'index.isLt
    ∃ nonzero : strictCrossingCount loop.vertex loop.vertex endpointWork.leaves ≠ 0,
      let hit := (strictCrossingSide loop.vertex loop.vertex endpointWork.leaves nonzero).val
      (∃ original : Fin 3, hit ∈ endpointWork.originalIncidenceWork.boundarySides original) ∨
      (∃ i : Fin endpointWork.originalIncidenceWork.indexedSeams.2.length,
        hit = (endpointWork.originalIncidenceWork.indexedSeams.2[i.val]'i.isLt).side) ∨
      ∃ i : Fin endpointWork.originalIncidenceWork.indexedSeams.1.length,
        let seam := endpointWork.originalIncidenceWork.indexedSeams.1[i.val]'i.isLt
        (hit = seam.reverseSide ∨ hit = seam.forwardSide) ∧
        ∃ entry ∈ recoveryCandidates endpointWork.leaves loop.vertex loop.vertex,
          (⟨entry.first, entry.last, entry.pair⟩ : EdgeCandidate endpointWork.leaves) = seam.candidate ∧
          StrictEdgeCrossing loop.vertex loop.vertex entry.first entry.last := by
  let loop := endpointWork.originalIncidenceWork.indexedSeams.2[index.val]'index.isLt
  have nonzero : strictCrossingCount loop.vertex loop.vertex endpointWork.leaves ≠ 0 := by
    intro zero
    have clear := (strictCrossingCount_eq_zero_iff loop.vertex loop.vertex endpointWork.leaves).mp zero loop.side
    apply clear
    rw [loop.coordinates]
    exact point_crossing loop.vertex
  exact ⟨nonzero, endpointWork.originalIncidenceWork.crossing_recovery_cover loop.vertex loop.vertex nonzero⟩

/-- Every actual retained seam pair appears in the ordered bank. -/
example (index : Fin endpointWork.originalIncidenceWork.indexedSeams.1.length) :
    let seam := endpointWork.originalIncidenceWork.indexedSeams.1[index.val]'index.isLt
    seam.candidate ∈ edgeCandidates endpointWork.leaves :=
  (endpointWork.originalIncidenceWork.indexedSeams.1[index.val]'index.isLt).candidate_mem

end TestPurelib.Geometry.TriangleRecoverySelection
