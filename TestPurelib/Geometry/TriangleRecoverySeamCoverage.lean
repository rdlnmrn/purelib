module

import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.SeamCoverage
meta import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.SeamCoverage
meta import Purelib.Data.Rat.Fraction.Arithmetic
meta import Purelib.Data.Rat.Fraction.Field

/-! An ordinary-import client of the original bank after its selected flip. -/

namespace TestPurelib.Geometry.TriangleRecoverySeamCoverage

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- The original triangle. -/
private def original : CoordinateTriangle := ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩

/-- The ordered line-cut construction. -/
private def cuts :=
  LineSequence.build [(⟨1, -1⟩, ⟨1, 3⟩), (⟨-1, 1⟩, ⟨3, 1⟩)] [original]

/-- Its retained refinement. -/
private def previous : Refinement original cuts.leaves := by
  simpa only [List.nil_append, List.append_nil] using cuts.refine [] [] .original

/-- A finite no-match proves a different opposite face for an exact tracked seam side. -/
example {faces : List CoordinateTriangle} {first last : Canonical}
    (selection : RecoverySelection (recoveryCandidates faces first last))
    (seams : List (CyclicIndexedSeam faces))
    (absent : ∀ index : Fin seams.length, ∀ direction : Bool,
      ¬ selection.SeamMatch (seams[index.val]'index.isLt) direction)
    (index : Fin seams.length) (direction : Bool)
    (tracked : (if direction then (seams[index.val]'index.isLt).second
      else (seams[index.val]'index.isLt).first) = selection.trackedSide) :
    (if direction then (seams[index.val]'index.isLt).first
      else (seams[index.val]'index.isLt).second).val.source ≠
        selection.selected.candidate.pair.rightFaceIndex :=
  selection.noMatch_opposite_face seams absent index direction tracked

/-- Read the actual first matching seam and the inserted output slots. -/
private def view {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    {first last : Canonical}
    (selection : RecoverySelection (recoveryCandidates work.leaves first last)) :
    Option (Nat × Bool × Nat × Nat × Nat × Nat × Nat) :=
  let bank := retained.currentBank
  match selection.findCurrentSeam bank.seams with
  | .inr _ => none
  | .inl found =>
    let seam := bank.seams[found.val.1.val]'found.val.1.isLt
    let pair := RecoverySelection.SeamMatch.pair selection seam found.val.2 found.property
    let next := (bank.flip pair).bank
    some (found.val.1.val, found.val.2, pair.insertedForward.val.source.val,
      pair.insertedForward.val.first.val, pair.insertedReverse.val.source.val,
      pair.insertedReverse.val.first.val, next.seams.length)

/-- Read the selection retained by the actual run. -/
private def runView {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    {first last : Canonical} {previous : Refinement triangle work.leaves}
    (run : RecoveryIteration triangle first last work.leaves previous) :
    Option (Nat × Bool × Nat × Nat × Nat × Nat × Nat) :=
  match run with
  | .zero .. | .exhausted .. => none
  | .recovered _ selection .. | .clear _ selection .. => view retained selection

/-- info: some (1, true, 0, 1, 3, 2, 4) -/
#guard_msgs in
#eval runView cuts.originalIncidenceWork
  (iterateRecovery original ⟨0, 1⟩ ⟨1, 0⟩ cuts.leaves previous)

/-- Read both face and slot indices of an indexed seam. -/
private def seamSlots {faces : List CoordinateTriangle} (seam : CyclicIndexedSeam faces) :
    Nat × Nat × Nat × Nat :=
  (seam.first.val.source.val, seam.first.val.first.val,
    seam.second.val.source.val, seam.second.val.first.val)

/-- Read each actual input seam and its successful transported output, if any. -/
private def seamView {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    {first last : Canonical}
    (selection : RecoverySelection (recoveryCandidates work.leaves first last)) :
    Option (List ((Nat × Nat × Nat × Nat) × Option (Nat × Nat × Nat × Nat))) :=
  let bank := retained.currentBank
  match selection.findCurrentSeam bank.seams with
  | .inr _ => none
  | .inl found =>
    let seam := bank.seams[found.val.1.val]'found.val.1.isLt
    let pair := RecoverySelection.SeamMatch.pair selection seam found.val.2 found.property
    let attempts := (bank.flip pair).seamAttempts
    some (attempts.map fun attempt => (seamSlots attempt.1,
      match attempt.2 with | .inl output => some (seamSlots output.val) | .inr _ => none))

/-- Read seam attempts retained by the actual recovery run. -/
private def runSeamView {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    {first last : Canonical} {previous : Refinement triangle work.leaves}
    (run : RecoveryIteration triangle first last work.leaves previous) :
    Option (List ((Nat × Nat × Nat × Nat) × Option (Nat × Nat × Nat × Nat))) :=
  match run with
  | .zero .. | .exhausted .. => none
  | .recovered _ selection .. | .clear _ selection .. => seamView retained selection

/-- info: some
  [((1, 1, 0, 2), some (1, 1, 3, 0)), ((3, 0, 0, 0), none), ((3, 1, 2, 2), some (3, 1, 2, 2)),
    ((4, 2, 2, 0), some (4, 2, 2, 0))] -/
#guard_msgs in
#eval runSeamView cuts.originalIncidenceWork
  (iterateRecovery original ⟨0, 1⟩ ⟨1, 0⟩ cuts.leaves previous)

/-- An ordinary import exposes actual-bank output coverage for every selected output slot. -/
example {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    (pair : IndexedSeamPair work.leaves) (target : IndexedSide pair.pair.flippedFaces) :
    let bank := (retained.currentBank.flip pair).bank
    (∃ parent : Fin 3, ∃ side : IndexedSide work.leaves, ∃ survives : pair.SideSurvives side,
      ∃ entry ∈ bank.boundary parent, entry.val.1 = side ∧ entry.val.2 = target ∧
        pair.flipSide side survives = target) ∨
    (∃ parent : Fin retained.indexedSeams.1.length,
      ∃ side : IndexedSide work.leaves, ∃ survives : pair.SideSurvives side,
      ∃ entry ∈ bank.pairSides parent, entry.val.1 = side ∧ entry.val.2 = target ∧
        pair.flipSide side survives = target) ∨
    (∃ parent : Fin retained.indexedSeams.2.length,
      ∃ side : IndexedSide work.leaves, ∃ survives : pair.SideSurvives side,
      ∃ entry ∈ bank.loopSides parent, entry.val.1 = side ∧ entry.val.2 = target ∧
        pair.flipSide side survives = target) ∨
    target = pair.insertedForward ∨ target = pair.insertedReverse :=
  retained.currentBank_flip_side_cover pair target

/-- The inserted pair remains in the exact stored output seam bank. -/
example {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {faces : List CoordinateTriangle} (bank : retained.CurrentBank faces)
    (pair : IndexedSeamPair faces) : pair.insertedCyclicSeam ∈ (bank.flip pair).bank.seams :=
  bank.flip_inserted_mem pair

/-- A surviving original seam remains in the output of that same stored bank. -/
example {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    (pair : IndexedSeamPair work.leaves) (index : Fin retained.indexedSeams.1.length)
    (first : pair.SideSurvives (retained.indexedSeams.1[index.val]'index.isLt).cyclicSeam.first)
    (second : pair.SideSurvives (retained.indexedSeams.1[index.val]'index.isLt).cyclicSeam.second) :
    (retained.indexedSeams.1[index.val]'index.isLt).cyclicSeam.flip pair first second ∈
      (retained.currentBank.flip pair).bank.seams :=
  retained.currentBank_flip_seam_mem pair index first second

/-- Both seam slots read back to their original flip images. -/
example {faces : List CoordinateTriangle} (pair : IndexedSeamPair faces)
    (seam : CyclicIndexedSeam faces) (first : pair.SideSurvives seam.first)
    (second : pair.SideSurvives seam.second) :
    (seam.flip pair first second).first = pair.flipSide seam.first first ∧
      (seam.flip pair first second).second = pair.flipSide seam.second second :=
  ⟨seam.flip_first pair first second, seam.flip_second pair first second⟩

end TestPurelib.Geometry.TriangleRecoverySeamCoverage
