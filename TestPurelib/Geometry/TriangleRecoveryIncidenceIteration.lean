module

import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.Iteration
meta import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.Iteration
meta import Purelib.Data.Rat.Fraction.Arithmetic
meta import Purelib.Data.Rat.Fraction.Field

/-! An ordinary-import client of the retained first recovery occurrence. -/

namespace TestPurelib.Geometry.TriangleRecoveryIncidenceIteration

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- The original triangle. -/
private def original : CoordinateTriangle := ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩

/-- The actual ordered line-cut construction. -/
private def cuts :=
  LineSequence.build [(⟨1, -1⟩, ⟨1, 3⟩), (⟨-1, 1⟩, ⟨3, 1⟩)] [original]

/-- Its retained refinement. -/
private def previous : Refinement original cuts.leaves := by
  simpa only [List.nil_append, List.append_nil] using cuts.refine [] [] .original

/-- Read a selected step's original seam index and boundary-bank sizes. -/
private def selectionView {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    {first last : Canonical}
    (selection : RecoverySelection (recoveryCandidates work.leaves first last))
    (status : (RecoverySelectionResult.found selection).OccurrenceStatus retained first last) :
    Option (Nat × Nat × Nat × Nat × Nat × Nat) :=
  match status with
  | .inr _ => none
  | .inl found =>
    let bank := retained.flipOccurrenceBank found.val
    some (found.val.val, selection.trackedSide.val.source.val, selection.trackedSide.val.first.val,
      (bank.1 0).length, (bank.1 1).length, (bank.1 2).length)

/-- Observe the actual first step and its original-bank match. -/
private def runView {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    {first last : Canonical} {previous : Refinement triangle work.leaves}
    (run : RecoveryIteration triangle first last work.leaves previous) :
    Nat × Option (Nat × Nat × Nat × Nat × Nat × Nat) :=
  match run with
  | .zero .. => (0, none)
  | .exhausted .. => (1, none)
  | .recovered previous selection oldReady same decision =>
      (2, selectionView retained selection
        ((RecoveryIteration.recovered previous selection oldReady same decision).initialOccurrence retained))
  | .clear previous selection oldReady reject decision next =>
      (3, selectionView retained selection
        ((RecoveryIteration.clear previous selection oldReady reject decision next).initialOccurrence retained))

/-- The first-step view reads the stored selection, with no new recovery search. -/
example {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    {first last : Canonical} {previous : Refinement triangle work.leaves}
    (selection : RecoverySelection (recoveryCandidates work.leaves first last))
    (oldReady : selection.selected.candidate.checked.Ready)
    (same : (selection.selected.candidate.pair.left.opposite = first ∧
        selection.selected.candidate.pair.right.opposite = last) ∨
      (selection.selected.candidate.pair.left.opposite = last ∧
        selection.selected.candidate.pair.right.opposite = first))
    (decision : selection.selected.complete = .recovered oldReady same) :
    (RecoveryIteration.recovered previous selection oldReady same decision).initialOccurrence retained =
      retained.selectedSeamOccurrenceSearch selection :=
  RecoveryIteration.initialOccurrence_recovered retained selection oldReady same decision

/- The matched recovery retains its original seam index and boundary counts. -/
/-- info: (2, some (1, 0, 0, 2, 2, 2)) -/
#guard_msgs in
#eval runView cuts.originalIncidenceWork
  (iterateRecovery original ⟨0, 1⟩ ⟨1, 0⟩ cuts.leaves previous)
/- A collapsed target ends in the zero case, without a selected seam. -/
/-- info: (0, none) -/
#guard_msgs in
#eval runView cuts.originalIncidenceWork
  (iterateRecovery original ⟨0, 0⟩ ⟨0, 0⟩ cuts.leaves previous)

/-- The uncut original triangle has an empty original seam bank. -/
private def uncut := LineSequence.build [] [original]

/-- Its exact retained refinement. -/
private def uncutPrevious : Refinement original uncut.leaves := by
  simpa only [List.nil_append, List.append_nil] using uncut.refine [] [] .original

/- An exhausted search retains its own inconclusive outcome. -/
/-- info: (1, none) -/
#guard_msgs in
#eval runView uncut.originalIncidenceWork
  (iterateRecovery original ⟨-1, 1 / 2⟩ ⟨1 / 2, 1 / 2⟩ uncut.leaves uncutPrevious)

/-- The ordered sequence uses the recovered terminal before the zero target. -/
private def ordered := RecoverySequence.build original
  [(⟨0, 1⟩, ⟨1, 0⟩), (⟨0, 0⟩, ⟨0, 0⟩)] cuts.leaves previous

/-- Inspect the actual selection against its original ordered cyclic seam bank. -/
private def cyclicView {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    {first last : Canonical}
    (selection : RecoverySelection (recoveryCandidates work.leaves first last)) :
    Option (Nat × Bool × Nat × Nat × Nat × Nat × Nat) :=
  let bank := retained.currentBank
  let seams := bank.seams
  match selection.findCurrentSeam seams with
  | .inr _ => none
  | .inl found =>
    let seam := seams[found.val.1.val]'found.val.1.isLt
    let pair := RecoverySelection.SeamMatch.pair selection seam found.val.2 found.property
    let flipped := bank.flip pair
    let seamAttempts := flipped.seamAttempts
    let boundaryAttempts := flipped.boundaryAttempts 0
    some (found.val.1.val, found.val.2, seamAttempts.length,
      (pair.survivingCyclicSeams seamAttempts).length, flipped.bank.seams.length,
      boundaryAttempts.length, (flipped.bank.boundary 0).length)

/-- Inspect a retained run's first selected cyclic seam. -/
private def runCyclicView {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    {first last : Canonical} {previous : Refinement triangle work.leaves}
    (run : RecoveryIteration triangle first last work.leaves previous) :
    Option (Nat × Bool × Nat × Nat × Nat × Nat × Nat) :=
  match run with
  | .zero .. | .exhausted .. => none
  | .recovered _ selection .. | .clear _ selection .. => cyclicView retained selection

/-- info: some (1, true, 4, 3, 4, 2, 2) -/
#guard_msgs in
#eval runCyclicView cuts.originalIncidenceWork
  (iterateRecovery original ⟨0, 1⟩ ⟨1, 0⟩ cuts.leaves previous)

/-- Observe the cached terminal kinds and unvisited target count. -/
private def sequenceView {original : CoordinateTriangle}
    {targets : List (Canonical × Canonical)} {faces : List CoordinateTriangle}
    {previous : Refinement original faces} (sequence : RecoverySequence original targets faces previous) :
    List Nat × Nat :=
  match sequence with
  | .nil _ => ([], 0)
  | .stopped _ terminal _ _ =>
      ([(match terminal with | .zero .. => 0 | .exhausted .. => 1 | .recovered .. => 2)],
        sequence.remaining.length)
  | .cons _ terminal _ _ tail =>
      let later := sequenceView tail
      ((match terminal with | .zero .. => 0 | .exhausted .. => 1 | .recovered .. => 2) :: later.1, later.2)

/-- info: ([2, 0], 1) -/
#guard_msgs in
#eval sequenceView ordered

/-- Read original and current face/slot indices from one traced original side. -/
private def sideIndices {original current : List CoordinateTriangle} (side : OriginalSide original current) :
    Nat × Nat × Nat × Nat :=
  (side.val.1.val.source.val, side.val.1.val.first.val, side.val.2.val.source.val, side.val.2.val.first.val)

/-- Read the retained boundary parents, seam bank and loop parents. -/
private def bankView {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {faces : List CoordinateTriangle} (bank : retained.CurrentBank faces) :
    List (Nat × Nat × Nat × Nat) × Nat × List Nat :=
  ((bank.boundary 0).map sideIndices, bank.seams.length,
    List.ofFn (fun index : Fin retained.indexedSeams.2.length => (bank.loopSides index).length))

/-- Follow the exact run and observe the final indexed bank or a finite obstruction. -/
private def runBankView {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    {first last : Canonical} {previous : Refinement triangle work.leaves}
    (run : RecoveryIteration triangle first last work.leaves previous) :
    Option (List (Nat × Nat × Nat × Nat) × Nat × List Nat) :=
  let bank := retained.currentBank
  let trace := run.bankTrace retained bank
  (RecoveryIteration.BankTrace.terminalBank retained run bank trace).map bankView

/-- Follow the actual ordered sequence and inspect its final bank. -/
private def sequenceBankView {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    {targets : List (Canonical × Canonical)} {previous : Refinement triangle work.leaves}
    (sequence : RecoverySequence triangle targets work.leaves previous) :
    Option (List (Nat × Nat × Nat × Nat) × Nat × List Nat) :=
  let bank := retained.currentBank
  let trace := sequence.bankTrace retained bank
  (RecoverySequence.BankTrace.finalBank retained sequence bank trace).map bankView

/-- info: some ([(0, 1, 0, 0), (1, 2, 1, 2)], 4, [1]) -/
#guard_msgs in
#eval runBankView cuts.originalIncidenceWork
  (iterateRecovery original ⟨0, 1⟩ ⟨1, 0⟩ cuts.leaves previous)
/-- info: some ([(0, 1, 0, 1), (1, 2, 1, 2)], 4, [1]) -/
#guard_msgs in
#eval runBankView cuts.originalIncidenceWork
  (iterateRecovery original ⟨1 / 5, 1 / 4⟩ ⟨4 / 5, 1 / 4⟩ cuts.leaves previous)
/-- info: some ([(0, 1, 0, 1), (1, 2, 1, 2)], 4, [1]) -/
#guard_msgs in
#eval runBankView cuts.originalIncidenceWork
  (iterateRecovery original ⟨0, 0⟩ ⟨0, 0⟩ cuts.leaves previous)
/-- info: some ([(0, 0, 0, 0)], 0, []) -/
#guard_msgs in
#eval runBankView uncut.originalIncidenceWork
  (iterateRecovery original ⟨-1, 1 / 2⟩ ⟨1 / 2, 1 / 2⟩ uncut.leaves uncutPrevious)
/-- info: some ([(0, 1, 0, 0), (1, 2, 1, 2)], 4, [1]) -/
#guard_msgs in
#eval sequenceBankView cuts.originalIncidenceWork ordered

/- This target makes a selected clear flip before its terminal outcome. -/
/-- info: (3, some (0, 0, 2, 2, 2, 2)) -/
#guard_msgs in
#eval runView cuts.originalIncidenceWork
  (iterateRecovery original ⟨1 / 5, 1 / 4⟩ ⟨8 / 5, 1 / 4⟩ cuts.leaves previous)

/-- info: some ([(0, 1, 1, 0), (1, 2, 1, 1)], 4, [1]) -/
#guard_msgs in
#eval runBankView cuts.originalIncidenceWork
  (iterateRecovery original ⟨1 / 5, 1 / 4⟩ ⟨8 / 5, 1 / 4⟩ cuts.leaves previous)

/-- A second actual target is attempted after the retained recovered terminal. -/
private def orderedTwo := RecoverySequence.build original
  [(⟨0, 1⟩, ⟨1, 0⟩), (⟨0, 2⟩, ⟨1, 0⟩), (⟨0, 0⟩, ⟨0, 0⟩)] cuts.leaves previous

/-- info: ([2, 2, 0], 1) -/
#guard_msgs in
#eval sequenceView orderedTwo
/-- info: some ([(0, 1, 0, 0), (1, 2, 1, 2)], 4, [1]) -/
#guard_msgs in
#eval sequenceBankView cuts.originalIncidenceWork orderedTwo

/-- An incomplete supplied seam bank exercises the finite no-match branch. -/
private def emptySeams : cuts.originalIncidenceWork.CurrentBank cuts.leaves :=
  { cuts.originalIncidenceWork.currentBank with seams := [] }

/-- Trace the actual recovered run against the explicitly incomplete bank. -/
private def blockedView : Bool :=
  let run := iterateRecovery original ⟨0, 1⟩ ⟨1, 0⟩ cuts.leaves previous
  let trace := run.bankTrace cuts.originalIncidenceWork emptySeams
  (RecoveryIteration.BankTrace.terminalBank cuts.originalIncidenceWork run emptySeams trace).isNone

/-- info: true -/
#guard_msgs in
#eval blockedView

/-- Read every original seam-side and loop-side parent in its retained order. -/
private def parentView {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {faces : List CoordinateTriangle} (bank : retained.CurrentBank faces) :
    List (List (Nat × Nat × Nat × Nat)) × List (List (Nat × Nat × Nat × Nat)) :=
  (List.ofFn (fun index : Fin retained.indexedSeams.1.length => (bank.pairSides index).map sideIndices),
    List.ofFn (fun index : Fin retained.indexedSeams.2.length => (bank.loopSides index).map sideIndices))

/-- Read the actual two-recovery sequence's original pair and loop parents. -/
private def orderedParents : Option (List (List (Nat × Nat × Nat × Nat)) ×
    List (List (Nat × Nat × Nat × Nat))) :=
  let retained := cuts.originalIncidenceWork
  let bank := retained.currentBank
  let trace := orderedTwo.bankTrace retained bank
  (RecoverySequence.BankTrace.finalBank retained orderedTwo bank trace).map parentView

/-- info: some ([[(0, 2, 2, 2), (1, 1, 1, 1)], [], [], [(2, 0, 2, 0), (4, 2, 4, 2)]], [[(4, 0, 4, 0)]]) -/
#guard_msgs in
#eval orderedParents

/-- Read an original parent kind and its bounded parent index. -/
private def parentTag {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    (parent : retained.SideParent) : Nat × Nat :=
  match parent with
  | .inl index => (0, index.val)
  | .inr (.inl index) => (1, index.val)
  | .inr (.inr index) => (2, index.val)

/-- An ordinary client can read a located boundary occurrence's original parent proof. -/
example {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {faces : List CoordinateTriangle} (bank : retained.CurrentBank faces)
    (entry : bank.OriginalOccurrence) (index : Fin 3) (parent : entry.val.1 = .inl index) :
    entry.val.2.val.1 ∈ retained.boundarySides index := by
  have original := entry.property
  rw [parent] at original
  exact original

/-- An indexed loop parent retains that original loop's exact side. -/
example {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {faces : List CoordinateTriangle} (bank : retained.CurrentBank faces)
    (entry : bank.OriginalOccurrence) (index : Fin retained.indexedSeams.2.length)
    (parent : entry.val.1 = .inr (.inr index)) :
    entry.val.2.val.1 = (retained.indexedSeams.2[index.val]'index.isLt).side := by
  have original := entry.property
  rw [parent] at original
  exact original

/-- An indexed pair parent retains the exact original side, including its orientation. -/
example {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {faces : List CoordinateTriangle} (bank : retained.CurrentBank faces)
    (entry : bank.OriginalOccurrence) (index : Fin retained.indexedSeams.1.length)
    (parent : entry.val.1 = .inr (.inl index)) :
    let pair := retained.indexedSeams.1[index.val]'index.isLt
    entry.val.2.val.1 = pair.reverseSide ∨ entry.val.2.val.1 = pair.forwardSide := by
  have original := entry.property
  rw [parent] at original
  exact original

/-- Read a located selected original occurrence without comparing coordinates. -/
private def originalResultView {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {faces : List CoordinateTriangle} (bank : retained.CurrentBank faces) (side : IndexedSide faces)
    (result : bank.OriginalResult side) : Option (Nat × Nat × Nat × Nat × Nat × Nat × Nat) :=
  match result with
  | .inr _ => none
  | .inl index =>
    let entry := bank.originalOccurrences[index.val.val]'index.val.isLt
    let parent := parentTag entry.val.1
    let positions := sideIndices entry.val.2
    some (index.val.val, parent.1, parent.2, positions.1, positions.2.1, positions.2.2.1, positions.2.2.2)

/-- Read the selected original occurrence from the actual run's stored trace. -/
private def selectedOriginalView {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    {first last : Canonical} {faces : List CoordinateTriangle} {previous : Refinement triangle faces}
    (run : RecoveryIteration triangle first last faces previous) (bank : retained.CurrentBank faces)
    (trace : run.BankTrace retained bank) : Option (Nat × Nat × Nat × Nat × Nat × Nat × Nat) :=
  match run with
  | .zero .. | .exhausted .. => none
  | .recovered previous selection oldReady same decision =>
    originalResultView bank selection.trackedSide
      (RecoveryIteration.BankTrace.selectedOriginal retained
        (.recovered previous selection oldReady same decision) bank trace)
  | .clear previous selection oldReady reject decision next =>
    originalResultView bank selection.trackedSide
      (RecoveryIteration.BankTrace.selectedOriginal retained
        (.clear previous selection oldReady reject decision next) bank trace)

/-- Read selected original occurrences along the exact traced sequence. -/
private def sequenceSelectedViews {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork) :
    {targets : List (Canonical × Canonical)} → {faces : List CoordinateTriangle} →
    {previous : Refinement triangle faces} →
    (sequence : RecoverySequence triangle targets faces previous) →
    (bank : retained.CurrentBank faces) → sequence.BankTrace retained bank →
      List (Option (Nat × Nat × Nat × Nat × Nat × Nat × Nat))
  | _, _, _, .nil _, _, _ => []
  | _, _, _, .stopped run .., bank, trace => [selectedOriginalView retained run bank trace]
  | _, _, _, .cons run _ same _ tail, bank, trace =>
    match trace with
    | ⟨first, ⟨none, _⟩, _⟩ => [selectedOriginalView retained run bank first]
    | ⟨first, ⟨some output, _⟩, later⟩ =>
      selectedOriginalView retained run bank first ::
        sequenceSelectedViews retained tail ((congrArg RecoveryIteration.Terminal.faces same.symm) ▸ output) later

/-- info: [some (8, 1, 1, 0, 0, 0, 0), some (8, 1, 2, 2, 2, 2, 2), none] -/
#guard_msgs in
#eval let retained := cuts.originalIncidenceWork
  let bank := retained.currentBank
  sequenceSelectedViews retained orderedTwo bank (orderedTwo.bankTrace retained bank)

end TestPurelib.Geometry.TriangleRecoveryIncidenceIteration
