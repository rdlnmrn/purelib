module

public import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.Bank
public import Purelib.Geometry.Triangles.BoxRefinement.RecoverySelection.Occurrence
public import Purelib.Geometry.Triangles.BoxRefinement.RecoverySequence
import Purelib.Data.List.FilterMap
import Purelib.Data.List.Map
-- Follow the exact terminal readback owned by RecoveryIteration in each retained branch.
import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIteration
meta import Purelib.Elab.ConstructiveInjectivity

/-! # Indexed incidence through retained recovery

The trace follows each selection already retained by an iteration, carries its
original indexed parents and current seam bank, and continues through the exact
terminal of an ordered sequence. A finite unmatched seam stops the incidence
trace with its search evidence; it does not change the recovery outcome.
-/

public section

namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- The original-bank comparison appropriate to the first retained iteration step.

A selected step compares both its actual candidate and its tracked cyclic side.
The finite negative case excludes a match in the supplied bank only. A zero or
exhausted step makes no selected-seam claim.
-/
@[expose] def RecoveryIteration.InitialOccurrence
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    {first last : Canonical} {previous : Refinement triangle work.leaves}
    (run : RecoveryIteration triangle first last work.leaves previous) : Type :=
  match run with
  | .zero .. | .exhausted .. => Unit
  | .recovered _ selection .. | .clear _ selection .. =>
      (RecoverySelectionResult.found selection).OccurrenceStatus retained first last

/-- Compare the selected occurrence in the existing iteration, without rerunning recovery. -/
def RecoveryIteration.initialOccurrence
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    {first last : Canonical} {previous : Refinement triangle work.leaves}
    (run : RecoveryIteration triangle first last work.leaves previous) : run.InitialOccurrence retained :=
  match run with
  | .zero .. | .exhausted .. => ()
  | .recovered _ selection .. | .clear _ selection .. => retained.selectedSeamOccurrenceSearch selection

/-- A recovered step compares its own retained selected occurrence. -/
theorem RecoveryIteration.initialOccurrence_recovered
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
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
      retained.selectedSeamOccurrenceSearch selection := (rfl)

/-- The original-bank comparison at the first attempted target of a retained sequence.

The empty sequence has no attempt. Both stopped and continued sequences use the
actual retained run, including a stopped inconclusive run.
-/
@[expose] def RecoverySequence.InitialOccurrence
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    {targets : List (Canonical × Canonical)} {previous : Refinement triangle work.leaves}
    (sequence : RecoverySequence triangle targets work.leaves previous) : Type :=
  match sequence with
  | .nil _ => Unit
  | .stopped run .. | .cons run .. => run.InitialOccurrence retained

/-- Compare the actual first run stored in an ordered recovery sequence. -/
def RecoverySequence.initialOccurrence
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    {targets : List (Canonical × Canonical)} {previous : Refinement triangle work.leaves}
    (sequence : RecoverySequence triangle targets work.leaves previous) : sequence.InitialOccurrence retained :=
  match sequence with
  | .nil _ => ()
  | .stopped run .. | .cons run .. => run.initialOccurrence retained

/-- A continued sequence compares the exact first run it retains. -/
theorem RecoverySequence.initialOccurrence_cons
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    {first last : Canonical} {targets : List (Canonical × Canonical)}
    {previous : Refinement triangle work.leaves}
    (run : RecoveryIteration triangle first last work.leaves previous)
    (terminal : RecoveryIteration.Terminal triangle first last) (same : terminal = run.terminal)
    (recovered : terminal.IsRecovered)
    (tail : RecoverySequence triangle targets terminal.faces terminal.refinement) :
    (RecoverySequence.cons run terminal same recovered tail).initialOccurrence retained =
      run.initialOccurrence retained := (rfl)

/-- An indexed seam with both original cyclic-side certificates retained. -/
abbrev CyclicIndexedSeam (faces : List CoordinateTriangle) :=
  {seam : IndexedSeam faces //
    seam.val.1.last = (crossingChildSource 0 seam.val.1.first).last ∧
    seam.val.2.last = (crossingChildSource 0 seam.val.2.first).last}

/-- The actual first cyclic occurrence of an indexed seam. -/
@[expose] def CyclicIndexedSeam.first {faces : List CoordinateTriangle} (seam : CyclicIndexedSeam faces) :
    IndexedSide faces := ⟨seam.val.val.1, seam.property.1⟩

/-- The actual second cyclic occurrence of an indexed seam. -/
@[expose] def CyclicIndexedSeam.second {faces : List CoordinateTriangle} (seam : CyclicIndexedSeam faces) :
    IndexedSide faces := ⟨seam.val.val.2, seam.property.2⟩

/-- Forget a retained geometric pair only to its same indexed seam and cyclic slots. -/
@[expose] def IndexedSeamPair.cyclicSeam {faces : List CoordinateTriangle} (pair : IndexedSeamPair faces) :
    CyclicIndexedSeam faces := ⟨pair.seam, pair.firstCyclic, pair.secondCyclic⟩

/-- The inserted diagonal as a cyclic indexed seam of the actual flipped faces. -/
@[expose] def IndexedSeamPair.insertedCyclicSeam {faces : List CoordinateTriangle} (pair : IndexedSeamPair faces) :
    CyclicIndexedSeam pair.pair.flippedFaces :=
  ⟨⟨(pair.insertedForward.val, pair.insertedReverse.val), pair.inserted_opposite⟩,
    pair.insertedForward.property, pair.insertedReverse.property⟩

/-- Transport an indexed seam when both of its actual cyclic sides survive a flip. -/
@[expose] def CyclicIndexedSeam.flip {faces : List CoordinateTriangle} (pair : IndexedSeamPair faces)
    (seam : CyclicIndexedSeam faces) (first : pair.SideSurvives seam.first)
    (second : pair.SideSurvives seam.second) : CyclicIndexedSeam pair.pair.flippedFaces := by
  let forward := pair.flipSide seam.first first
  let reverse := pair.flipSide seam.second second
  have opposite : sourceCoordinates pair.pair.flippedFaces reverse.val =
      (sourceCoordinates pair.pair.flippedFaces forward.val).swap :=
    (pair.flipSide_coordinates seam.second second).symm.trans
      (seam.val.property.1.trans (congrArg Prod.swap (pair.flipSide_coordinates seam.first first)))
  have distinct : forward.val ≠ reverse.val := by
    intro same
    have original := pair.flipSide_injective seam.first seam.second first second (Subtype.ext same)
    exact seam.val.property.2 (congrArg Subtype.val original)
  exact ⟨⟨(forward.val, reverse.val), opposite, distinct⟩, forward.property, reverse.property⟩

/-- Attempt to retain both sides of a seam through one actual indexed flip. -/
@[expose] def CyclicIndexedSeam.flipAttempt {faces : List CoordinateTriangle} (pair : IndexedSeamPair faces)
    (seam : CyclicIndexedSeam faces) :
    {result : CyclicIndexedSeam pair.pair.flippedFaces //
      ∃ first : pair.SideSurvives seam.first, ∃ second : pair.SideSurvives seam.second,
        result = seam.flip pair first second} ⊕
    {_unit : Unit // ¬ pair.SideSurvives seam.first ∨ ¬ pair.SideSurvives seam.second} := by
  letI : Decidable (pair.SideSurvives seam.first) := by unfold IndexedSeamPair.SideSurvives; infer_instance
  letI : Decidable (pair.SideSurvives seam.second) := by unfold IndexedSeamPair.SideSurvives; infer_instance
  if first : pair.SideSurvives seam.first then
    if second : pair.SideSurvives seam.second then
      exact .inl ⟨seam.flip pair first second, first, second, rfl⟩
    else exact .inr ⟨(), Or.inr second⟩
  else exact .inr ⟨(), Or.inl first⟩

/-- Whether an oriented current seam supplies the selected pair's exact two slots.

The Boolean selects which retained side is the selected reverse occurrence.
The opposite side must be in the selected later face and have its forward
reading; coordinate equality alone cannot identify either occurrence.
-/
@[expose] def RecoverySelection.SeamMatch {faces : List CoordinateTriangle} {first last : Canonical}
    (selection : RecoverySelection (recoveryCandidates faces first last))
    (seam : CyclicIndexedSeam faces) (second : Bool) : Prop :=
  let reverse := if second then seam.second else seam.first
  let forward := if second then seam.first else seam.second
  reverse = selection.trackedSide ∧
    forward.val.source = selection.selected.candidate.pair.rightFaceIndex ∧
    sourceCoordinates faces forward.val = (selection.selected.candidate.first, selection.selected.candidate.last)

/-- Decide whether a cyclic seam matches the selected recovery occurrence in one orientation. -/
@[expose] def RecoverySelection.seamMatchDecision {faces : List CoordinateTriangle} {first last : Canonical}
    (selection : RecoverySelection (recoveryCandidates faces first last))
    (seam : CyclicIndexedSeam faces) (second : Bool) : Decidable (selection.SeamMatch seam second) := by
  unfold RecoverySelection.SeamMatch
  letI := IndexedSide.eqDecision (if second then seam.second else seam.first) selection.trackedSide
  infer_instance

/-- The bounded selected-seam match or a proof that both orientations are absent. -/
abbrev RecoverySelection.CurrentSeamResult {faces : List CoordinateTriangle} {first last : Canonical}
    (selection : RecoverySelection (recoveryCandidates faces first last))
    (seams : List (CyclicIndexedSeam faces)) :=
  {index : Fin seams.length × Bool // selection.SeamMatch (seams[index.1.val]'index.1.isLt) index.2} ⊕
    {_unit : Unit // ∀ index : Fin seams.length, ∀ second : Bool,
      ¬ selection.SeamMatch (seams[index.val]'index.isLt) second}

/-- Reconstruct the selected geometric pair from the exact two matched seam occurrences.

The resulting pair uses the selection's own ordered `EdgePair`. Its cyclic
slots are the supplied seam's slots in the orientation named by the match.
-/
@[expose] def RecoverySelection.SeamMatch.pair {faces : List CoordinateTriangle} {first last : Canonical}
    (selection : RecoverySelection (recoveryCandidates faces first last))
    (seam : CyclicIndexedSeam faces) (second : Bool) (matched : selection.SeamMatch seam second) :
    IndexedSeamPair faces := by
  have selectedSource := selection.trackedSide_spec.1
  cases second with
  | false =>
    change seam.first = selection.trackedSide ∧
      seam.second.val.source = selection.selected.candidate.pair.rightFaceIndex ∧
      sourceCoordinates faces seam.second.val =
        (selection.selected.candidate.first, selection.selected.candidate.last) at matched
    have left : selection.selected.candidate.pair.left.faceIndex = seam.val.val.1.source :=
      (congrArg (fun side : IndexedSide faces => side.val.source) matched.1).trans selectedSource |>.symm
    exact ⟨⟨(seam.val.val.2, seam.val.val.1),
        (congrArg Prod.swap seam.val.property.1).symm, Ne.symm seam.val.property.2⟩,
      selection.selected.candidate.first, selection.selected.candidate.last,
      selection.selected.candidate.pair, left, matched.2.1.symm, matched.2.2,
      seam.property.2, seam.property.1⟩
  | true =>
    change seam.second = selection.trackedSide ∧
      seam.first.val.source = selection.selected.candidate.pair.rightFaceIndex ∧
      sourceCoordinates faces seam.first.val =
        (selection.selected.candidate.first, selection.selected.candidate.last) at matched
    have left : selection.selected.candidate.pair.left.faceIndex = seam.val.val.2.source :=
      (congrArg (fun side : IndexedSide faces => side.val.source) matched.1).trans selectedSource |>.symm
    exact ⟨seam.val, selection.selected.candidate.first, selection.selected.candidate.last,
      selection.selected.candidate.pair, left, matched.2.1.symm, matched.2.2,
      seam.property.1, seam.property.2⟩

/-- The matched pair flips the exact faces of the selected recovery candidate. -/
theorem RecoverySelection.SeamMatch.pair_flippedFaces {faces : List CoordinateTriangle}
    {first last : Canonical} (selection : RecoverySelection (recoveryCandidates faces first last))
    (seam : CyclicIndexedSeam faces) (second : Bool) (matched : selection.SeamMatch seam second) :
    (RecoverySelection.SeamMatch.pair selection seam second matched).pair.flippedFaces =
      selection.selected.candidate.pair.flippedFaces := by
  cases second <;> rfl

/-- Search an ordered current seam bank for the exact selected occurrence and opposite face.

Failure excludes both orientations at every retained index. It is a finite
obstruction for this selected pair, not evidence that recovery is impossible.
-/
@[expose] def RecoverySelection.findCurrentSeam {faces : List CoordinateTriangle} {first last : Canonical}
    (selection : RecoverySelection (recoveryCandidates faces first last)) :
    (seams : List (CyclicIndexedSeam faces)) → selection.CurrentSeamResult seams
  | [] => .inr ⟨(), by intro index; exact Fin.elim0 index⟩
  | seam :: rest =>
    letI := selection.seamMatchDecision seam false
    letI := selection.seamMatchDecision seam true
    if first : selection.SeamMatch seam false then
      .inl ⟨(⟨0, Nat.zero_lt_succ _⟩, false), first⟩
    else if second : selection.SeamMatch seam true then
      .inl ⟨(⟨0, Nat.zero_lt_succ _⟩, true), second⟩
    else
      match selection.findCurrentSeam rest with
      | .inl ⟨⟨index, direction⟩, found⟩ => .inl ⟨(index.succ, direction), found⟩
      | .inr ⟨_, absent⟩ => .inr ⟨(), by
          intro index direction
          refine Fin.cases ?_ (fun later => ?_) index
          · cases direction with
            | false => exact first
            | true => exact second
          · exact absent later direction⟩

/-- One input seam and the exact result of attempting its transport. -/
abbrev CyclicSeamFlip {faces : List CoordinateTriangle} (pair : IndexedSeamPair faces) :=
  Σ seam : CyclicIndexedSeam faces,
    {result : CyclicIndexedSeam pair.pair.flippedFaces //
      ∃ first : pair.SideSurvives seam.first, ∃ second : pair.SideSurvives seam.second,
        result = seam.flip pair first second} ⊕
    {_unit : Unit // ¬ pair.SideSurvives seam.first ∨ ¬ pair.SideSurvives seam.second}

/-- Attempt every current seam in order, retaining each input and each removal obstruction. -/
@[expose] def IndexedSeamPair.flipCyclicSeams {faces : List CoordinateTriangle} (pair : IndexedSeamPair faces)
    (seams : List (CyclicIndexedSeam faces)) : List (CyclicSeamFlip pair) :=
  seams.map fun seam => ⟨seam, seam.flipAttempt pair⟩

/-- The successful transported seams, preserving the order of the retained attempts. -/
@[expose] def IndexedSeamPair.survivingCyclicSeams {faces : List CoordinateTriangle} (pair : IndexedSeamPair faces)
    (attempts : List (CyclicSeamFlip pair)) : List (CyclicIndexedSeam pair.pair.flippedFaces) :=
  attempts.filterMap fun attempt =>
    match attempt.2 with
    | .inl result => some result.val
    | .inr _ => none

/-- A selected flip's next seam bank, with the inserted diagonal after the surviving inputs. -/
@[expose] def IndexedSeamPair.nextCyclicSeams {faces : List CoordinateTriangle} (pair : IndexedSeamPair faces)
    (attempts : List (CyclicSeamFlip pair)) : List (CyclicIndexedSeam pair.pair.flippedFaces) :=
  pair.survivingCyclicSeams attempts ++ [pair.insertedCyclicSeam]

/-- An original cyclic side and its current occurrence with the same directed reading. -/
abbrev OriginalSide (original current : List CoordinateTriangle) :=
  {sides : IndexedSide original × IndexedSide current //
    sourceCoordinates original sides.1.val = sourceCoordinates current sides.2.val}

/-- Begin tracking the supplied original indexed side itself. -/
@[expose] def IndexedSide.originalSide {faces : List CoordinateTriangle} (side : IndexedSide faces) :
    OriginalSide faces faces := ⟨(side, side), rfl⟩

/-- Attempt to follow the exact current side through a selected flip.

The success keeps the original side and the actual output slot. The obstruction
proves that this current occurrence is removed by the selected flip.
-/
@[expose] def OriginalSide.flipAttempt {original faces : List CoordinateTriangle} (pair : IndexedSeamPair faces)
    (side : OriginalSide original faces) :
    {result : OriginalSide original pair.pair.flippedFaces //
      ∃ survives : pair.SideSurvives side.val.2,
        result.val.1 = side.val.1 ∧ result.val.2 = pair.flipSide side.val.2 survives} ⊕
    {_unit : Unit // ¬ pair.SideSurvives side.val.2} := by
  letI : Decidable (pair.SideSurvives side.val.2) := by unfold IndexedSeamPair.SideSurvives; infer_instance
  if survives : pair.SideSurvives side.val.2 then
    exact .inl ⟨⟨(side.val.1, pair.flipSide side.val.2 survives),
      side.property.trans (pair.flipSide_coordinates side.val.2 survives)⟩, survives, rfl, rfl⟩
  else exact .inr ⟨(), survives⟩

/-- One original side and the retained result of its attempted transport. -/
abbrev OriginalSideFlip {original faces : List CoordinateTriangle} (pair : IndexedSeamPair faces) :=
  Σ side : OriginalSide original faces,
    {result : OriginalSide original pair.pair.flippedFaces //
      ∃ survives : pair.SideSurvives side.val.2,
        result.val.1 = side.val.1 ∧ result.val.2 = pair.flipSide side.val.2 survives} ⊕
    {_unit : Unit // ¬ pair.SideSurvives side.val.2}

/-- Attempt an ordered side bank without dropping removed original occurrences. -/
@[expose] def IndexedSeamPair.flipOriginalSides {original faces : List CoordinateTriangle}
    (pair : IndexedSeamPair faces) (sides : List (OriginalSide original faces)) :
    List (OriginalSideFlip (original := original) pair) :=
  sides.map fun side => ⟨side, side.flipAttempt pair⟩

/-- Collect the survivors in their original bank order. -/
@[expose] def IndexedSeamPair.survivingOriginalSides {original faces : List CoordinateTriangle}
    (pair : IndexedSeamPair faces) (attempts : List (OriginalSideFlip (original := original) pair)) :
    List (OriginalSide original pair.pair.flippedFaces) :=
  attempts.filterMap fun attempt =>
    match attempt.2 with
    | .inl result => some result.val
    | .inr _ => none

/-- Every surviving original side retains a parent property from the input bank. -/
theorem IndexedSeamPair.survivingOriginalSides_property {original faces : List CoordinateTriangle}
    (pair : IndexedSeamPair faces) (sides : List (OriginalSide original faces))
    (property : IndexedSide original → Prop)
    (parents : ∀ side ∈ sides, property side.val.1)
    (side : OriginalSide original pair.pair.flippedFaces)
    (member : side ∈ pair.survivingOriginalSides (pair.flipOriginalSides sides)) :
    property side.val.1 := by
  change side ∈ (sides.map fun side => (⟨side, side.flipAttempt pair⟩ :
    OriginalSideFlip (original := original) pair)).filterMap (fun attempt =>
    match attempt.2 with | .inl result => some result.val | .inr _ => none) at member
  obtain ⟨attempt, attemptMember, output⟩ := Purelib.Data.List.FilterMap.mem_filterMap.mp member
  obtain ⟨input, inputMember, same⟩ := Purelib.Data.List.Map.mem_map.mp attemptMember
  cases same
  cases selected : input.flipAttempt pair with
  | inr absent =>
    rw [selected] at output
    cases output
  | inl result =>
    rw [selected] at output
    have resultEq : result.val = side := Option.some.inj output
    obtain ⟨_, original, _⟩ := result.property
    have originalEq : side.val.1 = input.val.1 := (congrArg (fun value => value.val.1) resultEq).symm.trans original
    rw [originalEq]
    exact parents input inputMember

set_option genInjectivity false in
/-- The current indexed incidence banks of one retained original line construction.

Boundary, seam-side and loop-side entries retain their original parent indices
and original side occurrences. The current seam bank also includes diagonals
inserted by prior flips, in the order in which they were inserted.
-/
structure LineSequence.OriginalIncidenceWork.CurrentBank
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    (faces : List CoordinateTriangle) where
  /-- Surviving original sides for each original boundary side. -/
  boundary : Fin 3 → List (OriginalSide work.leaves faces)
  /-- Surviving original sides for each original indexed seam. -/
  pairSides : Fin retained.indexedSeams.1.length → List (OriginalSide work.leaves faces)
  /-- Surviving original sides for each original indexed loop. -/
  loopSides : Fin retained.indexedSeams.2.length → List (OriginalSide work.leaves faces)
  /-- Current cyclic pairings, including surviving and inserted seams. -/
  seams : List (CyclicIndexedSeam faces)
  /-- Each retained boundary entry belongs to its original indexed boundary. -/
  boundaryParent : ∀ index side, side ∈ boundary index → side.val.1 ∈ retained.boundarySides index
  /-- Each retained pair-side entry is one of that original indexed pair's sides. -/
  pairParent : ∀ index side, side ∈ pairSides index →
    let pair := retained.indexedSeams.1[index.val]'index.isLt
    side.val.1 = pair.reverseSide ∨ side.val.1 = pair.forwardSide
  /-- Each retained loop-side entry is that original indexed loop's side. -/
  loopParent : ∀ index side, side ∈ loopSides index →
    side.val.1 = (retained.indexedSeams.2[index.val]'index.isLt).side

constructive_injectivity LineSequence.OriginalIncidenceWork.CurrentBank

/-- Start the incidence bank at the exact leaves of its retained line construction. -/
@[expose] def LineSequence.OriginalIncidenceWork.currentBank
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork) :
    retained.CurrentBank work.leaves := by
  refine ⟨fun index => (retained.boundarySides index).map IndexedSide.originalSide,
    fun index =>
      let pair := retained.indexedSeams.1[index.val]'index.isLt
      [pair.reverseSide.originalSide, pair.forwardSide.originalSide],
    fun index =>
      let loop := retained.indexedSeams.2[index.val]'index.isLt
      [loop.side.originalSide],
    retained.indexedSeams.1.map IndexedSeamPair.cyclicSeam, ?_, ?_, ?_⟩
  · intro index side member
    obtain ⟨original, originalMember, same⟩ := Purelib.Data.List.Map.mem_map.mp member
    cases same
    exact originalMember
  · intro index side member
    cases member with
    | head => exact Or.inl rfl
    | tail _ member =>
      cases member with
      | head => exact Or.inr rfl
      | tail _ impossible => cases impossible
  · intro index side member
    cases member with
    | head => rfl
    | tail _ impossible => cases impossible

set_option genInjectivity false in
/-- The output bank and ordered attempts cached by one matched flip. -/
structure LineSequence.OriginalIncidenceWork.CurrentBank.FlipData
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {faces : List CoordinateTriangle} (_bank : retained.CurrentBank faces) (pair : IndexedSeamPair faces) where
  /-- The updated incidence bank for the selected flipped faces. -/
  bank : retained.CurrentBank pair.pair.flippedFaces
  /-- The ordered boundary-side flip attempts for each original triangle side. -/
  boundaryAttempts : Fin 3 → List (OriginalSideFlip (original := work.leaves) pair)
  /-- The ordered pair-side flip attempts for each original indexed seam pair. -/
  pairAttempts : Fin retained.indexedSeams.1.length → List (OriginalSideFlip (original := work.leaves) pair)
  /-- The ordered loop-side flip attempts for each original indexed loop. -/
  loopAttempts : Fin retained.indexedSeams.2.length → List (OriginalSideFlip (original := work.leaves) pair)
  /-- The ordered cyclic-seam flip attempts for the current seam bank. -/
  seamAttempts : List (CyclicSeamFlip pair)

/-- Apply one matched flip to every original indexed bank and retain all attempts.

The first field is the current bank for the selected flipped faces. The
remaining fields retain, in original order, every side and seam attempt,
including proofs for removed occurrences; the output consumes those attempts.
-/
@[expose] def LineSequence.OriginalIncidenceWork.CurrentBank.flip
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {faces : List CoordinateTriangle} (bank : retained.CurrentBank faces) (pair : IndexedSeamPair faces) :
    bank.FlipData pair :=
  let boundaryAttempts := fun index : Fin 3 => pair.flipOriginalSides (bank.boundary index)
  let pairAttempts := fun index : Fin retained.indexedSeams.1.length => pair.flipOriginalSides (bank.pairSides index)
  let loopAttempts := fun index : Fin retained.indexedSeams.2.length => pair.flipOriginalSides (bank.loopSides index)
  let seamAttempts := pair.flipCyclicSeams bank.seams
  ⟨⟨fun index => pair.survivingOriginalSides (boundaryAttempts index),
    fun index => pair.survivingOriginalSides (pairAttempts index),
    fun index => pair.survivingOriginalSides (loopAttempts index),
    pair.nextCyclicSeams seamAttempts,
    fun index side member => pair.survivingOriginalSides_property (bank.boundary index)
      (fun original => original ∈ retained.boundarySides index) (bank.boundaryParent index) side member,
    fun index side member => pair.survivingOriginalSides_property (bank.pairSides index)
      (fun original => original = (retained.indexedSeams.1[index.val]'index.isLt).reverseSide ∨
        original = (retained.indexedSeams.1[index.val]'index.isLt).forwardSide)
      (bank.pairParent index) side member,
    fun index side member => pair.survivingOriginalSides_property (bank.loopSides index)
      (fun original => original = (retained.indexedSeams.2[index.val]'index.isLt).side)
      (bank.loopParent index) side member⟩,
    boundaryAttempts, pairAttempts, loopAttempts, seamAttempts⟩

/-- An original boundary, indexed pair, or loop parent. -/
abbrev LineSequence.OriginalIncidenceWork.SideParent
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork) :=
  Fin 3 ⊕ Fin retained.indexedSeams.1.length ⊕ Fin retained.indexedSeams.2.length

/-- A current occurrence together with its certified original parent. -/
abbrev LineSequence.OriginalIncidenceWork.CurrentBank.OriginalOccurrence
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {faces : List CoordinateTriangle} (_bank : retained.CurrentBank faces) :=
  {entry : retained.SideParent × OriginalSide work.leaves faces //
    match entry.1 with
    | .inl index => entry.2.val.1 ∈ retained.boundarySides index
    | .inr (.inl index) =>
      let pair := retained.indexedSeams.1[index.val]'index.isLt
      entry.2.val.1 = pair.reverseSide ∨ entry.2.val.1 = pair.forwardSide
    | .inr (.inr index) => entry.2.val.1 = (retained.indexedSeams.2[index.val]'index.isLt).side}

/-- Flatten the current original-side banks in parent and occurrence order. -/
def LineSequence.OriginalIncidenceWork.CurrentBank.originalOccurrences
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {faces : List CoordinateTriangle} (bank : retained.CurrentBank faces) :
    List bank.OriginalOccurrence :=
  (List.ofFn fun index : Fin 3 => List.ofFn fun position : Fin (bank.boundary index).length =>
    let side := (bank.boundary index)[position.val]'position.isLt
    ⟨((Sum.inl index : retained.SideParent), side),
      bank.boundaryParent index side (List.getElem_mem position.isLt)⟩).flatten ++
  (List.ofFn fun index : Fin retained.indexedSeams.1.length =>
    List.ofFn fun position : Fin (bank.pairSides index).length =>
      let side := (bank.pairSides index)[position.val]'position.isLt
      ⟨((Sum.inr (Sum.inl index) : retained.SideParent), side),
        bank.pairParent index side (List.getElem_mem position.isLt)⟩).flatten ++
  (List.ofFn fun index : Fin retained.indexedSeams.2.length =>
    List.ofFn fun position : Fin (bank.loopSides index).length =>
      let side := (bank.loopSides index)[position.val]'position.isLt
      ⟨((Sum.inr (Sum.inr index) : retained.SideParent), side),
        bank.loopParent index side (List.getElem_mem position.isLt)⟩).flatten

/-- A bounded original occurrence, or proof that the supplied current side has none. -/
abbrev LineSequence.OriginalIncidenceWork.CurrentBank.OriginalResult
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {faces : List CoordinateTriangle} (bank : retained.CurrentBank faces) (side : IndexedSide faces) :=
  {index : Fin bank.originalOccurrences.length //
    (bank.originalOccurrences[index.val]'index.isLt).val.2.val.2 = side} ⊕
  {_unit : Unit // ∀ index : Fin bank.originalOccurrences.length,
    (bank.originalOccurrences[index.val]'index.isLt).val.2.val.2 ≠ side}

private def searchOriginalSide
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {faces : List CoordinateTriangle} (bank : retained.CurrentBank faces)
    (side : IndexedSide faces) : (entries : List bank.OriginalOccurrence) →
    {index : Fin entries.length // (entries[index.val]'index.isLt).val.2.val.2 = side} ⊕
    {_unit : Unit // ∀ index : Fin entries.length, (entries[index.val]'index.isLt).val.2.val.2 ≠ side}
  | [] => .inr ⟨(), by intro index; exact Fin.elim0 index⟩
  | entry :: rest =>
    letI := IndexedSide.eqDecision entry.val.2.val.2 side
    if same : entry.val.2.val.2 = side then
      .inl ⟨⟨0, Nat.zero_lt_succ _⟩, same⟩
    else
      match searchOriginalSide bank side rest with
      | .inl ⟨index, found⟩ => .inl ⟨index.succ, found⟩
      | .inr ⟨_, absent⟩ => .inr ⟨(), by
        intro index
        refine Fin.cases ?_ (fun later => ?_) index
        · exact same
        · exact absent later⟩

/-- Locate the exact current occurrence among the retained original parent banks.

Absence excludes this occurrence from all supplied original banks; it does not
exclude an inserted diagonal or identify a different occurrence by coordinates.
-/
def LineSequence.OriginalIncidenceWork.CurrentBank.findOriginalSide
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {faces : List CoordinateTriangle} (bank : retained.CurrentBank faces) (side : IndexedSide faces) :
    bank.OriginalResult side := searchOriginalSide bank side bank.originalOccurrences

/-- Retained indexed-bank work along an actual recovery iteration.

At each selected step the result keeps both the original-parent search and the
current-seam search. A match retains the cached flip data and a clear step
continues with that data's output bank. An unmatched seam search stops this
incidence trace, without changing the underlying recovery iteration or
asserting that recovery is impossible.
-/
@[expose] def RecoveryIteration.BankTrace
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    {first last : Canonical} : {faces : List CoordinateTriangle} →
    {previous : Refinement triangle faces} →
    (run : RecoveryIteration triangle first last faces previous) → retained.CurrentBank faces → Type
  | _, _, .zero .., _ | _, _, .exhausted .., _ => Unit
  | _, _, .recovered _ selection .., bank =>
    Σ _original : {result : bank.OriginalResult selection.trackedSide //
        result = bank.findOriginalSide selection.trackedSide},
    Σ result : {result : selection.CurrentSeamResult bank.seams //
        result = selection.findCurrentSeam bank.seams},
      match result.val with
      | .inr _ => Unit
      | .inl found =>
        let seam := bank.seams[found.val.1.val]'found.val.1.isLt
        let pair := RecoverySelection.SeamMatch.pair selection seam found.val.2 found.property
        {flipped : bank.FlipData pair // flipped = bank.flip pair}
  | _, _, .clear _ selection _ _ _ next, bank =>
    Σ _original : {result : bank.OriginalResult selection.trackedSide //
        result = bank.findOriginalSide selection.trackedSide},
    Σ result : {result : selection.CurrentSeamResult bank.seams //
        result = selection.findCurrentSeam bank.seams},
      match result.val with
      | .inr _ => Unit
      | .inl found =>
        let seam := bank.seams[found.val.1.val]'found.val.1.isLt
        let pair := RecoverySelection.SeamMatch.pair selection seam found.val.2 found.property
        Σ flipped : {flipped : bank.FlipData pair // flipped = bank.flip pair},
          let same := RecoverySelection.SeamMatch.pair_flippedFaces selection seam found.val.2 found.property
          next.BankTrace retained (same ▸ flipped.val.bank)

/-- Construct the incidence trace from the original run without selecting recovery again. -/
def RecoveryIteration.bankTrace
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    {first last : Canonical} : {faces : List CoordinateTriangle} →
    {previous : Refinement triangle faces} →
    (run : RecoveryIteration triangle first last faces previous) →
      (bank : retained.CurrentBank faces) → run.BankTrace retained bank
  | _, _, .zero .., _ | _, _, .exhausted .., _ => ()
  | _, _, .recovered _ selection .., bank =>
    let original := bank.findOriginalSide selection.trackedSide
    match result : selection.findCurrentSeam bank.seams with
    | .inr absent => ⟨⟨original, rfl⟩, ⟨.inr absent, result.symm⟩, ()⟩
    | .inl found =>
      let seam := bank.seams[found.val.1.val]'found.val.1.isLt
      let pair := RecoverySelection.SeamMatch.pair selection seam found.val.2 found.property
      ⟨⟨original, rfl⟩, ⟨.inl found, result.symm⟩, bank.flip pair, rfl⟩
  | _, _, .clear _ selection _ _ _ next, bank =>
    let original := bank.findOriginalSide selection.trackedSide
    match result : selection.findCurrentSeam bank.seams with
    | .inr absent => ⟨⟨original, rfl⟩, ⟨.inr absent, result.symm⟩, ()⟩
    | .inl found =>
      let seam := bank.seams[found.val.1.val]'found.val.1.isLt
      let pair := RecoverySelection.SeamMatch.pair selection seam found.val.2 found.property
      let flipped := bank.flip pair
      let same := RecoverySelection.SeamMatch.pair_flippedFaces selection seam found.val.2 found.property
      ⟨⟨original, rfl⟩, ⟨.inl found, result.symm⟩, ⟨flipped, rfl⟩,
        next.bankTrace retained (same ▸ flipped.bank)⟩

/-- The selected original-occurrence result appropriate to a retained run's first step. -/
@[expose] def RecoveryIteration.BankTrace.SelectedOriginal
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    {first last : Canonical} {faces : List CoordinateTriangle} {previous : Refinement triangle faces}
    (run : RecoveryIteration triangle first last faces previous) (bank : retained.CurrentBank faces) : Type :=
  match run with
  | .zero .. | .exhausted .. => Unit
  | .recovered _ selection .. | .clear _ selection .. => bank.OriginalResult selection.trackedSide

/-- Read the selected original parent or its finite absence from the retained trace. -/
def RecoveryIteration.BankTrace.selectedOriginal
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    {first last : Canonical} {faces : List CoordinateTriangle} {previous : Refinement triangle faces}
    (run : RecoveryIteration triangle first last faces previous) (bank : retained.CurrentBank faces)
    (trace : run.BankTrace retained bank) :
    RecoveryIteration.BankTrace.SelectedOriginal retained run bank :=
  match run with
  | .zero .. | .exhausted .. => ()
  | .recovered .. | .clear .. => trace.1.val

/-- Read the terminal bank from a complete incidence trace.

The result is absent only when the trace has stopped at a certified unmatched
current seam. The trace itself retains that finite obstruction and all prior
cached flip attempts.
-/
@[expose] def RecoveryIteration.BankTrace.terminalBank
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    {first last : Canonical} : {faces : List CoordinateTriangle} →
    {previous : Refinement triangle faces} →
    (run : RecoveryIteration triangle first last faces previous) →
    (bank : retained.CurrentBank faces) → run.BankTrace retained bank →
      Option (retained.CurrentBank run.terminal.faces)
  | _, _, .zero .., bank, _ | _, _, .exhausted .., bank, _ => some bank
  | _, _, .recovered _ selection .., bank, trace =>
    match trace with
    | ⟨_, ⟨.inr _, _⟩, _⟩ => none
    | ⟨_, ⟨.inl found, _⟩, flipped⟩ =>
      let seam := bank.seams[found.val.1.val]'found.val.1.isLt
      let same := RecoverySelection.SeamMatch.pair_flippedFaces selection seam found.val.2 found.property
      show Option (retained.CurrentBank selection.selected.candidate.pair.flippedFaces) from
        some (same ▸ flipped.val.bank)
  | _, _, .clear _ selection _ _ _ next, bank, trace =>
    match trace with
    | ⟨_, ⟨.inr _, _⟩, _⟩ => none
    | ⟨_, ⟨.inl found, _⟩, flipped, later⟩ =>
      let seam := bank.seams[found.val.1.val]'found.val.1.isLt
      let same := RecoverySelection.SeamMatch.pair_flippedFaces selection seam found.val.2 found.property
      RecoveryIteration.BankTrace.terminalBank retained next (same ▸ flipped.val.bank) later

/-- Indexed-bank traces for the exact runs in an ordered recovery sequence.

Each continued stage consumes its run's terminal bank through the retained
terminal equality. If a finite seam search is unmatched, the trace stops at
that obstruction and does not visit later targets.
-/
@[expose] def RecoverySequence.BankTrace
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork) :
    {targets : List (Canonical × Canonical)} → {faces : List CoordinateTriangle} →
    {previous : Refinement triangle faces} →
    (sequence : RecoverySequence triangle targets faces previous) → retained.CurrentBank faces → Type
  | _, _, _, .nil _, _ => Unit
  | _, _, _, .stopped run .., bank => run.BankTrace retained bank
  | _, _, _, .cons run _ same _ tail, bank =>
    Σ trace : run.BankTrace retained bank,
      Σ result : {result : Option (retained.CurrentBank run.terminal.faces) //
          result = RecoveryIteration.BankTrace.terminalBank retained run bank trace},
      match result.val with
      | none => Unit
      | some output =>
        tail.BankTrace retained ((congrArg RecoveryIteration.Terminal.faces same.symm) ▸ output)

/-- Follow the stored sequence and each stored run, carrying its actual terminal bank. -/
def RecoverySequence.bankTrace
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork) :
    {targets : List (Canonical × Canonical)} → {faces : List CoordinateTriangle} →
    {previous : Refinement triangle faces} →
    (sequence : RecoverySequence triangle targets faces previous) →
      (bank : retained.CurrentBank faces) → sequence.BankTrace retained bank
  | _, _, _, .nil _, _ => ()
  | _, _, _, .stopped run .., bank => run.bankTrace retained bank
  | _, _, _, .cons run _ same _ tail, bank =>
    let trace := run.bankTrace retained bank
    match result : RecoveryIteration.BankTrace.terminalBank retained run bank trace with
    | none => ⟨trace, ⟨none, result.symm⟩, ()⟩
    | some output =>
      ⟨trace, ⟨some output, result.symm⟩,
        tail.bankTrace retained ((congrArg RecoveryIteration.Terminal.faces same.symm) ▸ output)⟩

/-- Read the final bank of a retained sequence when every visited seam was matched.

An absent bank means that the accompanying trace stopped at a finite unmatched
seam search. The sequence's zero and exhausted terminal cases remain intact.
-/
@[expose] def RecoverySequence.BankTrace.finalBank
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork) :
    {targets : List (Canonical × Canonical)} → {faces : List CoordinateTriangle} →
    {previous : Refinement triangle faces} →
    (sequence : RecoverySequence triangle targets faces previous) →
    (bank : retained.CurrentBank faces) → sequence.BankTrace retained bank →
      Option (retained.CurrentBank sequence.faces)
  | _, _, _, .nil _, bank, _ => some bank
  | _, _, _, .stopped run terminal same _, bank, trace =>
    match RecoveryIteration.BankTrace.terminalBank retained run bank trace with
    | none => none
    | some output =>
      show Option (retained.CurrentBank terminal.faces) from
        some ((congrArg RecoveryIteration.Terminal.faces same.symm) ▸ output)
  | _, _, _, .cons _ _ same _ tail, _, trace =>
    match trace with
    | ⟨_, ⟨none, _⟩, _⟩ => none
    | ⟨_, ⟨some output, _⟩, later⟩ =>
      RecoverySequence.BankTrace.finalBank retained tail
        ((congrArg RecoveryIteration.Terminal.faces same.symm) ▸ output) later

end Purelib.Geometry.Triangles.BoxRefinement
