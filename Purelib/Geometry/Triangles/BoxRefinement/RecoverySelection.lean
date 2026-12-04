module

public import Purelib.Geometry.Triangles.BoxRefinement.ProgressDecision
public import Purelib.Geometry.Triangles.BoxRefinement.RecoveryMeasure
import Purelib.Data.List.Map
-- Read the retained seam side projections to connect them to their coordinate laws.
meta import Purelib.Elab.ConstructiveInjectivity

/-! # Ordered complete recovery selection

Each visited occurrence retains the preparation, check and complete decision
computed for that very candidate. Exhaustion is only a finite search outcome.
-/

public section

namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- The selected crossing side belongs to an original boundary, seam, or loop.

The side is exactly the witness selected from the nonzero count. The bounded
indices name occurrences in the retained banks, including repeated values.
-/
theorem LineSequence.OriginalIncidenceWork.crossing_cover_indexed
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    (first last : Canonical) (nonzero : strictCrossingCount first last work.leaves ≠ 0) :
    let side := (strictCrossingSide first last work.leaves nonzero).val
    (∃ original : Fin 3, side ∈ retained.boundarySides original) ∨
      (∃ index : Fin retained.indexedSeams.1.length,
        let pair := retained.indexedSeams.1[index.val]'index.isLt
        side = pair.reverseSide ∨ side = pair.forwardSide) ∨
      ∃ index : Fin retained.indexedSeams.2.length,
        side = (retained.indexedSeams.2[index.val]'index.isLt).side := by
  let side := (strictCrossingSide first last work.leaves nonzero).val
  cases retained.cover_indexed side with
  | inl boundary => exact Or.inl boundary
  | inr internal =>
    cases internal with
    | inl paired =>
      exact Or.inr (Or.inl paired)
    | inr looped => exact Or.inr (Or.inr looped)

/-- The exact ordered edge pair occurs in the complete candidate traversal. -/
theorem EdgePair.candidate_mem {faces : List CoordinateTriangle} {first last : Canonical}
    (pair : EdgePair first last faces) :
    (⟨first, last, pair⟩ : EdgeCandidate faces) ∈ edgeCandidates faces := by
  cases pair with
  | mk left right =>
    cases left with
    | mk before face after split opposite cycle =>
      cases right with
      | mk beforeR faceR afterR splitR oppositeR cycleR =>
        cases splitR
        have total : faces = before ++ face :: (beforeR ++ faceR :: afterR) := split
        cases total
        obtain ⟨other, member, lb, lf, la, lo, rb, rf, ra, ro⟩ :=
          edgeCandidates_complete before face beforeR faceR afterR first last opposite oppositeR cycle cycleR
        have same : other = ⟨⟨before, face, beforeR ++ faceR :: afterR, split, opposite, cycle⟩,
            ⟨beforeR, faceR, afterR, rfl, oppositeR, cycleR⟩⟩ := by
          cases other with
          | mk left' right' =>
            cases left' with
            | mk before' face' after' split' opposite' cycle' =>
              cases right' with
              | mk beforeR' faceR' afterR' splitR' oppositeR' cycleR' =>
                change before' = before at lb
                change face' = face at lf
                change after' = beforeR ++ faceR :: afterR at la
                change opposite' = opposite at lo
                change beforeR' = beforeR at rb
                change faceR' = faceR at rf
                change afterR' = afterR at ra
                change oppositeR' = oppositeR at ro
                cases lb; cases lf; cases la; cases lo
                cases rb; cases rf; cases ra; cases ro
                rfl
        rw [same] at member
        exact member

/-- An indexed seam's exact stored pair occurs in the ordered candidate bank. -/
theorem IndexedSeamPair.candidate_mem {faces : List CoordinateTriangle} (seam : IndexedSeamPair faces) :
    seam.candidate ∈ edgeCandidates faces :=
  seam.pair.candidate_mem

/-- A crossing seam side gives the exact stored pair in the recovery bank.

The supplied side is one of the two indexed occurrences carried by the seam.
Reversal transfers its crossing when it is the earlier, reverse occurrence.
-/
theorem IndexedSeamPair.crossing_recoveryCandidate {faces : List CoordinateTriangle}
    (seam : IndexedSeamPair faces) (side : IndexedSide faces) (first last : Canonical)
    (crossing : StrictEdgeCrossing first last (sourceCoordinates faces side.val).1
      (sourceCoordinates faces side.val).2)
    (selected : side = seam.reverseSide ∨ side = seam.forwardSide) :
    ∃ entry ∈ recoveryCandidates faces first last,
      (⟨entry.first, entry.last, entry.pair⟩ : EdgeCandidate faces) = seam.candidate ∧
      StrictEdgeCrossing first last entry.first entry.last := by
  have forward : sourceCoordinates faces seam.forwardSide.val = (seam.first, seam.last) := seam.coordinates
  have reverse : sourceCoordinates faces seam.reverseSide.val = (seam.last, seam.first) :=
    seam.seam.property.1.trans (congrArg Prod.swap forward)
  have crossed : StrictEdgeCrossing first last seam.first seam.last := by
    cases selected with
    | inl same =>
      rw [same, reverse] at crossing
      obtain ⟨value, strict⟩ := crossing
      exact ⟨value.reverseSecond, value.reverseSecond_strict strict⟩
    | inr same =>
      rw [same, forward] at crossing
      exact crossing
  obtain ⟨entry, member, same⟩ := recoveryCandidates_contains faces first last seam.candidate
    seam.pair.candidate_mem
  refine ⟨entry, member, same, ?_⟩
  have firstEq : entry.first = seam.first := congrArg EdgeCandidate.first same
  have lastEq : entry.last = seam.last := congrArg EdgeCandidate.last same
  rw [firstEq, lastEq]
  exact crossed

/-- Classify the actual crossing hit and retain a crossing bank entry for a seam.

Boundary and loop branches retain their original indexed occurrences. The seam
branch retains its bank index, both side slots and the exact ordered pair.
-/
theorem LineSequence.OriginalIncidenceWork.crossing_recovery_cover
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    (first last : Canonical) (nonzero : strictCrossingCount first last work.leaves ≠ 0) :
    let side := (strictCrossingSide first last work.leaves nonzero).val
    (∃ original : Fin 3, side ∈ retained.boundarySides original) ∨
    (∃ index : Fin retained.indexedSeams.2.length,
      side = (retained.indexedSeams.2[index.val]'index.isLt).side) ∨
    ∃ index : Fin retained.indexedSeams.1.length,
      let seam := retained.indexedSeams.1[index.val]'index.isLt
      (side = seam.reverseSide ∨ side = seam.forwardSide) ∧
      ∃ entry ∈ recoveryCandidates work.leaves first last,
        (⟨entry.first, entry.last, entry.pair⟩ : EdgeCandidate work.leaves) = seam.candidate ∧
        StrictEdgeCrossing first last entry.first entry.last := by
  let hit := strictCrossingSide first last work.leaves nonzero
  cases retained.crossing_cover_indexed first last nonzero with
  | inl boundary => exact Or.inl boundary
  | inr internal =>
    cases internal with
    | inr looped => exact Or.inr (Or.inl looped)
    | inl paired =>
      obtain ⟨index, selected⟩ := paired
      exact Or.inr (Or.inr ⟨index, selected,
        (retained.indexedSeams.1[index.val]'index.isLt).crossing_recoveryCandidate
          hit.val first last hit.property selected⟩)

set_option genInjectivity false in
/-- One candidate occurrence with its computed progress work and complete decision.

The equalities identify each retained value with the computation on the previous
one, including the original candidate and its cached local-flip check.
-/
structure RecoveryAttempt {faces : List CoordinateTriangle} {first last : Canonical} where
  /-- The original candidate occurrence. -/
  candidate : RecoveryCandidate faces first last
  /-- The retained replacement-intersection preparation. -/
  prepared : candidate.ProgressPreparation
  /-- The preparation was computed from this candidate. -/
  prepared_eq : prepared = candidate.prepareProgress
  /-- The retained progress check on that preparation. -/
  checked : candidate.ProgressCheck prepared
  /-- The check was computed on the retained preparation. -/
  checked_eq : checked = prepared.check
  /-- The complete decision on the retained check. -/
  complete : checked.Complete
  /-- The decision was computed from the retained check. -/
  complete_eq : complete = checked.complete

constructive_injectivity RecoveryAttempt

/-- Compute and retain all progress work for one original occurrence. -/
@[expose] def RecoveryCandidate.attempt {faces : List CoordinateTriangle} {first last : Canonical}
    (candidate : RecoveryCandidate faces first last) :
    RecoveryAttempt (faces := faces) (first := first) (last := last) :=
  let prepared := candidate.prepareProgress
  let checked := prepared.check
  let complete := checked.complete
  ⟨candidate, prepared, rfl, checked, rfl, complete, rfl⟩

set_option genInjectivity false in
/-- The first complete decision admitting a flip, with its actual attempted prefix.

The split is in the original list of occurrences. Every preceding retained
complete decision is unready; the suffix has not been inspected by this search.
-/
structure RecoverySelection {faces : List CoordinateTriangle} {first last : Canonical}
    (candidates : List (RecoveryCandidate faces first last)) where
  /-- The attempted occurrences before the selection. -/
  before : List (RecoveryAttempt (faces := faces) (first := first) (last := last))
  /-- The selected occurrence and its retained computations. -/
  selected : RecoveryAttempt (faces := faces) (first := first) (last := last)
  /-- The original, unvisited suffix. -/
  after : List (RecoveryCandidate faces first last)
  /-- The original list decomposes at the selected occurrence. -/
  split_eq : candidates = before.map RecoveryAttempt.candidate ++ selected.candidate :: after
  /-- Every earlier complete decision was unready. -/
  skipped : ∀ attempt ∈ before, ¬ attempt.complete.Ready
  /-- The selected complete decision is clear or recovered. -/
  ready : selected.complete.Ready

constructive_injectivity RecoverySelection

set_option genInjectivity false in
/-- Search result for a supplied finite ordered candidate bank.

Exhaustion retains every attempted outcome and proves only that none permits a
flip under this decision; it asserts no global obstruction or legal recovery.
-/
inductive RecoverySelectionResult {faces : List CoordinateTriangle} {first last : Canonical}
    (candidates : List (RecoveryCandidate faces first last)) where
  /-- The first ready complete decision. -/
  | found (selection : RecoverySelection candidates)
  /-- All original occurrences were attempted and none was ready. -/
  | exhausted (attempts : List (RecoveryAttempt (faces := faces) (first := first) (last := last)))
      (original : attempts.map RecoveryAttempt.candidate = candidates)
      (unready : ∀ attempt ∈ attempts, ¬ attempt.complete.Ready)

constructive_injectivity RecoverySelectionResult

/-- Inspect candidates in order, continuing past incomplete and crossed decisions. -/
@[expose] def selectRecovery {faces : List CoordinateTriangle} {first last : Canonical} :
    (candidates : List (RecoveryCandidate faces first last)) → RecoverySelectionResult candidates
  | [] => .exhausted [] rfl (by intro attempt member; nomatch member)
  | candidate :: rest =>
    let attempt := candidate.attempt
    letI := attempt.complete.readyDecision
    if ready : attempt.complete.Ready then
      .found ⟨[], attempt, rest, rfl, (by intro other member; nomatch member), ready⟩
    else
      match selectRecovery rest with
      | .found selection =>
        .found ⟨attempt :: selection.before, selection.selected, selection.after,
          congrArg (List.cons candidate) selection.split_eq,
          (by
            intro other member
            cases member with
            | head => exact ready
            | tail _ member => exact selection.skipped other member), selection.ready⟩
      | .exhausted attempts original unready =>
        .exhausted (attempt :: attempts) (congrArg (List.cons candidate) original) (by
          intro other member
          cases member with
          | head => exact ready
          | tail _ member => exact unready other member)

/-- A retained attempt is exactly the computation for its original candidate.

The retained preparation, check and complete decision are identified using the
equalities stored with the attempt, including their dependent indices.
-/
theorem RecoveryAttempt.eq_attempt {faces : List CoordinateTriangle} {first last : Canonical}
    (attempt : RecoveryAttempt (faces := faces) (first := first) (last := last)) :
    attempt = attempt.candidate.attempt := by
  cases attempt with
  | mk candidate prepared prepared_eq checked checked_eq complete complete_eq =>
    cases prepared_eq
    cases checked_eq
    cases complete_eq
    rfl

/-- Exhaustion retains an unready attempt for every occurrence in the original bank.

The witness belongs to the actual attempt list and is the complete computation
for the supplied bank entry.
-/
theorem RecoverySelectionResult.exhausted_attempt {faces : List CoordinateTriangle}
    {first last : Canonical} {candidates : List (RecoveryCandidate faces first last)}
    (attempts : List (RecoveryAttempt (faces := faces) (first := first) (last := last)))
    (original : attempts.map RecoveryAttempt.candidate = candidates)
    (unready : ∀ attempt ∈ attempts, ¬ attempt.complete.Ready)
    (candidate : RecoveryCandidate faces first last) (member : candidate ∈ candidates) :
    ∃ attempt ∈ attempts, attempt.candidate = candidate ∧
      attempt = candidate.attempt ∧ ¬ attempt.complete.Ready := by
  rw [← original] at member
  obtain ⟨attempt, found, same⟩ := Map.mem_map.mp member
  refine ⟨attempt, found, same, ?_, unready attempt found⟩
  rw [← same]
  exact attempt.eq_attempt

/-- A ready original bank entry forces selection of some ready occurrence.

The selected entry may precede the supplied entry; the returned selection
retains its original prefix, skipped attempts and unvisited suffix.
-/
theorem selectRecovery_found_of_ready {faces : List CoordinateTriangle} {first last : Canonical}
    {candidates : List (RecoveryCandidate faces first last)}
    (candidate : RecoveryCandidate faces first last) (member : candidate ∈ candidates)
    (ready : candidate.attempt.complete.Ready) :
    ∃ selection, selectRecovery candidates = .found selection := by
  cases result : selectRecovery candidates with
  | found selection => exact ⟨selection, rfl⟩
  | exhausted attempts original unready =>
    obtain ⟨attempt, _, _, same, notReady⟩ :=
      RecoverySelectionResult.exhausted_attempt attempts original unready candidate member
    cases same
    exact False.elim (notReady ready)

end Purelib.Geometry.Triangles.BoxRefinement
