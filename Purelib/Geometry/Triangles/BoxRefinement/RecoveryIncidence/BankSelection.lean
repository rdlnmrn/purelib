module

public import Purelib.Geometry.Triangles.BoxRefinement.RecoverySelection.Indexed
public import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.Iteration
-- Reduce the original attempt constructor to retain its candidate in refinement.
import Purelib.Geometry.Triangles.BoxRefinement.RecoverySelection

/-! # Ordered recovery selection against a current seam bank

A candidate's original position identifies its cyclic side, even when the
same face pair appears in more than one slot. The scan retains the actual
attempt and the reason for rejecting each visited occurrence.
-/

public section

namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- The candidate at an original traversal position. -/
abbrev recoveryCandidateAt {faces : List CoordinateTriangle} {first last : Canonical}
    (index : Fin (recoveryCandidates faces first last).length) :=
  (recoveryCandidates faces first last)[index.val]'index.isLt

/-- An oriented seam matches the two original candidate occurrences. -/
@[expose] def RecoveryBankMatch {faces : List CoordinateTriangle} {first last : Canonical}
    (index : Fin (recoveryCandidates faces first last).length)
    (seam : CyclicIndexedSeam faces) (second : Bool) : Prop :=
  let reverse := if second then seam.second else seam.first
  let forward := if second then seam.first else seam.second
  reverse = recoveryCandidateSide index ∧
    forward.val.source = (recoveryCandidateAt index).pair.rightFaceIndex ∧
    sourceCoordinates faces forward.val =
      ((recoveryCandidateAt index).first, (recoveryCandidateAt index).last)

/-- Decide whether the indexed candidate matches the seam in the given orientation. -/
@[expose] def recoveryBankMatchDecision {faces : List CoordinateTriangle} {first last : Canonical}
    (index : Fin (recoveryCandidates faces first last).length)
    (seam : CyclicIndexedSeam faces) (second : Bool) : Decidable (RecoveryBankMatch index seam second) := by
  unfold RecoveryBankMatch
  letI := IndexedSide.eqDecision (if second then seam.second else seam.first) (recoveryCandidateSide index)
  infer_instance

/-- A matching bank position or the absence of either orientation at every position. -/
abbrev RecoveryBankSeamResult {faces : List CoordinateTriangle} {first last : Canonical}
    (index : Fin (recoveryCandidates faces first last).length) (seams : List (CyclicIndexedSeam faces)) :=
  {hit : Fin seams.length × Bool // RecoveryBankMatch index (seams[hit.1.val]'hit.1.isLt) hit.2} ⊕
    {_unit : Unit // ∀ i : Fin seams.length, ∀ direction : Bool,
      ¬ RecoveryBankMatch index (seams[i.val]'i.isLt) direction}

/-- Inspect the current bank in order, preserving its exact seam index and orientation. -/
@[expose] def findRecoveryBankSeam {faces : List CoordinateTriangle} {first last : Canonical}
    (index : Fin (recoveryCandidates faces first last).length) :
    (seams : List (CyclicIndexedSeam faces)) → RecoveryBankSeamResult index seams
  | [] => .inr ⟨(), by intro i; exact Fin.elim0 i⟩
  | seam :: rest =>
    letI := recoveryBankMatchDecision index seam false
    letI := recoveryBankMatchDecision index seam true
    if first : RecoveryBankMatch index seam false then
      .inl ⟨(⟨0, Nat.zero_lt_succ _⟩, false), first⟩
    else if second : RecoveryBankMatch index seam true then
      .inl ⟨(⟨0, Nat.zero_lt_succ _⟩, true), second⟩
    else
      match findRecoveryBankSeam index rest with
      | .inl ⟨⟨i, direction⟩, found⟩ => .inl ⟨(i.succ, direction), found⟩
      | .inr ⟨_, absent⟩ => .inr ⟨(), by
          intro i direction
          refine Fin.cases ?_ (fun later => ?_) i
          · cases direction with
            | false => exact first
            | true => exact second
          · exact absent later direction⟩

set_option genInjectivity false in
/-- A visited occurrence and its original cached progress computation. -/
structure RecoveryBankAttempt {faces : List CoordinateTriangle} {first last : Canonical}
    (index : Fin (recoveryCandidates faces first last).length) where
  /-- The retained preparation, check and complete decision. -/
  attempt : RecoveryAttempt (faces := faces) (first := first) (last := last)
  /-- This is the computation on the original indexed occurrence. -/
  original : attempt = (recoveryCandidateAt index).attempt

/-- An unsuccessful visit, retaining readiness or a complete seam mismatch. -/
inductive RecoveryBankRejection {faces : List CoordinateTriangle} {first last : Canonical}
    (seams : List (CyclicIndexedSeam faces))
    (index : Fin (recoveryCandidates faces first last).length) (visit : RecoveryBankAttempt index) where
  /-- The complete decision does not admit a flip. -/
  | unready (reason : ¬ visit.attempt.complete.Ready)
  /-- The attempt is ready but neither orientation of any bank seam matches. -/
  | unmatched (ready : visit.attempt.complete.Ready)
      (absent : ∀ i : Fin seams.length, ∀ direction : Bool,
        ¬ RecoveryBankMatch index (seams[i.val]'i.isLt) direction)

set_option genInjectivity false in
/-- Ordered finite scan, with one retained outcome for every visited position.

The found constructor retains the unvisited suffix through its list index;
exhaustion records only this finite search and implies no geometric impossibility.
-/
inductive RecoveryBankScan {faces : List CoordinateTriangle} {first last : Canonical}
    (seams : List (CyclicIndexedSeam faces)) :
    List (Fin (recoveryCandidates faces first last).length) → Type where
  /-- No positions remain. -/
  | exhausted : RecoveryBankScan seams []
  /-- The first visited position is ready and matches its exact bank seam. -/
  | found {index rest} (visit : RecoveryBankAttempt index) (ready : visit.attempt.complete.Ready)
      (hit : Fin seams.length × Bool)
      (matched : RecoveryBankMatch index (seams[hit.1.val]'hit.1.isLt) hit.2) :
      RecoveryBankScan seams (index :: rest)
  /-- This occurrence was rejected and the scan continued. -/
  | rejected {index rest} (visit : RecoveryBankAttempt index)
      (reason : RecoveryBankRejection seams index visit) (tail : RecoveryBankScan seams rest) :
      RecoveryBankScan seams (index :: rest)

/-- Visit the given original positions in order, without repeating their progress work. -/
@[expose] def scanRecoveryBank {faces : List CoordinateTriangle} {first last : Canonical}
    (seams : List (CyclicIndexedSeam faces)) :
    (indices : List (Fin (recoveryCandidates faces first last).length)) → RecoveryBankScan seams indices
  | [] => .exhausted
  | index :: rest =>
    let visit : RecoveryBankAttempt index := ⟨(recoveryCandidateAt index).attempt, rfl⟩
    letI := visit.attempt.complete.readyDecision
    if ready : visit.attempt.complete.Ready then
      match findRecoveryBankSeam index seams with
      | .inl hit => .found visit ready hit.val hit.property
      | .inr absent => .rejected visit (.unmatched ready absent.property) (scanRecoveryBank seams rest)
    else .rejected visit (.unready ready) (scanRecoveryBank seams rest)

/-- Scan every position of the actual original recovery traversal in occurrence order. -/
@[expose] def selectRecoveryBank {faces : List CoordinateTriangle} (first last : Canonical)
    (seams : List (CyclicIndexedSeam faces)) :
    RecoveryBankScan seams (List.ofFn fun index : Fin (recoveryCandidates faces first last).length => index) :=
  scanRecoveryBank seams _

/-- Construct the indexed flip pair from the matched original slots.

The ordered face pair is the candidate at the supplied occurrence, and the
cyclic slots are the exact bank seam in the chosen orientation.
-/
@[expose] def RecoveryBankMatch.pair {faces : List CoordinateTriangle} {first last : Canonical}
    (index : Fin (recoveryCandidates faces first last).length)
    (seam : CyclicIndexedSeam faces) (second : Bool) (matched : RecoveryBankMatch index seam second) :
    IndexedSeamPair faces := by
  have selectedSource := (recoveryCandidateSide_spec index).1
  cases second with
  | false =>
    change seam.first = recoveryCandidateSide index ∧
      seam.second.val.source = (recoveryCandidateAt index).pair.rightFaceIndex ∧
      sourceCoordinates faces seam.second.val =
        ((recoveryCandidateAt index).first, (recoveryCandidateAt index).last) at matched
    have left : (recoveryCandidateAt index).pair.left.faceIndex = seam.val.val.1.source :=
      (congrArg (fun side : IndexedSide faces => side.val.source) matched.1).trans selectedSource |>.symm
    exact ⟨⟨(seam.val.val.2, seam.val.val.1),
        (congrArg Prod.swap seam.val.property.1).symm, Ne.symm seam.val.property.2⟩,
      (recoveryCandidateAt index).first, (recoveryCandidateAt index).last,
      (recoveryCandidateAt index).pair, left, matched.2.1.symm, matched.2.2,
      seam.property.2, seam.property.1⟩
  | true =>
    change seam.second = recoveryCandidateSide index ∧
      seam.first.val.source = (recoveryCandidateAt index).pair.rightFaceIndex ∧
      sourceCoordinates faces seam.first.val =
        ((recoveryCandidateAt index).first, (recoveryCandidateAt index).last) at matched
    have left : (recoveryCandidateAt index).pair.left.faceIndex = seam.val.val.2.source :=
      (congrArg (fun side : IndexedSide faces => side.val.source) matched.1).trans selectedSource |>.symm
    exact ⟨seam.val, (recoveryCandidateAt index).first, (recoveryCandidateAt index).last,
      (recoveryCandidateAt index).pair, left, matched.2.1.symm, matched.2.2,
      seam.property.1, seam.property.2⟩

/-- The exact matched pair flips the original candidate's faces. -/
theorem RecoveryBankMatch.pair_flippedFaces {faces : List CoordinateTriangle} {first last : Canonical}
    (index : Fin (recoveryCandidates faces first last).length)
    (seam : CyclicIndexedSeam faces) (second : Bool) (matched : RecoveryBankMatch index seam second) :
    (RecoveryBankMatch.pair index seam second matched).pair.flippedFaces =
      (recoveryCandidateAt index).pair.flippedFaces := by
  cases second <;> rfl

/-- Refine using the retained complete decision and the original candidate pair. -/
@[expose] def RecoveryBankAttempt.refine {faces : List CoordinateTriangle} {first last : Canonical}
    {index : Fin (recoveryCandidates faces first last).length} (visit : RecoveryBankAttempt index)
    (ready : visit.attempt.complete.Ready) {original : CoordinateTriangle}
    (previous : Refinement original faces) :
    Refinement original (recoveryCandidateAt index).pair.flippedFaces := by
  cases visit with
  | mk attempt original =>
    cases original
    exact (recoveryCandidateAt index).attempt.complete.refine ready previous

end Purelib.Geometry.Triangles.BoxRefinement
