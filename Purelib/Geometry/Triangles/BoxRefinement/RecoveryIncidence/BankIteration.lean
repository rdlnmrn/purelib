module
public import Purelib.Geometry.Triangles.BoxRefinement.RecoveryDecrease
import Purelib.Geometry.Triangles.BoxRefinement.RecoveryMeasure

public import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.BankSelection
public import Purelib.Geometry.Triangles.BoxRefinement.InteriorDisjoint
import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIteration.InteriorUnique
import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIteration.VertexPreservation
-- Inspect the original complete decision and its readiness in each branch.
import Purelib.Geometry.Triangles.BoxRefinement.ProgressDecision
-- Identify the retained attempt's candidate with its original indexed occurrence.
import Purelib.Geometry.Triangles.BoxRefinement.RecoverySelection

/-! # Bounded recovery against the current seam bank

The scan retains every rejected occurrence. A selected occurrence carries its
original complete decision and the bank flip into the next bounded step.
-/

public section

namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- A scan ended after rejecting all of its visited positions. -/
inductive RecoveryBankScan.Exhausted {faces : List CoordinateTriangle} {first last : Canonical}
    {seams : List (CyclicIndexedSeam faces)} :
    {indices : List (Fin (recoveryCandidates faces first last).length)} →
      RecoveryBankScan seams indices → Prop where
  /-- The empty suffix is exhausted. -/
  | nil : Exhausted .exhausted
  /-- A rejected head precedes an exhausted suffix. -/
  | rejected {index rest} {visit : RecoveryBankAttempt index}
      {reason : RecoveryBankRejection seams index visit} {tail : RecoveryBankScan seams rest}
      (later : Exhausted tail) : Exhausted (.rejected visit reason tail)

/-- The exact selected occurrence inside an ordered scan. -/
inductive RecoveryBankScan.Selected {faces : List CoordinateTriangle} {first last : Canonical}
    {seams : List (CyclicIndexedSeam faces)}
    (index : Fin (recoveryCandidates faces first last).length)
    (visit : RecoveryBankAttempt index) (ready : visit.attempt.complete.Ready)
    (hit : Fin seams.length × Bool)
    (matched : RecoveryBankMatch index (seams[hit.1.val]'hit.1.isLt) hit.2) :
    {indices : List (Fin (recoveryCandidates faces first last).length)} →
      RecoveryBankScan seams indices → Prop where
  /-- The selected occurrence is the head of this suffix. -/
  | here {rest} : Selected index visit ready hit matched (.found (rest := rest) visit ready hit matched)
  /-- The selected occurrence follows this retained rejection. -/
  | rejected {other rest} {prior : RecoveryBankAttempt other}
      {reason : RecoveryBankRejection seams other prior} {tail : RecoveryBankScan seams rest}
      (later : Selected index visit ready hit matched tail) :
      Selected index visit ready hit matched (.rejected prior reason tail)

set_option genInjectivity false in
/-- The selected entry and the proof that it belongs to this exact scan. -/
structure RecoveryBankScan.Selection {faces : List CoordinateTriangle} {first last : Canonical}
    {seams : List (CyclicIndexedSeam faces)}
    {indices : List (Fin (recoveryCandidates faces first last).length)}
    (scan : RecoveryBankScan seams indices) where
  /-- The original traversal position. -/
  index : Fin (recoveryCandidates faces first last).length
  /-- The original retained attempt. -/
  visit : RecoveryBankAttempt index
  /-- Its complete decision is ready. -/
  ready : visit.attempt.complete.Ready
  /-- The exact current seam and orientation. -/
  hit : Fin seams.length × Bool
  /-- That seam matches the original occurrence. -/
  matched : RecoveryBankMatch index (seams[hit.1.val]'hit.1.isLt) hit.2
  /-- The scan selected this very entry. -/
  selected : scan.Selected index visit ready hit matched

/-- A scan's exact selected entry or evidence that the entire scan exhausted. -/
abbrev RecoveryBankScan.Outcome {faces : List CoordinateTriangle} {first last : Canonical}
    {seams : List (CyclicIndexedSeam faces)}
    {indices : List (Fin (recoveryCandidates faces first last).length)}
    (scan : RecoveryBankScan seams indices) := scan.Selection ⊕ PLift scan.Exhausted

/-- Read the selected occurrence from the retained scan without rerunning attempts. -/
@[expose] def RecoveryBankScan.outcome {faces : List CoordinateTriangle} {first last : Canonical}
    {seams : List (CyclicIndexedSeam faces)} :
    {indices : List (Fin (recoveryCandidates faces first last).length)} →
      (scan : RecoveryBankScan seams indices) → scan.Outcome
  | _, .exhausted => .inr ⟨.nil⟩
  | _, .found (index := index) visit ready hit matched =>
      .inl ⟨index, visit, ready, hit, matched, .here⟩
  | _, .rejected _ _ tail =>
    match tail.outcome with
    | .inr done => .inr ⟨.rejected done.down⟩
    | .inl ⟨index, visit, ready, hit, matched, selected⟩ =>
      .inl ⟨index, visit, ready, hit, matched, .rejected selected⟩

/-- The attempt's candidate is the original occurrence selected by the scan. -/
theorem RecoveryBankAttempt.candidate_eq {faces : List CoordinateTriangle} {first last : Canonical}
    {index : Fin (recoveryCandidates faces first last).length} (visit : RecoveryBankAttempt index) :
    visit.attempt.candidate = recoveryCandidateAt index := by
  cases visit with
  | mk attempt original =>
    cases original
    rfl

/-- The actual indexed seam pair selected by this scan. -/
@[expose] def RecoveryBankScan.Selection.pair {faces : List CoordinateTriangle} {first last : Canonical}
    {seams : List (CyclicIndexedSeam faces)}
    {indices : List (Fin (recoveryCandidates faces first last).length)}
    {scan : RecoveryBankScan seams indices} (selection : scan.Selection) : IndexedSeamPair faces :=
  RecoveryBankMatch.pair selection.index (seams[selection.hit.1.val]'selection.hit.1.isLt)
    selection.hit.2 selection.matched

/-- The matched pair flips the faces of the original retained attempt. -/
theorem RecoveryBankScan.Selection.pair_faces {faces : List CoordinateTriangle} {first last : Canonical}
    {seams : List (CyclicIndexedSeam faces)}
    {indices : List (Fin (recoveryCandidates faces first last).length)}
    {scan : RecoveryBankScan seams indices} (selection : scan.Selection) :
    selection.pair.pair.flippedFaces = selection.visit.attempt.candidate.pair.flippedFaces :=
  (RecoveryBankMatch.pair_flippedFaces selection.index _ selection.hit.2 selection.matched).trans
    (congrArg (fun candidate => candidate.pair.flippedFaces) selection.visit.candidate_eq.symm)

/-- Refine the actual previous faces using the selected original attempt. -/
@[expose] def RecoveryBankScan.Selection.refine {faces : List CoordinateTriangle} {first last : Canonical}
    {seams : List (CyclicIndexedSeam faces)}
    {indices : List (Fin (recoveryCandidates faces first last).length)}
    {scan : RecoveryBankScan seams indices} (selection : scan.Selection)
    {original : CoordinateTriangle} (previous : Refinement original faces) :
    Refinement original selection.pair.pair.flippedFaces :=
  (RecoveryBankMatch.pair_flippedFaces selection.index _ selection.hit.2 selection.matched).symm ▸
    selection.visit.refine selection.ready previous

set_option genInjectivity false in
/-- A finite bank-aware recovery trace on its actual refinement and bank.

Each scan is the actual ordered scan. Clear steps retain the original complete
decision, its strict decrease, the exact bank flip and its continuation. A fuel
stop and a fully exhausted scan remain inconclusive outcomes.
-/
inductive RecoveryBankIteration
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    (first last : Canonical) : (fuel : Nat) → (faces : List CoordinateTriangle) →
      Refinement triangle faces → retained.CurrentBank faces → Type where
  /-- The current crossing count is zero. -/
  | zero {fuel faces previous bank} (count : strictCrossingCount first last faces = 0) :
      RecoveryBankIteration retained first last fuel faces previous bank
  /-- No more flips were requested by the finite budget. -/
  | limit {faces previous bank} (nonzero : strictCrossingCount first last faces ≠ 0) :
      RecoveryBankIteration retained first last 0 faces previous bank
  /-- Every original occurrence was rejected by this finite bank scan. -/
  | exhausted {fuel faces previous bank}
      (scan : RecoveryBankScan bank.seams (List.ofFn fun i : Fin (recoveryCandidates faces first last).length => i))
      (actual : scan = selectRecoveryBank first last bank.seams) (done : scan.Exhausted) :
      RecoveryBankIteration retained first last (fuel + 1) faces previous bank
  /-- The selected original attempt recovers the target. -/
  | recovered {fuel faces previous bank}
      (scan : RecoveryBankScan bank.seams (List.ofFn fun i : Fin (recoveryCandidates faces first last).length => i))
      (actual : scan = selectRecoveryBank first last bank.seams) (selection : scan.Selection)
      (oldReady : selection.visit.attempt.candidate.checked.Ready)
      (same : (selection.visit.attempt.candidate.pair.left.opposite = first ∧
          selection.visit.attempt.candidate.pair.right.opposite = last) ∨
        (selection.visit.attempt.candidate.pair.left.opposite = last ∧
          selection.visit.attempt.candidate.pair.right.opposite = first))
      (decision : selection.visit.attempt.complete = .recovered oldReady same)
      (flipped : bank.FlipData selection.pair) (flip_eq : flipped = bank.flip selection.pair) :
      RecoveryBankIteration retained first last (fuel + 1) faces previous bank
  /-- A clear flip continues with its exact resulting refinement and bank. -/
  | clear {fuel faces previous bank}
      (scan : RecoveryBankScan bank.seams (List.ofFn fun i : Fin (recoveryCandidates faces first last).length => i))
      (actual : scan = selectRecoveryBank first last bank.seams) (selection : scan.Selection)
      (oldReady : selection.visit.attempt.candidate.checked.Ready)
      (reject : ∀ crossing : DiagonalCrossing first selection.visit.attempt.candidate.pair.left.opposite
        last selection.visit.attempt.candidate.pair.right.opposite, ¬ crossing.Strict)
      (decision : selection.visit.attempt.complete = .clear oldReady reject)
      (decrease : strictCrossingCount first last selection.pair.pair.flippedFaces <
        strictCrossingCount first last faces)
      (flipped : bank.FlipData selection.pair) (flip_eq : flipped = bank.flip selection.pair)
      (next : RecoveryBankIteration retained first last fuel selection.pair.pair.flippedFaces
        (selection.refine previous) flipped.bank) :
      RecoveryBankIteration retained first last (fuel + 1) faces previous bank

set_option genInjectivity false in
/-- The reason a bank-aware recovery run stopped at its current faces and bank.

Fuel and exhausted scans are inconclusive. Only the recovered constructor
asserts the two directed target occurrences, obtained from the retained flip.
-/
inductive RecoveryBankIteration.Stop
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    (first last : Canonical) (faces : List CoordinateTriangle) (bank : retained.CurrentBank faces) where
  /-- The current crossing count is zero. -/
  | zero (count : strictCrossingCount first last faces = 0)
  /-- The finite flip budget was exhausted while crossings remain. -/
  | limit (nonzero : strictCrossingCount first last faces ≠ 0)
  /-- The actual scan rejected all candidate occurrences. -/
  | exhausted
      (scan : RecoveryBankScan bank.seams (List.ofFn fun i : Fin (recoveryCandidates faces first last).length => i))
      (actual : scan = selectRecoveryBank first last bank.seams) (done : scan.Exhausted)
  /-- Both target orientations occur in the actual flipped faces. -/
  | recovered (forward : (first, last) ∈ faceEdges faces) (reverse : (last, first) ∈ faceEdges faces)

set_option genInjectivity false in
/-- The terminal faces, refinement, bank and stopping reason of a retained run. -/
structure RecoveryBankIteration.Terminal
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    (first last : Canonical) where
  /-- The actual terminal ordered faces. -/
  faces : List CoordinateTriangle
  /-- The refinement at those faces. -/
  refinement : Refinement triangle faces
  /-- The current incidence bank at those faces. -/
  bank : retained.CurrentBank faces
  /-- The retained finite stopping reason. -/
  stop : Stop first last faces bank

/-- Read the exact terminal state of a retained bounded run.

Recovered steps use their selected refinement and retained flip; clear steps
follow their own continuation without rerunning the scan or bank update.
-/
@[expose] def RecoveryBankIteration.terminal
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {first last : Canonical} : {fuel : Nat} → {faces : List CoordinateTriangle} →
    {previous : Refinement triangle faces} → {bank : retained.CurrentBank faces} →
    RecoveryBankIteration retained first last fuel faces previous bank → Terminal retained first last
  | _, _, previous, bank, .zero count => ⟨_, previous, bank, .zero count⟩
  | _, _, previous, bank, .limit nonzero => ⟨_, previous, bank, .limit nonzero⟩
  | _, _, previous, bank, .exhausted scan actual done => ⟨_, previous, bank, .exhausted scan actual done⟩
  | _, _, previous, _, .recovered _ _ selection oldReady same _ flipped _ =>
      let both := RecoveryCandidate.ProgressCheck.recovered_mem oldReady same
      ⟨_, selection.refine previous, flipped.bank,
        .recovered (selection.pair_faces.symm ▸ both.1) (selection.pair_faces.symm ▸ both.2)⟩
  | _, _, _, _, .clear _ _ _ _ _ _ _ _ _ next => next.terminal

/-- The exact terminal refinement preserves the initial strict-interior uniqueness.

Every retained flip uses its original ready check and bounded crossing; fuel
and exhausted stops retain the uniqueness already established at their faces.
-/
theorem RecoveryBankIteration.terminal_strictInteriorUnique
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {first last : Canonical} {fuel : Nat} {faces : List CoordinateTriangle}
    {previous : Refinement triangle faces} {bank : retained.CurrentBank faces}
    (run : RecoveryBankIteration retained first last fuel faces previous bank)
    (unique : previous.StrictInteriorUnique) : run.terminal.refinement.StrictInteriorUnique := by
  induction run with
  | zero count => exact unique
  | limit nonzero => exact unique
  | exhausted scan actual done => exact unique
  | @recovered fuel faces previous bank scan actual selection oldReady same decision flipped flip_eq =>
    have result := selection.visit.attempt.candidate.checked.flipped_strictInteriorUnique oldReady previous unique
        (selection.pair_faces ▸ selection.refine previous)
    change (selection.refine previous).StrictInteriorUnique
    dsimp only [Refinement.StrictInteriorUnique] at result ⊢
    rw [selection.pair_faces]
    exact result
  | @clear fuel faces previous bank scan actual selection oldReady reject decision decrease flipped flip_eq next ih =>
    apply ih
    have result := selection.visit.attempt.candidate.checked.flipped_strictInteriorUnique oldReady previous unique
        (selection.pair_faces ▸ selection.refine previous)
    dsimp only [Refinement.StrictInteriorUnique] at result ⊢
    rw [selection.pair_faces]
    exact result

/-- Every terminal vertex of a bank-aware recovery run occurs in its original faces.

Each retained flip uses the selected indexed pair, and a clear continuation
is followed through its actual terminal. Inconclusive stops retain their input
faces and require no recovery-success hypothesis.
-/
theorem RecoveryBankIteration.terminal_vertex_origin
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {first last : Canonical} {fuel : Nat} {faces : List CoordinateTriangle}
    {previous : Refinement triangle faces} {bank : retained.CurrentBank faces}
    (run : RecoveryBankIteration retained first last fuel faces previous bank)
    (vertex : Canonical) (output : HasVertex run.terminal.faces vertex) : HasVertex faces vertex := by
  induction run with
  | zero count => exact output
  | limit nonzero => exact output
  | exhausted scan actual done => exact output
  | @recovered fuel faces previous bank scan actual selection oldReady same decision flipped flip_eq =>
    exact selection.pair.pair.flipped_vertex_origin vertex output
  | @clear fuel faces previous bank scan actual selection oldReady reject decision decrease flipped flip_eq next ih =>
    exact selection.pair.pair.flipped_vertex_origin vertex (ih output)

/-- An incomplete decision cannot be ready. -/
theorem RecoveryCandidate.ProgressCheck.Complete.not_ready_initial
    {faces : List CoordinateTriangle} {first last : Canonical}
    {candidate : RecoveryCandidate faces first last} {prepared : candidate.ProgressPreparation}
    {checked : candidate.ProgressCheck prepared} (complete : checked.Complete)
    (reject : ¬ candidate.checked.Ready) (decision : complete = .initialIncomplete reject) :
    ¬ complete.Ready := by
  intro ready
  rw [decision] at ready
  exact ready

/-- A strictly crossed decision cannot be ready. -/
theorem RecoveryCandidate.ProgressCheck.Complete.not_ready_crossed
    {faces : List CoordinateTriangle} {first last : Canonical}
    {candidate : RecoveryCandidate faces first last} {prepared : candidate.ProgressPreparation}
    {checked : candidate.ProgressCheck prepared} (complete : checked.Complete)
    (ready : candidate.checked.Ready)
    (crossing : DiagonalCrossing first candidate.pair.left.opposite last candidate.pair.right.opposite)
    (strict : crossing.Strict) (decision : complete = .crossed ready crossing strict) :
    ¬ complete.Ready := by
  intro admissible
  rw [decision] at admissible
  exact admissible

/-- Run at most the supplied number of matched flips on the current bank. -/
@[expose] def iterateRecoveryBank
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    (first last : Canonical) : (fuel : Nat) → (faces : List CoordinateTriangle) →
      (previous : Refinement triangle faces) → (bank : retained.CurrentBank faces) →
        RecoveryBankIteration retained first last fuel faces previous bank
  | 0, faces, _, _ =>
    if count : strictCrossingCount first last faces = 0 then .zero count else .limit count
  | fuel + 1, faces, previous, bank =>
    if count : strictCrossingCount first last faces = 0 then .zero count else
      let scan := selectRecoveryBank first last bank.seams
      match scan.outcome with
      | .inr done => .exhausted scan rfl done.down
      | .inl selection =>
        match decision : selection.visit.attempt.complete with
        | .initialIncomplete reject =>
          (selection.visit.attempt.complete.not_ready_initial reject decision selection.ready).elim
        | .crossed ready crossing strict =>
          (selection.visit.attempt.complete.not_ready_crossed ready crossing strict decision selection.ready).elim
        | .recovered oldReady same =>
          .recovered scan rfl selection oldReady same decision (bank.flip selection.pair) rfl
        | .clear oldReady reject =>
          let flipped := bank.flip selection.pair
          have decrease : strictCrossingCount first last selection.pair.pair.flippedFaces <
              strictCrossingCount first last faces :=
            selection.pair_faces.symm ▸
              selection.visit.attempt.complete.clear_strictCrossingCount_decreases oldReady reject decision
          .clear scan rfl selection oldReady reject decision decrease flipped rfl
            (iterateRecoveryBank retained first last fuel _ (selection.refine previous) flipped.bank)

end Purelib.Geometry.Triangles.BoxRefinement
