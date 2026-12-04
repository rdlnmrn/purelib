module

public import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.BankProtected.Recovered
public import Purelib.Geometry.Triangles.BoxRefinement.StrictCrossing.Reversal

/-! # Ordered bank-aware recovery

Each request retains its endpoints and finite flip budget. A later attempt
starts from the exact terminal refinement and bank of a genuinely recovered run.
-/

public section

namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- An ordered target together with its finite flip budget. -/
abbrev RecoveryBankRequest := (Canonical × Canonical) × Nat

/-- Decide whether the retained run actually reaches a recovered stop. -/
@[expose] def RecoveryBankIteration.recoveredDecision
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {first last : Canonical} : {fuel : Nat} → {faces : List CoordinateTriangle} →
    {previous : Refinement triangle faces} → {bank : retained.CurrentBank faces} →
    (run : RecoveryBankIteration retained first last fuel faces previous bank) → Decidable run.IsRecovered
  | _, _, _, _, .zero _ => isFalse (fun h => h)
  | _, _, _, _, .limit _ => isFalse (fun h => h)
  | _, _, _, _, .exhausted .. => isFalse (fun h => h)
  | _, _, _, _, .recovered .. => isTrue trivial
  | _, _, _, _, .clear _ _ _ _ _ _ _ _ _ next => next.recoveredDecision

set_option genInjectivity false in
/-- Ordered bounded attempts retaining the exact intervening banks.

A stopped run retains its request and unvisited suffix. Only a recovered run
permits a tail, whose input is exactly that run's terminal state.
-/
inductive RecoveryBankSequence
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork) :
    (requests : List RecoveryBankRequest) → (faces : List CoordinateTriangle) →
    (previous : Refinement triangle faces) → retained.CurrentBank faces → Type where
  /-- The request list is empty. -/
  | nil {faces previous bank} : RecoveryBankSequence retained [] faces previous bank
  /-- The current attempt stopped without a recovered witness. -/
  | stopped {first last fuel requests faces previous bank}
      (run : RecoveryBankIteration retained first last fuel faces previous bank)
      (inconclusive : ¬ run.IsRecovered) :
      RecoveryBankSequence retained (((first, last), fuel) :: requests) faces previous bank
  /-- The recovered attempt passes its exact terminal state to the suffix. -/
  | cons {first last fuel requests faces previous bank}
      (run : RecoveryBankIteration retained first last fuel faces previous bank)
      (recovered : run.IsRecovered)
      (tail : RecoveryBankSequence retained requests run.terminal.faces run.terminal.refinement run.terminal.bank) :
      RecoveryBankSequence retained (((first, last), fuel) :: requests) faces previous bank

/-- Run the requests in order, stopping at the first inconclusive result. -/
@[expose] def RecoveryBankSequence.build
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork) :
    (requests : List RecoveryBankRequest) → (faces : List CoordinateTriangle) →
    (previous : Refinement triangle faces) → (bank : retained.CurrentBank faces) →
    RecoveryBankSequence retained requests faces previous bank
  | [], _, _, _ => .nil
  | ((first, last), fuel) :: requests, faces, previous, bank =>
    let run := iterateRecoveryBank retained first last fuel faces previous bank
    letI := run.recoveredDecision
    if recovered : run.IsRecovered then
      .cons run recovered (build retained requests run.terminal.faces run.terminal.refinement run.terminal.bank)
    else .stopped run recovered

/-- The final faces of the actual attempted prefix. -/
@[expose] def RecoveryBankSequence.faces
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork} :
    {requests : List RecoveryBankRequest} → {faces : List CoordinateTriangle} →
    {previous : Refinement triangle faces} → {bank : retained.CurrentBank faces} →
    RecoveryBankSequence retained requests faces previous bank → List CoordinateTriangle
  | _, faces, _, _, .nil => faces
  | _, _, _, _, .stopped run _ => run.terminal.faces
  | _, _, _, _, .cons _ _ tail => tail.faces

/-- The stopped request and unvisited suffix, or the empty list on completion. -/
@[expose] def RecoveryBankSequence.remaining
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork} :
    {requests : List RecoveryBankRequest} → {faces : List CoordinateTriangle} →
    {previous : Refinement triangle faces} → {bank : retained.CurrentBank faces} →
    RecoveryBankSequence retained requests faces previous bank → List RecoveryBankRequest
  | _, _, _, _, .nil => []
  | _, _, _, _, .stopped (first := first) (last := last) (fuel := fuel) (requests := requests) .. =>
    ((first, last), fuel) :: requests
  | _, _, _, _, .cons _ _ tail => tail.remaining

/-- The refinement of the final faces, read from the actual retained runs. -/
@[expose] def RecoveryBankSequence.refinement
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork} :
    {requests : List RecoveryBankRequest} → {faces : List CoordinateTriangle} →
    {previous : Refinement triangle faces} → {bank : retained.CurrentBank faces} →
    (sequence : RecoveryBankSequence retained requests faces previous bank) → Refinement triangle sequence.faces
  | _, _, previous, _, .nil => previous
  | _, _, _, _, .stopped run _ => run.terminal.refinement
  | _, _, _, _, .cons _ _ tail => tail.refinement

/-- The exact final bank, indexed by the actual final faces. -/
@[expose] def RecoveryBankSequence.bank
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork} :
    {requests : List RecoveryBankRequest} → {faces : List CoordinateTriangle} →
    {previous : Refinement triangle faces} → {bank : retained.CurrentBank faces} →
    (sequence : RecoveryBankSequence retained requests faces previous bank) → retained.CurrentBank sequence.faces
  | _, _, _, bank, .nil => bank
  | _, _, _, _, .stopped run _ => run.terminal.bank
  | _, _, _, _, .cons _ _ tail => tail.bank

/-- The terminal reason of a bounded bank recovery attempt. -/
inductive RecoveryBankStopKind where
  /-- No strict crossings remained. -/
  | zero
  /-- The finite flip budget ran out. -/
  | limit
  /-- The current ordered scan exhausted its candidates. -/
  | exhausted
  /-- The retained run actually recovered the target. -/
  | recovered
  deriving @[expose] DecidableEq, Repr

/-- Read the stop of the retained run, following its actual clear continuations. -/
@[expose] def RecoveryBankIteration.stopKind
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {first last : Canonical} : {fuel : Nat} → {faces : List CoordinateTriangle} →
    {previous : Refinement triangle faces} → {bank : retained.CurrentBank faces} →
    RecoveryBankIteration retained first last fuel faces previous bank → RecoveryBankStopKind
  | _, _, _, _, .zero _ => .zero
  | _, _, _, _, .limit _ => .limit
  | _, _, _, _, .exhausted .. => .exhausted
  | _, _, _, _, .recovered .. => .recovered
  | _, _, _, _, .clear _ _ _ _ _ _ _ _ _ next => next.stopKind

/-- A genuinely recovered run reads back as recovered after all clear steps. -/
theorem RecoveryBankIteration.stopKind_of_recovered
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {first last : Canonical} {fuel : Nat} {faces : List CoordinateTriangle}
    {previous : Refinement triangle faces} {bank : retained.CurrentBank faces}
    (run : RecoveryBankIteration retained first last fuel faces previous bank)
    (recovered : run.IsRecovered) : run.stopKind = .recovered := by
  induction run with
  | zero _ => exact False.elim recovered
  | limit _ => exact False.elim recovered
  | exhausted _ _ _ => exact False.elim recovered
  | recovered _ _ _ _ _ _ _ _ => rfl
  | clear _ _ _ _ _ _ _ _ _ _ ih => exact ih recovered

/-- The attempted requests and their actual stops, in their original order. -/
@[expose] def RecoveryBankSequence.stops
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork} :
    {requests : List RecoveryBankRequest} → {faces : List CoordinateTriangle} →
    {previous : Refinement triangle faces} → {bank : retained.CurrentBank faces} →
    RecoveryBankSequence retained requests faces previous bank → List (RecoveryBankRequest × RecoveryBankStopKind)
  | _, _, _, _, .nil => []
  | _, _, _, _, .stopped (first := first) (last := last) (fuel := fuel) run _ =>
    [(((first, last), fuel), run.stopKind)]
  | _, _, _, _, .cons (first := first) (last := last) (fuel := fuel) run _ tail =>
    (((first, last), fuel), run.stopKind) :: tail.stops

/-- Carry an indexed protected seam through every actually attempted request.

The noncrossing evidence is attached to the original ordered requests. Each
step uses the preceding step's exact terminal bank and protected path; the
last attempted run is included even when it stops inconclusively.
-/
@[expose] def RecoveryBankSequence.protectedTerminal
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {a b : Canonical} :
    {requests : List RecoveryBankRequest} → {faces : List CoordinateTriangle} →
    {previous : Refinement triangle faces} → {bank : retained.CurrentBank faces} →
    (sequence : RecoveryBankSequence retained requests faces previous bank) →
    (seed : CyclicIndexedSeam.Protected bank a b) →
    (clear : ∀ request ∈ requests, ¬ StrictEdgeCrossing request.1.1 request.1.2 a b) →
    CyclicIndexedSeam.Protected sequence.bank a b
  | _, _, _, _, .nil, seed, _ => seed
  | _, _, _, _, .stopped (first := first) (last := last) (fuel := fuel) run _, seed, clear =>
    (run.protectedTerminal seed (clear ((first, last), fuel) List.mem_cons_self)).2.val
  | _, _, _, _, .cons (first := first) (last := last) (fuel := fuel) run _ tail, seed, clear =>
    tail.protectedTerminal
      (run.protectedTerminal seed (clear ((first, last), fuel) List.mem_cons_self)).2.val
      (fun request member => clear request (List.mem_cons_of_mem _ member))

/-- The actual inserted seam of a recovered head survives a noncrossing suffix.

The result keeps the first slot in the orientation supplied by the recovered
seed. No face index or successful result for a later request is assumed.
-/
@[expose] def RecoveryBankSequence.recoveredHeadProtected
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {first last : Canonical} {fuel : Nat} {faces : List CoordinateTriangle}
    {previous : Refinement triangle faces} {bank : retained.CurrentBank faces}
    (run : RecoveryBankIteration retained first last fuel faces previous bank)
    (recovered : run.IsRecovered) {requests : List RecoveryBankRequest}
    (tail : RecoveryBankSequence retained requests run.terminal.faces run.terminal.refinement run.terminal.bank)
    (clear : ∀ request ∈ requests, ¬ StrictEdgeCrossing request.1.1 request.1.2 first last) :
    CyclicIndexedSeam.Protected tail.bank first last ⊕ CyclicIndexedSeam.Protected tail.bank last first :=
  match (run.recoveredSeed recovered).protected run with
  | .inl seed => .inl (tail.protectedTerminal seed clear)
  | .inr seed => .inr (tail.protectedTerminal seed (fun request member crossing =>
      match crossing with
      | ⟨value, strict⟩ => clear request member ⟨value.reverseSecond, value.reverseSecond_strict strict⟩))

end Purelib.Geometry.Triangles.BoxRefinement
