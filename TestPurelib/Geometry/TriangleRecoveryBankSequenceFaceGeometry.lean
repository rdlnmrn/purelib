module

import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.BankSequence.FaceGeometry
meta import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.BankSequence.FaceGeometry
meta import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.BankSequence
meta import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.BankProtected.FaceGeometry
-- Reduce the fixed two-cut construction and its exact original bank indices.
import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.BankProtected
import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.ProtectedSeam
import Purelib.Geometry.Triangles.BoxRefinement.FlipSideTransport
import Purelib.Geometry.Triangles.BoxRefinement.FlipIndexed
import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.BankSelection
import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.BankIteration
import Purelib.Geometry.Triangles.BoxRefinement.RecoverySelection.Indexed
import Purelib.Geometry.Triangles.BoxRefinement.RecoverySelection
import Purelib.Geometry.Triangles.BoxRefinement.RecoveryMeasure
import Purelib.Geometry.Triangles.BoxRefinement.StrictCrossing.Reversal
import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.Iteration
import Purelib.Geometry.Triangles.BoxRefinement
import Purelib.Geometry.Triangles.BoxRefinement.ProgressDecision
import Purelib.Geometry.Triangles.BoxRefinement.StrictCrossing
import Purelib.Geometry.Triangles.AffineCut
import Purelib.Geometry.Triangles.Containment.Decision
import Purelib.Geometry.Triangles.SignedArea

/-! Ordinary-import clients of protected face transport. -/

namespace TestPurelib.Geometry.TriangleRecoveryBankSequenceFaceGeometry

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

variable {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
  {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
  {faces : List CoordinateTriangle} {first last a b : Canonical}
  {bank : retained.CurrentBank faces}
  {indices : List (Fin (recoveryCandidates faces first last).length)}
  {scan : RecoveryBankScan bank.seams indices}

/-- A client reads the actual first slot's area or the selected endpoint obstruction. -/
example (selection : scan.Selection) (previous : Refinement triangle faces)
    (flipped : bank.FlipData selection.pair) (flipEq : flipped = bank.flip selection.pair)
    (seed : CyclicIndexedSeam.Protected bank a b) (clear : ¬ StrictEdgeCrossing first last a b)
    (oldNonzero : let face := (seed.val.slot false).face;
      coordinateTriangleArea face.first face.second face.third ≠ 0) :
    (let face := ((selection.protectFlip flipped flipEq seed clear).val.slot false).face;
      coordinateTriangleArea face.first face.second face.third ≠ 0) ∨
    (((selection.protectFlip flipped flipEq seed clear).val.slot false).val.source =
        selection.pair.flippedLeftIndex ∧ selection.flipCrossing.firstTime = 0) ∨
    (((selection.protectFlip flipped flipEq seed clear).val.slot false).val.source =
        selection.pair.flippedRightIndex ∧ 1 - selection.flipCrossing.firstTime = 0) :=
  selection.protectFlip_slot_nonzero_or_endpoint previous flipped flipEq seed clear false oldNonzero

/-- The same selected flip independently supplies the second ordered slot's outcome. -/
example (selection : scan.Selection) (previous : Refinement triangle faces)
    (flipped : bank.FlipData selection.pair) (flipEq : flipped = bank.flip selection.pair)
    (seed : CyclicIndexedSeam.Protected bank a b) (clear : ¬ StrictEdgeCrossing first last a b)
    (oldNonzero : let face := (seed.val.slot true).face;
      coordinateTriangleArea face.first face.second face.third ≠ 0) :
    (let face := ((selection.protectFlip flipped flipEq seed clear).val.slot true).face;
      coordinateTriangleArea face.first face.second face.third ≠ 0) ∨
    (((selection.protectFlip flipped flipEq seed clear).val.slot true).val.source =
        selection.pair.flippedLeftIndex ∧ selection.flipCrossing.firstTime = 0) ∨
    (((selection.protectFlip flipped flipEq seed clear).val.slot true).val.source =
        selection.pair.flippedRightIndex ∧ 1 - selection.flipCrossing.firstTime = 0) :=
  selection.protectFlip_slot_nonzero_or_endpoint previous flipped flipEq seed clear true oldNonzero

/-- The actual ordered suffix transports both original slot outcomes. -/
example {requests : List RecoveryBankRequest} {previous : Refinement triangle faces}
    (sequence : RecoveryBankSequence retained requests faces previous bank)
    (seed : CyclicIndexedSeam.Protected bank a b)
    (clear : ∀ request ∈ requests, ¬ StrictEdgeCrossing request.1.1 request.1.2 a b)
    (geometry : seed.val.FaceGeometry) :
    ((let face := ((sequence.protectedTerminal seed clear).val.slot false).face;
       coordinateTriangleArea face.first face.second face.third ≠ 0) ∨ sequence.SlotEndpoint false seed clear) ∧
    ((let face := ((sequence.protectedTerminal seed clear).val.slot true).face;
       coordinateTriangleArea face.first face.second face.third ≠ 0) ∨ sequence.SlotEndpoint true seed clear) :=
  sequence.protectedTerminal_slots_nonzero_or_endpoint seed clear geometry

/-- A stopped zero-crossing run retains its own request and untouched suffix. -/
example {previous : Refinement triangle faces} {fuel : Nat} {requests : List RecoveryBankRequest}
    (count : strictCrossingCount first last faces = 0) :
    let run := RecoveryBankIteration.zero (retained := retained) (fuel := fuel) (previous := previous)
      (bank := bank) count
    let sequence : RecoveryBankSequence retained (((first, last), fuel) :: requests) faces previous bank :=
      .stopped run (fun h => h)
    sequence.remaining = (((first, last), fuel) :: requests) ∧
      sequence.stops = [(((first, last), fuel), .zero)] :=
  ⟨rfl, rfl⟩

/-- Both slots provide executable outcomes with the actual sequence in their types. -/
example {requests : List RecoveryBankRequest} {previous : Refinement triangle faces}
    (sequence : RecoveryBankSequence retained requests faces previous bank)
    (seed : CyclicIndexedSeam.Protected bank a b)
    (clear : ∀ request ∈ requests, ¬ StrictEdgeCrossing request.1.1 request.1.2 a b)
    (geometry : seed.val.FaceGeometry) :
    ({_entry : Unit // let face := ((sequence.protectedTerminal seed clear).val.slot false).face;
       coordinateTriangleArea face.first face.second face.third ≠ 0} ⊕
        sequence.SlotEndpointWitness false seed clear) ×
    ({_entry : Unit // let face := ((sequence.protectedTerminal seed clear).val.slot true).face;
       coordinateTriangleArea face.first face.second face.third ≠ 0} ⊕
        sequence.SlotEndpointWitness true seed clear) :=
  sequence.protectedTerminal_slotsOutcome seed clear geometry

/-- A genuinely recovered side supplies outcomes without an assumed area certificate. -/
example (box : Box) (proper : box.Proper) (side : Fin 4) (fuel : Nat)
    {previous : Refinement triangle faces}
    (run : RecoveryBankIteration retained (Corners.sideStart box side) (Corners.sideFinish box side)
      fuel faces previous bank) (recovered : run.IsRecovered)
    (tail : RecoveryBankSequence retained (boxSideRequests box (side.val + 1) fuel)
      run.terminal.faces run.terminal.refinement run.terminal.bank) :
    match (run.recoveredSeed recovered).protected run with
    | .inl seed => tail.SlotOutcomes seed (boxSideRequests_later_clear box proper side fuel)
    | .inr seed => tail.SlotOutcomes seed (boxSideRequests_later_clear_reverse box proper side fuel) :=
  by
    have outcome := RecoveryBankSequence.recoveredBoxSideSlotOutcomes box proper side fuel run recovered tail
    cases h : (run.recoveredSeed recovered).protected run with
    | inl seed =>
      rw [h] at outcome
      exact outcome
    | inr seed =>
      rw [h] at outcome
      exact outcome

/-- Those outcomes refer to the original recovered-side terminal projection. -/
example (box : Box) (proper : box.Proper) (side : Fin 4) (fuel : Nat)
    {previous : Refinement triangle faces}
    (run : RecoveryBankIteration retained (Corners.sideStart box side) (Corners.sideFinish box side)
      fuel faces previous bank) (recovered : run.IsRecovered)
    (tail : RecoveryBankSequence retained (boxSideRequests box (side.val + 1) fuel)
      run.terminal.faces run.terminal.refinement run.terminal.bank) :
    RecoveryBankSequence.recoveredBoxSideProtected box proper side fuel run recovered tail =
      match (run.recoveredSeed recovered).protected run with
      | .inl seed => .inl (tail.protectedTerminal seed (boxSideRequests_later_clear box proper side fuel))
      | .inr seed => .inr (tail.protectedTerminal seed (boxSideRequests_later_clear_reverse box proper side fuel)) :=
  by
    have identity := RecoveryBankSequence.recoveredBoxSideProtected_eq box proper side fuel run recovered tail
    cases h : (run.recoveredSeed recovered).protected run with
    | inl seed =>
      rw [h] at identity
      exact identity
    | inr seed =>
      rw [h] at identity
      exact identity

/-- First vertex of the two-cut retained example. -/
private def sampleA : Canonical := ⟨0, 0⟩
/-- Second vertex of the two-cut retained example. -/
private def sampleB : Canonical := ⟨1, 1⟩
/-- Third vertex of the two-cut retained example. -/
private def sampleC : Canonical := ⟨2, 0⟩
/-- Fourth vertex of the two-cut retained example. -/
private def sampleD : Canonical := ⟨-1, -1⟩
/-- Fifth vertex of the two-cut retained example. -/
private def sampleE : Canonical := ⟨0, 2⟩
/-- Start of the retained recovery request. -/
private def sampleFirst : Canonical := ⟨1, -1⟩
/-- End of the retained recovery request. -/
private def sampleLast : Canonical := ⟨1, 1 / 2⟩
/-- The actual two-cut line sequence and its incidence owner. -/
private def sampleWork : LineSequence [(sampleD, sampleB), (sampleA, sampleC)]
    [⟨sampleE, sampleC, sampleD⟩] :=
  LineSequence.build [(sampleD, sampleB), (sampleA, sampleC)] [⟨sampleE, sampleC, sampleD⟩]

/-- The incidence owner retained by the two original cuts. -/
private def sampleRetained : sampleWork.OriginalIncidenceWork := sampleWork.originalIncidenceWork
/-- The original bank generated by those same cuts. -/
private def sampleBank : sampleRetained.CurrentBank sampleWork.leaves := sampleRetained.currentBank
/-- The actual original bank contains its first seam. -/
private theorem sampleBank_hasFirst : 0 < sampleBank.seams.length := by
  unfold sampleBank sampleRetained sampleWork
  decide +kernel
/-- The first indexed seam of the actual original bank. -/
private def sampleSeam : CyclicIndexedSeam sampleWork.leaves :=
  @List.get (CyclicIndexedSeam sampleWork.leaves) sampleBank.seams ⟨0, sampleBank_hasFirst⟩
/-- The seam's first slot has the original directed AB coordinates. -/
private theorem sampleSeam_coordinates : sourceCoordinates sampleWork.leaves sampleSeam.first.val =
    (sampleA, sampleB) := by
  unfold sampleSeam sampleBank sampleWork
  decide +kernel
/-- The first seam is the protected AB seed in the actual bank. -/
private def sampleSeed : CyclicIndexedSeam.Protected sampleBank sampleA sampleB :=
  ⟨sampleSeam, List.getElem_mem sampleBank_hasFirst, sampleSeam_coordinates⟩
/-- The two original adjacent faces are nonzero and have distinct indices. -/
private theorem sampleSeed_geometry : sampleSeed.val.FaceGeometry := by
  unfold CyclicIndexedSeam.FaceGeometry sampleSeed sampleSeam sampleBank sampleRetained sampleWork
  decide +kernel
/-- The actual original cuts refine their starting triangle. -/
private def samplePrevious : Refinement ⟨sampleE, sampleC, sampleD⟩ sampleWork.leaves := by
  simpa only [List.nil_append, List.append_nil] using sampleWork.refine [] [] .original
/-- The recovery request is clear of the protected AB side. -/
private theorem sampleClear : ¬ StrictEdgeCrossing sampleFirst sampleLast sampleA sampleB := by
  intro ⟨value, strict⟩
  apply DiagonalCrossing.noStrict_of_x_separated ?_ value strict
  exact Or.inr (Or.inr (Or.inl ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩))
/-- The actual finite singleton recovery request is clear of the protected side. -/
private theorem sampleRequests_clear (fuel : Nat) :
    ∀ request ∈ [((sampleFirst, sampleLast), fuel), ((sampleFirst, sampleLast), 0)],
      ¬ StrictEdgeCrossing request.1.1 request.1.2 sampleA sampleB := by
  intro request member
  cases member with
  | head => exact sampleClear
  | tail _ later =>
    cases later with
    | head => exact sampleClear
    | tail _ impossible => cases impossible
/-- The original builder runs the fixed request with its explicit finite budget. -/
private def sampleSequence (fuel : Nat) :
    RecoveryBankSequence sampleRetained [((sampleFirst, sampleLast), fuel), ((sampleFirst, sampleLast), 0)]
      sampleWork.leaves samplePrevious sampleBank :=
  RecoveryBankSequence.build sampleRetained [((sampleFirst, sampleLast), fuel), ((sampleFirst, sampleLast), 0)]
    sampleWork.leaves samplePrevious sampleBank

/-- Read which ordered slots report a located endpoint collapse. -/
private def outcomeFlags {requests : List RecoveryBankRequest} {previous : Refinement triangle faces}
    (sequence : RecoveryBankSequence retained requests faces previous bank)
    (seed : CyclicIndexedSeam.Protected bank a b)
    (clear : ∀ request ∈ requests, ¬ StrictEdgeCrossing request.1.1 request.1.2 a b)
    (geometry : seed.val.FaceGeometry) : Bool × Bool :=
  let outcomes := sequence.protectedTerminal_slotsOutcome seed clear geometry
  (outcomes.1.isRight, outcomes.2.isRight)

/-- Read each actual selected occurrence, transported face index and crossing factors. -/
private def iterationTrace
    {start finish : Canonical} (clear : ¬ StrictEdgeCrossing start finish a b) (second : Bool) :
    {fuel : Nat} → {initialFaces : List CoordinateTriangle} → {previous : Refinement triangle initialFaces} →
    {initialBank : retained.CurrentBank initialFaces} →
    (run : RecoveryBankIteration retained start finish fuel initialFaces previous initialBank) →
    CyclicIndexedSeam.Protected initialBank a b → List (Nat × Nat × Bool × Bool)
  | _, _, _, _, .zero _, _ | _, _, _, _, .limit _, _ | _, _, _, _, .exhausted .., _ => []
  | _, _, _, _, .recovered _ _ selection _ _ _ flipped flipEq, seed =>
    [(selection.index.val, ((selection.protectFlip flipped flipEq seed clear).val.slot second).val.source.val,
      selection.flipCrossing.firstTime == 0, 1 - selection.flipCrossing.firstTime == 0)]
  | _, _, _, _, .clear _ _ selection _ _ _ _ flipped flipEq tail, seed =>
    (selection.index.val, ((selection.protectFlip flipped flipEq seed clear).val.slot second).val.source.val,
      selection.flipCrossing.firstTime == 0, 1 - selection.flipCrossing.firstTime == 0) ::
      iterationTrace clear second tail (selection.protectFlip flipped flipEq seed clear)

/-- Read the ordered selected-flip trace from the actual attempted sequence. -/
private def sequenceTrace (second : Bool) :
    {requests : List RecoveryBankRequest} → {initialFaces : List CoordinateTriangle} →
    {previous : Refinement triangle initialFaces} → {initialBank : retained.CurrentBank initialFaces} →
    (sequence : RecoveryBankSequence retained requests initialFaces previous initialBank) →
    (seed : CyclicIndexedSeam.Protected initialBank a b) →
    (clear : ∀ request ∈ requests, ¬ StrictEdgeCrossing request.1.1 request.1.2 a b) →
    List (Nat × Nat × Bool × Bool)
  | _, _, _, _, .nil, _, _ => []
  | _, _, _, _, .stopped (first := first) (last := last) (fuel := fuel) run _, seed, clear =>
    iterationTrace (clear ((first, last), fuel) List.mem_cons_self) second run seed
  | _, _, _, _, .cons (first := first) (last := last) (fuel := fuel) run _ tail, seed, clear =>
    iterationTrace (clear ((first, last), fuel) List.mem_cons_self) second run seed ++
      sequenceTrace second tail (run.protectedTerminal seed (clear ((first, last), fuel) List.mem_cons_self)).2.val
        (fun request member => clear request (List.mem_cons_of_mem _ member))

/-- Read the terminal slot's exact face index and zero-area flag. -/
private def terminalReading {requests : List RecoveryBankRequest} {previous : Refinement triangle faces}
    (sequence : RecoveryBankSequence retained requests faces previous bank)
    (seed : CyclicIndexedSeam.Protected bank a b)
    (clear : ∀ request ∈ requests, ¬ StrictEdgeCrossing request.1.1 request.1.2 a b) : Nat × Bool :=
  let slot := (sequence.protectedTerminal seed clear).val.slot false
  let face := slot.face
  (slot.val.source.val, coordinateTriangleArea face.first face.second face.third == 0)

/-- Read the actual stops and retained suffix length. -/
private def sequenceStopReading {requests : List RecoveryBankRequest} {previous : Refinement triangle faces}
    (sequence : RecoveryBankSequence retained requests faces previous bank) : List RecoveryBankStopKind × Nat :=
  (sequence.stops.map Prod.snd, sequence.remaining.length)

/- The same original seam survives one flip and collapses at the second flip. -/
/-- info: ((false, false),
 (true, false),
 (5, true),
 [(7, 5, true, false), (8, 5, false, true)],
 ([Purelib.Geometry.Triangles.BoxRefinement.RecoveryBankStopKind.limit], 2),
 [2, 0]) -/
#guard_msgs in
#eval
  (outcomeFlags (sampleSequence 1) sampleSeed (sampleRequests_clear 1) sampleSeed_geometry,
    outcomeFlags (sampleSequence 2) sampleSeed (sampleRequests_clear 2) sampleSeed_geometry,
    terminalReading (sampleSequence 2) sampleSeed (sampleRequests_clear 2),
    sequenceTrace false (sampleSequence 2) sampleSeed (sampleRequests_clear 2),
    sequenceStopReading (sampleSequence 2),
    ((sampleSequence 2).remaining.map Prod.snd))

end TestPurelib.Geometry.TriangleRecoveryBankSequenceFaceGeometry
