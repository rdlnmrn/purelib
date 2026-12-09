module

public import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.BankProtected.FaceGeometry
public import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.BankSequence.BoxSeams
import Purelib.Geometry.Triangles.BoxRefinement.StrictCrossing.Reversal
-- Identify the original recovered box-side projection.
public import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.BankSeedArea
-- Follow the actual protected terminal path through its original constructors.
import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.BankProtected.Terminal
import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.BankProtected
-- Read the sequence terminal from its original attempted prefix.
import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.BankSequence
-- Read the retained recovered-seed projection on each original constructor.
import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.BankProtected.Recovered
-- Reduce the original neighboring sides to their selected face indices.
import Purelib.Geometry.Triangles.BoxRefinement.FlipIndexed
import Purelib.Geometry.Triangles.SignedArea

/-! # Face geometry along ordered bank recovery

A protected slot transported by an actual selected flip either retains nonzero
area or identifies the exact endpoint factor that vanishes.
-/

public section

namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)

/-- A surviving side lands in a replacement face or keeps its original face.

The location alternatives are the actual indices in the selected pair's
flipped face list. The last alternative identifies an untouched input occurrence.
-/
theorem IndexedSeamPair.flipSide_location {faces : List CoordinateTriangle}
    (pair : IndexedSeamPair faces) (side : IndexedSide faces) (survives : pair.SideSurvives side) :
    ((pair.flipSide side survives).val.source = pair.flippedLeftIndex ∨
      (pair.flipSide side survives).val.source = pair.flippedRightIndex) ∧
      (side.val.source = pair.reverseSide.val.source ∨ side.val.source = pair.forwardSide.val.source) ∨
    (side.val.source ≠ pair.reverseSide.val.source ∧ side.val.source ≠ pair.forwardSide.val.source) := by
  rcases pair.originalSide_partition side with removed | next | previous | removed | next | previous | untouched
  · exact False.elim (survives.1 ((congrArg pair.flipPositions
      (congrArg Sum.inl (Prod.ext removed.1 removed.2))).trans pair.flipPositions_removedReverse))
  · left
    constructor
    · left
      have same : (side.val.source, side.val.first) = (pair.leftNext.val.source, pair.leftNext.val.first) :=
        Prod.ext next.1 next.2
      have pos := (congrArg pair.flipPositions (congrArg Sum.inl same)).symm.trans
        (pair.flipSide_position side survives)
      exact (congrArg Prod.fst (Sum.inl.inj (pair.flipPositions_leftNext.symm.trans pos))).symm
    · left
      exact next.1
  · left
    constructor
    · right
      have same : (side.val.source, side.val.first) = (pair.leftPrevious.val.source, pair.leftPrevious.val.first) :=
        Prod.ext previous.1 previous.2
      have pos := (congrArg pair.flipPositions (congrArg Sum.inl same)).symm.trans
        (pair.flipSide_position side survives)
      exact (congrArg Prod.fst (Sum.inl.inj (pair.flipPositions_leftPrevious.symm.trans pos))).symm
    · left
      exact previous.1
  · exact False.elim (survives.2 ((congrArg pair.flipPositions
      (congrArg Sum.inl (Prod.ext removed.1 removed.2))).trans pair.flipPositions_removedForward))
  · left
    constructor
    · right
      have same : (side.val.source, side.val.first) = (pair.rightNext.val.source, pair.rightNext.val.first) :=
        Prod.ext next.1 next.2
      have pos := (congrArg pair.flipPositions (congrArg Sum.inl same)).symm.trans
        (pair.flipSide_position side survives)
      exact (congrArg Prod.fst (Sum.inl.inj (pair.flipPositions_rightNext.symm.trans pos))).symm
    · right
      exact next.1
  · left
    constructor
    · left
      have same : (side.val.source, side.val.first) = (pair.rightPrevious.val.source, pair.rightPrevious.val.first) :=
        Prod.ext previous.1 previous.2
      have pos := (congrArg pair.flipPositions (congrArg Sum.inl same)).symm.trans
        (pair.flipSide_position side survives)
      exact (congrArg Prod.fst (Sum.inl.inj (pair.flipPositions_rightPrevious.symm.trans pos))).symm
    · right
      exact previous.1
  · exact .inr untouched

/-- A nonzero protected slot survives one selected flip or identifies its endpoint collapse.

The two obstruction cases retain the actual replacement index and the cached
crossing of the same original selection. An untouched slot keeps its exact face.
-/
theorem RecoveryBankScan.Selection.protectFlip_slot_nonzero_or_endpoint
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {faces : List CoordinateTriangle} {first last a b : Canonical}
    {bank : retained.CurrentBank faces}
    {indices : List (Fin (recoveryCandidates faces first last).length)}
    {scan : RecoveryBankScan bank.seams indices} (selection : scan.Selection)
    (previous : Refinement triangle faces)
    (flipped : bank.FlipData selection.pair) (flipEq : flipped = bank.flip selection.pair)
    (seed : CyclicIndexedSeam.Protected bank a b) (clear : ¬ StrictEdgeCrossing first last a b)
    (second : Bool)
    (oldNonzero : let face := (seed.val.slot second).face;
      coordinateTriangleArea face.first face.second face.third ≠ 0) :
    (let face := ((selection.protectFlip flipped flipEq seed clear).val.slot second).face;
      coordinateTriangleArea face.first face.second face.third ≠ 0) ∨
    (((selection.protectFlip flipped flipEq seed clear).val.slot second).val.source =
        selection.pair.flippedLeftIndex ∧ selection.flipCrossing.firstTime = 0) ∨
    (((selection.protectFlip flipped flipEq seed clear).val.slot second).val.source =
        selection.pair.flippedRightIndex ∧ 1 - selection.flipCrossing.firstTime = 0) := by
  obtain ⟨survives, image⟩ := selection.protectFlip_slot flipped flipEq seed clear second
  have location := selection.pair.flipSide_location (seed.val.slot second) survives
  rw [← image] at location
  rcases location with ⟨location, source⟩ | untouched
  · have selectedNonzero :
        coordinateTriangleArea selection.pair.pair.left.face.first
          selection.pair.pair.left.face.second selection.pair.pair.left.face.third ≠ 0 ∨
        coordinateTriangleArea selection.pair.pair.right.face.first
          selection.pair.pair.right.face.second selection.pair.pair.right.face.third ≠ 0 := by
      rcases source with leftSource | rightSource
      · left
        have face : (seed.val.slot second).face = selection.pair.pair.left.face := by
          change faces[(seed.val.slot second).val.source.val]'(seed.val.slot second).val.source.isLt = _
          rw [leftSource, selection.pair.reverseSide_source]
          exact selection.pair.originalLeft_face
        rw [← face]
        exact oldNonzero
      · right
        have face : (seed.val.slot second).face = selection.pair.pair.right.face := by
          change faces[(seed.val.slot second).val.source.val]'(seed.val.slot second).val.source.isLt = _
          rw [rightSource, selection.pair.forwardSide_source]
          exact selection.pair.originalRight_face
        rw [← face]
        exact oldNonzero
    rcases location with left | right
    · by_cases zero : selection.flipCrossing.firstTime = 0
      · exact .inr (.inl ⟨left, zero⟩)
      · exact .inl ((selection.protectFlip_slot_left_nonzero_iff previous selectedNonzero
          selection.flipCrossing flipped flipEq seed clear second left).mpr zero)
    · by_cases zero : 1 - selection.flipCrossing.firstTime = 0
      · exact .inr (.inr ⟨right, zero⟩)
      · exact .inl ((selection.protectFlip_slot_right_nonzero_iff previous selectedNonzero
          selection.flipCrossing flipped flipEq seed clear second right).mpr zero)
  · left
    rw [← selection.protectFlip_slot_face_untouched flipped flipEq seed clear second untouched.1 untouched.2]
    exact oldNonzero

/-- An endpoint collapse at the actual transported slot of a selected flip. -/
abbrev RecoveryBankScan.Selection.SlotEndpoint
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {faces : List CoordinateTriangle} {first last a b : Canonical}
    {bank : retained.CurrentBank faces}
    {indices : List (Fin (recoveryCandidates faces first last).length)}
    {scan : RecoveryBankScan bank.seams indices} (selection : scan.Selection)
    (flipped : bank.FlipData selection.pair) (flipEq : flipped = bank.flip selection.pair)
    (seed : CyclicIndexedSeam.Protected bank a b) (clear : ¬ StrictEdgeCrossing first last a b)
    (second : Bool) : Prop :=
    (((selection.protectFlip flipped flipEq seed clear).val.slot second).val.source =
        selection.pair.flippedLeftIndex ∧ selection.flipCrossing.firstTime = 0) ∨
    (((selection.protectFlip flipped flipEq seed clear).val.slot second).val.source =
        selection.pair.flippedRightIndex ∧ 1 - selection.flipCrossing.firstTime = 0)

/-- An actual selected flip in the run collapses the transported original slot.

Clear constructors retain the exact selected bank flip and continue with the
same protected entry; stop constructors contain no selected flip.
-/
@[expose] def RecoveryBankIteration.SlotEndpoint
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {first last a b : Canonical} (clear : ¬ StrictEdgeCrossing first last a b) (second : Bool) :
    {fuel : Nat} → {faces : List CoordinateTriangle} → {previous : Refinement triangle faces} →
    {bank : retained.CurrentBank faces} →
    (run : RecoveryBankIteration retained first last fuel faces previous bank) →
    CyclicIndexedSeam.Protected bank a b → Prop
  | _, _, _, _, .zero _, _ | _, _, _, _, .limit _, _ | _, _, _, _, .exhausted .., _ => False
  | _, _, _, _, .recovered _ _ selection _ _ _ flipped flipEq, seed =>
    selection.SlotEndpoint flipped flipEq seed clear second
  | _, _, _, _, .clear _ _ selection _ _ _ _ flipped flipEq next, seed =>
    selection.SlotEndpoint flipped flipEq seed clear second ∨
      next.SlotEndpoint clear second (selection.protectFlip flipped flipEq seed clear)

/-- Transport a nonzero original slot through the actual finite bank iteration.

The terminal area is read from the iteration's own protected path. An endpoint
obstruction identifies a selected flip and the original slot along that path,
including when the iteration itself stops inconclusively.
-/
theorem RecoveryBankIteration.protectedTerminal_slot_nonzero_or_endpoint
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {first last a b : Canonical} (clear : ¬ StrictEdgeCrossing first last a b) (second : Bool) :
    {fuel : Nat} → {faces : List CoordinateTriangle} → {previous : Refinement triangle faces} →
    {bank : retained.CurrentBank faces} →
    (run : RecoveryBankIteration retained first last fuel faces previous bank) →
    (seed : CyclicIndexedSeam.Protected bank a b) →
    (let face := (seed.val.slot second).face; coordinateTriangleArea face.first face.second face.third ≠ 0) →
    (let face := ((run.protectedTerminal seed clear).2.val.val.slot second).face;
      coordinateTriangleArea face.first face.second face.third ≠ 0) ∨ run.SlotEndpoint clear second seed
  | _, _, _, _, .zero _, _, old | _, _, _, _, .limit _, _, old |
    _, _, _, _, .exhausted .., _, old => .inl old
  | _, _, previous, _, .recovered _ _ selection _ _ _ flipped flipEq, seed, old =>
    selection.protectFlip_slot_nonzero_or_endpoint previous flipped flipEq seed clear second old
  | _, _, previous, _, .clear _ _ selection _ _ _ _ flipped flipEq next, seed, old => by
    have step := selection.protectFlip_slot_nonzero_or_endpoint previous flipped flipEq seed clear second old
    cases step with
    | inl nonzero =>
      have tail := next.protectedTerminal_slot_nonzero_or_endpoint clear second
        (selection.protectFlip flipped flipEq seed clear) nonzero
      cases tail with
      | inl result => exact .inl result
      | inr obstruction => exact .inr (.inr obstruction)
    | inr obstruction => exact .inr (.inl obstruction)

/-- An endpoint collapse in an actual attempted prefix of an ordered sequence.

The head uses its own original run and seed. A recovered head passes exactly
its terminal protected entry to the ordered suffix; an inconclusive stop has
no suffix attempt.
-/
@[expose] def RecoveryBankSequence.SlotEndpoint
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {a b : Canonical} (second : Bool) :
    {requests : List RecoveryBankRequest} → {faces : List CoordinateTriangle} →
    {previous : Refinement triangle faces} → {bank : retained.CurrentBank faces} →
    (sequence : RecoveryBankSequence retained requests faces previous bank) →
    (seed : CyclicIndexedSeam.Protected bank a b) →
    (clear : ∀ request ∈ requests, ¬ StrictEdgeCrossing request.1.1 request.1.2 a b) → Prop
  | _, _, _, _, .nil, _, _ => False
  | _, _, _, _, .stopped (first := first) (last := last) (fuel := fuel) run _, seed, clear =>
    run.SlotEndpoint (clear ((first, last), fuel) List.mem_cons_self) second seed
  | _, _, _, _, .cons (first := first) (last := last) (fuel := fuel) run _ tail, seed, clear =>
    run.SlotEndpoint (clear ((first, last), fuel) List.mem_cons_self) second seed ∨
      tail.SlotEndpoint second
        (run.protectedTerminal seed (clear ((first, last), fuel) List.mem_cons_self)).2.val
        (fun request member => clear request (List.mem_cons_of_mem _ member))

/-- A nonzero original protected slot either reaches the final bank or collapses at an actual flip.

The returned terminal slot is that of `protectedTerminal`, including the last
attempt of a stopped sequence. The obstruction retains the ordered run prefix.
-/
theorem RecoveryBankSequence.protectedTerminal_slot_nonzero_or_endpoint
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {a b : Canonical} (second : Bool) :
    {requests : List RecoveryBankRequest} → {faces : List CoordinateTriangle} →
    {previous : Refinement triangle faces} → {bank : retained.CurrentBank faces} →
    (sequence : RecoveryBankSequence retained requests faces previous bank) →
    (seed : CyclicIndexedSeam.Protected bank a b) →
    (clear : ∀ request ∈ requests, ¬ StrictEdgeCrossing request.1.1 request.1.2 a b) →
    (let face := (seed.val.slot second).face; coordinateTriangleArea face.first face.second face.third ≠ 0) →
    (let face := ((sequence.protectedTerminal seed clear).val.slot second).face;
      coordinateTriangleArea face.first face.second face.third ≠ 0) ∨ sequence.SlotEndpoint second seed clear
  | _, _, _, _, .nil, _, _, old => .inl old
  | _, _, _, _, .stopped (first := first) (last := last) (fuel := fuel) run _, seed, clear, old =>
    run.protectedTerminal_slot_nonzero_or_endpoint (clear ((first, last), fuel) List.mem_cons_self)
      second seed old
  | _, _, _, _, .cons (first := first) (last := last) (fuel := fuel) run _ tail, seed, clear, old => by
    have head := run.protectedTerminal_slot_nonzero_or_endpoint
      (clear ((first, last), fuel) List.mem_cons_self) second seed old
    cases head with
    | inl nonzero =>
      have rest := tail.protectedTerminal_slot_nonzero_or_endpoint second
        (run.protectedTerminal seed (clear ((first, last), fuel) List.mem_cons_self)).2.val
        (fun request member => clear request (List.mem_cons_of_mem _ member)) nonzero
      cases rest with
      | inl result => exact .inl result
      | inr obstruction => exact .inr (.inr obstruction)
    | inr obstruction => exact .inr (.inl obstruction)

/-- Both ordered original slots receive independent terminal outcomes. -/
theorem RecoveryBankSequence.protectedTerminal_slots_nonzero_or_endpoint
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {a b : Canonical} {requests : List RecoveryBankRequest} {faces : List CoordinateTriangle}
    {previous : Refinement triangle faces} {bank : retained.CurrentBank faces}
    (sequence : RecoveryBankSequence retained requests faces previous bank)
    (seed : CyclicIndexedSeam.Protected bank a b)
    (clear : ∀ request ∈ requests, ¬ StrictEdgeCrossing request.1.1 request.1.2 a b)
    (geometry : seed.val.FaceGeometry) :
    ((let face := ((sequence.protectedTerminal seed clear).val.slot false).face;
       coordinateTriangleArea face.first face.second face.third ≠ 0) ∨ sequence.SlotEndpoint false seed clear) ∧
    ((let face := ((sequence.protectedTerminal seed clear).val.slot true).face;
       coordinateTriangleArea face.first face.second face.third ≠ 0) ∨ sequence.SlotEndpoint true seed clear) :=
  ⟨sequence.protectedTerminal_slot_nonzero_or_endpoint false seed clear geometry.1,
    sequence.protectedTerminal_slot_nonzero_or_endpoint true seed clear geometry.2.1⟩

/-- An executable location of a collapsing flip in the retained iteration.

A clear step either identifies its selected flip or carries the witness into
its exact continuation. The payload proves the indexed slot and endpoint.
-/
@[expose] def RecoveryBankIteration.SlotEndpointWitness
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {first last a b : Canonical} (clear : ¬ StrictEdgeCrossing first last a b) (second : Bool) :
    {fuel : Nat} → {faces : List CoordinateTriangle} → {previous : Refinement triangle faces} →
    {bank : retained.CurrentBank faces} →
    (run : RecoveryBankIteration retained first last fuel faces previous bank) →
    CyclicIndexedSeam.Protected bank a b → Type
  | _, _, _, _, .zero _, _ | _, _, _, _, .limit _, _ | _, _, _, _, .exhausted .., _ => Empty
  | _, _, _, _, .recovered _ _ selection _ _ _ flipped flipEq, seed =>
    {_entry : Unit // selection.SlotEndpoint flipped flipEq seed clear second}
  | _, _, _, _, .clear _ _ selection _ _ _ _ flipped flipEq next, seed =>
    {_entry : Unit // selection.SlotEndpoint flipped flipEq seed clear second} ⊕
      next.SlotEndpointWitness clear second (selection.protectFlip flipped flipEq seed clear)

/-- Decide the endpoint proposition by inspecting only the retained finite run. -/
def RecoveryBankIteration.slotEndpointDecision
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {first last a b : Canonical} (clear : ¬ StrictEdgeCrossing first last a b) (second : Bool) :
    {fuel : Nat} → {faces : List CoordinateTriangle} → {previous : Refinement triangle faces} →
    {bank : retained.CurrentBank faces} →
    (run : RecoveryBankIteration retained first last fuel faces previous bank) →
    (seed : CyclicIndexedSeam.Protected bank a b) → Decidable (run.SlotEndpoint clear second seed)
  | _, _, _, _, .zero _, _ | _, _, _, _, .limit _, _ | _, _, _, _, .exhausted .., _ => isFalse id
  | _, _, _, _, .recovered _ _ selection _ _ _ flipped flipEq, seed => by
    change Decidable (selection.SlotEndpoint flipped flipEq seed clear second)
    exact inferInstance
  | _, _, _, _, .clear _ _ selection _ _ _ _ flipped flipEq next, seed => by
    letI := next.slotEndpointDecision clear second (selection.protectFlip flipped flipEq seed clear)
    change Decidable (selection.SlotEndpoint flipped flipEq seed clear second ∨
      next.SlotEndpoint clear second (selection.protectFlip flipped flipEq seed clear))
    exact inferInstance

/-- Locate a proved endpoint collapse without choosing from an erased existence. -/
def RecoveryBankIteration.slotEndpointWitness
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {first last a b : Canonical} (clear : ¬ StrictEdgeCrossing first last a b) (second : Bool) :
    {fuel : Nat} → {faces : List CoordinateTriangle} → {previous : Refinement triangle faces} →
    {bank : retained.CurrentBank faces} →
    (run : RecoveryBankIteration retained first last fuel faces previous bank) →
    (seed : CyclicIndexedSeam.Protected bank a b) →
    run.SlotEndpoint clear second seed → run.SlotEndpointWitness clear second seed
  | _, _, _, _, .zero _, _, impossible | _, _, _, _, .limit _, _, impossible |
    _, _, _, _, .exhausted .., _, impossible => False.elim impossible
  | _, _, _, _, .recovered _ _ _ _ _ _ _ _, _, endpoint => ⟨(), endpoint⟩
  | _, _, _, _, .clear _ _ selection _ _ _ _ flipped flipEq next, seed, endpoint => by
    if here : selection.SlotEndpoint flipped flipEq seed clear second then
      exact .inl ⟨(), here⟩
    else
      exact .inr (next.slotEndpointWitness clear second
        (selection.protectFlip flipped flipEq seed clear) (endpoint.resolve_left here))

/-- An executable request and flip position for a collapse in an ordered sequence. -/
@[expose] def RecoveryBankSequence.SlotEndpointWitness
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {a b : Canonical} (second : Bool) :
    {requests : List RecoveryBankRequest} → {faces : List CoordinateTriangle} →
    {previous : Refinement triangle faces} → {bank : retained.CurrentBank faces} →
    (sequence : RecoveryBankSequence retained requests faces previous bank) →
    (seed : CyclicIndexedSeam.Protected bank a b) →
    (clear : ∀ request ∈ requests, ¬ StrictEdgeCrossing request.1.1 request.1.2 a b) → Type
  | _, _, _, _, .nil, _, _ => Empty
  | _, _, _, _, .stopped (first := first) (last := last) (fuel := fuel) run _, seed, clear =>
    run.SlotEndpointWitness (clear ((first, last), fuel) List.mem_cons_self) second seed
  | _, _, _, _, .cons (first := first) (last := last) (fuel := fuel) run _ tail, seed, clear =>
    run.SlotEndpointWitness (clear ((first, last), fuel) List.mem_cons_self) second seed ⊕
      tail.SlotEndpointWitness second
        (run.protectedTerminal seed (clear ((first, last), fuel) List.mem_cons_self)).2.val
        (fun request member => clear request (List.mem_cons_of_mem _ member))

/-- Locate the actual collapsing request and selected flip in the retained sequence. -/
def RecoveryBankSequence.slotEndpointWitness
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {a b : Canonical} (second : Bool) :
    {requests : List RecoveryBankRequest} → {faces : List CoordinateTriangle} →
    {previous : Refinement triangle faces} → {bank : retained.CurrentBank faces} →
    (sequence : RecoveryBankSequence retained requests faces previous bank) →
    (seed : CyclicIndexedSeam.Protected bank a b) →
    (clear : ∀ request ∈ requests, ¬ StrictEdgeCrossing request.1.1 request.1.2 a b) →
    sequence.SlotEndpoint second seed clear → sequence.SlotEndpointWitness second seed clear
  | _, _, _, _, .nil, _, _, impossible => False.elim impossible
  | _, _, _, _, .stopped (first := first) (last := last) (fuel := fuel) run _, seed, clear, endpoint =>
    run.slotEndpointWitness (clear ((first, last), fuel) List.mem_cons_self) second seed endpoint
  | _, _, _, _, .cons (first := first) (last := last) (fuel := fuel) run _ tail, seed, clear, endpoint => by
    letI := run.slotEndpointDecision (clear ((first, last), fuel) List.mem_cons_self) second seed
    if here : run.SlotEndpoint (clear ((first, last), fuel) List.mem_cons_self) second seed then
      exact .inl (run.slotEndpointWitness (clear ((first, last), fuel) List.mem_cons_self) second seed here)
    else
      exact .inr (tail.slotEndpointWitness second
        (run.protectedTerminal seed (clear ((first, last), fuel) List.mem_cons_self)).2.val
        (fun request member => clear request (List.mem_cons_of_mem _ member)) (endpoint.resolve_left here))

/-- Compute a terminal nonzero certificate or a located endpoint-collapse witness. -/
def RecoveryBankSequence.protectedTerminal_slotOutcome
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {a b : Canonical} {requests : List RecoveryBankRequest} {faces : List CoordinateTriangle}
    {previous : Refinement triangle faces} {bank : retained.CurrentBank faces}
    (sequence : RecoveryBankSequence retained requests faces previous bank)
    (seed : CyclicIndexedSeam.Protected bank a b)
    (clear : ∀ request ∈ requests, ¬ StrictEdgeCrossing request.1.1 request.1.2 a b)
    (second : Bool)
    (old : let face := (seed.val.slot second).face; coordinateTriangleArea face.first face.second face.third ≠ 0) :
    {_entry : Unit // let face := ((sequence.protectedTerminal seed clear).val.slot second).face;
      coordinateTriangleArea face.first face.second face.third ≠ 0} ⊕
      sequence.SlotEndpointWitness second seed clear := by
  let face := ((sequence.protectedTerminal seed clear).val.slot second).face
  if nonzero : coordinateTriangleArea face.first face.second face.third ≠ 0 then
    exact .inl ⟨(), nonzero⟩
  else
    exact .inr (sequence.slotEndpointWitness second seed clear
      ((sequence.protectedTerminal_slot_nonzero_or_endpoint second seed clear old).resolve_left nonzero))

/-- Compute independent outcomes for both original ordered slots. -/
def RecoveryBankSequence.protectedTerminal_slotsOutcome
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {a b : Canonical} {requests : List RecoveryBankRequest} {faces : List CoordinateTriangle}
    {previous : Refinement triangle faces} {bank : retained.CurrentBank faces}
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
  ⟨sequence.protectedTerminal_slotOutcome seed clear false geometry.1,
    sequence.protectedTerminal_slotOutcome seed clear true geometry.2.1⟩

/-- The projected recovered seed carries the geometry of its retained insertion. -/
theorem RecoveryBankIteration.RecoveredSeed.protected_faceGeometry
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {first last : Canonical} : {fuel : Nat} → {faces : List CoordinateTriangle} →
    {previous : Refinement triangle faces} → {bank : retained.CurrentBank faces} →
    (run : RecoveryBankIteration retained first last fuel faces previous bank) →
    (seed : run.RecoveredSeed) →
    match seed.protected run with
    | .inl entry => entry.val.FaceGeometry
    | .inr entry => entry.val.FaceGeometry
  | _, _, _, _, .zero _, seed => nomatch seed
  | _, _, _, _, .limit _, seed => nomatch seed
  | _, _, _, _, .exhausted .., seed => nomatch seed
  | _, _, _, _, .recovered .., seed => by
    have geometry := seed.faceGeometry _
    cases seed with
    | inl seed => exact geometry
    | inr seed => exact geometry
  | _, _, _, _, .clear _ _ _ _ _ _ _ _ _ next, seed => by
    cases next with
    | zero _ => cases seed
    | limit _ => cases seed
    | exhausted _ _ _ => cases seed
    | recovered scan actual selection oldReady same decision flipped flipEq =>
      have geometry := seed.faceGeometry (.recovered scan actual selection oldReady same decision flipped flipEq)
      cases seed with
      | inl seed => exact geometry
      | inr seed => exact geometry
    | clear _ _ _ _ _ _ _ _ _ tail =>
      have geometry := seed.protected_faceGeometry tail
      simp only [RecoveryBankIteration.RecoveredSeed.protected]
      cases h : seed.protected tail with
      | inl entry =>
        rw [h] at geometry
        change entry.val.FaceGeometry at geometry ⊢
        exact geometry
      | inr entry =>
        rw [h] at geometry
        change entry.val.FaceGeometry at geometry ⊢
        exact geometry

/-- The two executable outcomes for a protected entry and an ordered clear suffix. -/
abbrev RecoveryBankSequence.SlotOutcomes
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {a b : Canonical} {requests : List RecoveryBankRequest} {faces : List CoordinateTriangle}
    {previous : Refinement triangle faces} {bank : retained.CurrentBank faces}
    (sequence : RecoveryBankSequence retained requests faces previous bank)
    (seed : CyclicIndexedSeam.Protected bank a b)
    (clear : ∀ request ∈ requests, ¬ StrictEdgeCrossing request.1.1 request.1.2 a b) : Type :=
    ({_entry : Unit // let face := ((sequence.protectedTerminal seed clear).val.slot false).face;
       coordinateTriangleArea face.first face.second face.third ≠ 0} ⊕
        sequence.SlotEndpointWitness false seed clear) ×
    ({_entry : Unit // let face := ((sequence.protectedTerminal seed clear).val.slot true).face;
       coordinateTriangleArea face.first face.second face.third ≠ 0} ⊕
        sequence.SlotEndpointWitness true seed clear)

/-- The reversed orientation is clear of the exact later box-side requests. -/
theorem boxSideRequests_later_clear_reverse (box : Box) (proper : box.Proper) (side : Fin 4) (fuel : Nat) :
    ∀ request ∈ boxSideRequests box (side.val + 1) fuel,
      ¬ StrictEdgeCrossing request.1.1 request.1.2
        (Corners.sideFinish box side) (Corners.sideStart box side) := by
  intro request member crossing
  obtain ⟨value, strict⟩ := crossing
  exact boxSideRequests_later_clear box proper side fuel request member
    ⟨value.reverseSecond, value.reverseSecond_strict strict⟩

/-- Compute both slot outcomes for the actual recovered box-side seed and later requests.

The recovered seed supplies the initial nonzero areas. The suffix is the exact
ordered box-side sequence, including any actual stopped request; the choice
of orientation and every endpoint witness remain attached to the original run.
-/
def RecoveryBankSequence.recoveredBoxSideSlotOutcomes (box : Box) (proper : box.Proper)
    (side : Fin 4) (fuel : Nat)
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {faces : List CoordinateTriangle} {previous : Refinement triangle faces} {bank : retained.CurrentBank faces}
    (run : RecoveryBankIteration retained (Corners.sideStart box side) (Corners.sideFinish box side)
      fuel faces previous bank) (recovered : run.IsRecovered)
    (tail : RecoveryBankSequence retained (boxSideRequests box (side.val + 1) fuel)
      run.terminal.faces run.terminal.refinement run.terminal.bank) :
    match (run.recoveredSeed recovered).protected run with
    | .inl seed => tail.SlotOutcomes seed (boxSideRequests_later_clear box proper side fuel)
    | .inr seed => tail.SlotOutcomes seed (boxSideRequests_later_clear_reverse box proper side fuel) := by
  have geometry := (run.recoveredSeed recovered).protected_faceGeometry run
  cases orientation : (run.recoveredSeed recovered).protected run with
  | inl seed =>
    rw [orientation] at geometry
    exact tail.protectedTerminal_slotsOutcome seed (boxSideRequests_later_clear box proper side fuel) geometry
  | inr seed =>
    rw [orientation] at geometry
    exact tail.protectedTerminal_slotsOutcome seed (boxSideRequests_later_clear_reverse box proper side fuel) geometry

/-- The box-side slot outcomes use the same terminal entry as the original protected readback. -/
theorem RecoveryBankSequence.recoveredBoxSideProtected_eq (box : Box) (proper : box.Proper)
    (side : Fin 4) (fuel : Nat)
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {faces : List CoordinateTriangle} {previous : Refinement triangle faces} {bank : retained.CurrentBank faces}
    (run : RecoveryBankIteration retained (Corners.sideStart box side) (Corners.sideFinish box side)
      fuel faces previous bank) (recovered : run.IsRecovered)
    (tail : RecoveryBankSequence retained (boxSideRequests box (side.val + 1) fuel)
      run.terminal.faces run.terminal.refinement run.terminal.bank) :
    RecoveryBankSequence.recoveredBoxSideProtected box proper side fuel run recovered tail =
      match (run.recoveredSeed recovered).protected run with
      | .inl seed => .inl (tail.protectedTerminal seed (boxSideRequests_later_clear box proper side fuel))
      | .inr seed => .inr (tail.protectedTerminal seed (boxSideRequests_later_clear_reverse box proper side fuel)) := by
  unfold RecoveryBankSequence.recoveredBoxSideProtected RecoveryBankSequence.recoveredHeadProtected
  cases (run.recoveredSeed recovered).protected run <;> rfl

end Purelib.Geometry.Triangles.BoxRefinement
