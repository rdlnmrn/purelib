module

import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.BankSequence.BoxSeams
meta import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.BankSequence.BoxSeams

/-! Ordinary-import clients of the protected box seam readbacks. -/

namespace TestPurelib.Geometry.TriangleRecoveryBankSequenceBoxSeams

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

variable {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
  {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
  {faces : List CoordinateTriangle} {previous : Refinement triangle faces}
  {bank : retained.CurrentBank faces}

/-- A recovered diagonal is read on the final bank of the actual side sequence. -/
example (box : Box) (proper : box.Proper) (diagonalFuel sideFuel : Nat)
    (run : RecoveryBankIteration retained (Corners.lowerLeft box) (Corners.upperRight box)
      diagonalFuel faces previous bank)
    (recovered : run.IsRecovered)
    (tail : RecoveryBankSequence retained (boxSideRequests box 0 sideFuel)
      run.terminal.faces run.terminal.refinement run.terminal.bank) :
    let sequence : RecoveryBankSequence retained (boxSeamRequests box diagonalFuel sideFuel)
      faces previous bank := .cons run recovered tail
    CyclicIndexedSeam.Protected sequence.bank (Corners.lowerLeft box) (Corners.upperRight box) ⊕
      CyclicIndexedSeam.Protected sequence.bank (Corners.upperRight box) (Corners.lowerLeft box) :=
  (RecoveryBankSequence.boxSeams box proper diagonalFuel sideFuel (.cons run recovered tail)).1

/-- A recovered side supplies the actual bank occurrence and its first slot reading. -/
example (box : Box) (proper : box.Proper) (side : Fin 4) (fuel : Nat)
    (run : RecoveryBankIteration retained (Corners.sideStart box side) (Corners.sideFinish box side)
      fuel faces previous bank)
    (recovered : run.IsRecovered)
    (tail : RecoveryBankSequence retained (boxSideRequests box (side.val + 1) fuel)
      run.terminal.faces run.terminal.refinement run.terminal.bank) :
    (∃ seam : CyclicIndexedSeam tail.faces, seam ∈ tail.bank.seams ∧
      sourceCoordinates tail.faces seam.first.val = (Corners.sideStart box side, Corners.sideFinish box side) ∧
      sourceCoordinates tail.faces seam.second.val = (Corners.sideFinish box side, Corners.sideStart box side)) ∨
    (∃ seam : CyclicIndexedSeam tail.faces, seam ∈ tail.bank.seams ∧
      sourceCoordinates tail.faces seam.first.val = (Corners.sideFinish box side, Corners.sideStart box side) ∧
      sourceCoordinates tail.faces seam.second.val = (Corners.sideStart box side, Corners.sideFinish box side)) := by
  cases RecoveryBankSequence.recoveredBoxSideProtected box proper side fuel run recovered tail with
  | inl seed =>
    left
    have opposite := seed.val.val.property.1
    change sourceCoordinates tail.faces seed.val.second.val =
      (sourceCoordinates tail.faces seed.val.first.val).swap at opposite
    rw [seed.property.2] at opposite
    exact ⟨seed.val, seed.property.1, seed.property.2, opposite⟩
  | inr seed =>
    right
    have opposite := seed.val.val.property.1
    change sourceCoordinates tail.faces seed.val.second.val =
      (sourceCoordinates tail.faces seed.val.first.val).swap at opposite
    rw [seed.property.2] at opposite
    exact ⟨seed.val, seed.property.1, seed.property.2, opposite⟩

/-- A stopped diagonal retains its own request and the full unvisited side suffix. -/
example (box : Box) (diagonalFuel sideFuel : Nat)
    (count : strictCrossingCount (Corners.lowerLeft box) (Corners.upperRight box) faces = 0) :
    let run := RecoveryBankIteration.zero (fuel := diagonalFuel) (previous := previous) (bank := bank) count
    let sequence : RecoveryBankSequence retained (boxSeamRequests box diagonalFuel sideFuel)
      faces previous bank := .stopped run (fun h => h)
    sequence.remaining = boxSeamRequests box diagonalFuel sideFuel ∧
      sequence.stops = [(((Corners.lowerLeft box, Corners.upperRight box), diagonalFuel), .zero)] :=
  ⟨rfl, rfl⟩

/-- Two recovered runs expose their requested seams on the same final bank. -/
example {a b c d : Canonical} {firstFuel secondFuel : Nat}
    (firstRun : RecoveryBankIteration retained a b firstFuel faces previous bank)
    (firstRecovered : firstRun.IsRecovered)
    (secondRun : RecoveryBankIteration retained c d secondFuel firstRun.terminal.faces
      firstRun.terminal.refinement firstRun.terminal.bank)
    (secondRecovered : secondRun.IsRecovered) (clear : ¬ StrictEdgeCrossing c d a b) :
    let sequence : RecoveryBankSequence retained [((a, b), firstFuel), ((c, d), secondFuel)]
      faces previous bank := .cons firstRun firstRecovered (.cons secondRun secondRecovered .nil)
    (CyclicIndexedSeam.Protected sequence.bank a b ⊕ CyclicIndexedSeam.Protected sequence.bank b a) ×
      (CyclicIndexedSeam.Protected sequence.bank c d ⊕ CyclicIndexedSeam.Protected sequence.bank d c) := by
  let sequence : RecoveryBankSequence retained [((a, b), firstFuel), ((c, d), secondFuel)]
      faces previous bank := .cons firstRun firstRecovered (.cons secondRun secondRecovered .nil)
  have ordered : [((a, b), firstFuel), ((c, d), secondFuel)].Pairwise
      (fun earlier later => ¬ StrictEdgeCrossing later.1.1 later.1.2 earlier.1.1 earlier.1.2) := by
    apply List.Pairwise.cons
    · intro request member
      cases member with
      | head => exact clear
      | tail _ impossible => cases impossible
    · apply List.Pairwise.cons
      · intro _ impossible
        cases impossible
      · exact List.Pairwise.nil
  let entries := sequence.recoveredSeams ordered
  exact ⟨entries.1, entries.2.1⟩

/-- The side request retains its original side index and later request order. -/
example (box : Box) (side : Fin 4) (fuel : Nat) :
    boxSideRequests box side.val fuel =
      ((Corners.sideStart box side, Corners.sideFinish box side), fuel) ::
        boxSideRequests box (side.val + 1) fuel :=
  boxSideRequests_cons box side fuel

/-- An original positive-area triangle for a concrete unit-box run. -/
private def sampleTriangle : CoordinateTriangle := ⟨⟨-1, -1⟩, ⟨1, 0⟩, ⟨-1, 1 / 2⟩⟩

/-- The actual four original unit-box line cuts. -/
private def sampleWork := boxLineSequence Box.unit sampleTriangle

/-- The refinement produced by those retained cuts. -/
private def samplePrevious : Refinement sampleTriangle sampleWork.leaves := by
  simpa only [List.nil_append, List.append_nil] using sampleWork.refine [] [] .original

/- Zero diagonal fuel retains the actual first stop and all five requests. -/
/-- info: ([Purelib.Geometry.Triangles.BoxRefinement.RecoveryBankStopKind.limit], 5) -/
#guard_msgs in
#eval
  let sequence := RecoveryBankSequence.build sampleWork.originalIncidenceWork
    (boxSeamRequests Box.unit 0 1) sampleWork.leaves samplePrevious
    sampleWork.originalIncidenceWork.currentBank
  (sequence.stops.map Prod.snd, sequence.remaining.length)

end TestPurelib.Geometry.TriangleRecoveryBankSequenceBoxSeams
