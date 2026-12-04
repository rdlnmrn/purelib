module

import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.Bank
import Purelib.Geometry.Triangles.BoxRefinement.RecoverySelection.Occurrence
meta import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.Bank
meta import Purelib.Geometry.Triangles.BoxRefinement.RecoverySelection.Occurrence
meta import Purelib.Data.Rat.Fraction.Arithmetic
meta import Purelib.Data.Rat.Fraction.Field

/-! An ordinary-import consumer of the retained occurrence bank. -/

namespace TestPurelib.Geometry.TriangleRecoveryIncidenceBank

open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- An ordinary client can use coverage on the bank's own projections. -/
example {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    (selected : Fin retained.indexedSeams.1.length)
    (target : IndexedSide (retained.indexedSeams.1[selected.val]'selected.isLt).pair.flippedFaces) :
    let bank := retained.flipOccurrenceBank selected
    (∃ original : Fin 3, ∃ entry ∈ bank.1 original, entry.output = target) ∨
    (∃ index : Fin retained.indexedSeams.1.length, ∃ entry ∈ bank.2.1 index, entry.output = target) ∨
    (∃ index : Fin retained.indexedSeams.2.length, ∃ entry ∈ bank.2.2.1 index, entry.output = target) ∨
    target = bank.2.2.2.1.1 ∨ target = bank.2.2.2.1.2 :=
  retained.flipOccurrenceBank_cover selected target

/-- The original two-cut triangle used by the tracked recovery search. -/
private def endpointWork :=
  LineSequence.build [(⟨1, -1⟩, ⟨1, 3⟩), (⟨-1, 1⟩, ⟨3, 1⟩)]
    [⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩]

/-- Run the actual tracked search and count its selected flip's original boundary survivors. -/
private def boundaryCounts : Option (Nat × Nat × Nat) :=
  let retained := endpointWork.originalIncidenceWork
  match retained.selectRecoveryBank ⟨0, 1⟩ ⟨1, 0⟩ with
  | ⟨.found _, .inl _, bank⟩ =>
    some ((bank.val.1 0).length, (bank.val.1 1).length, (bank.val.1 2).length)
  | _ => none

/-- info: some (2, 2, 2) -/
#guard_msgs in
#eval boundaryCounts

/-- Inspect the matched selected seam and the two inserted indexed side positions. -/
private def selectedReadback : Option (Nat × Nat × Nat × Nat × Nat × Nat × Nat) :=
  let retained := endpointWork.originalIncidenceWork
  match retained.selectRecoveryTracked ⟨0, 1⟩ ⟨1, 0⟩ with
  | ⟨.found _, .inl found⟩ =>
    let selected := found.val
    let seam := retained.indexedSeams.1[selected.val]'selected.isLt
    some (selected.val,
      (seam.survivingOccurrences [seam.reverseSide, seam.forwardSide]).length,
      retained.indexedSeams.2.length,
      seam.insertedForward.val.source.val, seam.insertedForward.val.first.val,
      seam.insertedReverse.val.source.val, seam.insertedReverse.val.first.val)
  | _ => none

/-- info: some (1, 0, 1, 0, 1, 3, 2) -/
#guard_msgs in
#eval selectedReadback

/-- Inspect the paired-seam and loop outcomes for the actual selected flip. -/
private def pairingReadback : Option (List Bool × List Bool) :=
  let retained := endpointWork.originalIncidenceWork
  match retained.selectRecoveryTracked ⟨0, 1⟩ ⟨1, 0⟩ with
  | ⟨.found _, .inl found⟩ =>
    let seam := retained.indexedSeams.1[found.val.val]'found.val.isLt
    some (retained.indexedSeams.1.map fun pair =>
        match seam.flipIndexedSeamAttempt pair with
        | .inl _ => true
        | .inr _ => false,
      retained.indexedSeams.2.map fun loop =>
        match seam.flipLoopAttempt loop with
        | .inl _ => true
        | .inr _ => false)
  | _ => none

/-- info: some ([true, false, true, true], [true]) -/
#guard_msgs in
#eval pairingReadback

/-- A disjoint request keeps the original exhausted search outcome. -/
private def exhaustedReadback : Bool :=
  let work := LineSequence.build [(⟨1, -1⟩, ⟨1, 1⟩)] [⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩⟩]
  match work.originalIncidenceWork.selectRecoveryBank ⟨3 / 2, -1⟩ ⟨3 / 2, 1⟩ with
  | ⟨.exhausted .., _, _⟩ => true
  | _ => false

/-- info: true -/
#guard_msgs in
#eval exhaustedReadback

end TestPurelib.Geometry.TriangleRecoveryIncidenceBank
