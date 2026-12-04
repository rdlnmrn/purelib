module

import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.Terminal
meta import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.Terminal
meta import Purelib.Data.Rat.Fraction.Arithmetic
meta import Purelib.Data.Rat.Fraction.Field

/-! Ordinary-import client of final recovered face indices and original banks. -/

namespace TestPurelib.Geometry.TriangleRecoveryTerminalIndex

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- The original triangle and its retained ordered cuts. -/
private def original : CoordinateTriangle := ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩⟩

/-- The two cuts retain the original incidence bank. -/
private def cuts :=
  LineSequence.build [(⟨1, -1⟩, ⟨1, 3⟩), (⟨-1, 1⟩, ⟨3, 1⟩)] [original]

/-- The refinement consumed by the actual ordered recovery. -/
private def previous : Refinement original cuts.leaves := by
  simpa only [List.nil_append, List.append_nil] using cuts.refine [] [] .original

/-- A recovered first target followed by an inconclusive zero target. -/
private def ordered := RecoverySequence.build original
  [(⟨0, 1⟩, ⟨1, 0⟩), (⟨0, 0⟩, ⟨0, 0⟩)] cuts.leaves previous

/-- Read an index pair without identifying coincident occurrences. -/
private def searchView {faces : List CoordinateTriangle} {edge : Canonical × Canonical}
    (result : IndexedCoordinateResult faces edge) : Option (Nat × Nat) :=
  match result with
  | .inl found => some (found.val.1.val, found.val.2.val)
  | .inr _ => none

/-- Read the actual final searches in both orientations. -/
private def orderedView : Option (Nat × Nat) × Option (Nat × Nat) :=
  let searches := ordered.finalCoordinateSearch ⟨0, 1⟩ ⟨1, 0⟩
  (searchView searches.1, searchView searches.2)

/-- info: (some (3, 2), some (0, 1)) -/
#guard_msgs in
#eval orderedView

/-- Repeated faces and coincident corners remain distinct indexed occurrences. -/
private def repeated : List CoordinateTriangle :=
  [⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩]

/-- info: (some (0, 0), some (0, 2), none) -/
#guard_msgs in
#eval (searchView (findIndexedCoordinates (⟨0, 0⟩, ⟨0, 0⟩) repeated),
  searchView (findIndexedCoordinates (⟨1, 0⟩, ⟨0, 0⟩) repeated),
  searchView (findIndexedCoordinates (⟨2, 0⟩, ⟨0, 0⟩) repeated))

/-- Two equal faces retain separate matching side indices. -/
example : indexedCoordinates repeated (⟨0, by decide⟩, 0) = (⟨0, 0⟩, ⟨0, 0⟩) ∧
    indexedCoordinates repeated (⟨1, by decide⟩, 0) = (⟨0, 0⟩, ⟨0, 0⟩) := ⟨rfl, rfl⟩

/-- Read the actual retained sequence constructors and terminal kinds. -/
private def outcomes {triangle : CoordinateTriangle} {targets : List (Canonical × Canonical)}
    {faces : List CoordinateTriangle} {previous : Refinement triangle faces}
    (sequence : RecoverySequence triangle targets faces previous) : List Nat :=
  match sequence with
  | .nil _ => []
  | .stopped _ terminal _ _ => [match terminal with
      | .zero .. => 0 | .exhausted .. => 1 | .recovered .. => 2]
  | .cons _ terminal _ _ tail => (match terminal with
      | .zero .. => 0 | .exhausted .. => 1 | .recovered .. => 2) :: outcomes tail

/-- info: [2, 0] -/
#guard_msgs in
#eval outcomes ordered

/-- The supplied trace is the one used for both actual final-bank searches. -/
private def bankView : Option (Bool × Bool) :=
  let retained := cuts.originalIncidenceWork
  let bank := retained.currentBank
  let trace := ordered.bankTrace retained bank
  let searches := ordered.finalCoordinateSearch ⟨0, 1⟩ ⟨1, 0⟩
  match searches with
  | (.inl first, .inl second) =>
    match RecoverySequence.BankTrace.finalOriginalSearches retained ordered bank trace
        (indexedCoordinateSide first) (indexedCoordinateSide second) with
    | none => none
    | some output =>
      some (output.2.1.isLeft, output.2.2.isLeft)
  | _ => none

/-- info: some (false, false) -/
#guard_msgs in
#eval bankView

/-- The initial bank can locate an actual original cyclic occurrence. -/
private def initialBankView : Bool :=
  let retained := cuts.originalIncidenceWork
  let bank := retained.currentBank
  match findIndexedCoordinates (⟨0, 0⟩, ⟨1, 0⟩) cuts.leaves with
  | .inl found => (bank.findOriginalSide (indexedCoordinateSide found)).isLeft
  | .inr _ => false

/-- info: true -/
#guard_msgs in
#eval initialBankView

/-- A client receives both constructive indices from the recovered-head theorem. -/
example {triangle : CoordinateTriangle} {first last : Canonical}
    {targets : List (Canonical × Canonical)} {faces : List CoordinateTriangle}
    {previous : Refinement triangle faces} (run : RecoveryIteration triangle first last faces previous)
    (terminal : RecoveryIteration.Terminal triangle first last) (same : terminal = run.terminal)
    (recovered : terminal.IsRecovered)
    (tail : RecoverySequence triangle targets terminal.faces terminal.refinement)
    (clear : ∀ target ∈ targets, ¬ StrictEdgeCrossing target.1 target.2 first last) :
    let indices := RecoverySequence.recoveredHeadIndices run terminal same recovered tail clear
    sourceCoordinates tail.faces (indexedCoordinateSide indices.1).val = (first, last) ∧
      sourceCoordinates tail.faces (indexedCoordinateSide indices.2).val = (last, first) := by
  exact ⟨indexedCoordinateSide_coordinates _, indexedCoordinateSide_coordinates _⟩

end TestPurelib.Geometry.TriangleRecoveryTerminalIndex
