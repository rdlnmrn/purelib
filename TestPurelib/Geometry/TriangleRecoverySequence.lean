module

import Purelib.Geometry.Triangles.BoxRefinement.RecoverySequence
meta import Purelib.Geometry.Triangles.BoxRefinement.RecoverySequence
meta import Purelib.Data.Rat.Fraction.Arithmetic
meta import Purelib.Data.Rat.Fraction.Field

/-! Ordinary-import client of successive retained recovery runs. -/

namespace TestPurelib.Geometry.TriangleRecoverySequence

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- The original triangle and its retained two-cut refinement. -/
private def original : CoordinateTriangle := ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩⟩

/-- Ordered original-coordinate leaves. -/
private def faces : List CoordinateTriangle :=
  [⟨⟨1 / 2, 0⟩, ⟨0, 1⟩, ⟨0, 1 / 2⟩⟩,
   ⟨⟨0, 0⟩, ⟨1 / 2, 0⟩, ⟨0, 1 / 2⟩⟩,
   ⟨⟨1 / 2, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩⟩]

/-- The original refinement passed to the first run. -/
private def previous : Refinement original faces :=
  Refinement.cutAtFirst [] [] ⟨0, 0⟩ ⟨1, 0⟩ ⟨0, 1⟩ ⟨1 / 2, 0⟩ ⟨0, 1 / 2⟩ (1 / 2) (1 / 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) .original

/-- The bottom original edge is separated from the first target. -/
private theorem first_clear :
    ¬ StrictEdgeCrossing ⟨0, 1 / 2⟩ ⟨1, 0⟩ ⟨0, 0⟩ ⟨1 / 2, 0⟩ := by
  intro ⟨value, strict⟩
  exact DiagonalCrossing.noStrict_of_neg_y_separated
    (a := ⟨0, 1 / 2⟩) (b := ⟨0, 0⟩) (c := ⟨1, 0⟩) (d := ⟨1 / 2, 0⟩)
    (Or.inl ⟨by decide, by decide, by decide⟩) value strict

/-- The same original edge is separated from the later target. -/
private theorem next_clear :
    ¬ StrictEdgeCrossing ⟨0, 0⟩ ⟨0, 1 / 2⟩ ⟨0, 0⟩ ⟨1 / 2, 0⟩ := by
  intro ⟨value, strict⟩
  exact DiagonalCrossing.noStrict_of_neg_y_separated
    (a := ⟨0, 0⟩) (b := ⟨0, 0⟩) (c := ⟨0, 1 / 2⟩) (d := ⟨1 / 2, 0⟩)
    (Or.inr (Or.inl ⟨by decide, by decide, by decide⟩)) value strict

/-- The actual second iteration retains the original bottom edge. -/
example : (⟨0, 0⟩, ⟨1 / 2, 0⟩) ∈ faceEdges
    (((iterateRecovery original ⟨0, 1 / 2⟩ ⟨1, 0⟩ faces previous).continue
      ⟨0, 0⟩ ⟨0, 1 / 2⟩).terminal.faces) := by
  apply ((iterateRecovery original ⟨0, 1 / 2⟩ ⟨1, 0⟩ faces previous).continue_protected_mem
    ⟨0, 0⟩ ⟨0, 1 / 2⟩ ⟨0, 0⟩ ⟨1 / 2, 0⟩ first_clear next_clear).1
  decide

/-- The later vertical side and the earlier diagonal meet only at an endpoint. -/
private theorem diagonal_clear :
    ¬ StrictEdgeCrossing ⟨0, 0⟩ ⟨0, 1 / 2⟩ ⟨0, 1 / 2⟩ ⟨1, 0⟩ := by
  intro ⟨value, strict⟩
  exact DiagonalCrossing.noStrict_of_neg_x_separated
    (a := ⟨0, 0⟩) (b := ⟨0, 1 / 2⟩) (c := ⟨0, 1 / 2⟩) (d := ⟨1, 0⟩)
    (Or.inr (Or.inr (Or.inr ⟨by decide, by decide, by decide⟩))) value strict

/-- Both orientations survive the later run if the first terminal recovered. -/
example (recovered :
    (iterateRecovery original ⟨0, 1 / 2⟩ ⟨1, 0⟩ faces previous).terminal.IsRecovered) :
    (⟨0, 1 / 2⟩, ⟨1, 0⟩) ∈ faceEdges
      (((iterateRecovery original ⟨0, 1 / 2⟩ ⟨1, 0⟩ faces previous).continue
        ⟨0, 0⟩ ⟨0, 1 / 2⟩).terminal.faces) ∧
    (⟨1, 0⟩, ⟨0, 1 / 2⟩) ∈ faceEdges
      (((iterateRecovery original ⟨0, 1 / 2⟩ ⟨1, 0⟩ faces previous).continue
        ⟨0, 0⟩ ⟨0, 1 / 2⟩).terminal.faces) :=
  (iterateRecovery original ⟨0, 1 / 2⟩ ⟨1, 0⟩ faces previous).continue_recovered_mem
    ⟨0, 0⟩ ⟨0, 1 / 2⟩ recovered diagonal_clear

/-- Read the actual terminal kind without identifying zero with recovery. -/
private def terminalTag {original : CoordinateTriangle}
    {first last : Canonical}
    (terminal : RecoveryIteration.Terminal original first last) : Nat :=
  match terminal with
  | .zero _ _ _ => 0
  | .exhausted _ _ _ _ _ => 1
  | .recovered _ _ _ _ => 2

/-- info: (2, 1) -/
#guard_msgs in
#eval let first := iterateRecovery original ⟨0, 1 / 2⟩ ⟨1, 0⟩ faces previous
  (terminalTag first.terminal, terminalTag (first.continue ⟨0, 0⟩ ⟨0, 1 / 2⟩).terminal)

/-- The ordered targets retain the stopped side and the unvisited suffix. -/
private def targets : List (Canonical × Canonical) :=
  [(⟨0, 1 / 2⟩, ⟨1, 0⟩), (⟨0, 0⟩, ⟨0, 1 / 2⟩), (⟨0, 1 / 2⟩, ⟨1, 0⟩)]

/-- Each target stays clear of the original bottom side. -/
private theorem targets_clear :
    ∀ target ∈ targets, ¬ StrictEdgeCrossing target.1 target.2 ⟨0, 0⟩ ⟨1 / 2, 0⟩ := by
  intro target member
  change target ∈ [(⟨0, 1 / 2⟩, ⟨1, 0⟩), (⟨0, 0⟩, ⟨0, 1 / 2⟩),
    (⟨0, 1 / 2⟩, ⟨1, 0⟩)] at member
  rcases Membership.mem_cons.mp member with same | rest
  · cases same
    exact first_clear
  · rcases Membership.mem_cons.mp rest with same | rest
    · cases same
      exact next_clear
    · rcases Membership.mem_cons.mp rest with same | rest
      · cases same
        exact first_clear
      · exact False.elim (List.not_mem_nil rest)

/-- The actual ordered search retains the original side through its stopped prefix. -/
example : (⟨0, 0⟩, ⟨1 / 2, 0⟩) ∈ faceEdges
    (RecoverySequence.build original targets faces previous).faces := by
  apply ((RecoverySequence.build original targets faces previous).protected_mem
    ⟨0, 0⟩ ⟨1 / 2, 0⟩ targets_clear).1
  decide

/-- Observe retained run outcomes and remaining target count. -/
private def sequenceView {original : CoordinateTriangle} {targets : List (Canonical × Canonical)}
    {faces : List CoordinateTriangle} {previous : Refinement original faces}
    (work : RecoverySequence original targets faces previous) : List Nat × Nat :=
  match work with
  | .nil _ => ([], 0)
  | .stopped _ terminal _ _ => ([terminalTag terminal], work.remaining.length)
  | .cons _ terminal _ _ tail => (terminalTag terminal :: (sequenceView tail).1, (sequenceView tail).2)

/-- info: ([2, 1], 2) -/
#guard_msgs in
#eval sequenceView (RecoverySequence.build original targets faces previous)

/-- Every original box side preserves the ascending diagonal in either orientation. -/
example (box : Box) (proper : box.Proper) (side : Fin 4) {original : CoordinateTriangle}
    {faces : List CoordinateTriangle} {previous : Refinement original faces}
    (run : RecoveryIteration original (Corners.sideStart box side) (Corners.sideFinish box side) faces previous) :
    ((Corners.lowerLeft box, Corners.upperRight box) ∈ faceEdges faces →
      (Corners.lowerLeft box, Corners.upperRight box) ∈ faceEdges run.terminal.faces) ∧
    ((Corners.upperRight box, Corners.lowerLeft box) ∈ faceEdges faces →
      (Corners.upperRight box, Corners.lowerLeft box) ∈ faceEdges run.terminal.faces) :=
  run.protected_mem (Corners.lowerLeft box) (Corners.upperRight box) (box_side_diagonal_clear box proper side)

/-- The built ordered box-side sequence preserves a supplied ascending diagonal. -/
example (box : Box) (proper : box.Proper) {original : CoordinateTriangle}
    {faces : List CoordinateTriangle} (previous : Refinement original faces)
    (edge : (Corners.lowerLeft box, Corners.upperRight box) ∈ faceEdges faces) :
    (Corners.lowerLeft box, Corners.upperRight box) ∈
      faceEdges (RecoverySequence.build original (boxLines box) faces previous).faces :=
  ((RecoverySequence.build original (boxLines box) faces previous).box_diagonal_mem box proper).1 edge

/-- An actual recovered side remains through the built ordered suffix, in both orientations. -/
example (box : Box) (proper : box.Proper) (earlier : Fin 4) {original : CoordinateTriangle}
    {faces : List CoordinateTriangle} (previous : Refinement original faces)
    (recovered : (iterateRecovery original (Corners.sideStart box earlier)
      (Corners.sideFinish box earlier) faces previous).terminal.IsRecovered) :
    let run := iterateRecovery original (Corners.sideStart box earlier)
      (Corners.sideFinish box earlier) faces previous
    let tail := RecoverySequence.build original ((boxLines box).drop (earlier.val + 1))
      run.terminal.faces run.terminal.refinement
    (Corners.sideStart box earlier, Corners.sideFinish box earlier) ∈ faceEdges tail.faces ∧
      (Corners.sideFinish box earlier, Corners.sideStart box earlier) ∈ faceEdges tail.faces := by
  let run := iterateRecovery original (Corners.sideStart box earlier)
    (Corners.sideFinish box earlier) faces previous
  let tail := RecoverySequence.build original ((boxLines box).drop (earlier.val + 1))
    run.terminal.faces run.terminal.refinement
  exact RecoverySequence.recovered_box_side_mem box proper earlier run run.terminal rfl recovered tail

end TestPurelib.Geometry.TriangleRecoverySequence
