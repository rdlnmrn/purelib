module

import Purelib.Geometry.Triangles.BoxRefinement.RecoveryProtected.Survival
meta import Purelib.Geometry.Triangles.BoxRefinement.RecoveryProtected.Survival
meta import Purelib.Data.Rat.Fraction.Arithmetic
meta import Purelib.Data.Rat.Fraction.Field

/-! Ordinary-import clients of protected occurrence survival. -/

namespace TestPurelib.Geometry.TriangleRecoveryProtectedSurvival

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- The original triangle for the retained two cuts. -/
private def original : CoordinateTriangle := ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩⟩

/-- The actual ordered leaves before recovery. -/
private def faces : List CoordinateTriangle :=
  [⟨⟨1 / 2, 0⟩, ⟨0, 1⟩, ⟨0, 1 / 2⟩⟩,
   ⟨⟨0, 0⟩, ⟨1 / 2, 0⟩, ⟨0, 1 / 2⟩⟩,
   ⟨⟨1 / 2, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩⟩]

/-- The original refinement supplied to both actual runs. -/
private def previous : Refinement original faces :=
  Refinement.cutAtFirst [] [] ⟨0, 0⟩ ⟨1, 0⟩ ⟨0, 1⟩ ⟨1 / 2, 0⟩ ⟨0, 1 / 2⟩ (1 / 2) (1 / 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) .original

/-- A boundary edge stays below the recovered target's interior. -/
private theorem recovered_clear :
    ¬ StrictEdgeCrossing ⟨0, 1 / 2⟩ ⟨1, 0⟩ ⟨0, 0⟩ ⟨1 / 2, 0⟩ := by
  intro ⟨value, strict⟩
  exact DiagonalCrossing.noStrict_of_neg_y_separated
    (a := ⟨0, 1 / 2⟩) (b := ⟨0, 0⟩) (c := ⟨1, 0⟩) (d := ⟨1 / 2, 0⟩)
    (Or.inl ⟨by decide, by decide, by decide⟩) value strict

/-- The recovered run retains an original boundary edge. -/
example : (⟨0, 0⟩, ⟨1 / 2, 0⟩) ∈
    faceEdges (iterateRecovery original ⟨0, 1 / 2⟩ ⟨1, 0⟩ faces previous).terminal.faces := by
  apply ((iterateRecovery original ⟨0, 1 / 2⟩ ⟨1, 0⟩ faces previous).protected_mem
    ⟨0, 0⟩ ⟨1 / 2, 0⟩ recovered_clear).1
  decide

/-- The vertical boundary is to the left of the clear-step target. -/
private theorem clear_clear :
    ¬ StrictEdgeCrossing ⟨1 / 10, 1 / 8⟩ ⟨2 / 5, 1 / 8⟩ ⟨0, 1 / 2⟩ ⟨0, 0⟩ := by
  intro ⟨value, strict⟩
  exact DiagonalCrossing.noStrict_of_neg_x_separated
    (a := ⟨1 / 10, 1 / 8⟩) (b := ⟨0, 1 / 2⟩) (c := ⟨2 / 5, 1 / 8⟩) (d := ⟨0, 0⟩)
    (Or.inr (Or.inl ⟨by decide, by decide, by decide⟩)) value strict

/-- The actual clear-step run retains a directed boundary occurrence. -/
example : (⟨0, 1 / 2⟩, ⟨0, 0⟩) ∈
    faceEdges (iterateRecovery original ⟨1 / 10, 1 / 8⟩ ⟨2 / 5, 1 / 8⟩ faces previous).terminal.faces := by
  apply ((iterateRecovery original ⟨1 / 10, 1 / 8⟩ ⟨2 / 5, 1 / 8⟩ faces previous).protected_mem
    ⟨0, 1 / 2⟩ ⟨0, 0⟩ clear_clear).1
  decide

/-- An arbitrary protected edge retains both counts in the actual recovered run. -/
example (a b : Canonical) (clear : ¬ StrictEdgeCrossing ⟨0, 1 / 2⟩ ⟨1, 0⟩ a b) :
    let run := iterateRecovery original ⟨0, 1 / 2⟩ ⟨1, 0⟩ faces previous
    edgeMultiplicity (a, b) (faceEdges faces) ≤ edgeMultiplicity (a, b) (faceEdges run.terminal.faces) ∧
    edgeMultiplicity (b, a) (faceEdges faces) ≤ edgeMultiplicity (b, a) (faceEdges run.terminal.faces) :=
  (iterateRecovery original ⟨0, 1 / 2⟩ ⟨1, 0⟩ faces previous).protected_multiplicity_le a b clear

/-- The exact balance also exposes the independent inserted count in a clear-step run. -/
example (a b : Canonical) (clear : ¬ StrictEdgeCrossing ⟨1 / 10, 1 / 8⟩ ⟨2 / 5, 1 / 8⟩ a b) :
    let run := iterateRecovery original ⟨1 / 10, 1 / 8⟩ ⟨2 / 5, 1 / 8⟩ faces previous
    edgeMultiplicity (a, b) (faceEdges faces) + edgeMultiplicity (a, b) run.insertedEdges =
      edgeMultiplicity (a, b) (faceEdges run.terminal.faces) :=
  ((iterateRecovery original ⟨1 / 10, 1 / 8⟩ ⟨2 / 5, 1 / 8⟩ faces previous).protected_multiplicity_balance
    a b clear).1

/-- The exhausted actual run is covered by the same conditional survival law. -/
example (a b : Canonical) (clear : ¬ StrictEdgeCrossing ⟨-1, 1 / 2⟩ ⟨1 / 2, 1 / 2⟩ a b) :
    let run := iterateRecovery original ⟨-1, 1 / 2⟩ ⟨1 / 2, 1 / 2⟩ [original] .original
    (a, b) ∈ faceEdges [original] → (a, b) ∈ faceEdges run.terminal.faces :=
  ((iterateRecovery original ⟨-1, 1 / 2⟩ ⟨1 / 2, 1 / 2⟩ [original] .original).protected_mem a b clear).1

/-- Observe the independent original, inserted and terminal counts. -/
private def counts {original : CoordinateTriangle} {first last : Canonical}
    {faces : List CoordinateTriangle} {previous : Refinement original faces}
    (run : RecoveryIteration original first last faces previous) (edge : Canonical × Canonical) :
    Nat × Nat × Nat :=
  (edgeMultiplicity edge (faceEdges faces), edgeMultiplicity edge run.insertedEdges,
    edgeMultiplicity edge (faceEdges run.terminal.faces))

/-- info: (0, 1, 1) -/
#guard_msgs in
#eval counts (iterateRecovery original ⟨1 / 10, 1 / 8⟩ ⟨2 / 5, 1 / 8⟩ faces previous)
  (⟨0, 0⟩, ⟨0, 1⟩)

/-- A triangle with three repeated coordinates keeps its three occurrences. -/
private def repeated : CoordinateTriangle := ⟨⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩⟩

/-- The collapsed edge touches only the endpoint of the target. -/
private theorem repeated_clear : ¬ StrictEdgeCrossing ⟨0, 0⟩ ⟨0, 1⟩ ⟨0, 1⟩ ⟨0, 1⟩ := by
  intro ⟨value, strict⟩
  exact DiagonalCrossing.noStrict_of_y_separated
    (a := ⟨0, 0⟩) (b := ⟨0, 1⟩) (c := ⟨0, 1⟩) (d := ⟨0, 1⟩)
    (Or.inl ⟨by decide, by decide, by decide⟩) value strict

/-- Repetition is counted, without assuming distinct endpoints or insertion exclusion. -/
example : 3 ≤ edgeMultiplicity (⟨0, 1⟩, ⟨0, 1⟩)
    (faceEdges (iterateRecovery repeated ⟨0, 0⟩ ⟨0, 1⟩ [repeated] .original).terminal.faces) := by
  have bound := ((iterateRecovery repeated ⟨0, 0⟩ ⟨0, 1⟩ [repeated] .original).protected_multiplicity_le
    ⟨0, 1⟩ ⟨0, 1⟩ repeated_clear).1
  change 3 ≤ _ at bound
  exact bound

end TestPurelib.Geometry.TriangleRecoveryProtectedSurvival
