module

import Purelib.Geometry.Triangles.BoxRefinement.RecoveryProtected
meta import Purelib.Geometry.Triangles.BoxRefinement.RecoveryProtected
meta import Purelib.Data.Rat.Fraction.Arithmetic
meta import Purelib.Data.Rat.Fraction.Field

/-! Ordinary-import clients of protected edges on actual recovery iterations. -/

namespace TestPurelib.Geometry.TriangleRecoveryProtected

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- The original triangle for the two-cut example. -/
private def original : CoordinateTriangle := ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩⟩

/-- The ordered leaves retained by the two cuts. -/
private def faces : List CoordinateTriangle :=
  [⟨⟨1 / 2, 0⟩, ⟨0, 1⟩, ⟨0, 1 / 2⟩⟩,
   ⟨⟨0, 0⟩, ⟨1 / 2, 0⟩, ⟨0, 1 / 2⟩⟩,
   ⟨⟨1 / 2, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩⟩]

/-- The actual refinement passed to recovery. -/
private def previous : Refinement original faces :=
  Refinement.cutAtFirst [] [] ⟨0, 0⟩ ⟨1, 0⟩ ⟨0, 1⟩ ⟨1 / 2, 0⟩ ⟨0, 1 / 2⟩ (1 / 2) (1 / 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) .original

/-- The horizontal edge is strictly separated in height from the target's interior. -/
private theorem horizontal_clear :
    ¬ StrictEdgeCrossing ⟨0, 1 / 2⟩ ⟨1, 0⟩ ⟨0, 1 / 2⟩ ⟨1 / 2, 1 / 2⟩ := by
  intro ⟨value, strict⟩
  exact DiagonalCrossing.noStrict_of_y_separated
    (a := ⟨0, 1 / 2⟩) (b := ⟨0, 1 / 2⟩) (c := ⟨1, 0⟩) (d := ⟨1 / 2, 1 / 2⟩)
    (Or.inr (Or.inl ⟨by decide, by decide, by decide⟩)) value strict

/-- A concrete exclusion uses separation evidence on the actual iteration. -/
example :
    let run := iterateRecovery original ⟨0, 1 / 2⟩ ⟨1, 0⟩ faces previous
    (⟨0, 1 / 2⟩, ⟨1 / 2, 1 / 2⟩) ∉ run.removedEdges ∧
      (⟨1 / 2, 1 / 2⟩, ⟨0, 1 / 2⟩) ∉ run.removedEdges :=
  (iterateRecovery original ⟨0, 1 / 2⟩ ⟨1, 0⟩ faces previous).protected_not_removed
    ⟨0, 1 / 2⟩ ⟨1 / 2, 1 / 2⟩ horizontal_clear

/-- A collapsed edge at the target endpoint is excluded by the same strict separation. -/
example :
    let run := iterateRecovery original ⟨0, 1 / 2⟩ ⟨1, 0⟩ faces previous
    (⟨0, 1 / 2⟩, ⟨0, 1 / 2⟩) ∉ run.removedEdges := by
  apply ((iterateRecovery original ⟨0, 1 / 2⟩ ⟨1, 0⟩ faces previous).protected_not_removed
    ⟨0, 1 / 2⟩ ⟨0, 1 / 2⟩ ?_).1
  intro ⟨value, strict⟩
  exact DiagonalCrossing.noStrict_of_y_separated
    (a := ⟨0, 1 / 2⟩) (b := ⟨0, 1 / 2⟩) (c := ⟨1, 0⟩) (d := ⟨0, 1 / 2⟩)
    (Or.inr (Or.inl ⟨by decide, by decide, by decide⟩)) value strict

/-- Both orientations are excluded for the actual computed recovery, given clearance. -/
example (a b : Canonical)
    (clear : ¬ StrictEdgeCrossing ⟨0, 1 / 2⟩ ⟨1, 0⟩ a b) :
    let run := iterateRecovery original ⟨0, 1 / 2⟩ ⟨1, 0⟩ faces previous
    (a, b) ∉ run.removedEdges ∧ (b, a) ∉ run.removedEdges :=
  (iterateRecovery original ⟨0, 1 / 2⟩ ⟨1, 0⟩ faces previous).protected_not_removed a b clear

/-- A repeated-coordinate edge is covered without assuming distinct endpoints. -/
example {first last a : Canonical}
    (clear : ¬ StrictEdgeCrossing first last a a) :
    let run := iterateRecovery original first last faces previous
    (a, a) ∉ run.removedEdges :=
  ((iterateRecovery original first last faces previous).protected_not_removed a a clear).1

/-- The count law still requires separate evidence for the inserted list. -/
example {first last a b : Canonical}
    (clear : ¬ StrictEdgeCrossing first last a b)
    (inserted : (a, b) ∉ (iterateRecovery original first last faces previous).insertedEdges) :
    let run := iterateRecovery original first last faces previous
    edgeMultiplicity (a, b) (faceEdges faces) =
      edgeMultiplicity (a, b) (faceEdges run.terminal.faces) :=
  (iterateRecovery original first last faces previous).multiplicity_preserved (a, b) inserted
    ((iterateRecovery original first last faces previous).protected_not_removed a b clear).1

end TestPurelib.Geometry.TriangleRecoveryProtected
