module

import Purelib.Geometry.Triangles.BoxRefinement.RecoveryDecrease
meta import Purelib.Geometry.Triangles.BoxRefinement.RecoveryDecrease
meta import Purelib.Data.Rat.Fraction.Arithmetic
meta import Purelib.Data.Rat.Fraction.Field

/-! Ordinary-import consumers of complete recovery decrease. -/

namespace TestPurelib.Geometry.TriangleRecoveryDecrease

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- A complete clear branch replays its actual refinement with its decrease. -/
example {faces : List CoordinateTriangle} {first last : Canonical}
    {candidate : RecoveryCandidate faces first last} {prepared : candidate.ProgressPreparation}
    {checked : candidate.ProgressCheck prepared} (complete : checked.Complete)
    (oldReady : candidate.checked.Ready)
    (reject : ∀ crossing : DiagonalCrossing first candidate.pair.left.opposite
      last candidate.pair.right.opposite, ¬ crossing.Strict)
    (clear : complete = .clear oldReady reject) (ready : complete.Ready)
    {original : CoordinateTriangle} (previous : Refinement original faces) :
    Refinement original candidate.pair.flippedFaces ×
      PLift (strictCrossingCount first last candidate.pair.flippedFaces < strictCrossingCount first last faces) :=
  ⟨complete.refine ready previous, ⟨complete.clear_strictCrossingCount_decreases oldReady reject clear⟩⟩

/-- The same connection applies to the complete decision computed from the original preparation. -/
example {faces : List CoordinateTriangle} {first last : Canonical}
    {candidate : RecoveryCandidate faces first last} (prepared : candidate.ProgressPreparation)
    (oldReady : candidate.checked.Ready)
    (reject : ∀ crossing : DiagonalCrossing first candidate.pair.left.opposite
      last candidate.pair.right.opposite, ¬ crossing.Strict)
    (clear : prepared.complete = .clear oldReady reject) (ready : prepared.complete.Ready)
    {original : CoordinateTriangle} (previous : Refinement original faces) :
    Refinement original candidate.pair.flippedFaces ×
      PLift (strictCrossingCount first last candidate.pair.flippedFaces < strictCrossingCount first last faces) :=
  ⟨prepared.complete.refine ready previous,
    ⟨prepared.complete.clear_strictCrossingCount_decreases oldReady reject clear⟩⟩

/-- The original unit triangle for the retained cut. -/
private def original : CoordinateTriangle := ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩⟩

/-- The ordered leaves of the two-cut refinement. -/
private def faces : List CoordinateTriangle :=
  [⟨⟨1 / 2, 0⟩, ⟨0, 1⟩, ⟨0, 1 / 2⟩⟩,
   ⟨⟨0, 0⟩, ⟨1 / 2, 0⟩, ⟨0, 1 / 2⟩⟩,
   ⟨⟨1 / 2, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩⟩]

/-- An actual original triangle refinement obtained by two bounded edge cuts. -/
private def previous : Refinement original faces :=
  Refinement.cutAtFirst [] [] ⟨0, 0⟩ ⟨1, 0⟩ ⟨0, 1⟩ ⟨1 / 2, 0⟩ ⟨0, 1 / 2⟩ (1 / 2) (1 / 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) .original

/-- The first endpoint of the tested target segment. -/
private def targetFirst : Canonical := ⟨1 / 10, 1 / 8⟩
/-- The last endpoint of the tested target segment. -/
private def targetLast : Canonical := ⟨2 / 5, 1 / 8⟩

/-- Compute a clear complete decision and replay its retained refinement. -/
private def actualClear : Option (Σ leaves : List CoordinateTriangle,
    Refinement original leaves × PLift (strictCrossingCount targetFirst targetLast leaves <
      strictCrossingCount targetFirst targetLast faces)) :=
  match locateRecovery (recoveryCandidates faces targetFirst targetLast) with
  | .exhausted _ => none
  | .found location =>
    let prepared := location.selected.prepareProgress
    match prepared.complete with
    | .clear oldReady reject =>
      let complete : prepared.check.Complete := .clear oldReady reject
      letI := complete.readyDecision
      if ready : complete.Ready then
        some ⟨_, complete.refine ready previous,
          ⟨complete.clear_strictCrossingCount_decreases oldReady reject rfl⟩⟩
      else none
    | _ => none

/- The old directed crossing occurrences disappear in the actual retained flip. -/
/-- info: some (2, 0) -/
#guard_msgs in
#eval match actualClear with
  | none => none
  | some ⟨leaves, _, _⟩ => some (strictCrossingCount targetFirst targetLast faces,
      strictCrossingCount targetFirst targetLast leaves)

end TestPurelib.Geometry.TriangleRecoveryDecrease
