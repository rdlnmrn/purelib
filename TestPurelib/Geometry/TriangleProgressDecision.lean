module

import Purelib.Geometry.Triangles.BoxRefinement.ProgressDecision
meta import Purelib.Geometry.Triangles.BoxRefinement.ProgressDecision
meta import Purelib.Geometry.Triangles.BoxRefinement.StrictCrossing
meta import Purelib.Data.Rat.Fraction.Arithmetic
meta import Purelib.Data.Rat.Fraction.Field

/-! Ordinary-import clients for complete decisions on actual recovery candidates. -/

namespace TestPurelib.Geometry.TriangleProgressDecision

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- The complete exclusion replays the original candidate's flip on its exact faces. -/
example {faces : List CoordinateTriangle} {first last : Canonical}
    {candidate : RecoveryCandidate faces first last} {prepared : candidate.ProgressPreparation}
    {checked : candidate.ProgressCheck prepared} (complete : checked.Complete) (ready : complete.Ready)
    {original : CoordinateTriangle} (previous : Refinement original faces) :
    Refinement original candidate.pair.flippedFaces :=
  complete.refine ready previous

private def faces : List CoordinateTriangle :=
  [⟨⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩, ⟨⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩⟩]

/-- Read the old and complete decisions from the same located candidate. -/
private def tags (faces : List CoordinateTriangle) (first last : Canonical) : Nat × Nat :=
  match locateRecovery (recoveryCandidates faces first last) with
  | .exhausted _ => (5, 5)
  | .found location =>
    let prepared := location.selected.prepareProgress
    let checked := prepared.check
    let old := match checked with
      | .initialIncomplete _ => 0
      | .recovered _ _ => 1
      | .crossed _ _ _ => 2
      | .unresolved _ _ => 3
      | .clear _ _ => 4
    let new := match checked.complete with
      | .initialIncomplete _ => 0
      | .recovered _ _ => 1
      | .crossed _ _ _ => 2
      | .clear _ _ => 4
    (old, new)

/- Collinear overlap, parallel separation, and the coincident target. -/
/-- info: [(3, 2), (4, 4), (1, 1)] -/
#guard_msgs in
#eval [tags faces ⟨1 / 4, 1 / 4⟩ ⟨3 / 4, 3 / 4⟩,
  tags faces ⟨0, 3 / 5⟩ ⟨2 / 5, 1⟩,
  tags faces ⟨0, 0⟩ ⟨1, 1⟩]

end TestPurelib.Geometry.TriangleProgressDecision
