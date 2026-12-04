module

public import Purelib.Geometry.Triangles.BoxRefinement.RecoveryMeasure
public import Purelib.Geometry.Triangles.BoxRefinement.ProgressDecision

/-! # Decrease for a complete recovery decision -/

public section

namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- A clear complete decision decreases the original directed crossing count.

The equality identifies the branch of the same complete decision that can be
replayed by `Complete.refine`. Its retained old readiness supplies the selected
crossing, and its retained rejection excludes the replacement diagonal.
-/
theorem RecoveryCandidate.ProgressCheck.Complete.clear_strictCrossingCount_decreases
    {faces : List CoordinateTriangle} {targetFirst targetLast : Canonical}
    {candidate : RecoveryCandidate faces targetFirst targetLast}
    {prepared : candidate.ProgressPreparation} {checked : candidate.ProgressCheck prepared}
    (complete : checked.Complete) (oldReady : candidate.checked.Ready)
    (reject : ∀ crossing : DiagonalCrossing targetFirst candidate.pair.left.opposite
      targetLast candidate.pair.right.opposite, ¬ crossing.Strict)
    (_clear : complete = .clear oldReady reject) :
    strictCrossingCount targetFirst targetLast candidate.pair.flippedFaces <
      strictCrossingCount targetFirst targetLast faces :=
  RecoveryCandidate.ProgressCheck.clear_strictCrossingCount_decreases oldReady reject

end Purelib.Geometry.Triangles.BoxRefinement
