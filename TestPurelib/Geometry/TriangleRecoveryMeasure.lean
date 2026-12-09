module

import Purelib.Geometry.Triangles.BoxRefinement.RecoveryMeasure
meta import Purelib.Geometry.Triangles.BoxRefinement.RecoveryMeasure
meta import Purelib.Topology.Mesh.CoordinateTriangulation

/-! Ordinary-import clients of strict recovery occurrence counts. -/

namespace TestPurelib.Geometry.TriangleRecoveryMeasure

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- Each supplied strict crossing contributes one. -/
example {a b c d : Canonical} (crossing : StrictEdgeCrossing a b c d) :
    strictEdgeWeight a b c d = 1 := strictEdgeWeight_of_crossing crossing

/-- A certified clear original edge contributes zero. -/
example {a b c d : Canonical} (clear : ¬ StrictEdgeCrossing a b c d) :
    strictEdgeWeight a b c d = 0 := strictEdgeWeight_of_clear clear

/-- Duplicate coordinates remain six distinct directed occurrences in two faces. -/
example {targetFirst targetLast point : Canonical}
    (crossing : StrictEdgeCrossing targetFirst targetLast point point) :
    strictCrossingCount targetFirst targetLast [⟨point, point, point⟩, ⟨point, point, point⟩] = 6 := by
  unfold strictCrossingCount
  change strictEdgeWeight targetFirst targetLast point point +
    (strictEdgeWeight targetFirst targetLast point point +
    (strictEdgeWeight targetFirst targetLast point point +
    (strictEdgeWeight targetFirst targetLast point point +
    (strictEdgeWeight targetFirst targetLast point point +
    (strictEdgeWeight targetFirst targetLast point point + 0))))) = 6
  rw [strictEdgeWeight_of_crossing crossing]

/-- The two unit-square diagonals have an explicit strict crossing at their midpoint. -/
example : StrictEdgeCrossing ⟨0, 0⟩ ⟨1, 1⟩ ⟨1, 0⟩ ⟨0, 1⟩ := by
  let crossing : DiagonalCrossing ⟨0, 0⟩ ⟨1, 0⟩ ⟨1, 1⟩ ⟨0, 1⟩ :=
    ⟨⟨1 / 2, 1 / 2⟩, ⟨1 / 2, by decide, by decide, by decide⟩, ⟨1 / 2, by decide, by decide, by decide⟩⟩
  exact ⟨crossing, by decide⟩

/- Concrete repeated face occurrences count both orientations of a nondegenerate crossing. -/
/-- info: 4 -/
#guard_msgs in
#eval strictCrossingCount ⟨0, 0⟩ ⟨1, 1⟩
  [⟨⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩⟩, ⟨⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩⟩]

/-- An empty original list has no crossing indexed side. -/
example (first last : Canonical) :
    ∀ side : IndexedSide [], ¬ StrictEdgeCrossing first last
      (sourceCoordinates [] side.val).1 (sourceCoordinates [] side.val).2 :=
  (strictCrossingCount_eq_zero_iff first last []).mp rfl

/-- A nonzero count supplies a cyclic side at an original bounded face index. -/
example (first last : Canonical) (faces : List CoordinateTriangle)
    (count : strictCrossingCount first last faces ≠ 0) :
    {side : IndexedSide faces // StrictEdgeCrossing first last
      (sourceCoordinates faces side.val).1 (sourceCoordinates faces side.val).2} :=
  strictCrossingSide first last faces count

/-- Collapsed edges still count when their shared coordinate lies on the target interior. -/
private theorem collapsed_crossing :
    StrictEdgeCrossing ⟨0, 0⟩ ⟨1, 1⟩ ⟨1 / 2, 1 / 2⟩ ⟨1 / 2, 1 / 2⟩ := by
  let crossing : DiagonalCrossing ⟨0, 0⟩ ⟨1 / 2, 1 / 2⟩ ⟨1, 1⟩ ⟨1 / 2, 1 / 2⟩ :=
    ⟨⟨1 / 2, 1 / 2⟩, ⟨1 / 2, by decide, by decide, by decide⟩, ⟨1 / 2, by decide, by decide, by decide⟩⟩
  exact ⟨crossing, by decide⟩

/-- Repeated faces with equal coordinates retain six original occurrences. -/
example {targetFirst targetLast point : Canonical}
    (crossing : StrictEdgeCrossing targetFirst targetLast point point) :
    {side : IndexedSide [⟨point, point, point⟩, ⟨point, point, point⟩] //
      StrictEdgeCrossing targetFirst targetLast
        (sourceCoordinates [⟨point, point, point⟩, ⟨point, point, point⟩] side.val).1
        (sourceCoordinates [⟨point, point, point⟩, ⟨point, point, point⟩] side.val).2} := by
  apply strictCrossingSide
  intro zero
  have six : strictCrossingCount targetFirst targetLast
      [⟨point, point, point⟩, ⟨point, point, point⟩] = 6 := by
    change strictEdgeWeight targetFirst targetLast point point +
      (strictEdgeWeight targetFirst targetLast point point +
      (strictEdgeWeight targetFirst targetLast point point +
      (strictEdgeWeight targetFirst targetLast point point +
      (strictEdgeWeight targetFirst targetLast point point +
      (strictEdgeWeight targetFirst targetLast point point + 0))))) = 6
    rw [strictEdgeWeight_of_crossing crossing]
  exact Nat.noConfusion (six.symm.trans zero)

/-- A nonempty collapsed face with a clear point has zero count at every indexed side. -/
example {first last point : Canonical} (clear : ¬ StrictEdgeCrossing first last point point) :
    ∀ side : IndexedSide [⟨point, point, point⟩], ¬ StrictEdgeCrossing first last
      (sourceCoordinates [⟨point, point, point⟩] side.val).1
      (sourceCoordinates [⟨point, point, point⟩] side.val).2 := by
  apply (strictCrossingCount_eq_zero_iff first last _).mp
  change strictEdgeWeight first last point point +
    (strictEdgeWeight first last point point + (strictEdgeWeight first last point point + 0)) = 0
  rw [strictEdgeWeight_of_clear clear]

/-- A concrete collapsed crossing yields an occurrence in repeated original faces. -/
example :
    {side : IndexedSide [⟨⟨1 / 2, 1 / 2⟩, ⟨1 / 2, 1 / 2⟩, ⟨1 / 2, 1 / 2⟩⟩,
        ⟨⟨1 / 2, 1 / 2⟩, ⟨1 / 2, 1 / 2⟩, ⟨1 / 2, 1 / 2⟩⟩] //
      StrictEdgeCrossing ⟨0, 0⟩ ⟨1, 1⟩
        (sourceCoordinates [⟨⟨1 / 2, 1 / 2⟩, ⟨1 / 2, 1 / 2⟩, ⟨1 / 2, 1 / 2⟩⟩,
          ⟨⟨1 / 2, 1 / 2⟩, ⟨1 / 2, 1 / 2⟩, ⟨1 / 2, 1 / 2⟩⟩] side.val).1
        (sourceCoordinates [⟨⟨1 / 2, 1 / 2⟩, ⟨1 / 2, 1 / 2⟩, ⟨1 / 2, 1 / 2⟩⟩,
          ⟨⟨1 / 2, 1 / 2⟩, ⟨1 / 2, 1 / 2⟩, ⟨1 / 2, 1 / 2⟩⟩] side.val).2} := by
  apply strictCrossingSide
  intro zero
  have six : strictCrossingCount ⟨0, 0⟩ ⟨1, 1⟩
      [⟨⟨1 / 2, 1 / 2⟩, ⟨1 / 2, 1 / 2⟩, ⟨1 / 2, 1 / 2⟩⟩,
        ⟨⟨1 / 2, 1 / 2⟩, ⟨1 / 2, 1 / 2⟩, ⟨1 / 2, 1 / 2⟩⟩] = 6 := by
    change strictEdgeWeight _ _ _ _ + (strictEdgeWeight _ _ _ _ +
      (strictEdgeWeight _ _ _ _ + (strictEdgeWeight _ _ _ _ +
      (strictEdgeWeight _ _ _ _ + (strictEdgeWeight _ _ _ _ + 0))))) = 6
    rw [strictEdgeWeight_of_crossing collapsed_crossing]
  exact Nat.noConfusion (six.symm.trans zero)

/-- An ordinary client replays the actual clear check and consumes its strict decrease. -/
example {faces : List CoordinateTriangle} {targetFirst targetLast : Canonical}
    {candidate : RecoveryCandidate faces targetFirst targetLast}
    {prepared : candidate.ProgressPreparation}
    (oldReady : candidate.checked.Ready)
    (reject : ∀ crossing : DiagonalCrossing targetFirst candidate.pair.left.opposite
      targetLast candidate.pair.right.opposite, ¬ crossing.Strict)
    {original : CoordinateTriangle} (previous : Refinement original faces) :
    Refinement original candidate.pair.flippedFaces ×
      PLift (strictCrossingCount targetFirst targetLast candidate.pair.flippedFaces <
        strictCrossingCount targetFirst targetLast faces) :=
  ⟨((RecoveryCandidate.ProgressCheck.clear oldReady reject : candidate.ProgressCheck prepared).refineWithEdges
      (RecoveryCandidate.ProgressCheck.clear_ready oldReady reject) previous).1,
    ⟨RecoveryCandidate.ProgressCheck.clear_strictCrossingCount_decreases oldReady reject⟩⟩

end TestPurelib.Geometry.TriangleRecoveryMeasure
