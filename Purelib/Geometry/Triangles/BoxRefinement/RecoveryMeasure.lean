module

public import Purelib.Geometry.Triangles.BoxRefinement.FlipIncidence
public import Purelib.Geometry.Triangles.BoxRefinement.StrictCrossing.Reversal
-- Reduce RecoveryCheck.Ready to extract the retained crossing from its ready branch.

/-! # Strict crossing occurrences for segment recovery -/

public section

namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- A strict intersection of the target and the original directed edge. -/
@[expose] def StrictEdgeCrossing (targetFirst targetLast first last : Canonical) : Prop :=
  ∃ crossing : DiagonalCrossing targetFirst first targetLast last, crossing.Strict

/-- Decide strict intersection on the actual original segments.

The complete classifier retains a crossing or excludes every strict witness,
including in collapsed and collinear cases.
-/
@[expose] def strictEdgeCrossingDecision (targetFirst targetLast first last : Canonical) :
    Decidable (StrictEdgeCrossing targetFirst targetLast first last) := by
  let work := DiagonalCrossing.attempt targetFirst first targetLast last
  let result := work.strictComplete work.intersection
  cases result with
  | mk decision resolved =>
    cases decision with
    | crossing value strict => exact .isTrue ⟨value, strict⟩
    | excluded reject => exact .isFalse (fun ⟨value, strict⟩ => reject value strict)
    | unresolved _ => exact resolved.elim

/-- Count one occurrence exactly when the original edge strictly crosses the target. -/
@[expose] def strictEdgeWeight (targetFirst targetLast first last : Canonical) : Nat :=
  letI := strictEdgeCrossingDecision targetFirst targetLast first last
  if StrictEdgeCrossing targetFirst targetLast first last then 1 else 0

/-- Count all original directed face-edge occurrences against the target.

Face order and repeated coordinates remain present in `faceEdges`; no quotient
or deduplication is used in the sum.
-/
@[expose] def strictCrossingCount (targetFirst targetLast : Canonical) (faces : List CoordinateTriangle) : Nat :=
  edgeWeight (strictEdgeWeight targetFirst targetLast) (faceEdges faces)

/-- A strict crossing contributes one to the occurrence count. -/
theorem strictEdgeWeight_of_crossing {targetFirst targetLast first last : Canonical}
    (crossing : StrictEdgeCrossing targetFirst targetLast first last) :
    strictEdgeWeight targetFirst targetLast first last = 1 := by
  unfold strictEdgeWeight
  exact ite_eq_left crossing

/-- An edge with no strict crossing contributes zero to the occurrence count. -/
theorem strictEdgeWeight_of_clear {targetFirst targetLast first last : Canonical}
    (clear : ¬ StrictEdgeCrossing targetFirst targetLast first last) :
    strictEdgeWeight targetFirst targetLast first last = 0 := by
  unfold strictEdgeWeight
  exact ite_eq_right clear

/-- Select a strictly crossing original indexed side from a nonzero count.

The face and cyclic side indices refer to the supplied list itself, even when
faces or their coordinates repeat. The search uses the same strict crossing
decision as the occurrence count. -/
def strictCrossingSide (targetFirst targetLast : Canonical) (faces : List CoordinateTriangle)
    (nonzero : strictCrossingCount targetFirst targetLast faces ≠ 0) :
    {side : IndexedSide faces // StrictEdgeCrossing targetFirst targetLast
      (sourceCoordinates faces side.val).1 (sourceCoordinates faces side.val).2} := by
  induction faces with
  | nil => exact False.elim (nonzero rfl)
  | cons face rest ih =>
    letI := strictEdgeCrossingDecision targetFirst targetLast face.first face.second
    letI := strictEdgeCrossingDecision targetFirst targetLast face.second face.third
    letI := strictEdgeCrossingDecision targetFirst targetLast face.third face.first
    by_cases first : StrictEdgeCrossing targetFirst targetLast face.first face.second
    · exact ⟨⟨⟨0, 0, 1⟩, rfl⟩, first⟩
    by_cases second : StrictEdgeCrossing targetFirst targetLast face.second face.third
    · exact ⟨⟨⟨0, 1, 2⟩, rfl⟩, second⟩
    by_cases third : StrictEdgeCrossing targetFirst targetLast face.third face.first
    · exact ⟨⟨⟨0, 2, 0⟩, rfl⟩, third⟩
    · have tailNonzero : strictCrossingCount targetFirst targetLast rest ≠ 0 := by
        intro tailZero
        apply nonzero
        change strictEdgeWeight targetFirst targetLast face.first face.second +
          (strictEdgeWeight targetFirst targetLast face.second face.third +
          (strictEdgeWeight targetFirst targetLast face.third face.first +
            strictCrossingCount targetFirst targetLast rest)) = 0
        rw [strictEdgeWeight_of_clear first, strictEdgeWeight_of_clear second,
          strictEdgeWeight_of_clear third, tailZero]
      let found := ih tailNonzero
      exact ⟨⟨⟨found.val.val.source.succ, found.val.val.first, found.val.val.last⟩,
        found.val.property⟩, found.property⟩

private theorem strictCrossingCount_clear_at (targetFirst targetLast : Canonical)
    (faces : List CoordinateTriangle) (zero : strictCrossingCount targetFirst targetLast faces = 0)
    (face : Fin faces.length) (side : Fin 3) :
    ¬ StrictEdgeCrossing targetFirst targetLast
      (coordinateSide (faces[face.val]'face.isLt) side).1
      (coordinateSide (faces[face.val]'face.isLt) side).2 := by
  induction faces generalizing side with
  | nil => exact Fin.elim0 face
  | cons head tail ih =>
    have sumZero : strictEdgeWeight targetFirst targetLast head.first head.second +
        (strictEdgeWeight targetFirst targetLast head.second head.third +
        (strictEdgeWeight targetFirst targetLast head.third head.first +
          strictCrossingCount targetFirst targetLast tail)) = 0 := zero
    have firstZero := Nat.eq_zero_of_add_eq_zero_right sumZero
    have restZero := Nat.eq_zero_of_add_eq_zero_left sumZero
    have secondZero := Nat.eq_zero_of_add_eq_zero_right restZero
    have restZero' := Nat.eq_zero_of_add_eq_zero_left restZero
    have thirdZero := Nat.eq_zero_of_add_eq_zero_right restZero'
    have tailZero := Nat.eq_zero_of_add_eq_zero_left restZero'
    refine Fin.cases ?_ (fun index => ?_) face
    · refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty))) side
      · intro crossing
        have impossible := (strictEdgeWeight_of_crossing crossing).symm.trans firstZero
        exact Nat.noConfusion impossible
      · intro crossing
        have impossible := (strictEdgeWeight_of_crossing crossing).symm.trans secondZero
        exact Nat.noConfusion impossible
      · intro crossing
        have impossible := (strictEdgeWeight_of_crossing crossing).symm.trans thirdZero
        exact Nat.noConfusion impossible
    · exact ih tailZero index side

/-- The count vanishes exactly when every actual indexed side is clear.

The quantification is over original face and cyclic side occurrences, including
repetitions and collapsed sides. -/
theorem strictCrossingCount_eq_zero_iff (targetFirst targetLast : Canonical)
    (faces : List CoordinateTriangle) :
    strictCrossingCount targetFirst targetLast faces = 0 ↔
      ∀ side : IndexedSide faces, ¬ StrictEdgeCrossing targetFirst targetLast
        (sourceCoordinates faces side.val).1 (sourceCoordinates faces side.val).2 := by
  constructor
  · intro zero side crossing
    have same := side.coordinates
    rw [same] at crossing
    exact strictCrossingCount_clear_at targetFirst targetLast faces zero side.val.source side.val.first crossing
  · intro clear
    by_cases zero : strictCrossingCount targetFirst targetLast faces = 0
    · exact zero
    · let found := strictCrossingSide targetFirst targetLast faces zero
      exact False.elim (clear found.val found.property)

/-- Reversing the original edge preserves its strict crossing indicator. -/
theorem strictEdgeWeight_reverse (targetFirst targetLast first last : Canonical) :
    strictEdgeWeight targetFirst targetLast first last =
      strictEdgeWeight targetFirst targetLast last first := by
  let := strictEdgeCrossingDecision targetFirst targetLast first last
  let := strictEdgeCrossingDecision targetFirst targetLast last first
  by_cases crossing : StrictEdgeCrossing targetFirst targetLast first last
  · obtain ⟨value, strict⟩ := crossing
    exact (strictEdgeWeight_of_crossing ⟨value, strict⟩).trans
      (strictEdgeWeight_of_crossing ⟨value.reverseSecond, value.reverseSecond_strict strict⟩).symm
  · have reverseClear : ¬ StrictEdgeCrossing targetFirst targetLast last first := by
      rintro ⟨value, strict⟩
      exact crossing ⟨value.reverseSecond, value.reverseSecond_strict strict⟩
    exact (strictEdgeWeight_of_clear crossing).trans (strictEdgeWeight_of_clear reverseClear).symm

/-- The actual strict crossing count balances both directed diagonals of a flip. -/
theorem EdgePair.flip_strictCrossingCount {first last targetFirst targetLast : Canonical}
    {faces : List CoordinateTriangle} (pair : EdgePair first last faces) :
    strictCrossingCount targetFirst targetLast faces +
        (strictEdgeWeight targetFirst targetLast pair.left.opposite pair.right.opposite +
          strictEdgeWeight targetFirst targetLast pair.left.opposite pair.right.opposite) =
      strictCrossingCount targetFirst targetLast pair.flippedFaces +
        (strictEdgeWeight targetFirst targetLast first last +
          strictEdgeWeight targetFirst targetLast first last) :=
  pair.flip_edgeWeight (strictEdgeWeight targetFirst targetLast)
    (strictEdgeWeight_reverse targetFirst targetLast)

/-- A selected crossing flip with a clear replacement removes two occurrences.

The pair retains the original positions and both orientations of the old and
replacement diagonals. No existence or global recovery assertion is made.
-/
theorem EdgePair.strictCrossingCount_decreases {first last targetFirst targetLast : Canonical}
    {faces : List CoordinateTriangle} (pair : EdgePair first last faces)
    (crossing : StrictEdgeCrossing targetFirst targetLast first last)
    (clear : ¬ StrictEdgeCrossing targetFirst targetLast pair.left.opposite pair.right.opposite) :
    strictCrossingCount targetFirst targetLast pair.flippedFaces <
      strictCrossingCount targetFirst targetLast faces := by
  have balance := pair.flip_strictCrossingCount (targetFirst := targetFirst) (targetLast := targetLast)
  rw [strictEdgeWeight_of_crossing crossing, strictEdgeWeight_of_clear clear] at balance
  have count : strictCrossingCount targetFirst targetLast faces =
      strictCrossingCount targetFirst targetLast pair.flippedFaces + 2 := by
    simpa only [Nat.add_zero] using balance
  rw [count]
  exact Nat.lt_add_of_pos_right (by decide)

/-- A ready recovery check retains a strict crossing of its selected old edge. -/
theorem EdgePair.RecoveryCheck.strictCrossing {first last targetFirst targetLast : Canonical}
    {faces : List CoordinateTriangle} {pair : EdgePair first last faces}
    {prepared : pair.RecoveryPreparation targetFirst targetLast}
    (checked : pair.RecoveryCheck prepared) (ready : checked.Ready) :
    StrictEdgeCrossing targetFirst targetLast first last := by
  cases checked with
  | ready accepted strict _ => exact ⟨prepared.targetResult.value accepted, strict⟩
  | targetIncomplete _ => exact ready.elim
  | targetBoundary _ _ => exact ready.elim
  | flipIncomplete _ _ _ => exact ready.elim

/-- A clear progress branch is ready for its retained refinement. -/
theorem RecoveryCandidate.ProgressCheck.clear_ready
    {faces : List CoordinateTriangle} {targetFirst targetLast : Canonical}
    {candidate : RecoveryCandidate faces targetFirst targetLast} {prepared : candidate.ProgressPreparation}
    (oldReady : candidate.checked.Ready)
    (reject : ∀ crossing : DiagonalCrossing targetFirst candidate.pair.left.opposite
      targetLast candidate.pair.right.opposite, ¬ crossing.Strict) :
    (RecoveryCandidate.ProgressCheck.clear oldReady reject : candidate.ProgressCheck prepared).Ready :=
  trivial

/-- A clear progress branch strictly decreases the actual occurrence count.

The branch's retained initial readiness supplies the crossing and its rejection
supplies clearance; the replay is the same refinement returned by `refineWithEdges`.
-/
theorem RecoveryCandidate.ProgressCheck.clear_strictCrossingCount_decreases
    {faces : List CoordinateTriangle} {targetFirst targetLast : Canonical}
    {candidate : RecoveryCandidate faces targetFirst targetLast}
    (oldReady : candidate.checked.Ready)
    (reject : ∀ crossing : DiagonalCrossing targetFirst candidate.pair.left.opposite
      targetLast candidate.pair.right.opposite, ¬ crossing.Strict) :
    strictCrossingCount targetFirst targetLast candidate.pair.flippedFaces <
      strictCrossingCount targetFirst targetLast faces := by
  apply candidate.pair.strictCrossingCount_decreases (candidate.checked.strictCrossing oldReady)
  rintro ⟨crossing, strict⟩
  exact reject crossing strict

end Purelib.Geometry.Triangles.BoxRefinement
