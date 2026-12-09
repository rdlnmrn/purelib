module

public import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.BankProtected.Recovered
-- Read the exact inserted cyclic slots and their original face-index casts.
import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.Iteration
import Purelib.Geometry.Triangles.BoxRefinement.FlipIndexed
-- Inspect the retained intersection and endpoint decisions, including their parameters.
import Purelib.Geometry.Triangles.BoxRefinement
import Purelib.Tactic.Ring
import Purelib.Geometry.Triangles.SignedArea

/-! # Face geometry of an inserted recovery seam

The two slots of an inserted seam occupy the ordered replacement occurrences
of the very same indexed flip pair. A genuinely recovered selection supplies
nonzero signed areas for those occurrences through its actual strict target
crossing; later flips require separate preservation evidence.
-/

public section

namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)

attribute [local instance high] Purelib.Algebra.Group.Negation.subNegZeroMonoid

/-- A strict crossing returned by an intersection attempt has a nonzero denominator.

The actual computed crossing has the retained quotient parameters. Endpoint
fallbacks cannot be strict because one of their parameters is zero or one.
-/
theorem DiagonalCrossing.Intersection.strict_denominator_ne_zero
    {a b c d : Canonical} {work : DiagonalCrossing.Attempt a b c d}
    (result : DiagonalCrossing.Intersection work) (accepted : result.Accepted)
    (strict : (result.value accepted).Strict) : work.parameters.denominator ≠ 0 := by
  intro zero
  cases result with
  | computed value =>
    have parameterZero : work.parameters.firstTime = 0 := by
      rw [work.parameters.times_eq.1, zero, Purelib.Data.Rat.Fraction.Field.div_zero_direct]
    have reading := value.property.1.trans parameterZero
    have strictFirst : 0 < value.val.firstTime := strict.1
    rw [reading] at strictFirst
    exact (lt_irrefl (0 : Rational)) strictFirst
  | endpoint search same value reading =>
    cases search with
    | first position =>
      cases reading
      exact (lt_irrefl (0 : Rational)) strict.1
    | third position =>
      cases reading
      exact (lt_irrefl (1 : Rational)) strict.2.1
    | second position =>
      cases reading
      exact (lt_irrefl (0 : Rational)) strict.2.2.1
    | fourth position =>
      cases reading
      exact (lt_irrefl (1 : Rational)) strict.2.2.2
    | none first third second fourth => cases reading
  | disjoint none => exact accepted.elim
  | unresolved parallelZero firstZero secondZero rejected search same empty => exact accepted.elim

/-- A strict nonparallel crossing gives both replacement triangles nonzero area.

The crossing's first segment joins the replacement endpoints, and its second
segment joins the old edge endpoints. Both conclusions use the same retained
crossing and its strictly interior old-edge parameter.
-/
theorem DiagonalCrossing.new_areas_ne_zero {a b c d : Canonical}
    (work : DiagonalCrossing.Attempt b a d c) (crossing : DiagonalCrossing b a d c)
    (strict : crossing.Strict) (nonzero : work.parameters.denominator ≠ 0) :
    coordinateTriangleArea a b d ≠ 0 ∧ coordinateTriangleArea b c d ≠ 0 := by
  let determinant := work.parameters.denominator
  let numerator := positionDeterminant work.parameters.offset work.parameters.firstDirection
  have numeratorEq : numerator = crossing.secondTime * determinant :=
    (work.parameters.crossing_numerators crossing).2
  have firstEq : numerator = - positionDeterminant (displacement (point a) (point b))
      (displacement (point a) (point d)) := by
    dsimp only [numerator]
    rw [work.parameters.vectors_eq.1, work.parameters.vectors_eq.2.2]
    dsimp only [displacement, positionDeterminant, point]
    ring1
  have secondEq : numerator - determinant =
      positionDeterminant (displacement (point b) (point c)) (displacement (point b) (point d)) := by
    dsimp only [numerator, determinant]
    rw [work.parameters.denominator_eq, work.parameters.vectors_eq.1,
      work.parameters.vectors_eq.2.1, work.parameters.vectors_eq.2.2]
    dsimp only [displacement, positionDeterminant, point]
    ring1
  have timeNonzero : crossing.secondTime ≠ 0 := by
    intro same
    have positive := strict.2.2.1
    rw [same] at positive
    exact (lt_irrefl (0 : Rational)) positive
  have complementNonzero : 1 - crossing.secondTime ≠ 0 := by
    intro same
    have positive := Arithmetic.sub_pos_direct strict.2.2.2
    rw [same] at positive
    exact (lt_irrefl (0 : Rational)) positive
  constructor
  · intro zero
    have areaZero := determinant_zero_of_signed_area_zero a b d zero
    have numeratorZero : numerator = 0 := by rw [firstEq, areaZero]; ring1
    have productZero : crossing.secondTime * determinant = 0 := numeratorEq.symm.trans numeratorZero
    exact Purelib.Data.Rat.Fraction.Field.mul_ne_zero_direct timeNonzero nonzero productZero
  · intro zero
    have areaZero := determinant_zero_of_signed_area_zero b c d zero
    have differenceZero : numerator - determinant = 0 := secondEq.trans areaZero
    rw [numeratorEq] at differenceZero
    have productZero : (1 - crossing.secondTime) * determinant = 0 := by
      calc
        _ = -(crossing.secondTime * determinant - determinant) := by ring1
        _ = 0 := by rw [differenceZero]; ring1
    exact Purelib.Data.Rat.Fraction.Field.mul_ne_zero_direct complementNonzero nonzero productZero

/-- A ready recovered pair has two nonzero replacement areas.

Readiness supplies the exact checked target intersection and its strict
parameters. The target equality retains either orientation of the pair's
original opposite coordinates.
-/
theorem EdgePair.RecoveryCheck.recovered_new_areas_ne_zero
    {a c first last : Canonical} {faces : List CoordinateTriangle}
    {pair : EdgePair a c faces} {prepared : pair.RecoveryPreparation first last}
    (checked : pair.RecoveryCheck prepared) (ready : checked.Ready)
    (same : (pair.left.opposite = first ∧ pair.right.opposite = last) ∨
      (pair.left.opposite = last ∧ pair.right.opposite = first)) :
    coordinateTriangleArea a pair.left.opposite pair.right.opposite ≠ 0 ∧
      coordinateTriangleArea pair.left.opposite c pair.right.opposite ≠ 0 := by
  cases checked with
  | targetIncomplete reject => exact ready.elim
  | targetBoundary accepted reject => exact ready.elim
  | flipIncomplete accepted strict reject => exact ready.elim
  | ready accepted strict flipAccepted =>
    have denominator := prepared.targetResult.strict_denominator_ne_zero accepted strict
    have areas := DiagonalCrossing.new_areas_ne_zero prepared.targetAttempt
      (prepared.targetResult.value accepted) strict denominator
    rcases same with ⟨left, right⟩ | ⟨left, right⟩
    · rw [left, right]
      exact areas
    · rw [left, right]
      have firstReverse : coordinateTriangleArea a last first = - coordinateTriangleArea a first last := by
        dsimp only [coordinateTriangleArea]
        simp only [Purelib.Data.Rat.Fraction.Field.div_eq_mul_inv_direct]
        ring1
      have secondReverse : coordinateTriangleArea last c first = - coordinateTriangleArea first c last := by
        dsimp only [coordinateTriangleArea]
        simp only [Purelib.Data.Rat.Fraction.Field.div_eq_mul_inv_direct]
        ring1
      constructor
      · intro zero
        apply areas.1
        calc
          _ = -(-coordinateTriangleArea a first last) := by ring1
          _ = -0 := congrArg Neg.neg (firstReverse.symm.trans zero)
          _ = 0 := by ring1
      · intro zero
        apply areas.2
        calc
          _ = -(-coordinateTriangleArea first c last) := by ring1
          _ = -0 := congrArg Neg.neg (secondReverse.symm.trans zero)
          _ = 0 := by ring1

/-- The matched pair uses the original candidate's replacement coordinates. -/
private theorem RecoveryBankMatch.pair_new_areas {faces : List CoordinateTriangle}
    {first last : Canonical} (index : Fin (recoveryCandidates faces first last).length)
    (seam : CyclicIndexedSeam faces) (direction : Bool) (matched : RecoveryBankMatch index seam direction) :
    let pair := RecoveryBankMatch.pair index seam direction matched
    coordinateTriangleArea pair.first pair.pair.left.opposite pair.pair.right.opposite =
        coordinateTriangleArea (recoveryCandidateAt index).first (recoveryCandidateAt index).pair.left.opposite
          (recoveryCandidateAt index).pair.right.opposite ∧
      coordinateTriangleArea pair.pair.left.opposite pair.last pair.pair.right.opposite =
        coordinateTriangleArea (recoveryCandidateAt index).pair.left.opposite (recoveryCandidateAt index).last
          (recoveryCandidateAt index).pair.right.opposite := by
  cases direction <;> exact ⟨rfl, rfl⟩

/-- The exact matched selected pair has nonzero replacement-face areas.

The ready evidence and target equality belong to the selected original
candidate, while the result uses the pair constructed from its actual bank hit.
-/
theorem RecoveryBankScan.Selection.recovered_new_areas_ne_zero
    {faces : List CoordinateTriangle} {first last : Canonical}
    {seams : List (CyclicIndexedSeam faces)}
    {indices : List (Fin (recoveryCandidates faces first last).length)}
    {scan : RecoveryBankScan seams indices} (selection : scan.Selection)
    (oldReady : selection.visit.attempt.candidate.checked.Ready)
    (same : (selection.visit.attempt.candidate.pair.left.opposite = first ∧
        selection.visit.attempt.candidate.pair.right.opposite = last) ∨
      (selection.visit.attempt.candidate.pair.left.opposite = last ∧
        selection.visit.attempt.candidate.pair.right.opposite = first)) :
    coordinateTriangleArea selection.pair.first selection.pair.pair.left.opposite
        selection.pair.pair.right.opposite ≠ 0 ∧
      coordinateTriangleArea selection.pair.pair.left.opposite selection.pair.last
        selection.pair.pair.right.opposite ≠ 0 := by
  have areas := selection.visit.attempt.candidate.checked.recovered_new_areas_ne_zero oldReady same
  rw [selection.visit.candidate_eq] at areas
  have pairAreas := RecoveryBankMatch.pair_new_areas selection.index _ selection.hit.2 selection.matched
  change coordinateTriangleArea selection.pair.first selection.pair.pair.left.opposite
      selection.pair.pair.right.opposite = _ ∧
    coordinateTriangleArea selection.pair.pair.left.opposite selection.pair.last
      selection.pair.pair.right.opposite = _ at pairAreas
  rw [pairAreas.1, pairAreas.2]
  exact areas

/-- The inserted cyclic seam occupies two distinct actual face indices.

The earlier and later indices come from the original ordered edge pair; this
holds even if the replacement face values or their coordinates coincide.
-/
theorem IndexedSeamPair.insertedCyclicSeam_faces_distinct {faces : List CoordinateTriangle}
    (pair : IndexedSeamPair faces) :
    pair.insertedCyclicSeam.first.val.source ≠ pair.insertedCyclicSeam.second.val.source := by
  change pair.flippedLeftIndex ≠ pair.flippedRightIndex
  intro same
  have positions : pair.seam.val.2.source.val < pair.seam.val.1.source.val := by
    rw [← pair.leftIndex, ← pair.rightIndex]
    exact pair.pair.faceIndices_lt
  apply Nat.ne_of_lt positions
  have values := congrArg Fin.val same
  change pair.seam.val.2.source.val = pair.seam.val.1.source.val at values
  exact values

/-- The actual inserted seam slots read the two replacement-face areas.

The input conditions concern the ordered replacement coordinates, and the
result reads the faces at the seam's own retained indices in the flipped list.
-/
theorem IndexedSeamPair.insertedCyclicSeam_areas_ne_zero {faces : List CoordinateTriangle}
    (pair : IndexedSeamPair faces)
    (areas : coordinateTriangleArea pair.first pair.pair.left.opposite pair.pair.right.opposite ≠ 0 ∧
      coordinateTriangleArea pair.pair.left.opposite pair.last pair.pair.right.opposite ≠ 0) :
    coordinateTriangleArea (pair.pair.flippedFaces.get pair.insertedCyclicSeam.first.val.source).first
        (pair.pair.flippedFaces.get pair.insertedCyclicSeam.first.val.source).second
        (pair.pair.flippedFaces.get pair.insertedCyclicSeam.first.val.source).third ≠ 0 ∧
      coordinateTriangleArea (pair.pair.flippedFaces.get pair.insertedCyclicSeam.second.val.source).first
        (pair.pair.flippedFaces.get pair.insertedCyclicSeam.second.val.source).second
        (pair.pair.flippedFaces.get pair.insertedCyclicSeam.second.val.source).third ≠ 0 := by
  change coordinateTriangleArea (pair.pair.flippedFaces[pair.flippedLeftIndex.val]'pair.flippedLeftIndex.isLt).first
      (pair.pair.flippedFaces[pair.flippedLeftIndex.val]'pair.flippedLeftIndex.isLt).second
      (pair.pair.flippedFaces[pair.flippedLeftIndex.val]'pair.flippedLeftIndex.isLt).third ≠ 0 ∧
    coordinateTriangleArea (pair.pair.flippedFaces[pair.flippedRightIndex.val]'pair.flippedRightIndex.isLt).first
      (pair.pair.flippedFaces[pair.flippedRightIndex.val]'pair.flippedRightIndex.isLt).second
      (pair.pair.flippedFaces[pair.flippedRightIndex.val]'pair.flippedRightIndex.isLt).third ≠ 0
  rw [pair.flippedLeft_face, pair.flippedRight_face]
  exact areas

/-- Both actual seam face occurrences have nonzero signed areas and distinct indices.

The areas are read from the same face list and indices retained by the seam.
-/
abbrev CyclicIndexedSeam.FaceGeometry {faces : List CoordinateTriangle} (seam : CyclicIndexedSeam faces) : Prop :=
  coordinateTriangleArea (faces.get seam.first.val.source).first (faces.get seam.first.val.source).second
      (faces.get seam.first.val.source).third ≠ 0 ∧
    coordinateTriangleArea (faces.get seam.second.val.source).first (faces.get seam.second.val.source).second
      (faces.get seam.second.val.source).third ≠ 0 ∧ seam.first.val.source ≠ seam.second.val.source

/-- A recovered selected bank pair supplies geometry for its exact inserted seam. -/
theorem RecoveryBankScan.Selection.recovered_inserted_geometry
    {faces : List CoordinateTriangle} {first last : Canonical}
    {seams : List (CyclicIndexedSeam faces)}
    {indices : List (Fin (recoveryCandidates faces first last).length)}
    {scan : RecoveryBankScan seams indices} (selection : scan.Selection)
    (oldReady : selection.visit.attempt.candidate.checked.Ready)
    (same : (selection.visit.attempt.candidate.pair.left.opposite = first ∧
        selection.visit.attempt.candidate.pair.right.opposite = last) ∨
      (selection.visit.attempt.candidate.pair.left.opposite = last ∧
        selection.visit.attempt.candidate.pair.right.opposite = first)) :
    selection.pair.insertedCyclicSeam.FaceGeometry := by
  have areas := selection.pair.insertedCyclicSeam_areas_ne_zero
    (selection.recovered_new_areas_ne_zero oldReady same)
  exact ⟨areas.1, areas.2, selection.pair.insertedCyclicSeam_faces_distinct⟩

/-- Geometry of the actual protected seed retained by a recovered run.

Clear steps follow their retained continuation; at recovery the predicate reads
the protected seed in its actual orientation and flipped face list.
-/
@[expose] def RecoveryBankIteration.RecoveredSeed.FaceGeometry
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {first last : Canonical} : {fuel : Nat} → {faces : List CoordinateTriangle} →
    {previous : Refinement triangle faces} → {bank : retained.CurrentBank faces} →
    (run : RecoveryBankIteration retained first last fuel faces previous bank) → run.RecoveredSeed → Prop
  | _, _, _, _, .zero _, seed => nomatch seed
  | _, _, _, _, .limit _, seed => nomatch seed
  | _, _, _, _, .exhausted .., seed => nomatch seed
  | _, _, _, _, .recovered .., seed =>
    match seed with
    | .inl seed => seed.val.val.FaceGeometry
    | .inr seed => seed.val.val.FaceGeometry
  | _, _, _, _, .clear _ _ _ _ _ _ _ _ _ next, seed => seed.FaceGeometry next

/-- Every retained recovered seed has two nonzero-area, distinct face occurrences.

The proof follows clear steps to the actual recovered selection and transports
the selected flip's geometry through the retained inserted-seam equality.
-/
theorem RecoveryBankIteration.RecoveredSeed.faceGeometry
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {first last : Canonical} : {fuel : Nat} → {faces : List CoordinateTriangle} →
    {previous : Refinement triangle faces} → {bank : retained.CurrentBank faces} →
    (run : RecoveryBankIteration retained first last fuel faces previous bank) →
    (seed : run.RecoveredSeed) → seed.FaceGeometry run
  | _, _, _, _, .zero _, seed => nomatch seed
  | _, _, _, _, .limit _, seed => nomatch seed
  | _, _, _, _, .exhausted .., seed => nomatch seed
  | _, _, _, _, .recovered _ _ selection oldReady same _ _ _, seed => by
    cases seed with
    | inl seed =>
      change seed.val.val.FaceGeometry
      rw [seed.property.1]
      exact selection.recovered_inserted_geometry oldReady same
    | inr seed =>
      change seed.val.val.FaceGeometry
      rw [seed.property.1]
      exact selection.recovered_inserted_geometry oldReady same
  | _, _, _, _, .clear _ _ _ _ _ _ _ _ _ next, seed => seed.faceGeometry next

end Purelib.Geometry.Triangles.BoxRefinement
