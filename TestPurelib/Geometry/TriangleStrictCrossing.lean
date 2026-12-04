module

import Purelib.Geometry.Triangles.BoxRefinement.StrictCrossing
meta import Purelib.Geometry.Triangles.BoxRefinement.StrictCrossing
meta import Purelib.Data.Rat.Fraction.Arithmetic

/-! Ordinary-import checks for strict candidates on retained attempts. -/

namespace TestPurelib.Geometry.TriangleStrictCrossing

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Data.Rat.Interval

/-- A strict parameter gives a strict scalar reading between distinct endpoints. -/
example {first last time : Rational} (distinct : first ≠ last)
    (positive : 0 < time) (below : time < 1) :
    min first last < (1 - time) * first + time * last ∧
      (1 - time) * first + time * last < max first last :=
  DiagonalCrossing.scalar_strict_inside distinct positive below

/-- A scalar strictly between increasing endpoints yields a strict segment parameter. -/
example : 0 < ConvexCombination.segmentParameter 0 2 1 ∧
    ConvexCombination.segmentParameter 0 2 1 < 1 :=
  DiagonalCrossing.strict_segment_parameter 0 2 1 (by decide)

/-- A scalar strictly between decreasing endpoints yields a strict segment parameter. -/
example : 0 < ConvexCombination.segmentParameter 2 0 1 ∧
    ConvexCombination.segmentParameter 2 0 1 < 1 :=
  DiagonalCrossing.strict_segment_parameter 2 0 1 (by decide)

/-- Classify the midpoint candidate and retain the underlying intersection. -/
private def midpointTag (a b c d : Canonical) : Nat :=
  let work := DiagonalCrossing.attempt a b c d
  match work.strictMidpoint work.intersection with
  | .crossing _ _ => 0
  | .excluded _ => 1
  | .unresolved _ => 2

/- Parallel separation, common midpoints, endpoint contact and a nonparallel crossing. -/
/-- info: [1, 0, 2, 0, 0, 1, 0] -/
#guard_msgs in
#eval [midpointTag ⟨0, 0⟩ ⟨0, 1⟩ ⟨1, 0⟩ ⟨1, 1⟩,
  midpointTag ⟨0, 0⟩ ⟨1, 0⟩ ⟨2, 0⟩ ⟨1, 0⟩,
  midpointTag ⟨0, 0⟩ ⟨1, 0⟩ ⟨1, 0⟩ ⟨2, 0⟩,
  midpointTag ⟨0, 0⟩ ⟨0, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩,
  midpointTag ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩,
  midpointTag ⟨0, 0⟩ ⟨1, 0⟩ ⟨0, 0⟩ ⟨1, 0⟩,
  midpointTag ⟨0, 0⟩ ⟨1, -1⟩ ⟨2, 0⟩ ⟨1, 1⟩]

/-- Classify the midpoint and endpoint probes on the original retained intersection. -/
private def searchTag (a b c d : Canonical) : Nat :=
  let work := DiagonalCrossing.attempt a b c d
  match work.strictEndpointSearch work.intersection with
  | .crossing _ _ => 0
  | .excluded _ => 1
  | .unresolved _ => 2

/- The endpoint-only case remains unresolved. -/
/-- info: [1, 0, 2, 0, 0, 0, 1, 0, 0] -/
#guard_msgs in
#eval [searchTag ⟨0, 0⟩ ⟨0, 1⟩ ⟨1, 0⟩ ⟨1, 1⟩,
  searchTag ⟨0, 0⟩ ⟨1, 0⟩ ⟨2, 0⟩ ⟨3, 0⟩,
  searchTag ⟨0, 0⟩ ⟨1, 0⟩ ⟨1, 0⟩ ⟨2, 0⟩,
  searchTag ⟨0, 0⟩ ⟨0, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩,
  searchTag ⟨1 / 4, 0⟩ ⟨0, 0⟩ ⟨1 / 4, 0⟩ ⟨1, 0⟩,
  searchTag ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩,
  searchTag ⟨0, 0⟩ ⟨1, 0⟩ ⟨0, 0⟩ ⟨1, 0⟩,
  searchTag ⟨0, 0⟩ ⟨1, -1⟩ ⟨2, 0⟩ ⟨1, 1⟩,
  searchTag ⟨0, 0⟩ ⟨9, 0⟩ ⟨10, 0⟩ ⟨11, 0⟩]

/-- A progress preparation supplies the same cached attempt and intersection to the search. -/
example {faces : List Purelib.Topology.Mesh.CoordinateTriangulation.CoordinateTriangle}
    {first last : Canonical} {candidate : RecoveryCandidate faces first last}
    (prepared : candidate.ProgressPreparation) :
    DiagonalCrossing.StrictDecision prepared.attempt :=
  prepared.attempt.strictEndpointSearch prepared.result

/-- Inspect the certified coordinate-separation result on the retained intersection. -/
private def separatedTag (a b c d : Canonical) : Nat :=
  let work := DiagonalCrossing.attempt a b c d
  match work.strictSeparated work.intersection with
  | .crossing _ _ => 0
  | .excluded _ => 1
  | .unresolved _ => 2

/- Endpoint contact is excluded under reversals, segment exchange and collapsed endpoints. -/
/-- info: [1, 1, 1, 1, 1, 1, 0, 0, 1, 0] -/
#guard_msgs in
#eval [separatedTag ⟨0, 0⟩ ⟨1, 0⟩ ⟨1, 0⟩ ⟨2, 0⟩,
  separatedTag ⟨1, 0⟩ ⟨1, 0⟩ ⟨0, 0⟩ ⟨2, 0⟩,
  separatedTag ⟨1, 0⟩ ⟨2, 0⟩ ⟨0, 0⟩ ⟨1, 0⟩,
  separatedTag ⟨2, 0⟩ ⟨0, 0⟩ ⟨1, 0⟩ ⟨1, 0⟩,
  separatedTag ⟨0, 0⟩ ⟨0, 1⟩ ⟨0, 1⟩ ⟨0, 2⟩,
  separatedTag ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨1, 0⟩,
  separatedTag ⟨1 / 4, 0⟩ ⟨0, 0⟩ ⟨1 / 4, 0⟩ ⟨1, 0⟩,
  separatedTag ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩,
  separatedTag ⟨0, 0⟩ ⟨1, 0⟩ ⟨0, 0⟩ ⟨1, 0⟩,
  separatedTag ⟨0, 0⟩ ⟨1, -1⟩ ⟨2, 0⟩ ⟨1, 1⟩]

/-- Read the collapsed-segment classification of the original retained intersection. -/
private def collapsedTag (a b c d : Canonical) : Nat :=
  let work := DiagonalCrossing.attempt a b c d
  match work.strictCollapsed work.intersection with
  | .crossing _ _ => 0
  | .excluded _ => 1
  | .unresolved _ => 2

/- Both collapsed points and each segment order retain their strict or excluded result. -/
/-- info: [0, 1, 0, 1, 1, 0, 1, 1, 0] -/
#guard_msgs in
#eval [collapsedTag ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩,
  collapsedTag ⟨0, 0⟩ ⟨1, 0⟩ ⟨0, 0⟩ ⟨1, 0⟩,
  collapsedTag ⟨1 / 4, 0⟩ ⟨0, 0⟩ ⟨1 / 4, 0⟩ ⟨1, 0⟩,
  collapsedTag ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨1, 0⟩,
  collapsedTag ⟨2, 0⟩ ⟨0, 0⟩ ⟨2, 0⟩ ⟨1, 0⟩,
  collapsedTag ⟨0, 0⟩ ⟨1 / 4, 0⟩ ⟨1, 0⟩ ⟨1 / 4, 0⟩,
  collapsedTag ⟨0, 0⟩ ⟨0, 0⟩ ⟨1, 0⟩ ⟨0, 0⟩,
  collapsedTag ⟨0, 0⟩ ⟨2, 0⟩ ⟨1, 0⟩ ⟨2, 0⟩,
  collapsedTag ⟨0, 0⟩ ⟨1, -1⟩ ⟨2, 0⟩ ⟨1, 1⟩]

/-- A prepared recovery attempt with a collapsed target is always classified. -/
example {faces : List Purelib.Topology.Mesh.CoordinateTriangulation.CoordinateTriangle}
    {first last : Canonical} {candidate : RecoveryCandidate faces first last}
    (prepared : candidate.ProgressPreparation) (same : first = last) :
    (prepared.attempt.strictCollapsed prepared.result).Resolved :=
  prepared.attempt.strictCollapsed_first_resolved prepared.result same

/- Vertical and reversed vertical segments exercise the other coordinate's uniqueness. -/
/-- info: [0, 1, 0, 1] -/
#guard_msgs in
#eval [collapsedTag ⟨0, 1 / 4⟩ ⟨0, 0⟩ ⟨0, 1 / 4⟩ ⟨0, 1⟩,
  collapsedTag ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 1⟩,
  collapsedTag ⟨0, 1⟩ ⟨0, 1 / 4⟩ ⟨0, 0⟩ ⟨0, 1 / 4⟩,
  collapsedTag ⟨0, 1⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩]

/-- Read the exact original parameters of a collinear open-overlap witness. -/
private def projectedOverlap : Option (Rational × Rational) :=
  let work := DiagonalCrossing.attempt ⟨0, 0⟩ ⟨1, 1⟩ ⟨2, 2⟩ ⟨3, 3⟩
  match work.strictCollinear work.intersection false
      (by rw [work.parameters.denominator_eq, work.parameters.vectors_eq.1, work.parameters.vectors_eq.2.1]
          change (2 : Rational) * 2 - 2 * 2 = 0
          decide)
      (by rw [work.parameters.vectors_eq.2.2, work.parameters.vectors_eq.1]
          change (1 : Rational) * 2 - 2 * 1 = 0
          decide)
      (by decide) (by decide) with
  | .crossing value _ => some (value.firstTime, value.secondTime)
  | .excluded _ => none
  | .unresolved _ => none

/- The intersection midpoint is 3/2 on both coordinates. -/
/-- info: true -/
#guard_msgs in
#eval projectedOverlap == some (3 / 4, 1 / 4)

/-- Test endpoint contact through the same retained collinear classifier. -/
private def projectedContact : Bool :=
  let work := DiagonalCrossing.attempt ⟨0, 0⟩ ⟨1, 1⟩ ⟨1, 1⟩ ⟨2, 2⟩
  match work.strictCollinear work.intersection false
      (by rw [work.parameters.denominator_eq, work.parameters.vectors_eq.1, work.parameters.vectors_eq.2.1]
          change (1 : Rational) * 1 - 1 * 1 = 0
          decide)
      (by rw [work.parameters.vectors_eq.2.2, work.parameters.vectors_eq.1]
          change (1 : Rational) * 1 - 1 * 1 = 0
          decide)
      (by decide) (by decide) with
  | .excluded _ => true
  | _ => false

/-- info: true -/
#guard_msgs in
#eval projectedContact

/-- Read the complete strict decision on the original retained attempt. -/
private def completeTag (a b c d : Canonical) : Nat :=
  let work := DiagonalCrossing.attempt a b c d
  match work.strictComplete work.intersection with
  | ⟨.crossing _ _, _⟩ => 0
  | ⟨.excluded _, _⟩ => 1
  | ⟨.unresolved _, impossible⟩ => impossible.elim

/- Separation, overlap, contact, identical, collapsed, crossing and vertical cases. -/
/-- info: [1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1] -/
#guard_msgs in
#eval [completeTag ⟨0, 0⟩ ⟨0, 1⟩ ⟨1, 0⟩ ⟨1, 1⟩,
  completeTag ⟨0, 0⟩ ⟨1, 0⟩ ⟨2, 0⟩ ⟨3, 0⟩,
  completeTag ⟨0, 0⟩ ⟨1, 0⟩ ⟨1, 0⟩ ⟨2, 0⟩,
  completeTag ⟨0, 0⟩ ⟨0, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩,
  completeTag ⟨1 / 4, 0⟩ ⟨0, 0⟩ ⟨1 / 4, 0⟩ ⟨1, 0⟩,
  completeTag ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨1, 0⟩,
  completeTag ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩,
  completeTag ⟨0, 0⟩ ⟨1, 0⟩ ⟨0, 0⟩ ⟨1, 0⟩,
  completeTag ⟨0, 0⟩ ⟨1, -1⟩ ⟨2, 0⟩ ⟨1, 1⟩,
  completeTag ⟨0, 0⟩ ⟨0, 1⟩ ⟨0, 2⟩ ⟨0, 3⟩,
  completeTag ⟨0, 2⟩ ⟨0, 3⟩ ⟨0, 0⟩ ⟨0, 1⟩,
  completeTag ⟨0, 0⟩ ⟨0, 1⟩ ⟨0, 1⟩ ⟨0, 2⟩]

/-- Run the complete decision on an actual selected recovery candidate's retained progress. -/
private def preparedCompleteTag (first last : Canonical) : Nat :=
  let faces : List Purelib.Topology.Mesh.CoordinateTriangulation.CoordinateTriangle :=
    [⟨⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩, ⟨⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩⟩]
  match locateRecovery (recoveryCandidates faces first last) with
  | .exhausted _ => 3
  | .found location =>
    let prepared := location.selected.prepareProgress
    match prepared.attempt.strictComplete prepared.result with
    | ⟨.crossing _ _, _⟩ => 0
    | ⟨.excluded _, _⟩ => 1
    | ⟨.unresolved _, impossible⟩ => impossible.elim

/- The old collinear uncertainty is resolved using the actual cached preparation. -/
/-- info: 0 -/
#guard_msgs in
#eval preparedCompleteTag ⟨1 / 4, 1 / 4⟩ ⟨3 / 4, 3 / 4⟩

/-- Read the exact original parameters of a vertically projected overlap witness. -/
private def verticalOverlap : Option (Rational × Rational) :=
  let work := DiagonalCrossing.attempt ⟨0, 0⟩ ⟨0, 1⟩ ⟨0, 2⟩ ⟨0, 3⟩
  match work.strictCollinear work.intersection true
      (by rw [work.parameters.denominator_eq, work.parameters.vectors_eq.1, work.parameters.vectors_eq.2.1]
          change (0 : Rational) * 2 - 0 * 2 = 0
          decide)
      (by rw [work.parameters.vectors_eq.2.2, work.parameters.vectors_eq.1]
          change (0 : Rational) * 2 - 0 * 1 = 0
          decide)
      (by decide) (by decide) with
  | .crossing value _ => some (value.firstTime, value.secondTime)
  | .excluded _ => none
  | .unresolved _ => none

/-- info: true -/
#guard_msgs in
#eval verticalOverlap == some (3 / 4, 1 / 4)

end TestPurelib.Geometry.TriangleStrictCrossing
