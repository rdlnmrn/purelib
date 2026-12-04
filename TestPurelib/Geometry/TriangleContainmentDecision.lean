module

import Purelib.Geometry.Triangles.Containment.Decision
meta import Purelib.Geometry.Triangles.Containment.Decision

/-! Ordinary-import clients of the original triangle's barycentric decision. -/

namespace TestPurelib.Geometry.TriangleContainmentDecision

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Triangles
open Purelib.Geometry.Triangles.LiesOnTriangle
open Purelib.Geometry.Triangles.Crossing (side)
open Purelib.Geometry.Plane.Point

/-- Original signed-area quotients retain the full witness for any nondegenerate member. -/
example (point first second third : Point Rational)
    (nonzero : side third first second ≠ 0) (member : LiesOnTriangle point first second third) :
    let a := side point second third / side third first second
    let b := side point third first / side third first second
    let c := side point first second / side third first second
    0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
      Affine.affineCombinationThree a first b second c third = point :=
  candidate_valid point first second third nonzero member

/-- Read the computed weights of a query in the positively oriented unit triangle. -/
private def positive (point : Point Rational) : Option (Rational × Rational × Rational) :=
  match decideNondegenerate point ⟨0, 0⟩ ⟨1, 0⟩ ⟨0, 1⟩ (by decide) with
  | .inside weights => some (weights.firstWeight, weights.secondWeight, weights.thirdWeight)
  | .outside _ => none

/-- Read the computed weights of the same triangle in reverse orientation. -/
private def negative (point : Point Rational) : Option (Rational × Rational × Rational) :=
  match decideNondegenerate point ⟨0, 0⟩ ⟨0, 1⟩ ⟨1, 0⟩ (by decide) with
  | .inside weights => some (weights.firstWeight, weights.secondWeight, weights.thirdWeight)
  | .outside _ => none

/-- Both orientations retain the original vertex weights, including edge and vertex cases. -/
private def checks : List Bool :=
  [positive ⟨1 / 4, 1 / 2⟩ == some (1 / 4, 1 / 4, 1 / 2),
   negative ⟨1 / 4, 1 / 2⟩ == some (1 / 4, 1 / 2, 1 / 4),
   positive ⟨1 / 2, 1 / 2⟩ == some (0, 1 / 2, 1 / 2),
   negative ⟨0, 0⟩ == some (1, 0, 0),
   (positive ⟨1, 1⟩).isNone, (negative ⟨1, 1⟩).isNone]

/-- info: [true, true, true, true, true, true] -/
#guard_msgs in
#eval checks

/-- The negative branch of an arbitrary original decision really rejects membership. -/
example (point first second third : Point Rational)
    (decision : Decision point first second third) :
    LiesOnTriangle point first second third ∨ ¬ LiesOnTriangle point first second third := by
  cases decision with
  | inside weights => exact Or.inl weights.contains
  | outside reject => exact Or.inr reject

/-- Read the actual computed weights for an arbitrary original triangle. -/
private def weights (point first second third : Point Rational) : Option (Rational × Rational × Rational) :=
  match decideMembership point first second third with
  | .inside result => some (result.firstWeight, result.secondWeight, result.thirdWeight)
  | .outside _ => none

/-- All six orders of a slanted collinear triangle accept the same segment point. -/
private def collinearOrders : List Bool :=
  let a : Point Rational := ⟨0, 0⟩
  let b : Point Rational := ⟨1, 1⟩
  let c : Point Rational := ⟨2, 2⟩
  let p : Point Rational := ⟨3 / 2, 3 / 2⟩
  [(weights p a b c).isSome, (weights p a c b).isSome,
   (weights p b a c).isSome, (weights p b c a).isSome,
   (weights p c a b).isSome, (weights p c b a).isSome]

/-- info: [true, true, true, true, true, true] -/
#guard_msgs in
#eval collinearOrders

/-- The zero-area branches retain edge weights and reject off-line and outside points. -/
private def degenerateChecks : List Bool :=
  [weights ⟨3 / 2, 3 / 2⟩ ⟨0, 0⟩ ⟨1, 1⟩ ⟨2, 2⟩ == some (1 / 4, 0, 3 / 4),
   (weights ⟨3, 3⟩ ⟨0, 0⟩ ⟨1, 1⟩ ⟨2, 2⟩).isNone,
   (weights ⟨1, 0⟩ ⟨0, 0⟩ ⟨1, 1⟩ ⟨2, 2⟩).isNone,
   weights ⟨2, 1⟩ ⟨2, 0⟩ ⟨2, 2⟩ ⟨2, 1⟩ == some (1 / 2, 1 / 2, 0),
   (weights ⟨3, 1⟩ ⟨2, 0⟩ ⟨2, 2⟩ ⟨2, 1⟩).isNone,
   weights ⟨2, 3⟩ ⟨2, 3⟩ ⟨2, 3⟩ ⟨2, 3⟩ == some (1, 0, 0),
   (weights ⟨2, 4⟩ ⟨2, 3⟩ ⟨2, 3⟩ ⟨2, 3⟩).isNone,
   (weights ⟨1, 1⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨2, 2⟩).isSome]

/-- info: [true, true, true, true, true, true, true, true] -/
#guard_msgs in
#eval degenerateChecks

/-- The unified procedure also retains both nondegenerate orientations and boundary cases. -/
private def unifiedChecks : List Bool :=
  [weights ⟨1 / 4, 1 / 2⟩ ⟨0, 0⟩ ⟨1, 0⟩ ⟨0, 1⟩ == some (1 / 4, 1 / 4, 1 / 2),
   weights ⟨1 / 4, 1 / 2⟩ ⟨0, 0⟩ ⟨0, 1⟩ ⟨1, 0⟩ == some (1 / 4, 1 / 2, 1 / 4),
   weights ⟨1 / 2, 1 / 2⟩ ⟨0, 0⟩ ⟨1, 0⟩ ⟨0, 1⟩ == some (0, 1 / 2, 1 / 2),
   weights ⟨0, 0⟩ ⟨0, 0⟩ ⟨1, 0⟩ ⟨0, 1⟩ == some (1, 0, 0),
   (weights ⟨1, 1⟩ ⟨0, 0⟩ ⟨1, 0⟩ ⟨0, 1⟩).isNone]

/-- info: [true, true, true, true, true] -/
#guard_msgs in
#eval unifiedChecks

/-- Arbitrary original inputs admit the same typed membership-or-rejection result. -/
example (point first second third : Point Rational) :
    LiesOnTriangle point first second third ∨ ¬ LiesOnTriangle point first second third := by
  cases decideMembership point first second third with
  | inside result => exact Or.inl result.contains
  | outside reject => exact Or.inr reject

end TestPurelib.Geometry.TriangleContainmentDecision
