module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim
public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.UniformBracket

/-! # Opposing face certificates for an ambient trim on an implicit graph -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimCell

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)

variable {equation trim : Sparse Rational 3} {box : Box} {normal axis : Fin 3}
variable {patch : Patch equation box normal} {heights : Bool → Bounds}

/-- Keep one complete face transverse to the trim axis, with a proposed normal bracket. -/
public def faceRegion (box : Box) (normal axis : Fin 3) (upper : Bool) (height : Bounds) : Box :=
  (box.face axis upper).withAxis normal height

/-- The proposed face interval lies in the original chart when its normal bracket does. -/
public theorem faceRegion_refines {upper : Bool} {height : Bounds}
    (within : height.Refines (box.axis normal)) : (faceRegion box normal axis upper height).Refines box := by
  intro coordinate
  unfold faceRegion
  by_cases normalAxis : coordinate = normal
  · subst coordinate
    rewrite [Box.withAxis_same]
    exact within
  · rewrite [Box.withAxis_other _ _ _ _ normalAxis]
    let side := box.face axis upper
    have endpoints (high : Bool) : side.Contains (fun i => side.endpoint i high) :=
      fun i => side.endpoint_contains i high
    have lower := ((box.face_contains_iff axis upper _).mp (endpoints false)).1 coordinate
    have upperBound := ((box.face_contains_iff axis upper _).mp (endpoints true)).1 coordinate
    dsimp only at lower upperBound
    rewrite [Box.endpoint_lower] at lower
    rewrite [Box.endpoint_upper] at upperBound
    exact ⟨lower.1, upperBound.2⟩

set_option genInjectivity false in
/-- The computed signed slope and both original graph and trim face observations.

The candidate intervals enclose the normal coordinate independently on
each of the two original trim faces. The transverse coordinate retained
in each face still runs over its whole original interval.
-/
public structure Tests (patch : Patch equation box normal) (trim : Sparse Rational 3)
    (axis : Fin 3) (heights : Bool → Bounds) where
  /-- The trim axis is a coordinate of the parent graph's base. -/
  transverse : axis ≠ normal
  /-- The retained whole-chart secant enclosure of the trimming polynomial. -/
  secants : SecantRanges trim box
  /-- The lower trim face's two original normal signs. -/
  lowerGraph : UniformBracket.Tests equation box (faceRegion box normal axis false (heights false)) normal
  /-- The upper trim face's two original normal signs. -/
  upperGraph : UniformBracket.Tests equation box (faceRegion box normal axis true (heights true)) normal
  /-- The original trim enclosure on the whole proposed lower graph face. -/
  lowerTrim : ValueRange trim (faceRegion box normal axis false (heights false))
  /-- The original trim enclosure on the whole proposed upper graph face. -/
  upperTrim : ValueRange trim (faceRegion box normal axis true (heights true))

/-- Compute the actual graph and trim observations for the two proposed original sides. -/
public def Tests.ofHeights (patch : Patch equation box normal) (trim : Sparse Rational 3)
    (axis : Fin 3) (transverse : axis ≠ normal) (heights : Bool → Bounds)
    (within : ∀ side, (heights side).Refines (box.axis normal)) : Tests patch trim axis heights :=
  let lower := faceRegion box normal axis false (heights false)
  let upper := faceRegion box normal axis true (heights true)
  ⟨transverse, SecantRanges.ofEquation trim box,
    UniformBracket.Tests.ofRegion equation normal (region := lower) (faceRegion_refines (within false)),
    UniformBracket.Tests.ofRegion equation normal (region := upper) (faceRegion_refines (within true)),
    ValueRange.ofEquation trim lower, ValueRange.ofEquation trim upper⟩

/-- Select the cached normal observations on the original trim side. -/
public def Tests.graphFace (tests : Tests patch trim axis heights) (upper : Bool) :
    UniformBracket.Tests equation box (faceRegion box normal axis upper (heights upper)) normal :=
  match upper with
  | false => tests.lowerGraph
  | true => tests.upperGraph

/-- Select the original trimming observation on the whole certified side. -/
public def Tests.trimFace (tests : Tests patch trim axis heights) (upper : Bool) :
    ValueRange trim (faceRegion box normal axis upper (heights upper)) :=
  match upper with
  | false => tests.lowerTrim
  | true => tests.upperTrim

set_option genInjectivity false in
/-- A whole graph cell crosses the trim from one certified face sign to the other.

The strict slope selects the trim direction at every original slice.
Each face certificate uses that same parent equation and encloses the
corresponding original graph root at all values of the remaining coordinate.
-/
public structure Crossing (tests : Tests patch trim axis heights) where
  /-- The retained orientation of the trim on the graph. -/
  direction : StrictSign (patch.trimSlopeRange tests.secants axis)
  /-- The original equation is bracketed over both complete sides. -/
  graphs (upper : Bool) : patch.UniformBracket (faceRegion box normal axis upper (heights upper))
  /-- Both face certificates retain the tests used by the checker. -/
  graphTests_eq (upper : Bool) : (graphs upper).tests = tests.graphFace upper
  /-- The trim sign of each original side agrees with the strict common direction. -/
  signs (upper : Bool) : PatchTests.FaceSign direction upper (tests.trimFace upper).range

set_option genInjectivity false in
/-- The outcome of checking the selected slope and both original face brackets and signs. -/
public inductive Outcome (tests : Tests patch trim axis heights) where
  /-- Both entire sides bracket the original trim in the retained slope direction. -/
  | crossed (saved : Crossing tests)
  /-- The actual signed slope enclosure still allows zero. -/
  | unresolvedSlope (possible : (patch.trimSlopeRange tests.secants axis).Contains 0)
  /-- A retained graph normal-face test fails on the specified trim side. -/
  | unresolvedGraph (side normalSide : Bool)
      (unpaid : ¬ PatchTests.FaceSign patch.orientation normalSide ((tests.graphFace side).face normalSide).range)
  /-- A whole-face trim range does not certify the required side of the trim. -/
  | unresolvedTrim (direction : StrictSign (patch.trimSlopeRange tests.secants axis)) (side : Bool)
      (unpaid : ¬ PatchTests.FaceSign direction side (tests.trimFace side).range)

/-- Verify the retained candidates without changing the original chart or the trim equation. -/
public def Tests.check (tests : Tests patch trim axis heights) : Outcome tests :=
  match StrictSign.check (patch.trimSlopeRange tests.secants axis) with
  | .possible possible => .unresolvedSlope possible
  | .signed direction =>
    match (tests.graphFace false).check patch with
    | .unresolved side unpaid => .unresolvedGraph false side unpaid
    | .ready lower lowerOriginal =>
      match (tests.graphFace true).check patch with
      | .unresolved side unpaid => .unresolvedGraph true side unpaid
      | .ready upper upperOriginal =>
        if lowerSign : PatchTests.FaceSign direction false (tests.trimFace false).range then
          if upperSign : PatchTests.FaceSign direction true (tests.trimFace true).range then
            .crossed
              { direction
                graphs := fun side => match side with
                  | false => lower
                  | true => upper
                graphTests_eq := fun side => match side with
                  | false => lowerOriginal
                  | true => upperOriginal
                signs := fun side => match side with
                  | false => lowerSign
                  | true => upperSign }
          else .unresolvedTrim direction true upperSign
        else .unresolvedTrim direction false lowerSign

/-- The signed trim range encloses every common finite original face-clock observation. -/
public theorem Crossing.trim_contains {tests : Tests patch trim axis heights}
    (saved : Crossing tests) (upper : Bool) {anchor : Fin 3 → Rational}
    (inside : (faceRegion box normal axis upper (heights upper)).Contains anchor) (depth : Nat)
    {time : Rational} (retained : ((saved.graphs upper).sharedBracketAt inside depth).val.interval.Contains time) :
    let original := (saved.graphs upper).tests.refines.contains inside
    let fiber := patch.fiber (patch.project anchor) (patch.project_inside original)
    (tests.trimFace upper).range.Contains (trim.eval (fiber.point time)) :=
  (saved.graphs upper).sharedBracketAt_contains (tests.trimFace upper) inside depth retained

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimCell
