module

public import Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange.Triple
public import Purelib.Topology.Knot.Braid.Artin
public import Purelib.Data.Fin.AdjacentTriple
import Purelib.Data.Fin.Bijection.Transposition
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Tactic.Ring

/-! # Signed adjacent readings of the two triple-tie resolutions

Both resolutions move the same middle reading inside its own owner.
They retain the same three pair certificates. The third reading lies
strictly outside the tied pair at every resolved event, which determines
the adjacent position in the triple block.
-/

namespace Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Coordinates.Rotation (rotate)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Rotation (Before interpolate crossingParameter)
open Purelib.Topology.Knot.Braid
open Purelib.Data.Fin
open Purelib.Data.Fin.Bijection

set_option genInjectivity false in
/-- The actual crossing of two displayed original owner readings in a pair window. -/
public structure ReadingEvent {first last : Rational} {left right : Box}
    (crossing : Crossing first last left right) (a b : Canonical) where
  /-- The actual first reading belongs to the original first owner. -/
  leftInside : left.Contains a
  /-- The actual second reading belongs to the original second owner. -/
  rightInside : right.Contains b
  /-- The literal exact rational crossing parameter of the two retained readings. -/
  time : Rational
  /-- The time is computed from those same owner readings. -/
  time_eq : time = crossingParameter first last a b

namespace ReadingEvent

variable {first last : Rational} {left right : Box} {crossing : Crossing first last left right}

/-- Compute the event time of the actual supplied pair of contained readings. -/
public def build (crossing : Crossing first last left right) {a b : Canonical}
    (leftInside : left.Contains a) (rightInside : right.Contains b) : ReadingEvent crossing a b :=
  ⟨leftInside, rightInside, crossingParameter first last a b, rfl⟩

/-- The two exact contained readings tie at their retained event time. -/
public theorem tie {a b : Canonical} (event : ReadingEvent crossing a b) :
    (rotate (interpolate first last event.time) a).re = (rotate (interpolate first last event.time) b).re :=
  (crossing.inversion.reading_eq_iff event.leftInside event.rightInside event.time).mpr event.time_eq

/-- The retained time reads in the original window of this same pair. -/
public theorem inside_window {a b : Canonical} (event : ReadingEvent crossing a b) :
    crossing.window.Contains event.time :=
  crossing.contains_tie event.leftInside event.rightInside event.tie

/-- The previously left reading remains left strictly before its exact event. -/
public theorem before {a b : Canonical} (event : ReadingEvent crossing a b) {time : Rational}
    (earlier : time < event.time) :
    (rotate (interpolate first last time) a).re < (rotate (interpolate first last time) b).re :=
  (crossing.inversion.order_at event.leftInside event.rightInside time).1 (earlier.trans_eq event.time_eq)

/-- The previously left reading lies to the right strictly after its exact event. -/
public theorem after {a b : Canonical} (event : ReadingEvent crossing a b) {time : Rational}
    (later : event.time < time) :
    (rotate (interpolate first last time) b).re < (rotate (interpolate first last time) a).re :=
  (crossing.inversion.order_at event.leftInside event.rightInside time).2 (event.time_eq.symm.trans_lt later)

/-- Read the sign of this event from its retained original pair. -/
public def sign {a b : Canonical} (_event : ReadingEvent crossing a b) : CrossingSign :=
  crossing.sign

/-- The sign of an exact reading event remains the retained original pair sign. -/
public theorem height {a b : Canonical} (event : ReadingEvent crossing a b) :
    let slope := interpolate first last event.time
    match crossing.sign with
    | .positive => (rotate slope a).im < (rotate slope b).im
    | .negative => (rotate slope b).im < (rotate slope a).im :=
  crossing.height_at_tie event.leftInside event.rightInside event.tie

/-- Two perturbed readings cannot collide anywhere in the rotating piece or its fixed-slope collars. -/
public theorem no_collision {a b : Canonical} (event : ReadingEvent crossing a b) (slope : Rational) :
    rotate slope a ≠ rotate slope b := by
  intro same
  have sameReal := congrArg Purelib.Data.Gaussian.Basic.Canonical.re same
  have sameHeight := congrArg Purelib.Data.Gaussian.Basic.Canonical.im same
  have strict := crossing.height_at_tie event.leftInside event.rightInside sameReal
  cases sign : crossing.sign with
  | positive =>
      rw [sign] at strict
      exact strict.2 (le_of_eq sameHeight.symm)
  | negative =>
      rw [sign] at strict
      exact strict.2 (le_of_eq sameHeight)

end ReadingEvent

namespace TripleTie

variable {first last : Rational} {left middle right : Box}

/-- The positive and negative extreme allowed horizontal offsets lie in the same original room. -/
public theorem offsets_fit (tie : TripleTie first last left middle right) :
    -tie.radius ≤ tie.radius ∧ 0 < tie.radius := by
  have negative := Arithmetic.neg_le_neg_direct tie.radius_positive.le
  rw [show -(0 : Rational) = 0 by ring1] at negative
  exact ⟨negative.trans tie.radius_positive.le, tie.radius_positive⟩

set_option genInjectivity false in
/-- The three original signed pair occurrences read with a single actual displaced middle reading. -/
public structure Resolution (tie : TripleTie first last left middle right) (offset : Rational) where
  /-- Every piece of the resolution uses the same permitted original offset. -/
  fits : -tie.radius ≤ offset ∧ offset ≤ tie.radius
  /-- This actual shift is nonzero. -/
  nonzero : offset ≠ 0
  /-- The original first pair, retaining the displaced middle reading. -/
  leftEvent : ReadingEvent tie.leftMiddle tie.leftReading.val (shiftReal tie.middleReading.val offset)
  /-- The original outer pair, retaining both unchanged readings. -/
  outerEvent : ReadingEvent tie.leftRight tie.leftReading.val tie.rightReading.val
  /-- The original final pair, retaining the same displaced middle reading. -/
  rightEvent : ReadingEvent tie.middleRight (shiftReal tie.middleReading.val offset) tie.rightReading.val

/-- Compute and retain the three actual pair cuts of the same original tied group. -/
public def resolve (tie : TripleTie first last left middle right) {offset : Rational}
    (fits : -tie.radius ≤ offset ∧ offset ≤ tie.radius) (nonzero : offset ≠ 0) :
    Resolution tie offset :=
  let shifted := tie.shifted_inside fits
  ⟨fits, nonzero, ReadingEvent.build tie.leftMiddle tie.leftReading.property shifted,
    ReadingEvent.build tie.leftRight tie.leftReading.property tie.rightReading.property,
    ReadingEvent.build tie.middleRight shifted tie.rightReading.property⟩

/-- Resolve the simultaneous tie by moving the middle reading to the left. -/
public def resolveLeft (tie : TripleTie first last left middle right) : Resolution tie (-tie.radius) :=
  let bound := tie.offsets_fit
  let negative := Arithmetic.neg_lt_neg_direct bound.2
  let paid : -tie.radius < 0 := by
    rw [show -(0 : Rational) = 0 by ring1] at negative
    exact negative
  tie.resolve ⟨le_rfl, bound.1⟩ paid.ne

/-- Resolve the simultaneous tie by moving the same middle reading to the right. -/
public def resolveRight (tie : TripleTie first last left middle right) : Resolution tie tie.radius :=
  tie.resolve ⟨tie.offsets_fit.1, le_rfl⟩ tie.radius_positive.ne'

/-- All intermediate offsets between the two resolutions fit the same original middle box. -/
public theorem between_offsets (tie : TripleTie first last left middle right) {fraction : Rational}
    (inside : 0 ≤ fraction ∧ fraction ≤ 1) :
    middle.Contains (shiftReal tie.middleReading.val (interpolate (-tie.radius) tie.radius fraction)) :=
  tie.shifted_inside (Box.coordinate_between
    (first := -tie.radius) (last := tie.radius)
    ⟨le_rfl, tie.offsets_fit.1⟩ ⟨tie.offsets_fit.1, le_rfl⟩ inside)

/-- The three active readings remain distinct at every rotation of any admitted middle reading. -/
public theorem rotated_readings_distinct (tie : TripleTie first last left middle right) (slope : Rational)
    {point : Canonical} (inside : middle.Contains point) :
    rotate slope tie.leftReading.val ≠ rotate slope point ∧
      rotate slope tie.leftReading.val ≠ rotate slope tie.rightReading.val ∧
      rotate slope point ≠ rotate slope tie.rightReading.val :=
  ⟨(ReadingEvent.build tie.leftMiddle tie.leftReading.property inside).no_collision slope,
    (ReadingEvent.build tie.leftRight tie.leftReading.property tie.rightReading.property).no_collision slope,
    (ReadingEvent.build tie.middleRight inside tie.rightReading.property).no_collision slope⟩

namespace Resolution

variable {tie : TripleTie first last left middle right} {offset : Rational}

/-- The actual insertion and removal collars have the same original endpoints as the unshifted change.

Their inner endpoints match the rotating piece at parameters zero and
one respectively. Both outer endpoints are the exact original reading.
-/
public theorem collar_endpoints (_resolution : Resolution tie offset) :
    rotate first (tie.collar offset 0) = rotate first tie.middleReading.val ∧
      rotate first (tie.collar offset 1) =
        rotate (interpolate first last 0) (shiftReal tie.middleReading.val offset) ∧
      rotate (interpolate first last 1) (shiftReal tie.middleReading.val offset) =
        rotate last (tie.collar offset 1) ∧
      rotate last (tie.collar offset 0) = rotate last tie.middleReading.val := by
  rw [tie.collar_zero, tie.collar_one, Box.Rotation.interpolate_zero, Box.Rotation.interpolate_one]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- No collar changes the corresponding strict endpoint order of the actual three readings. -/
public theorem collar_orders (resolution : Resolution tie offset) {fraction : Rational}
    (inside : 0 ≤ fraction ∧ fraction ≤ 1) :
    let point := tie.collar offset fraction
    (rotate first tie.leftReading.val).re < (rotate first point).re ∧
      (rotate first point).re < (rotate first tie.rightReading.val).re ∧
      (rotate last tie.rightReading.val).re < (rotate last point).re ∧
      (rotate last point).re < (rotate last tie.leftReading.val).re := by
  have middleInside := tie.collar_inside resolution.fits inside
  exact ⟨tie.leftMiddle.inversion.initial.readings tie.leftReading.property middleInside,
    tie.middleRight.inversion.initial.readings middleInside tie.rightReading.property,
    tie.middleRight.inversion.final.readings tie.rightReading.property middleInside,
    tie.leftMiddle.inversion.final.readings middleInside tie.leftReading.property⟩

/-- The actual left shift has event order left-middle, outer, middle-right. -/
public theorem negative_times (resolution : Resolution tie offset) (negative : offset < 0) :
    resolution.leftEvent.time < resolution.outerEvent.time ∧
      resolution.outerEvent.time < resolution.rightEvent.time := by
  have ordered := tie.negative_order negative resolution.fits
  rw [resolution.leftEvent.time_eq, resolution.outerEvent.time_eq, resolution.rightEvent.time_eq, tie.outer_time]
  exact ordered

/-- The actual right shift retains the reverse pair chronology. -/
public theorem positive_times (resolution : Resolution tie offset) (positive : 0 < offset) :
    resolution.rightEvent.time < resolution.outerEvent.time ∧
      resolution.outerEvent.time < resolution.leftEvent.time := by
  have ordered := tie.positive_order positive resolution.fits
  rw [resolution.leftEvent.time_eq, resolution.outerEvent.time_eq, resolution.rightEvent.time_eq, tie.outer_time]
  exact ordered

/-- A left shift makes each tied pair adjacent within the original three-readings block.

The third reading is on the right at the first and last events, and on the
left at the middle event. The signed height readbacks of the same pair
events produce the lower, upper, lower sequence.
-/
public theorem negative_neighbors (resolution : Resolution tie offset) (negative : offset < 0) :
    let startSlope := interpolate first last resolution.leftEvent.time
    let middleSlope := interpolate first last resolution.outerEvent.time
    let lastSlope := interpolate first last resolution.rightEvent.time
    (rotate startSlope tie.leftReading.val).re < (rotate startSlope tie.rightReading.val).re ∧
    (rotate middleSlope (shiftReal tie.middleReading.val offset)).re < (rotate middleSlope tie.leftReading.val).re ∧
    (rotate lastSlope tie.rightReading.val).re < (rotate lastSlope tie.leftReading.val).re := by
  have ordered := resolution.negative_times negative
  exact ⟨resolution.outerEvent.before ordered.1, resolution.leftEvent.after ordered.1,
    resolution.outerEvent.after ordered.2⟩

/-- A right shift yields the upper, lower, upper sequence of actual adjacent ties. -/
public theorem positive_neighbors (resolution : Resolution tie offset) (positive : 0 < offset) :
    let startSlope := interpolate first last resolution.rightEvent.time
    let middleSlope := interpolate first last resolution.outerEvent.time
    let lastSlope := interpolate first last resolution.leftEvent.time
    (rotate startSlope tie.leftReading.val).re < (rotate startSlope tie.rightReading.val).re ∧
    (rotate middleSlope tie.leftReading.val).re < (rotate middleSlope (shiftReal tie.middleReading.val offset)).re ∧
    (rotate lastSlope tie.rightReading.val).re < (rotate lastSlope tie.leftReading.val).re := by
  have ordered := resolution.positive_times positive
  exact ⟨resolution.outerEvent.before ordered.1, resolution.leftEvent.before ordered.2,
    resolution.outerEvent.after ordered.2⟩

/-- Read the three adjacent generators from the original ordered pair occurrences.

The surrounding exact frame supplies the first index of the triple block.
The signed generators keep each of the three original geometric signs.
-/
public def negativeWord (resolution : Resolution tie offset) {strands : Nat} (index : Fin (strands - 2))
    (_negative : offset < 0) : Word strands :=
  [Artin.Generator.lower index resolution.leftEvent.sign, Artin.Generator.upper index resolution.outerEvent.sign,
    Artin.Generator.lower index resolution.rightEvent.sign]

/-- Read the three generators in the opposite original pair chronology. -/
public def positiveWord (resolution : Resolution tie offset) {strands : Nat} (index : Fin (strands - 2))
    (_positive : 0 < offset) : Word strands :=
  [Artin.Generator.upper index resolution.rightEvent.sign, Artin.Generator.lower index resolution.outerEvent.sign,
    Artin.Generator.upper index resolution.leftEvent.sign]

end Resolution

/-- The two resolutions at the same original block are related by the signed Artin move.

Their opposite chronological orders retain exactly the same three original
pair occurrences. The common sign is derived from the same slope change,
and the original generators act on the same adjacent block positions.
-/
public theorem resolutions_artin (tie : TripleTie first last left middle right)
    {strands : Nat} (index : Fin (strands - 2))
    {negative positive : Rational} (leftResolution : Resolution tie negative)
    (rightResolution : Resolution tie positive) (leftShift : negative < 0) (rightShift : 0 < positive) :
    Artin.Equivalent (leftResolution.negativeWord index leftShift) (rightResolution.positiveWord index rightShift) := by
  unfold Resolution.negativeWord Resolution.positiveWord ReadingEvent.sign
  rw [← tie.same_sign.1, ← tie.same_sign.2]
  exact .step (Artin.Rewrite.artin [] [] index tie.leftMiddle.sign)

/-- Three alternating adjacent swaps exchange the outer positions and fix the rest. -/
private theorem reverseTriple {strands : Nat} (index : Fin (strands - 2)) (position : Fin strands) :
    Transposition.swapIndices (AdjacentTriple.tripleLeft index) (AdjacentTriple.tripleMiddle index)
        (Transposition.swapIndices (AdjacentTriple.tripleMiddle index) (AdjacentTriple.tripleRight index)
          (Transposition.swapIndices (AdjacentTriple.tripleLeft index) (AdjacentTriple.tripleMiddle index) position)) =
      Transposition.swapIndices (AdjacentTriple.tripleLeft index) (AdjacentTriple.tripleRight index) position := by
  let first := AdjacentTriple.tripleLeft index
  let middle := AdjacentTriple.tripleMiddle index
  let last := AdjacentTriple.tripleRight index
  have firstMiddle : first ≠ middle := AdjacentTriple.tripleLeft_ne_middle index
  have firstLast : first ≠ last := AdjacentTriple.tripleLeft_ne_right index
  have middleLast : middle ≠ last := AdjacentTriple.tripleMiddle_ne_right index
  change Transposition.swapIndices first middle
    (Transposition.swapIndices middle last (Transposition.swapIndices first middle position)) =
      Transposition.swapIndices first last position
  by_cases atFirst : position = first
  · rw [atFirst, Transposition.swapIndices_left, Transposition.swapIndices_left,
      Transposition.swapIndices_of_ne firstLast.symm middleLast.symm, Transposition.swapIndices_left]
  · by_cases atMiddle : position = middle
    · rw [atMiddle, Transposition.swapIndices_right first,
        Transposition.swapIndices_of_ne firstMiddle firstLast, Transposition.swapIndices_left,
        Transposition.swapIndices_of_ne firstMiddle.symm middleLast]
    · by_cases atLast : position = last
      · rw [atLast, Transposition.swapIndices_of_ne firstLast.symm middleLast.symm,
          Transposition.swapIndices_right middle, Transposition.swapIndices_right first,
          Transposition.swapIndices_right first]
      · rw [Transposition.swapIndices_of_ne atFirst atMiddle, Transposition.swapIndices_of_ne atMiddle atLast,
          Transposition.swapIndices_of_ne atFirst atMiddle, Transposition.swapIndices_of_ne atFirst atLast]

/-- Both resolutions exchange exactly the outer positions of the original adjacent block. -/
public theorem resolutions_transport (tie : TripleTie first last left middle right)
    {strands : Nat} (index : Fin (strands - 2))
    {negative positive : Rational} (leftResolution : Resolution tie negative)
    (rightResolution : Resolution tie positive) (leftShift : negative < 0) (rightShift : 0 < positive)
    (position : Fin strands) :
    let exchanged := Transposition.swapIndices (AdjacentTriple.tripleLeft index) (AdjacentTriple.tripleRight index)
      position
    (leftResolution.negativeWord index leftShift).permutation.forward position = exchanged ∧
      (rightResolution.positiveWord index rightShift).permutation.forward position = exchanged := by
  have leftReadback :
      (leftResolution.negativeWord index leftShift).permutation.forward position =
        Transposition.swapIndices (AdjacentTriple.tripleLeft index) (AdjacentTriple.tripleRight index) position := by
    unfold Resolution.negativeWord
    exact reverseTriple index position
  have same := tie.resolutions_artin index leftResolution rightResolution leftShift rightShift
  exact ⟨leftReadback, (same.permutationSame position).symm.trans leftReadback⟩

end TripleTie

end Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange
