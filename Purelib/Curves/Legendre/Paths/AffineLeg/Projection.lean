module

public import Purelib.Curves.Legendre.Paths.AffineLeg
public import Purelib.Curves.Legendre.Paths.Projection
import Purelib.Data.Gaussian.Coordinates.Rotation
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Data.Rat.Interval.Gap
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Tactic.Ring
import Purelib.Topology.Knot.Braid.Basic
import Purelib.Topology.Knot.Braid.Word.Basic

/-! # Projected crossings of an original affine Legendre leg

The retained chart reads the original affine leg between its two displayed
vertices. Affine interpolation identifies every crossing with a fixed
reading and excludes stationary projected crossings once the vertices
miss that reading. Physical clearance determines the signed generator.
-/

public section

namespace Purelib.Curves.Legendre.Paths.AffineLeg.Projection

open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Cast
open Purelib.Data.Gaussian.Coordinates
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.Topology.Knot
open Fraction.Order

/-- The exact displayed projection at every original parameter is its affine endpoint interpolation. -/
theorem reading_line (start finish : Gaussian) (slope time : Coordinate) :
    (Rotation.rotate slope (Affine.line start (finish - start) time)).re =
      (Rotation.rotate slope start).re +
        time * ((Rotation.rotate slope finish).re - (Rotation.rotate slope start).re) := by
  calc
    _ = (1 - time) * (Rotation.rotate slope start).re + time * (Rotation.rotate slope finish).re :=
      Affine.Segment.rotated_line_real_eq_convex ⟨1, -slope⟩ start finish time
    _ = _ := by ring1

/-- The endpoint readings of the original affine leg define their closed rational interval. -/
@[expose] def bounds (start finish : Gaussian) (slope : Coordinate) : Interval.Bounds :=
  let first := (Rotation.rotate slope start).re
  let last := (Rotation.rotate slope finish).re
  ⟨min first last, max first last, (Basic.min_le_left _ _).trans (Basic.le_max_left _ _)⟩

/-- Every displayed unit parameter has its original reading inside the endpoint interval. -/
theorem reading_contains (start finish : Gaussian) (slope time : Coordinate)
    (inside : 0 ≤ time ∧ time ≤ 1) :
    (bounds start finish slope).Contains (Rotation.rotate slope (Affine.line start (finish - start) time)).re := by
  have first : (bounds start finish slope).Contains (Rotation.rotate slope start).re :=
    ⟨Basic.min_le_left _ _, Basic.le_max_left _ _⟩
  have last : (bounds start finish slope).Contains (Rotation.rotate slope finish).re :=
    ⟨Basic.min_le_right _ _, Basic.le_max_right _ _⟩
  rewrite [reading_line]
  exact Box.coordinate_between first last inside

/-- The original affine projection velocity is the signed difference of its endpoint readings. -/
@[expose] def velocity (start finish : Gaussian) (slope : Coordinate) : Coordinate :=
  (Rotation.rotate slope finish).re - (Rotation.rotate slope start).re

set_option genInjectivity false in
/-- A retained crossing computes an interior affine time with nonzero projected velocity.

The stored reading is the exact projection at that time on the original
affine leg. The positive or negative velocity controls its traversal.
-/
structure Crossing (start finish : Gaussian) (slope reading : Coordinate) where
  /-- The computed original time. -/
  time : Coordinate
  /-- The time lies strictly between the original endpoints. -/
  interior : 0 < time ∧ time < 1
  /-- The actual original affine point has the prescribed real reading. -/
  hits : (Rotation.rotate slope (Affine.line start (finish - start) time)).re = reading
  /-- The exact original projected velocity is nonzero. -/
  nonstationary : velocity start finish slope ≠ 0

/-- A crossing is the only original affine time attaining its retained reading. -/
theorem Crossing.unique {start finish : Gaussian} {slope reading : Coordinate}
    (event : Crossing start finish slope reading) (time : Coordinate)
    (hits : (Rotation.rotate slope (Affine.line start (finish - start) time)).re = reading) :
    time = event.time := by
  have endsDifferent : (Rotation.rotate slope start).re ≠ (Rotation.rotate slope finish).re := by
    intro same
    apply event.nonstationary
    unfold velocity
    rewrite [same]
    ring1
  have retained := event.hits
  rewrite [reading_line] at hits retained
  exact Interval.ConvexCombination.parameter_eq_of_interpolation endsDifferent (hits.trans retained.symm)

/-- A retained crossing puts its exact prescribed reading inside the original endpoint interval. -/
theorem Crossing.contains {start finish : Gaussian} {slope reading : Coordinate}
    (event : Crossing start finish slope reading) : (bounds start finish slope).Contains reading := by
  have inside := reading_contains start finish slope event.time ⟨event.interior.1.le, event.interior.2.le⟩
  rewrite [event.hits] at inside
  exact inside

/-- A paid projection gap records the distance from the same fixed reading to the original projected interval. -/
@[expose] def Clearance (start finish : Gaussian) (slope reading : Coordinate) : Type :=
  { gap : Coordinate // gap = Interval.Gap.gapFrom (bounds start finish slope) reading ∧ 0 < gap }

/-- The original projected gap applies at every point of the original closed leg. -/
theorem Clearance.pays {start finish : Gaussian} {slope reading : Coordinate}
    (gap : Clearance start finish slope reading) (time : Coordinate)
    (interior : 0 ≤ time ∧ time ≤ 1) :
    gap.val ≤ Fraction.abs ((Rotation.rotate slope (Affine.line start (finish - start) time)).re - reading) := by
  rewrite [gap.property.1]
  exact Interval.Gap.gapFrom_le_abs _ _ (reading_contains start finish slope time interior)

/-- A retained positive gap excludes its prescribed reading from the original endpoint interval. -/
theorem Clearance.not_contains {start finish : Gaussian} {slope reading : Coordinate}
    (gap : Clearance start finish slope reading) : ¬ (bounds start finish slope).Contains reading := by
  intro inside
  have paid := Interval.Gap.gapFrom_le_abs (bounds start finish slope) reading inside
  rewrite [← gap.property.1, show reading - reading = 0 by ring1,
    Bounds.Abs.abs_of_nonnegative (by decide +kernel : (0 : Coordinate) ≤ 0)] at paid
  exact lt_irrefl _ (gap.property.2.trans_le paid)

/-- Check the original projected reading without subdivision or a nonstationarity hypothesis.

A contained reading computes its original affine crossing time. The retained
vertex exclusions imply strict interiority and nonzero velocity. In the
other case the original endpoint interval supplies a positive clearance.
-/
def checkReading (start finish : Gaussian) (slope reading : Coordinate)
    (firstMisses : (Rotation.rotate slope start).re ≠ reading)
    (lastMisses : (Rotation.rotate slope finish).re ≠ reading) :
    Crossing start finish slope reading ⊕ Clearance start finish slope reading := by
  let interval := bounds start finish slope
  let first := (Rotation.rotate slope start).re
  let last := (Rotation.rotate slope finish).re
  if contained : interval.Contains reading then
    let time := Interval.ConvexCombination.segmentParameter first last reading
    have inside := Interval.ConvexCombination.segmentParameter_bounds first last reading contained
    have interpolates := Interval.ConvexCombination.segmentParameter_interpolates first last reading contained
    have hits := (reading_line start finish slope time).trans interpolates
    have timeNeZero : time ≠ 0 := by
      intro same
      apply firstMisses
      rewrite [same, Affine.Segment.line_segment_zero] at hits
      exact hits
    have timeNeOne : time ≠ 1 := by
      intro same
      apply lastMisses
      rewrite [same, Affine.Segment.line_segment_one] at hits
      exact hits
    have nonstationary : velocity start finish slope ≠ 0 := by
      intro zero
      apply firstMisses
      change first + time * velocity start finish slope = reading at interpolates
      rewrite [zero, Fraction.Field.mul_zero_direct,
        show first + 0 = first by ring1] at interpolates
      exact interpolates
    exact .inl ⟨time,
      ⟨⟨inside.1, fun reverse => timeNeZero (Basic.le_antisymm _ _ reverse inside.1)⟩,
        ⟨inside.2, fun reverse => timeNeOne (Basic.le_antisymm _ _ inside.2 reverse)⟩⟩,
      hits, nonstationary⟩
  else
    exact .inr ⟨Interval.Gap.gapFrom interval reading, rfl,
      Interval.Gap.gapFrom_positive interval reading contained⟩

/-- Physical clearance forbids zero original imaginary height at a fixed real crossing. -/
theorem Crossing.imaginary_ne_zero {start finish : Gaussian} {slope reading : Coordinate}
    (event : Crossing start finish slope reading)
    (avoids : Affine.Segment.Avoids start finish (⟨reading, 0⟩ : Gaussian)) :
    (Affine.line start (finish - start) event.time).im ≠ 0 := by
  intro zero
  apply avoids event.time event.interior.1.le event.interior.2.le
  have projected := event.hits
  rewrite [Rotation.rotate_real, zero, Fraction.Field.mul_zero_direct] at projected
  apply Basic.ext
  · exact (show (Affine.line start (finish - start) event.time).re =
        (Affine.line start (finish - start) event.time).re + 0 by ring1).trans projected
  · exact zero

/-- The original crossing height times the projected velocity is the signed endpoint determinant.

The imaginary height and velocity are read from the same actual event.
The determinant depends only on the unprojected affine endpoints and
the fixed real branch, so its sign can compare two retained charts.
-/
theorem Crossing.height_velocity {start finish : Gaussian} {slope reading : Coordinate}
    (event : Crossing start finish slope reading) :
    (Affine.line start (finish - start) event.time).im * velocity start finish slope =
      start.im * (finish.re - reading) - finish.im * (start.re - reading) := by
  have height :
      (Affine.line start (finish - start) event.time).im =
        start.im + event.time * (finish.im - start.im) := by
    simp only [Affine.line, Basic.add_im, Basic.mul_im, Basic.sub_re, Basic.sub_im,
      Cast.ofCoordinate_re, Cast.ofCoordinate_im]
    ring1
  have hit := (reading_line start finish slope event.time).symm.trans event.hits
  change (Rotation.rotate slope start).re + event.time * velocity start finish slope = reading at hit
  calc
    _ = start.im * (finish.re - reading) - finish.im * (start.re - reading) +
          (finish.im - start.im) *
            ((Rotation.rotate slope start).re + event.time * velocity start finish slope - reading) := by
      rewrite [height, velocity, Rotation.rotate_real, Rotation.rotate_real]
      ring1
    _ = _ := by rewrite [hit]; ring1

/-- Read the actual crossing sign using the existing fixed-to-moving height convention.

At a projected crossing rotation scales the unrotated imaginary height
by a positive number. Positive projected velocity reverses this height
sign, and negative velocity retains it.
-/
private def Crossing.sign {start finish : Gaussian} {slope reading : Coordinate}
    (event : Crossing start finish slope reading) : Braid.CrossingSign :=
  let heightSign : Braid.CrossingSign :=
    if 0 < (Affine.line start (finish - start) event.time).im then .positive else .negative
  if 0 < velocity start finish slope then heightSign.reverse else heightSign

/-- A nonzero signed rational below or equal to zero is strictly negative. -/
private theorem negative_of_not_positive (value : Coordinate) (nonzero : value ≠ 0)
    (notPositive : ¬ 0 < value) : value < 0 := by
  rcases lt_trichotomy value 0 with negative | zero | positive
  · exact negative
  · exact (nonzero zero).elim
  · exact (notPositive positive).elim

/-- The actual chart sign agrees with the original affine determinant orientation. -/
private theorem Crossing.sign_eq_determinant {start finish : Gaussian} {slope reading : Coordinate}
    (event : Crossing start finish slope reading)
    (avoids : Affine.Segment.Avoids start finish (⟨reading, 0⟩ : Gaussian)) :
    event.sign = if 0 < (start.re - reading) * finish.im - start.im * (finish.re - reading)
      then .positive else .negative := by
  let height := (Affine.line start (finish - start) event.time).im
  let speed := velocity start finish slope
  have determinant :
      (start.re - reading) * finish.im - start.im * (finish.re - reading) = -(height * speed) := by
    change _ = -((Affine.line start (finish - start) event.time).im * velocity start finish slope)
    rewrite [event.height_velocity]
    ring1
  rewrite [determinant]
  have heightNonzero := event.imaginary_ne_zero avoids
  unfold Crossing.sign
  by_cases speedPositive : 0 < speed
  · rewrite [ite_eq_left speedPositive]
    by_cases heightPositive : 0 < height
    · have determinantNegative := Arithmetic.neg_lt_neg_direct (Arithmetic.mul_pos_direct heightPositive speedPositive)
      rewrite [neg_zero] at determinantNegative
      rewrite [ite_eq_left heightPositive, ite_eq_right (fun positive => lt_asymm positive determinantNegative)]
      rfl
    · have heightNegative := negative_of_not_positive height heightNonzero heightPositive
      have determinantPositive := Arithmetic.neg_lt_neg_direct
        (Arithmetic.mul_neg_of_neg_of_pos_direct heightNegative speedPositive)
      rewrite [neg_zero] at determinantPositive
      rewrite [ite_eq_right heightPositive, ite_eq_left determinantPositive]
      rfl
  · have speedNegative := negative_of_not_positive speed event.nonstationary speedPositive
    rewrite [ite_eq_right speedPositive]
    by_cases heightPositive : 0 < height
    · have determinantPositive := Arithmetic.neg_lt_neg_direct
        (Arithmetic.mul_neg_of_pos_of_neg_direct heightPositive speedNegative)
      rewrite [neg_zero] at determinantPositive
      rewrite [ite_eq_left heightPositive, ite_eq_left determinantPositive]
      rfl
    · have heightNegative := negative_of_not_positive height heightNonzero heightPositive
      have determinantNegative := Arithmetic.neg_lt_neg_direct
        (Arithmetic.mul_pos_of_neg_of_neg_direct heightNegative speedNegative)
      rewrite [neg_zero] at determinantNegative
      rewrite [ite_eq_right heightPositive, ite_eq_right (fun positive => lt_asymm positive determinantNegative)]
      rfl

/-- The fixed-zero crossing has a signed lower adjacent generator on the original safe affine leg. -/
def Crossing.zeroGenerator {start finish : Gaussian} {slope : Coordinate}
    (event : Crossing start finish slope 0) (safe : AffineLeg.Safe start finish) :
    {generator : Braid.Generator 3 // generator.index = 0 ∧
      (Affine.line start (finish - start) event.time).im ≠ 0} :=
  ⟨⟨0, event.sign⟩, rfl, event.imaginary_ne_zero safe.1.avoids⟩

/-- The fixed-one crossing has a signed upper adjacent generator on the original safe affine leg. -/
def Crossing.oneGenerator {start finish : Gaussian} {slope : Coordinate}
    (event : Crossing start finish slope 1) (safe : AffineLeg.Safe start finish) :
    {generator : Braid.Generator 3 // generator.index = 1 ∧
      (Affine.line start (finish - start) event.time).im ≠ 0} :=
  ⟨⟨1, event.sign⟩, rfl, event.imaginary_ne_zero safe.2.avoids⟩

/-- Independent separating charts give the same signed lower generator on the original affine leg. -/
theorem Crossing.zeroGenerator_eq_of_chart {start finish : Gaussian} {first last : Coordinate}
    (left : Crossing start finish first 0) (right : Crossing start finish last 0)
    (safe : AffineLeg.Safe start finish) :
    (left.zeroGenerator safe).val = (right.zeroGenerator safe).val :=
  congrArg (fun sign : Braid.CrossingSign => ({index := 0, sign := sign} : Braid.Generator 3))
    ((left.sign_eq_determinant safe.1.avoids).trans (right.sign_eq_determinant safe.1.avoids).symm)

/-- Independent separating charts give the same signed upper generator on the original affine leg. -/
theorem Crossing.oneGenerator_eq_of_chart {start finish : Gaussian} {first last : Coordinate}
    (left : Crossing start finish first 1) (right : Crossing start finish last 1)
    (safe : AffineLeg.Safe start finish) :
    (left.oneGenerator safe).val = (right.oneGenerator safe).val :=
  congrArg (fun sign : Braid.CrossingSign => ({index := 1, sign := sign} : Braid.Generator 3))
    ((left.sign_eq_determinant safe.2.avoids).trans (right.sign_eq_determinant safe.2.avoids).symm)

/-- The two fixed readings cannot occur at the same original affine time. -/
theorem Crossing.zero_time_ne_one {start finish : Gaussian} {slope : Coordinate}
    (zero : Crossing start finish slope 0) (one : Crossing start finish slope 1) :
    zero.time ≠ one.time := by
  intro same
  have zeroHits := zero.hits
  rewrite [same] at zeroHits
  exact (by decide +kernel : (0 : Coordinate) ≠ 1) (zeroHits.symm.trans one.hits)

/-- When both fixed crossings occur, their original order is paid by the source reading.

The exact difference of the two crossing equations is the product of
their time difference and the original projected velocity. Interiority
of the zero crossing identifies forward traversal with the source
reading lying below zero.
-/
theorem Crossing.zero_before_one_iff {start finish : Gaussian} {slope : Coordinate}
    (zero : Crossing start finish slope 0) (one : Crossing start finish slope 1) :
    zero.time < one.time ↔ (Rotation.rotate slope start).re ≤ 0 := by
  let initial := (Rotation.rotate slope start).re
  let speed := velocity start finish slope
  have zeroRead : initial + zero.time * speed = 0 := (reading_line start finish slope zero.time).symm.trans zero.hits
  have oneRead : initial + one.time * speed = 1 := (reading_line start finish slope one.time).symm.trans one.hits
  have difference : (one.time - zero.time) * speed = 1 := by
    calc
      _ = (initial + one.time * speed) - (initial + zero.time * speed) := by ring1
      _ = _ := by rewrite [oneRead, zeroRead]; ring1
  have fromSource : 0 - initial = zero.time * speed := by
    calc
      _ = (initial + zero.time * speed) - initial :=
        congrArg (fun reading : Coordinate => reading - initial) zeroRead.symm
      _ = _ := by ring1
  have positiveDifference : 0 < (one.time - zero.time) * speed :=
    (by decide +kernel : (0 : Coordinate) < 1).trans_eq difference.symm
  constructor
  · intro ordered
    have speedPositive := Arithmetic.pos_of_mul_pos_right_direct positiveDifference
      (Arithmetic.sub_pos_direct ordered).le
    exact (Arithmetic.lt_of_sub_pos_direct
      ((Arithmetic.mul_pos_direct zero.interior.1 speedPositive).trans_eq fromSource.symm)).le
  · intro sourceBelow
    by_cases speedPositive : 0 < speed
    · rewrite [Fraction.Field.mul_comm] at positiveDifference
      exact Arithmetic.lt_of_sub_pos_direct
        (Arithmetic.pos_of_mul_pos_right_direct positiveDifference speedPositive.le)
    · have speedNegative := negative_of_not_positive speed zero.nonstationary speedPositive
      have negative := Arithmetic.mul_neg_of_pos_of_neg_direct zero.interior.1 speedNegative
      have nonnegative := (Arithmetic.sub_nonneg_direct sourceBelow).trans_eq fromSource
      exact (not_le_of_gt negative nonnegative).elim

/-- The two retained event decisions of an original affine leg in one chart. -/
abbrev Events (start finish : Gaussian) (slope : Coordinate) : Type :=
  (Crossing start finish slope 0 ⊕ Clearance start finish slope 0) ×
    (Crossing start finish slope 1 ⊕ Clearance start finish slope 1)

/-- Check both fixed readings of the actual affine leg in the same separating chart. -/
def Events.inChart (start finish : Gaussian) (slope : Coordinate)
    (first : (Rotation.rotate slope start).re ≠ 0 ∧ (Rotation.rotate slope start).re ≠ 1)
    (last : (Rotation.rotate slope finish).re ≠ 0 ∧ (Rotation.rotate slope finish).re ≠ 1) :
    Events start finish slope :=
  ⟨checkReading start finish slope 0 first.1 last.1, checkReading start finish slope 1 first.2 last.2⟩

/-- Read the signed projected word in order of the retained affine times.

Physical clearance gives the sign at each retained crossing. The two
possible crossings from the actual original leg have distinct times.
-/
def Events.word {start finish : Gaussian} {slope : Coordinate} (events : Events start finish slope)
    (safe : AffineLeg.Safe start finish) : Braid.Word 3 :=
  match events with
  | (.inr _, .inr _) => []
  | (.inl zero, .inr _) => [(zero.zeroGenerator safe).val]
  | (.inr _, .inl one) => [(one.oneGenerator safe).val]
  | (.inl zero, .inl one) =>
    if zero.time < one.time then [(zero.zeroGenerator safe).val, (one.oneGenerator safe).val]
    else [(one.oneGenerator safe).val, (zero.zeroGenerator safe).val]

/-- Any two whole-leg safety witnesses produce the exact same signed leg word. -/
theorem Events.word_eq_of_safe {start finish : Gaussian} {slope : Coordinate}
    (events : Events start finish slope) (first second : AffineLeg.Safe start finish) :
    events.word first = events.word second := by
  rcases events with ⟨z, o⟩
  cases z with
  | inr _ => cases o <;> rfl
  | inl _ => cases o <;> rfl

/-- Every affine Legendre leg word contains at most two braid generators. -/
theorem Events.word_length_le {start finish : Gaussian} {slope : Coordinate}
    (events : Events start finish slope) (safe : AffineLeg.Safe start finish) :
    (events.word safe).length ≤ 2 := by
  rcases events with ⟨zeroEv, oneEv⟩
  cases zeroEv with
  | inl z =>
    cases oneEv with
    | inl o =>
      change (if z.time < o.time then [(z.zeroGenerator safe).val, (o.oneGenerator safe).val]
        else [(o.oneGenerator safe).val, (z.zeroGenerator safe).val]).length ≤ 2
      by_cases before : z.time < o.time
      · rw [ite_eq_left before]; exact Nat.le_refl 2
      · rw [ite_eq_right before]; exact Nat.le_refl 2
    | inr _ => exact Nat.le_succ 1
  | inr _ =>
    cases oneEv with
    | inl _ => exact Nat.le_succ 1
    | inr _ => exact Nat.zero_le 2

/-- Two charts paying both original vertex costs give the same complete affine Legendre word.

The two events are compared at their original readings, so a crossing in
one chart and a paid gap in the other are incompatible. The original
determinant signs and the common source-side decision preserve the
complete ordered word when both fixed readings are crossed.
-/
theorem Events.word_eq_of_slopeCost {start finish : Gaussian} {first last : Coordinate}
    (left : Events start finish first) (right : Events start finish last) (safe : AffineLeg.Safe start finish)
    (startFirst : Paths.Projection.slopeCost start < first) (finishFirst : Paths.Projection.slopeCost finish < first)
    (startLast : Paths.Projection.slopeCost start < last) (finishLast : Paths.Projection.slopeCost finish < last) :
    left.word safe = right.word safe := by
  have zeroInterval : (bounds start finish first).Contains 0 ↔ (bounds start finish last).Contains 0 :=
    Paths.Projection.endpointInterval_contains_iff_of_slopeCost start finish first last 0
      startFirst finishFirst startLast finishLast (by decide +kernel) (by decide +kernel)
  have oneInterval : (bounds start finish first).Contains 1 ↔ (bounds start finish last).Contains 1 :=
    Paths.Projection.endpointInterval_contains_iff_of_slopeCost start finish first last 1
      startFirst finishFirst startLast finishLast (by decide +kernel) (by decide +kernel)
  have source := (Paths.Projection.reading_comparisons_of_slopeCost start first last 0
    startFirst startLast (by decide +kernel) (by decide +kernel)).1
  rewrite [← Rotation.rotate_real first start, ← Rotation.rotate_real last start] at source
  rcases left with ⟨leftZero, leftOne⟩
  rcases right with ⟨rightZero, rightOne⟩
  cases leftZero with
  | inl leftZero =>
      cases rightZero with
      | inr rightZero => exact (rightZero.not_contains (zeroInterval.mp leftZero.contains)).elim
      | inl rightZero =>
          have zero := leftZero.zeroGenerator_eq_of_chart rightZero safe
          cases leftOne with
          | inl leftOne =>
              cases rightOne with
              | inr rightOne => exact (rightOne.not_contains (oneInterval.mp leftOne.contains)).elim
              | inl rightOne =>
                  have one := leftOne.oneGenerator_eq_of_chart rightOne safe
                  have order := (leftZero.zero_before_one_iff leftOne).trans
                    (source.trans (rightZero.zero_before_one_iff rightOne).symm)
                  change (if leftZero.time < leftOne.time
                    then [(leftZero.zeroGenerator safe).val, (leftOne.oneGenerator safe).val]
                    else [(leftOne.oneGenerator safe).val, (leftZero.zeroGenerator safe).val]) =
                      (if rightZero.time < rightOne.time
                        then [(rightZero.zeroGenerator safe).val, (rightOne.oneGenerator safe).val]
                        else [(rightOne.oneGenerator safe).val, (rightZero.zeroGenerator safe).val])
                  rewrite [zero, one]
                  by_cases before : leftZero.time < leftOne.time
                  · rewrite [ite_eq_left before, ite_eq_left (order.mp before)]
                    rfl
                  · rewrite [ite_eq_right before, ite_eq_right (fun other => before (order.mpr other))]
                    rfl
          | inr leftOne =>
              cases rightOne with
              | inl rightOne => exact (leftOne.not_contains (oneInterval.mpr rightOne.contains)).elim
              | inr rightOne => exact congrArg (fun generator => [generator]) zero
  | inr leftZero =>
      cases rightZero with
      | inl rightZero => exact (leftZero.not_contains (zeroInterval.mpr rightZero.contains)).elim
      | inr rightZero =>
          cases leftOne with
          | inl leftOne =>
              cases rightOne with
              | inr rightOne => exact (rightOne.not_contains (oneInterval.mp leftOne.contains)).elim
              | inl rightOne =>
                  exact congrArg (fun generator => [generator]) (leftOne.oneGenerator_eq_of_chart rightOne safe)
          | inr leftOne =>
              cases rightOne with
              | inl rightOne => exact (leftOne.not_contains (oneInterval.mpr rightOne.contains)).elim
              | inr rightOne => rfl

/-- Acquire an actual leg's two projected decisions in its family's computed common chart.

The retained vertex indices identify the admitted leg's endpoints in the
same finite vertex family. The retained chart is the one computed for that
family. The whole-leg clearances give endpoint regularity, and the chart
construction supplies the separating endpoint certificates.
-/
def Events.inVertexChart {count : Nat} (vertex : Fin count → Gaussian)
    (chart : { slope : Coordinate // slope = Paths.Projection.forParameters vertex })
    (first last : Fin count) (safe : AffineLeg.Safe (vertex first) (vertex last)) :
    Events (vertex first) (vertex last) chart.val := by
  have sourceZero := safe.1.avoids 0 (by decide +kernel) (by decide +kernel)
  have sourceOne := safe.2.avoids 0 (by decide +kernel) (by decide +kernel)
  have targetZero := safe.1.avoids 1 (by decide +kernel) (by decide +kernel)
  have targetOne := safe.2.avoids 1 (by decide +kernel) (by decide +kernel)
  rewrite [Affine.Segment.line_segment_zero] at sourceZero sourceOne
  rewrite [Affine.Segment.line_segment_one] at targetZero targetOne
  have firstSeparates := Paths.Projection.forParameters_separates vertex first sourceZero sourceOne
  have lastSeparates := Paths.Projection.forParameters_separates vertex last targetZero targetOne
  rewrite [← chart.property, ← Rotation.rotate_real] at firstSeparates lastSeparates
  exact Events.inChart (vertex first) (vertex last) chart.val
    firstSeparates lastSeparates

/-- Prepare both projected decisions in the common chart of the admitted leg's original two vertices. -/
def Events.ofSafe {start finish : Gaussian} (safe : AffineLeg.Safe start finish) :
    Σ slope : Coordinate, Events start finish slope :=
  let endpoints : Fin 2 → Gaussian := fun index => if index.val = 0 then start else finish
  let slope := Paths.Projection.forParameters endpoints
  ⟨slope, Events.inVertexChart endpoints ⟨slope, rfl⟩ 0 1 safe⟩

/-- The chart of the full vertex family and the leg's own endpoint chart have the same ordered word.

Both original charts retain their computed event decisions and possibly
different crossing times. The finite vertex cost bounds pay the comparison.
-/
theorem Events.inVertexChart_word_eq_ofSafe {count : Nat} (vertex : Fin count → Gaussian)
    (chart : {slope : Coordinate // slope = Paths.Projection.forParameters vertex})
    (first last : Fin count) (safe : AffineLeg.Safe (vertex first) (vertex last)) :
    (Events.inVertexChart vertex chart first last safe).word safe = (Events.ofSafe safe).2.word safe := by
  let endpoints : Fin 2 → Gaussian := fun index => if index.val = 0 then vertex first else vertex last
  have firstPaid := Paths.Projection.slopeCost_lt_forParameters vertex first
  have lastPaid := Paths.Projection.slopeCost_lt_forParameters vertex last
  rewrite [← chart.property] at firstPaid lastPaid
  exact Events.word_eq_of_slopeCost _ _ safe firstPaid lastPaid
    (Paths.Projection.slopeCost_lt_forParameters endpoints 0)
    (Paths.Projection.slopeCost_lt_forParameters endpoints 1)

/-- Evaluating the reversed affine segment at `1 - time` recovers the original point. -/
private theorem line_reverse_eq (start finish : Gaussian) (time : Coordinate) :
    Affine.line finish (start - finish) (1 - time) = Affine.line start (finish - start) time := by
  apply Basic.ext <;>
    simp only [Affine.line, Basic.add_re, Basic.add_im, Basic.mul_re, Basic.mul_im,
      Basic.sub_re, Basic.sub_im, Cast.ofCoordinate_re, Cast.ofCoordinate_im] <;>
    ring1

/-- Reversing the endpoints leaves the projected closed interval unchanged. -/
private theorem bounds_comm (start finish : Gaussian) (slope : Coordinate) :
    bounds finish start slope = bounds start finish slope := by
  have minComm (a b : Coordinate) : min a b = min b a := by
    by_cases hab : a ≤ b
    · by_cases hba : b ≤ a
      · have eq := Basic.le_antisymm _ _ hab hba
        subst eq; rfl
      · change (if a ≤ b then a else b) = (if b ≤ a then b else a)
        rw [ite_eq_left hab, ite_eq_right hba]
    · have hba : b ≤ a := (Arithmetic.lt_of_not_ge_direct hab).le
      change (if a ≤ b then a else b) = (if b ≤ a then b else a)
      rw [ite_eq_right hab, ite_eq_left hba]
  have maxComm (a b : Coordinate) : max a b = max b a := by
    by_cases hab : a ≤ b
    · by_cases hba : b ≤ a
      · have eq := Basic.le_antisymm _ _ hab hba
        subst eq; rfl
      · change (if a ≤ b then b else a) = (if b ≤ a then a else b)
        rw [ite_eq_left hab, ite_eq_right hba]
    · have hba : b ≤ a := (Arithmetic.lt_of_not_ge_direct hab).le
      change (if a ≤ b then b else a) = (if b ≤ a then a else b)
      rw [ite_eq_right hab, ite_eq_left hba]
  dsimp only [bounds]
  congr 1
  · exact minComm _ _
  · exact maxComm _ _

/-- Reversing an affine leg negates its projected velocity. -/
private theorem velocity_reverse (start finish : Gaussian) (slope : Coordinate) :
    velocity finish start slope = -velocity start finish slope := by
  unfold velocity
  ring1

/-- Reverse a retained projected crossing onto the reversed affine leg. -/
def Crossing.reverse {start finish : Gaussian} {slope reading : Coordinate}
    (event : Crossing start finish slope reading) : Crossing finish start slope reading where
  time := 1 - event.time
  interior :=
    ⟨Arithmetic.sub_pos_direct event.interior.2,
     (Arithmetic.sub_lt_sub_left_direct event.interior.1 1).trans_eq (by ring1)⟩
  hits := by rw [line_reverse_eq, event.hits]
  nonstationary := by
    rw [velocity_reverse]
    intro negZero
    apply event.nonstationary
    calc
      velocity start finish slope = -(-velocity start finish slope) := by ring1
      _ = 0 := by rw [negZero]; decide +kernel

/-- Reversing a crossing flips its braid crossing sign. -/
private theorem Crossing.reverse_sign {start finish : Gaussian} {slope reading : Coordinate}
    (event : Crossing start finish slope reading) :
    event.reverse.sign = event.sign.reverse := by
  unfold Crossing.sign
  have him : (Affine.line finish (start - finish) event.reverse.time).im =
      (Affine.line start (finish - start) event.time).im :=
    congrArg Basic.Canonical.im (line_reverse_eq start finish event.time)
  rw [him, velocity_reverse]
  by_cases pos : 0 < velocity start finish slope
  · have neg : ¬ 0 < -velocity start finish slope := by
      intro h
      have hneg := Arithmetic.neg_lt_neg_direct pos
      rw [neg_zero] at hneg
      exact lt_asymm h hneg
    rw [ite_eq_left pos, ite_eq_right neg, Braid.CrossingSign.reverse_reverse]
  · have negSpeed := negative_of_not_positive _ event.nonstationary pos
    have revPos : 0 < -velocity start finish slope := by
      have h := Arithmetic.neg_lt_neg_direct negSpeed
      rw [neg_zero] at h
      exact h
    rw [ite_eq_right pos, ite_eq_left revPos]

/-- Reverse a retained projected clearance onto the reversed affine leg. -/
def Clearance.reverse {start finish : Gaussian} {slope reading : Coordinate}
    (gap : Clearance start finish slope reading) : Clearance finish start slope reading :=
  ⟨gap.val,
    gap.property.1.trans (congrArg (fun b => Interval.Gap.gapFrom b reading) (bounds_comm start finish slope).symm),
    gap.property.2⟩

/-- Reverse both projected crossing/clearance decisions of an affine Legendre leg. -/
def Events.reverse {start finish : Gaussian} {slope : Coordinate}
    (events : Events start finish slope) : Events finish start slope :=
  ⟨events.1.elim (fun z => .inl z.reverse) (fun g => .inr g.reverse),
   events.2.elim (fun o => .inl o.reverse) (fun g => .inr g.reverse)⟩

/-- Reversing an affine leg in the same separating chart inverts its signed braid word. -/
theorem Events.word_reverse {start finish : Gaussian} {slope : Coordinate}
    (events : Events start finish slope) (safe : AffineLeg.Safe start finish) :
    events.reverse.word safe.reverse = Braid.Word.inverse (events.word safe) := by
  rcases events with ⟨zeroEv, oneEv⟩
  cases zeroEv with
  | inr _ =>
    cases oneEv with
    | inr _ => rfl
    | inl o =>
      change [({ index := 1, sign := o.reverse.sign } : Braid.Generator 3)] =
        [({ index := 1, sign := o.sign.reverse } : Braid.Generator 3)]
      rw [o.reverse_sign]
  | inl z =>
    cases oneEv with
    | inr _ =>
      change [({ index := 0, sign := z.reverse.sign } : Braid.Generator 3)] =
        [({ index := 0, sign := z.sign.reverse } : Braid.Generator 3)]
      rw [z.reverse_sign]
    | inl o =>
      change (if 1 - z.time < 1 - o.time then
          [({ index := 0, sign := z.reverse.sign } : Braid.Generator 3),
           ({ index := 1, sign := o.reverse.sign } : Braid.Generator 3)]
        else
          [({ index := 1, sign := o.reverse.sign } : Braid.Generator 3),
           ({ index := 0, sign := z.reverse.sign } : Braid.Generator 3)]) =
        Braid.Word.inverse (if z.time < o.time then
          [({ index := 0, sign := z.sign } : Braid.Generator 3),
           ({ index := 1, sign := o.sign } : Braid.Generator 3)]
        else
          [({ index := 1, sign := o.sign } : Braid.Generator 3),
           ({ index := 0, sign := z.sign } : Braid.Generator 3)])
      rw [z.reverse_sign, o.reverse_sign]
      by_cases before : z.time < o.time
      · have revNot : ¬ (1 - z.time < 1 - o.time) := by
          intro h
          have hrev := Arithmetic.sub_lt_sub_left_direct before 1
          exact lt_asymm h hrev
        rw [ite_eq_left before, ite_eq_right revNot]
        rfl
      · have after : o.time < z.time := by
          rcases lt_trichotomy z.time o.time with h | eq | h
          · exact (before h).elim
          · exact (z.zero_time_ne_one o eq).elim
          · exact h
        have revBefore : 1 - z.time < 1 - o.time :=
          Arithmetic.sub_lt_sub_left_direct after 1
        rw [ite_eq_right before, ite_eq_left revBefore]
        rfl

end Purelib.Curves.Legendre.Paths.AffineLeg.Projection

end
