module
import Purelib.Examples.Geometry.GraphStrip.UpperEnvelope.Incidence

public import Purelib.Examples.Geometry.GraphStrip.UpperEnvelope.Euclidean.Arc
import Purelib.Examples.Geometry.GraphStrip.UpperEnvelope.Euclidean.Clock
import Purelib.Integration.Partition.Interval.Reading.Reversal
import Purelib.Data.List.Map
import Purelib.Data.List.Rat.Linear
import Purelib.Tactic.Ring

/-! # The signed original boundary banks of the Euclidean upper envelope -/

namespace Purelib.Examples.Geometry.GraphStrip.UpperEnvelope.Euclidean

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Quadrant)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod
open Purelib.Integration.Partition renaming Interval → Clock

/-- Observe the positively directed chord between the original axis rays at the retained tags. -/
private def axisReading (grid : Quadrature) (index : Quadrant) : Rational :=
  Clock.taggedReading grid.cells (fun time => ((axisCorner index).turningCoefficient 1 time).re)

/-- Each actual original axis chord yields the retained quarter reading at the same tags. -/
private theorem axisReading_eq (grid : Quadrature) (index : Quadrant) :
    axisReading grid index = grid.read 1 :=
  Clock.taggedReading_congr grid.cells (fun cell _ => axisCorner_rate index cell.start)

/-- The first portion of the actual upper-right corner is sampled with its exact quarter clock. -/
private def rightQuarterReading (grid : Quadrature) : Rational :=
  Clock.taggedReading grid.cells (fun time =>
    (rightCorner.turningCoefficient 1 (rightQuarterClock time)).re * rightQuarterVelocity time)

/-- The first portion of the original right-corner reading retains the exact quarter clock. -/
private theorem rightQuarterReading_eq (grid : Quadrature) : rightQuarterReading grid = grid.read 1 :=
  Clock.taggedReading_congr grid.cells (fun cell member => by
    have inside := (grid.contained member).1
    change (rightCorner.turningCoefficient 1 (rightQuarterClock cell.start)).re * rightQuarterVelocity cell.start = _
    rw [rightQuarterVelocity_eq inside]
    exact rightQuarter_rate inside)

/-- Observe the original upper-right corner on its remaining positive slope path. -/
private def rightSlopeReading (grid : Quadrature) (slope : Rational → Rational) (speed : Rational) : Rational :=
  (grid.cells.map fun cell =>
    let value := slope cell.finish
    cell.signedLength *
      (speed * ((rightCorner.turningCoefficient 1 (rightSlopeClock value)).re * rightSlopeVelocity value))).sum

/-- The slope readback pairs the actual upper-right corner's finish tags with the reverse start tags. -/
private theorem rightSlopeReading_eq (grid : Quadrature) (slope : Rational → Rational) (speed : Rational)
    (bounded : ∀ time, span.Contains time → slope time ≤ 2) :
    rightSlopeReading grid slope speed =
      (grid.cells.map fun cell => cell.signedLength * (speed * slopeKernel (slope cell.finish))).sum := by
  unfold rightSlopeReading
  exact congrArg List.sum (Purelib.Data.List.Map.map_congr_left fun cell member =>
    congrArg (fun value => cell.signedLength * (speed * value))
      (by
        have upper := bounded cell.finish (grid.contained member).2
        rw [rightSlopeVelocity_eq upper]
        exact rightSlope_rate upper))

/-- The first positive slope leg always samples a slope no larger than the departing parabolic ray. -/
private theorem firstSlope_le {marker time : Rational} (inside : extent.Contains marker)
    (tag : span.Contains time) : firstSlope marker time ≤ 2 := by
  have positive : 0 ≤ 2 * marker := Arithmetic.mul_nonneg_direct (by decide +kernel) inside.1
  calc
    firstSlope marker time ≤ (2 * marker) * 1 := Arithmetic.mul_le_mul_of_nonneg_left_direct tag.2 positive
    _ = 2 * marker := by ring1
    _ ≤ 2 * 1 := Arithmetic.mul_le_mul_of_nonneg_left_direct inside.2 (by decide +kernel)
    _ = 2 := by ring1

/-- The second positive slope leg reaches the original departing parabolic ray at its finish. -/
private theorem lastSlope_le {marker time : Rational} (inside : extent.Contains marker)
    (tag : span.Contains time) : lastSlope marker time ≤ 2 := by
  have positive : 0 ≤ 2 * (1 - marker) :=
    Arithmetic.mul_nonneg_direct (by decide +kernel) (Arithmetic.sub_nonneg_direct inside.2)
  calc
    lastSlope marker time ≤ 2 * marker + 2 * (1 - marker) * 1 :=
      Arithmetic.add_le_add_direct (Basic.le_refl _) (Arithmetic.mul_le_mul_of_nonneg_left_direct tag.2 positive)
    _ = 2 := by ring1

/-- Read the straight arc from the actual original exterior slot and its directed endpoints. -/
public def straightReading (grid : Quadrature) (depth : Nat) (edge : {slot : Fin 5 // slot ≠ 2}) : Rational :=
  let first := arcPoint depth edge.val 0
  let last := arcPoint depth edge.val 1
  Clock.taggedReading grid.cells (straightCoefficient first last)

/-- Every original straight arc has exactly zero sampled geodesic turn. -/
public theorem straightReading_zero (grid : Quadrature) (depth : Nat) (edge : {slot : Fin 5 // slot ≠ 2}) :
    straightReading grid depth edge = 0 := by
  unfold straightReading
  calc
    _ = Clock.taggedReading grid.cells (fun _ => 0) :=
      Clock.taggedReading_congr grid.cells (fun cell _ => straightCoefficient_zero _ _ cell.start)
    _ = _ := by
      unfold Clock.taggedReading
      refine (Purelib.Data.List.Rat.Linear.sum_congr _ _ grid.cells (fun cell _ => ?_)).trans
        (Purelib.Data.List.Rat.Linear.sum_zero grid.cells)
      exact Fraction.Field.mul_zero_direct cell.signedLength

set_option genInjectivity false in
/-- One observation bank keeps the actual original arc and five original corner readings.

The three axis corners retain their oriented original rays. The right corner
uses its quarter and two slope clocks on the same original chord, and the
crossing and parabola retain their own reversed directions.
-/
public structure Angles where
  /-- The actual shared time tags and widths. -/
  grid : Quadrature
  /-- The original rational crossing marker. -/
  marker : Rational
  /-- The canonical positive quarter read on the same retained tags. -/
  quarter : Rational
  /-- The original bottom left turn from down to east. -/
  bottomLeft : Rational
  /-- The original bottom right turn from east to north. -/
  bottomRight : Rational
  /-- The original top right turn from north to the outgoing parabola. -/
  topRight : Rational
  /-- The original signed crossing turn from the parabola to the horizontal top. -/
  crossing : Rational
  /-- The original top left turn from west to south. -/
  topLeft : Rational
  /-- The original directed smooth parabolic turning. -/
  parabola : Rational
  /-- The retained quarter is the actual reading of the canonical source. -/
  quarter_eq : quarter = grid.read 1

namespace Angles

/-- Observe the original signed corner and smooth-arc coefficients on the selected common clock. -/
public def read (grid : Quadrature) (marker : Rational) : Angles :=
  ⟨grid, marker, grid.read 1, axisReading grid 3, axisReading grid 0,
    rightQuarterReading grid + rightSlopeReading grid (firstSlope marker) (2 * marker) +
      rightSlopeReading grid (lastSlope marker) (2 * (1 - marker)),
    readCornerOn grid marker, axisReading grid 2,
    Clock.taggedReading grid.cells (geodesicCoefficient marker), rfl⟩

/-- The resulting observations retain the supplied original clock without rebuilding it. -/
public theorem read_grid (grid : Quadrature) (marker : Rational) : (read grid marker).grid = grid := by
  unfold read
  rfl

/-- The resulting observations retain the supplied original marker without modification. -/
public theorem read_marker (grid : Quadrature) (marker : Rational) : (read grid marker).marker = marker := by
  unfold read
  rfl

/-- Sum the actual signed arc and corner readings in exterior order. -/
@[expose] public def total (saved : Angles) : Rational :=
  saved.bottomLeft + saved.bottomRight + saved.topRight + saved.parabola + saved.crossing + saved.topLeft

/-- The exact original sampled crossing is preserved at the selected bracket and clock depth. -/
public theorem read_crossing (depth : Nat) :
    (read (Quadrature.build depth) (cut depth)).crossing = readCorner depth := by
  unfold read readCorner
  rfl

/-- Opposite tags of the original parameter paths cancel exactly, leaving four positive quarters.

The comparison uses the original signed corner and smooth arc samples on the
same retained dyadic clock. Their upper-right partner is sampled at its finish
tags, so reversing either original path preserves all paired widths exactly.
-/
public theorem total_read (grid : Quadrature) {marker : Rational} (inside : extent.Contains marker)
    (upper : marker < 1) :
    (read grid marker).total = 4 * (read grid marker).quarter := by
  have first : Clock.taggedReading grid.cells (cornerCoefficient marker) =
      -rightSlopeReading grid (firstSlope marker) (2 * marker) := by
    rw [rightSlopeReading_eq grid _ _ (fun _ tag => firstSlope_le inside tag), grid.cells_eq]
    exact Clock.taggedReading_reverse_eq_neg_finish span grid.depth (firstRate marker) (cornerCoefficient marker)
      (fun time _ => crossing_reverse marker time)
  have last : Clock.taggedReading grid.cells (smoothCoefficient marker) =
      -rightSlopeReading grid (lastSlope marker) (2 * (1 - marker)) := by
    rw [rightSlopeReading_eq grid _ _ (fun _ tag => lastSlope_le inside tag), grid.cells_eq]
    exact Clock.taggedReading_reverse_eq_neg_finish span grid.depth (lastRate marker) (smoothCoefficient marker)
      (fun time _ => smooth_reverse marker time)
  change axisReading grid 3 + axisReading grid 0 +
    (rightQuarterReading grid + rightSlopeReading grid (firstSlope marker) (2 * marker) +
      rightSlopeReading grid (lastSlope marker) (2 * (1 - marker))) +
    Clock.taggedReading grid.cells (geodesicCoefficient marker) +
    Clock.taggedReading grid.cells (cornerCoefficient marker) + axisReading grid 2 = 4 * grid.read 1
  have physical : Clock.taggedReading grid.cells (geodesicCoefficient marker) =
      Clock.taggedReading grid.cells (smoothCoefficient marker) :=
    Clock.taggedReading_congr grid.cells (fun cell _ => geodesicCoefficient_read upper cell.start)
  rw [axisReading_eq, axisReading_eq, axisReading_eq, rightQuarterReading_eq, first, physical, last]
  ring1

end Angles

end Purelib.Examples.Geometry.GraphStrip.UpperEnvelope.Euclidean
