module

public import Purelib.Examples.Geometry.GraphStrip.LineParabola
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Crossing.Area
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Crossing.Corner
import Purelib.Examples.Geometry.GraphStrip.LineParabola.Euler.Metric
public import Purelib.Examples.Geometry.GraphStrip.UpperEnvelope.Euclidean.Turning
import Purelib.Data.List.Rat.Linear
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # The retained original corner bank and its paired signed slope clocks -/

namespace Purelib.Examples.Geometry.GraphStrip.LineParabola.Euler

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Geometry.Rational.Plane
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary (ordinate)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.UpperCrossing
open Purelib.Examples.Geometry.GraphStrip.UpperEnvelope.Euclidean
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod
open Purelib.Integration.Partition renaming Interval → Clock

/-- The retained bracket interior is the only omitted physical boundary interval. -/
@[expose] public def middleSpan (candidate : Cut crossing) : Bounds :=
  (crossing.bracket candidate.depth).interval

/-- The safely retained first original graph goes from the left wall to the original lower bracket end. -/
@[expose] public def leftSpan (candidate : Cut crossing) : Bounds :=
  let original := crossing.bracket_inside candidate.depth
  ⟨0, (middleSpan candidate).lower, original.1⟩

/-- The safely retained second original graph goes from the original upper bracket end to the right wall. -/
@[expose] public def rightSpan (candidate : Cut crossing) : Bounds :=
  let original := crossing.bracket_inside candidate.depth
  ⟨(middleSpan candidate).upper, 1, original.2⟩

/-- The original rightward-ray slope leg up to the retained candidate slope. -/
@[expose] public def positiveSlopes (candidate : Cut crossing) : Bounds :=
  ⟨0, candidate.marker, candidate.marker_inside.1⟩

/-- The original slope leg inside the omitted original parabolic interval. -/
@[expose] public def omittedSlopes (candidate : Cut crossing) : Bounds :=
  ⟨candidate.marker, (middleSpan candidate).upper, candidate.inside.2⟩

/-- The whole negative-slope axis interval from the original outward line tangent to the intervening left axis. -/
@[expose] public def negativeSlopes : Bounds := ⟨-(1 / 2), 0, by decide +kernel⟩

/-- The original upper-right boundary vertex, where the vertical wall enters its parabolic graph. -/
@[expose] public def upperRight : Point Rational := ⟨1, ordinate parabola 1⟩

/-- The original upper-left boundary vertex, where the line leaves into the downward wall. -/
@[expose] public def upperLeft : Point Rational := ⟨0, ordinate line 0⟩

/-- The actual conformal metric reads an original adjacent pair of axis rays at its vertex. -/
private def axisSample (point : Point Rational) (index : Quadrant) : Rational → Rational :=
  let curve := axisCorner index
  fun time =>
    let position := curve.position 1 time
    let tangent := curve.tangent 1 time
    metricJet point ⟨0, 0⟩ ⟨position.re, position.im⟩ ⟨tangent.re, tangent.im⟩

/-- An actual original positively oriented axis connector has the canonical positive quarter rate. -/
private theorem axisSample_read (point : Point Rational) (inside : 0 ≤ point.x)
    (index : Quadrant) (time : Rational) : axisSample point index time = kernel 1 time := by
  let curve := axisCorner index
  let ray := curve.position 1 time
  let tangent := curve.tangent 1 time
  have reading : Turn.Differential.eta ray tangent = kernel 1 time := by
    have actual := axisCorner_rate index time
    change (curve.turningCoefficient 1 time).re = _ at actual
    rw [curve.turningCoefficient_unit] at actual
    exact actual
  have nonzero : ray ≠ 0 := by
    intro vanished
    have zero : Turn.Differential.eta (0 : Pair Rational 1) tangent = 0 := by
      dsimp only [Turn.Differential.eta, Pair.norm]
      change (0 * tangent.im - 0 * tangent.re) / (0 * 0 + 1 * 0 * 0) = 0
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1
    rw [vanished, zero] at reading
    exact ((kernel_pos (by decide +kernel) time).ne') reading.symm
  exact (stationary_read point ray tangent inside nonzero).trans reading

/-- The exact original axis-ray observation, retained on the supplied quarter grid. -/
private def axisRead (grid : Quadrature) (point : Point Rational) (index : Quadrant) : Rational :=
  Clock.taggedReading grid.cells (axisSample point index)

/-- Each actual positively oriented axis corner uses the same original quarter sample word. -/
private theorem axisRead_eq (grid : Quadrature) (point : Point Rational) (inside : 0 ≤ point.x)
    (index : Quadrant) : axisRead grid point index = grid.read 1 :=
  Clock.taggedReading_congr grid.cells (fun cell _ => axisSample_read point inside index cell.start)

/-- Read the actual first bank's prepared original axis-ray connector in its affine coordinates. -/
private theorem axis_position (index : Quadrant) (time : Rational) :
    let first := Quadrant.axis index
    let last := Quadrant.axis (Quadrant.next index)
    (axisCorner index).position 1 time =
      ⟨first.x + time * (last.x - first.x), first.y + time * (last.y - first.y)⟩ := by
  let first := Quadrant.axis index
  let last := Quadrant.axis (Quadrant.next index)
  have point := Line.segment_point (⟨first.x, first.y⟩ : Canonical) ⟨last.x, last.y⟩ time
  exact Pair.ext (congrArg Canonical.re point) (congrArg Canonical.im point)

/-- The original leftward direction of a graph or intermediate corner ray of displayed slope. -/
@[expose] public def slopeRay (value : Rational) : Pair Rational 1 := ⟨-1, -value⟩

/-- Both pieces at the upper right stay in the original sector between the wall and the departing parabola.

The quarter uses the intervening left ray. The positive slope leg
starts at that same ray and ends at the original parabolic tangent.
The displayed nonnegative coefficients measure both pieces against
the same original adjacent rays.
-/
public theorem upperRight_sector {time value : Rational} (timeInside : 0 ≤ time) (valueUpper : value ≤ 1) :
    let incoming : Pair Rational 1 := ⟨0, 1⟩
    let outgoing : Pair Rational 1 := ⟨(topRay parabola 1).re, (topRay parabola 1).im⟩
    0 ≤ time ∧ 0 ≤ 1 - value ∧
    (axisCorner 1).position 1 time = incoming + Pair.scale time outgoing ∧
    slopeRay value = Pair.scale (1 - value) incoming + outgoing := by
  have outgoing : (⟨(topRay parabola 1).re, (topRay parabola 1).im⟩ : Pair Rational 1) = ⟨-1, -1⟩ := by
    dsimp only [topRay]
    rw [parabola_slope]
  dsimp only
  rw [outgoing]
  refine ⟨timeInside, Arithmetic.sub_nonneg_direct valueUpper, ?_, ?_⟩
  · refine (axis_position 1 time).trans ?_
    have first : Quadrant.axis 1 = (⟨0, 1⟩ : Point Rational) := by decide +kernel
    have last : Quadrant.axis (Quadrant.next 1) = (⟨-1, 0⟩ : Point Rational) := by decide +kernel
    rw [first, last]
    apply Pair.ext
    · rw [Pair.add_re]; dsimp only [Pair.scale]; ring1
    · rw [Pair.add_im]; dsimp only [Pair.scale]; ring1
  · apply Pair.ext
    · rw [Pair.add_re]; dsimp only [Pair.scale, slopeRay]; ring1
    · rw [Pair.add_im]; dsimp only [Pair.scale, slopeRay]; ring1

/-- Both pieces at the upper left stay in the original sector between the line and the downward wall.

The first piece starts at the original line tangent and ends at the same
left ray used by the quarter. The quarter then reaches the downward wall.
The displayed coefficients give the sector of the original two incident rays.
-/
public theorem upperLeft_sector {time value : Rational}
    (timeLow : 0 ≤ time) (timeHigh : time ≤ 1) (valueLower : -(1 / 2 : Rational) ≤ value) :
    let incoming : Pair Rational 1 := ⟨(topRay line 0).re, (topRay line 0).im⟩
    let outgoing : Pair Rational 1 := ⟨0, -1⟩
    0 ≤ 1 - time ∧ 0 ≤ time + (1 / 2 : Rational) * (1 - time) ∧ 0 ≤ value + 1 / 2 ∧
    slopeRay value = incoming + Pair.scale (value + 1 / 2) outgoing ∧
    (axisCorner 2).position 1 time =
      Pair.scale (1 - time) incoming + Pair.scale (time + (1 / 2 : Rational) * (1 - time)) outgoing := by
  have incoming : (⟨(topRay line 0).re, (topRay line 0).im⟩ : Pair Rational 1) = ⟨-1, 1 / 2⟩ := by
    dsimp only [topRay]
    rw [line_slope]
    decide +kernel
  have endNonnegative : 0 ≤ 1 - time := Arithmetic.sub_nonneg_direct timeHigh
  have half : (0 : Rational) ≤ 1 / 2 := by decide +kernel
  dsimp only
  rw [incoming]
  refine ⟨endNonnegative, ?_, ?_, ?_, ?_⟩
  · exact (show (0 : Rational) = 0 + 0 by decide +kernel).trans_le
      (Arithmetic.add_le_add_direct timeLow (Arithmetic.mul_nonneg_direct half endNonnegative))
  · exact (show (0 : Rational) = -(1 / 2 : Rational) + 1 / 2 by decide +kernel).trans_le
      (Arithmetic.add_le_add_right_direct valueLower _)
  · apply Pair.ext
    · rw [Pair.add_re]; dsimp only [Pair.scale, slopeRay]; ring1
    · rw [Pair.add_im]; dsimp only [Pair.scale, slopeRay]; ring1
  · refine (axis_position 2 time).trans ?_
    have first : Quadrant.axis 2 = (⟨-1, 0⟩ : Point Rational) := by decide +kernel
    have last : Quadrant.axis (Quadrant.next 2) = (⟨0, -1⟩ : Point Rational) := by decide +kernel
    rw [first, last]
    apply Pair.ext
    · rw [Pair.add_re]; dsimp only [Pair.scale]; ring1
    · rw [Pair.add_im]; dsimp only [Pair.scale]; ring1

/-- The intrinsic turning of the original leftward ray as its slope positively advances. -/
private def positiveSlope (point : Point Rational) (slope : Rational) : Rational :=
  let ray := slopeRay slope
  metricJet point ⟨0, 0⟩ ⟨ray.re, ray.im⟩ ⟨0, -1⟩

/-- A positive unit change of the actual leftward slope reads its original reciprocal norm. -/
private theorem positiveSlope_read (point : Point Rational) (inside : 0 ≤ point.x) (value : Rational) :
    positiveSlope point value = slopeKernel value := by
  let ray : Pair Rational 1 := slopeRay value
  have nonzero : ray ≠ 0 := fun equal => (by decide +kernel : (-1 : Rational) ≠ 0) (congrArg Pair.re equal)
  refine (stationary_read point ray ⟨0, -1⟩ inside nonzero).trans ?_
  change Turn.Differential.eta (⟨-1, -value⟩ : Pair Rational 1) ⟨0, -1⟩ = _
  rw [slope_turning value 1, Fraction.Field.one_mul]

/-- The original signed crossing clock traverses the actual retained connector in decreasing slope. -/
@[expose] public def crossingTime (candidate : Cut crossing) (value : Rational) : Rational :=
  (candidate.marker - value) / (candidate.marker + 1 / 2)

/-- The original crossing clock runs within the actual affine connector on its full original slope interval. -/
public theorem crossingTime_inside (candidate : Cut crossing) {value : Rational}
    (lower : -(1 / 2 : Rational) ≤ value) (upper : value ≤ candidate.marker) :
    0 ≤ crossingTime candidate value ∧ crossingTime candidate value ≤ 1 := by
  have positive : 0 < candidate.marker + 1 / 2 :=
    Arithmetic.add_pos_of_nonneg_of_pos_direct candidate.marker_inside.1 (by decide +kernel)
  constructor
  · exact Field.div_nonneg_direct (Arithmetic.sub_nonneg_direct upper) positive.le
  · unfold crossingTime
    apply (Field.div_le_iff_pos positive).mpr
    have paid := Arithmetic.sub_le_sub_left_direct lower candidate.marker
    exact paid.trans_eq (by ring1)

/-- The affine connector at that exact time reads the same original slope coordinate. -/
private theorem crossing_slope (candidate : Cut crossing) (value : Rational) :
    blendSlope line parabola candidate.marker (crossingTime candidate value) = value := by
  let duration := candidate.marker + 1 / 2
  let time := crossingTime candidate value
  have positive : 0 < duration :=
    Arithmetic.add_pos_of_nonneg_of_pos_direct candidate.marker_inside.1 (by decide +kernel)
  have elapsed : time * duration = candidate.marker - value :=
    Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne'
  change blendSlope line parabola candidate.marker time = _
  rw [blendSlope, line_slope, parabola_slope]
  calc
    _ = candidate.marker - time * duration := by dsimp only [duration]; ring1
    _ = _ := by rw [elapsed]; ring1

/-- Read the actual original varying-metric crossing at the exact slope clock and its unit speed. -/
public def crossingSlope (candidate : Cut crossing) (value : Rational) : Rational :=
  let marker := candidate.marker
  let point : Point Rational := ⟨marker, ordinate parabola marker⟩
  metricCorner point marker (crossingTime candidate value) / (marker + 1 / 2)

/-- The same retained original signed crossing reads the negative unit slope rate. -/
public theorem crossingSlope_read (candidate : Cut crossing) (value : Rational) :
    crossingSlope candidate value = -slopeKernel value := by
  have positive : 0 < candidate.marker + 1 :=
    Arithmetic.add_pos_of_nonneg_of_pos_direct candidate.marker_inside.1 (by decide +kernel)
  have point : 0 < 1 + candidate.marker := positive.trans_eq (by ring1)
  have duration : 0 < candidate.marker + 1 / 2 :=
    Arithmetic.add_pos_of_nonneg_of_pos_direct candidate.marker_inside.1 (by decide +kernel)
  change metricCorner ⟨candidate.marker, ordinate parabola candidate.marker⟩ candidate.marker
    (crossingTime candidate value) / (candidate.marker + 1 / 2) = _
  rw [metricCorner_read _ _ _ point, cornerCoefficient_eq, crossing_slope, line_slope, parabola_slope]
  dsimp only [slopeKernel]
  have numerator : -(1 / 2 : Rational) - candidate.marker = -(candidate.marker + 1 / 2) := by ring1
  rw [numerator, Fraction.Field.div_eq_mul_inv_direct (-(candidate.marker + 1 / 2)) (1 + value ^ 2),
    Fraction.Field.div_eq_mul_inv_direct (-(candidate.marker + 1 / 2) * (1 + value ^ 2)⁻¹) (candidate.marker + 1 / 2)]
  calc
    _ = -(1 + value ^ 2)⁻¹ * ((candidate.marker + 1 / 2) * (candidate.marker + 1 / 2)⁻¹) := by ring1
    _ = _ := by rw [Fraction.Field.mul_inv_cancel _ duration.ne']; ring1

set_option genInjectivity false in
/-- A recorded corner reading has the original five signed exterior contributions and the same period grid.

The two outer top corners use their genuine intermediate left ray:
the upper-right turn uses its quarter followed by the positive slope
pieces, and the upper-left turn uses its positive slope piece followed
by its quarter. The reentrant corner follows the original affine ray
connector through the same left ray with the exact decreasing clock.
-/
public structure Corners (candidate : Cut crossing) where
  /-- The original shared period clock. -/
  grid : Quadrature
  /-- The original bottom-left corner. -/
  bottomLeft : Rational
  /-- The original bottom-right corner. -/
  bottomRight : Rational
  /-- The original segmented upper-right corner. -/
  topRight : Rational
  /-- The original negative crossing corner on its original slope intervals. -/
  crossingTurn : Rational
  /-- The original segmented upper-left corner. -/
  topLeft : Rational

namespace Corners

/-- The actual signed corner word shares the already retained original parabolic slope cells. -/
public def readOn (candidate : Cut crossing) (depth : Nat) (grid : Quadrature) (rest : List Clock)
    (_original : rest = Clock.dyadic (rightSpan candidate) depth) : Corners candidate :=
  let negative := Clock.dyadic negativeSlopes depth
  let positive := Clock.dyadic (positiveSlopes candidate) depth
  let omitted := Clock.dyadic (omittedSlopes candidate) depth
  let down := crossingSlope candidate
  ⟨grid, axisRead grid ⟨0, 0⟩ 3, axisRead grid ⟨1, 0⟩ 0,
    axisRead grid upperRight 1 + Clock.taggedReading positive (positiveSlope upperRight) +
      Clock.taggedReading omitted (positiveSlope upperRight) + Clock.taggedReading rest (positiveSlope upperRight),
    Clock.taggedReading negative down + Clock.taggedReading positive down,
    Clock.taggedReading negative (positiveSlope upperLeft) + axisRead grid upperLeft 2⟩

/-- Construct the original signed corner word with a fresh copy of the original parabolic slope cells. -/
@[expose] public def read (candidate : Cut crossing) (depth : Nat) (grid : Quadrature) : Corners candidate :=
  readOn candidate depth grid (Clock.dyadic (rightSpan candidate) depth) rfl

/-- The exact original corner construction retains the supplied period grid. -/
public theorem read_grid (candidate : Cut crossing) (depth : Nat) (grid : Quadrature) :
    (read candidate depth grid).grid = grid := by
  unfold read readOn
  rfl

/-- Sum the five original retained exterior turns in their directed order. -/
@[expose] public def total {candidate : Cut crossing} (corners : Corners candidate) : Rational :=
  corners.bottomLeft + corners.bottomRight + corners.topRight + corners.crossingTurn + corners.topLeft

/-- A linear sign change of the same actual dyadic coefficients reverses its signed total. -/
private theorem reading_neg (cells : List Clock) (read : Rational → Rational) :
    Clock.taggedReading cells (fun time => -read time) = -Clock.taggedReading cells read := by
  have same : Clock.taggedReading cells (fun time => -read time) =
      Clock.taggedReading cells (fun time => (-1 : Rational) * read time + 0) :=
    Clock.taggedReading_congr cells (fun _ _ => by ring1)
  have zero : Clock.taggedReading cells (fun _ => 0) = 0 := by
    unfold Clock.taggedReading
    exact (Purelib.Data.List.Rat.Linear.sum_congr _ _ cells
      (fun item _ => Fraction.Field.mul_zero_direct item.signedLength)).trans
      (Purelib.Data.List.Rat.Linear.sum_zero cells)
  rw [same, Clock.taggedReading_linear, zero]
  ring1

/-- The signed corner word and the original smooth parabolic shape have exactly four retained quarters.

All slope pieces use the same tags and true opposite unit rates. This
algebra compares their original sampled totals before adding any metric
curvature or connection contribution.
-/
public theorem total_read (candidate : Cut crossing) (depth : Nat) (grid : Quadrature) :
    (read candidate depth grid).total =
      4 * grid.read 1 + Clock.taggedReading (Clock.dyadic (omittedSlopes candidate) depth) slopeKernel +
        Clock.taggedReading (Clock.dyadic (rightSpan candidate) depth) slopeKernel := by
  let period := grid.read 1
  let negative := Clock.dyadic negativeSlopes depth
  let positive := Clock.dyadic (positiveSlopes candidate) depth
  let omitted := Clock.dyadic (omittedSlopes candidate) depth
  let rest := Clock.dyadic (rightSpan candidate) depth
  have right (cells : List Clock) : Clock.taggedReading cells (positiveSlope upperRight) =
      Clock.taggedReading cells slopeKernel :=
    Clock.taggedReading_congr cells (fun cell _ => positiveSlope_read upperRight (by decide +kernel) cell.start)
  have left : Clock.taggedReading negative (positiveSlope upperLeft) =
      Clock.taggedReading negative slopeKernel :=
    Clock.taggedReading_congr negative (fun cell _ => positiveSlope_read upperLeft (by decide +kernel) cell.start)
  have across (cells : List Clock) : Clock.taggedReading cells (crossingSlope candidate) =
      -Clock.taggedReading cells slopeKernel :=
    (Clock.taggedReading_congr cells (fun cell _ => crossingSlope_read candidate cell.start)).trans
      (reading_neg cells slopeKernel)
  change axisRead grid ⟨0, 0⟩ 3 + axisRead grid ⟨1, 0⟩ 0 +
    (axisRead grid upperRight 1 + Clock.taggedReading positive (positiveSlope upperRight) +
      Clock.taggedReading omitted (positiveSlope upperRight) + Clock.taggedReading rest (positiveSlope upperRight)) +
    (Clock.taggedReading negative (crossingSlope candidate) +
      Clock.taggedReading positive (crossingSlope candidate)) +
    (Clock.taggedReading negative (positiveSlope upperLeft) + axisRead grid upperLeft 2) =
    4 * period + Clock.taggedReading omitted slopeKernel + Clock.taggedReading rest slopeKernel
  rw [axisRead_eq grid ⟨0, 0⟩ (by decide +kernel) 3, axisRead_eq grid ⟨1, 0⟩ (by decide +kernel) 0,
    axisRead_eq grid upperRight (by decide +kernel) 1, axisRead_eq grid upperLeft (by decide +kernel) 2,
    right, right, right, left, across, across]
  ring1

end Corners

end Purelib.Examples.Geometry.GraphStrip.LineParabola.Euler
