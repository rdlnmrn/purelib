module

public import Purelib.Geometry.Rational.Polygon.Vertical.Period.SourceBoundary.Clock.Intrinsic
public import Purelib.Integration.Partition.Interval.Reading.Clock
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.List.Fold
import Purelib.Data.List.Map
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Finite weight payment on the exact original exterior half-side clock -/

namespace Purelib.Geometry.Rational.Polygon.Vertical

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order

/-- Both original projective halves stay in the same original unit edge clock. -/
public theorem SourceSegment.halfParameter_inUnit (segment : SourceSegment) (last : Bool)
    {time : Rational} (lower : 0 ≤ time) (upper : time ≤ 1) :
    0 ≤ segment.halfParameter last time ∧ segment.halfParameter last time ≤ 1 := by
  let width := segment.clock.upper - segment.clock.lower
  have widthLow : 0 ≤ width := Arithmetic.sub_nonneg_direct segment.clock.ordered.le
  have zeroOne : (0 : Rational) ≤ 1 := by decide +kernel
  have denominator := halfClockDenominator_ge_one last lower upper
  have positive := (show (0 : Rational) < 1 by decide +kernel).trans_le denominator
  have numerator : 0 ≤ (if last then (1 : Rational) else time) ∧
      (if last then (1 : Rational) else time) ≤ halfClockDenominator last time := by
    cases last
    · change 0 ≤ time ∧ time ≤ 1 + time
      exact ⟨lower, (show time = 0 + time by ring1).trans_le
        (Arithmetic.add_le_add_direct zeroOne le_rfl)⟩
    · exact ⟨zeroOne, denominator⟩
  have clockLow : 0 ≤ halfClock last time := Field.div_nonneg_direct numerator.1 positive.le
  have clockHigh : halfClock last time ≤ 1 :=
    (Field.div_le_iff_pos positive).mpr (numerator.2.trans_eq (by ring1))
  change 0 ≤ segment.clock.lower + width * halfClock last time ∧
    segment.clock.lower + width * halfClock last time ≤ 1
  exact ⟨(show (0 : Rational) = 0 + 0 by decide +kernel).trans_le
    (Arithmetic.add_le_add_direct segment.nonnegative (Arithmetic.mul_nonneg_direct widthLow clockLow)),
    ((Arithmetic.add_le_add_direct le_rfl
      (Arithmetic.mul_le_mul_of_nonneg_left_direct clockHigh widthLow)).trans_eq
      (show segment.clock.lower + width * 1 = segment.clock.upper by dsimp only [width]; ring1)).trans
      segment.atMostOne⟩

end Purelib.Geometry.Rational.Polygon.Vertical

namespace Purelib.Geometry.Rational.Polygon.Vertical.Region.PeriodSources

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature span)

variable {loops : List (List (Point Rational))} {region : Region loops}
  {metric : Field} {metricDepth : Nat}

/-- The original edge parameter's secant error uses the actual source segment width. -/
private theorem halfParameter_error (segment : SourceSegment) (last : Bool) {first final : Rational}
    (low : 0 ≤ first) (ordered : first ≤ final) (high : final ≤ 1) :
    let width := segment.clock.upper - segment.clock.lower
    Fraction.abs (segment.halfParameter last final - segment.halfParameter last first -
      (width * halfClockSpeed last first) * (final - first)) ≤ width * (final - first) ^ 2 := by
  let width := segment.clock.upper - segment.clock.lower
  have widthLow : 0 ≤ width := Arithmetic.sub_nonneg_direct segment.clock.ordered.le
  have error : segment.halfParameter last final - segment.halfParameter last first -
      (width * halfClockSpeed last first) * (final - first) =
      width * (halfClock last final - halfClock last first - halfClockSpeed last first * (final - first)) := by
    dsimp only [SourceSegment.halfParameter, width]
    ring1
  change Fraction.abs (segment.halfParameter last final - segment.halfParameter last first -
    (width * halfClockSpeed last first) * (final - first)) ≤ _
  rw [error, Bounds.Abs.abs_mul_direct, Bounds.Abs.abs_of_nonnegative widthLow]
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct (halfClock_remainder last low ordered high) widthLow

/-- Compare the actual native tagged half-side reading with the affine edge integrand on its original mapped cells.

The two readings retain exactly the same physical tags. The error comes
from the original derivative weight versus the mapped endpoint width. The
bound uses the native dyadic step, the actual original subsegment width,
and a bound on the affine integrand at the original mapped tags.
-/
public theorem sourceHalfReading_error (sources : PeriodSources region metric metricDepth)
    (grid clock : Quadrature) (index : Fin region.triangles.sourceTransitions.length)
    (last : Bool) (magnitude : Rational)
    (bounded : let segment := (region.triangles.sourceTransitions.get index).1
      ∀ time, span.Contains time →
        Fraction.abs (sources.edgeTurningCoefficient grid segment.edge (segment.halfParameter last time)) ≤ magnitude) :
    let actual := (region.surface.exteriorTransitions.get (region.exteriorClockBijection.forward index)).1
    let segment := (region.triangles.sourceTransitions.get index).1
    Fraction.abs (Cell.taggedReading clock.cells (sources.jets.smoothCoefficient sources.connection grid actual last) -
      Cell.taggedReading (segment.mappedHalfCells clock last) (sources.edgeTurningCoefficient grid segment.edge)) ≤
      (1 / 2 : Rational) ^ clock.depth * (segment.clock.upper - segment.clock.lower) * magnitude := by
  let actual := (region.surface.exteriorTransitions.get (region.exteriorClockBijection.forward index)).1
  let segment := (region.triangles.sourceTransitions.get index).1
  let width := segment.clock.upper - segment.clock.lower
  let parameter := segment.halfParameter last
  let speed (time : Rational) := width * halfClockSpeed last time
  let original := sources.jets.smoothCoefficient sources.connection grid actual last
  let target := sources.edgeTurningCoefficient grid segment.edge
  have widthLow : 0 ≤ width := Arithmetic.sub_nonneg_direct segment.clock.ordered.le
  have coefficient (time : Rational) (inside : span.Contains time) :
      Fraction.abs (original time - speed time * target (parameter time)) ≤ 0 := by
    have same : original time = speed time * target (parameter time) :=
      sources.sourceHalfCoefficient grid index last time inside.1 inside.2
    rw [same, show speed time * target (parameter time) - speed time * target (parameter time) = 0 by ring1]
    decide +kernel
  have rate (cell : Cell) (found : cell ∈ Cell.dyadic span clock.depth) :
      Fraction.abs (parameter cell.finish - parameter cell.start - speed cell.start * cell.signedLength) ≤
        width * cell.signedLength ^ 2 := by
    have inside := Cell.dyadic_contained span clock.depth found
    exact halfParameter_error segment last inside.1.1 (Cell.dyadic_ordered span clock.depth cell found) inside.2.2
  have paid := Cell.taggedReading_clock_error span clock.depth parameter speed original target
    0 width magnitude widthLow coefficient rate bounded
  rw [← clock.cells_eq, show span.width = 1 by decide +kernel] at paid
  exact paid.trans_eq (by ring1)

/-- Both retained native half-sides pay their own weight errors on the same original mapped subsegment.

The first and second native clocks keep every original tag. Adding their
error bounds gives the original subsegment width times twice the native step.
-/
public theorem sourceSegmentReading_error (sources : PeriodSources region metric metricDepth)
    (grid clock : Quadrature) (index : Fin region.triangles.sourceTransitions.length)
    (magnitude : Rational)
    (bounded : let segment := (region.triangles.sourceTransitions.get index).1
      ∀ last time, span.Contains time →
        Fraction.abs (sources.edgeTurningCoefficient grid segment.edge (segment.halfParameter last time)) ≤ magnitude) :
    let actual := (region.surface.exteriorTransitions.get (region.exteriorClockBijection.forward index)).1
    let segment := (region.triangles.sourceTransitions.get index).1
    Fraction.abs (sources.jets.smoothAt sources.connection grid clock actual -
      Cell.taggedReading (segment.mappedCells clock) (sources.edgeTurningCoefficient grid segment.edge)) ≤
      2 * (1 / 2 : Rational) ^ clock.depth * (segment.clock.upper - segment.clock.lower) * magnitude := by
  let actual := (region.surface.exteriorTransitions.get (region.exteriorClockBijection.forward index)).1
  let segment := (region.triangles.sourceTransitions.get index).1
  let native (last : Bool) := Cell.taggedReading clock.cells
    (sources.jets.smoothCoefficient sources.connection grid actual last)
  let mapped (last : Bool) := Cell.taggedReading (segment.mappedHalfCells clock last)
    (sources.edgeTurningCoefficient grid segment.edge)
  have first := sources.sourceHalfReading_error grid clock index false magnitude (bounded false)
  have final := sources.sourceHalfReading_error grid clock index true magnitude (bounded true)
  have append : Cell.taggedReading (segment.mappedCells clock) (sources.edgeTurningCoefficient grid segment.edge) =
      mapped false + mapped true := by
    unfold SourceSegment.mappedCells mapped Cell.taggedReading
    rw [Purelib.Data.List.Map.map_append, Purelib.Data.List.Fold.sum_append
      Fraction.Field.zero_add Fraction.Field.add_assoc]
  change Fraction.abs ((native false + native true) -
    Cell.taggedReading (segment.mappedCells clock) (sources.edgeTurningCoefficient grid segment.edge)) ≤ _
  rw [append, show native false + native true - (mapped false + mapped true) =
    (native false - mapped false) + (native true - mapped true) by ring1]
  refine (Bounds.Abs.abs_add_le_direct _ _).trans
    ((Arithmetic.add_le_add_direct first final).trans_eq ?_)
  ring1

end Purelib.Geometry.Rational.Polygon.Vertical.Region.PeriodSources
