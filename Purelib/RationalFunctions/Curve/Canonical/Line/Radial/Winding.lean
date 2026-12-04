module

public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial
public import Purelib.Geometry.Rational.Plane.Turn.Path.Cover
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.HalfPlane
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Polynomial.Geometry.Grid.AxisWalks
import Purelib.Data.Rat.Sign.Typed
import Purelib.Data.Sign.Pair.Cut
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega

/-!
# The original scanner on retained radial cells

The independently retained cover supplies every prefix reading. Actual
closed-quadrant membership on an original affine cell identifies its signed
positive-cut increment, and the original exhaustive partition walk telescopes
those same readings without constructing another cover or path.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Winding

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Sign.Pair
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions (Interval)
open Purelib.Polynomial.Geometry.Grid

/-- A whole original affine subinterval in one closed quadrant determines its same scanner-prefix increment.

The actual preparation and independent comparison remain supplied. Their
original cover and coordinate polynomials are read directly, including
zero-width queried intervals and either geometric traversal orientation.
-/
theorem quadrant_prefix_difference (start finish : Canonical)
    (source : RationalCurve) (source_eq : source = segment start finish)
    (whole : RationalCurve.Turning.Prepared source 0 1) (parameter : Rational)
    (comparison : Path.Winding.Comparison whole.edge parameter) (entry : Quadrant) (first last : Rational)
    (firstInside : comparison.interval.Contains first) (lastInside : comparison.interval.Contains last)
    (ordered : first ≤ last)
    (contains : ∀ time, first ≤ time → time ≤ last → Quadrant.Contains entry (coordinates start finish time)) :
    comparison.traversal.cover.prefixCount last - comparison.traversal.cover.prefixCount first =
      if entry.val = 3 then
        Cut.lowerIndicator (Sign.ofCoordinate (whole.edge.imagPart.eval first)) -
          Cut.lowerIndicator (Sign.ofCoordinate (whole.edge.imagPart.eval last)) else 0 := by
  cases source_eq
  apply comparison.quadrant_prefix_difference entry first last firstInside lastInside ordered
  intro time lower upper
  have real := segment_edge_real start finish whole time
  have imaginary := segment_edge_imaginary start finish whole time
  rewrite [real, imaginary]
  exact contains time lower upper

/-- A whole original affine edge in one closed quadrant reads its actual endpoint positive-cut indicators.

The supplied comparison keeps its original cover and normalization caches.
Its true unit interval and whole-edge quadrant membership specialize the
same cover-prefix law, so no restricted cover, scan or proposed crossing
count is introduced, including constant affine edges.
-/
theorem quadrant_crossings (start finish : Canonical)
    (source : RationalCurve) (source_eq : source = segment start finish)
    (whole : RationalCurve.Turning.Prepared source 0 1) (parameter : Rational)
    (comparison : Path.Winding.Comparison whole.edge parameter) (entry : Quadrant)
    (contains : ∀ time, 0 ≤ time → time ≤ 1 → Quadrant.Contains entry (coordinates start finish time)) :
    comparison.traversal.crossings = if entry.val = 3 then
      Cut.lowerIndicator (Sign.ofCoordinate start.im) - Cut.lowerIndicator (Sign.ofCoordinate finish.im) else 0 := by
  cases source_eq
  have lower : comparison.interval.lower = 0 := comparison.start_eq.trans whole.edge_start
  have upper : comparison.interval.upper = 1 := comparison.stop_eq.trans whole.edge_stop
  have firstInside : comparison.interval.Contains 0 := by
    change comparison.interval.lower ≤ 0 ∧ 0 ≤ comparison.interval.upper
    rewrite [lower, upper]
    constructor <;> decide
  have lastInside : comparison.interval.Contains 1 := by
    change comparison.interval.lower ≤ 1 ∧ 1 ≤ comparison.interval.upper
    rewrite [lower, upper]
    constructor <;> decide
  have first := comparison.traversal.cover.prefix_lower
  have last := comparison.traversal.cover.prefix_upper
  rewrite [lower] at first
  rewrite [upper] at last
  have actual := quadrant_prefix_difference start finish (segment start finish) rfl whole parameter comparison
    entry 0 1 firstInside lastInside (by decide) contains
  rewrite [first, last] at actual
  have initial : whole.edge.imagPart.eval 0 = start.im :=
    (segment_edge_imaginary start finish whole 0).trans (by ring1)
  have terminal : whole.edge.imagPart.eval 1 = finish.im :=
    (segment_edge_imaginary start finish whole 1).trans (by ring1)
  rewrite [initial, terminal] at actual
  exact comparison.traversal.crossings_eq.trans ((show comparison.traversal.cover.crossings =
    comparison.traversal.cover.crossings - 0 by omega0).trans actual)

/-- Each actual cell of the original retained axis partition has its derived independent scanner-prefix increment. -/
theorem cell_prefix_difference (start finish : Canonical)
    (source : RationalCurve) (source_eq : source = segment start finish)
    (whole : RationalCurve.Turning.Prepared source 0 1) (parameter : Rational)
    (comparison : Path.Winding.Comparison whole.edge parameter)
    (actual : AxisPartition 0 1 (cuts start finish)) (cell : Interval) (member : cell ∈ actual.intervals) :
    comparison.traversal.cover.prefixCount cell.upper - comparison.traversal.cover.prefixCount cell.lower =
      if (quadrant start finish cell).val = 3 then
        Cut.lowerIndicator (Sign.ofCoordinate (whole.edge.imagPart.eval cell.lower)) -
          Cut.lowerIndicator (Sign.ofCoordinate (whole.edge.imagPart.eval cell.upper)) else 0 := by
  have bounds := actual.interval_bounds member
  have lowerInside : comparison.interval.Contains cell.lower := by
    change comparison.interval.lower ≤ cell.lower ∧ cell.lower ≤ comparison.interval.upper
    rewrite [comparison.start_eq, comparison.stop_eq, whole.edge_start, whole.edge_stop]
    exact ⟨bounds.1, cell.ordered.le.trans bounds.2⟩
  have upperInside : comparison.interval.Contains cell.upper := by
    change comparison.interval.lower ≤ cell.upper ∧ cell.upper ≤ comparison.interval.upper
    rewrite [comparison.start_eq, comparison.stop_eq, whole.edge_start, whole.edge_stop]
    exact ⟨bounds.1.trans cell.ordered.le, bounds.2⟩
  exact quadrant_prefix_difference start finish source source_eq whole parameter comparison
    (quadrant start finish cell) cell.lower cell.upper lowerInside upperInside cell.ordered.le
    (fun time lower upper => quadrant_contains start finish actual member time ⟨lower, upper⟩)

/-- Prefix differences along an actual retained increasing walk telescope to its original endpoints. -/
private theorem prefix_sum_walk (reading : Rational → Int) {intervals : List Interval} :
    {first last : Rational} → (walk : AxisWalks.IncreasingWalk intervals first last) →
      walk.edges.foldr (fun cell total => reading cell.upper - reading cell.lower + total) 0 =
        reading last - reading first
  | _, _, .nil _ => by change 0 = _ - _; omega0
  | _, finish, .cons cell _ tail => by
      change reading cell.upper - reading cell.lower +
        tail.edges.foldr (fun cell total => reading cell.upper - reading cell.lower + total) 0 = _
      rewrite [prefix_sum_walk reading tail]
      change reading cell.upper - reading cell.lower + (reading finish - reading cell.upper) =
        reading finish - reading cell.lower
      omega0

/-- The exhaustive original axis partition telescopes the same cover prefixes to its retained crossing cache. -/
theorem partition_prefix_sum (start finish : Canonical) (source : RationalCurve)
    (whole : RationalCurve.Turning.Prepared source 0 1) (parameter : Rational)
    (comparison : Path.Winding.Comparison whole.edge parameter)
    (actual : AxisPartition 0 1 (cuts start finish)) :
    actual.intervals.foldr (fun cell total => comparison.traversal.cover.prefixCount cell.upper -
      comparison.traversal.cover.prefixCount cell.lower + total) 0 = comparison.traversal.crossings := by
  have telescope := prefix_sum_walk (comparison.traversal.cover.prefixCount) actual.walk
  rewrite [actual.walk_edges] at telescope
  have lower := comparison.traversal.cover.prefix_lower
  have upper := comparison.traversal.cover.prefix_upper
  rewrite [comparison.start_eq, whole.edge_start] at lower
  rewrite [comparison.stop_eq, whole.edge_stop] at upper
  exact telescope.trans (by
    rewrite [upper, lower]
    exact (show comparison.traversal.cover.crossings - 0 = comparison.traversal.cover.crossings by omega0).trans
      comparison.traversal.crossings_eq.symm)

/-- The same actual interval occurrences retain equal finite sums of their derived scanner readings. -/
private theorem cells_sum_eq (start finish : Canonical) (source : RationalCurve)
    (source_eq : source = segment start finish) (whole : RationalCurve.Turning.Prepared source 0 1)
    (parameter : Rational) (comparison : Path.Winding.Comparison whole.edge parameter)
    (actual : AxisPartition 0 1 (cuts start finish)) : (cells : List Interval) →
    (∀ cell, cell ∈ cells → cell ∈ actual.intervals) →
    cells.foldr (fun cell total => comparison.traversal.cover.prefixCount cell.upper -
      comparison.traversal.cover.prefixCount cell.lower + total) 0 =
    cells.foldr (fun cell total => (if (quadrant start finish cell).val = 3 then
      Cut.lowerIndicator (Sign.ofCoordinate (whole.edge.imagPart.eval cell.lower)) -
        Cut.lowerIndicator (Sign.ofCoordinate (whole.edge.imagPart.eval cell.upper)) else 0) + total) 0
  | [], _ => rfl
  | cell :: remaining, original => by
      change (comparison.traversal.cover.prefixCount cell.upper -
        comparison.traversal.cover.prefixCount cell.lower) + _ = _
      rewrite [cell_prefix_difference start finish source source_eq whole parameter comparison actual cell
        (original cell List.mem_cons_self)]
      exact congrArg (fun tail => (if (quadrant start finish cell).val = 3 then
        Cut.lowerIndicator (Sign.ofCoordinate (whole.edge.imagPart.eval cell.lower)) -
          Cut.lowerIndicator (Sign.ofCoordinate (whole.edge.imagPart.eval cell.upper)) else 0) + tail)
        (cells_sum_eq start finish source source_eq whole parameter comparison actual remaining
          (fun entry member => original entry (List.mem_cons_of_mem cell member)))

/-- The original exhaustive radial partition computes the same independently cached scanner crossing count.

Only actual quadrant-three cells contribute their original endpoint lower
indicators. The included positive-real-axis convention is retained, and
the complete finite occurrence list comes from the original partition walk.
-/
theorem partition_crossings (start finish : Canonical) (source : RationalCurve)
    (source_eq : source = segment start finish) (whole : RationalCurve.Turning.Prepared source 0 1)
    (parameter : Rational) (comparison : Path.Winding.Comparison whole.edge parameter)
    (actual : AxisPartition 0 1 (cuts start finish)) :
    comparison.traversal.crossings = actual.intervals.foldr (fun cell total =>
      (if (quadrant start finish cell).val = 3 then
        Cut.lowerIndicator (Sign.ofCoordinate (whole.edge.imagPart.eval cell.lower)) -
          Cut.lowerIndicator (Sign.ofCoordinate (whole.edge.imagPart.eval cell.upper)) else 0) + total) 0 :=
  (partition_prefix_sum start finish source whole parameter comparison actual).symm.trans
    (cells_sum_eq start finish source source_eq whole parameter comparison actual actual.intervals
      (fun _ member => member))

/-- The original raw winding retains factor four and its actual positive-cut endpoint phases over the same cells. -/
theorem partition_raw_eq (start finish : Canonical) (source : RationalCurve)
    (source_eq : source = segment start finish) (whole : RationalCurve.Turning.Prepared source 0 1)
    (parameter : Rational) (comparison : Path.Winding.Comparison whole.edge parameter)
    (actual : AxisPartition 0 1 (cuts start finish)) :
    whole.edge.doubledWinding = Path.Winding.quarterPhase whole.edge whole.edge.stop -
      Path.Winding.quarterPhase whole.edge whole.edge.start +
        4 * actual.intervals.foldr (fun cell total =>
          (if (quadrant start finish cell).val = 3 then
            Cut.lowerIndicator (Sign.ofCoordinate (whole.edge.imagPart.eval cell.lower)) -
              Cut.lowerIndicator (Sign.ofCoordinate (whole.edge.imagPart.eval cell.upper)) else 0) + total) 0 := by
  have raw := comparison.raw_eq
  rewrite [partition_crossings start finish source source_eq whole parameter comparison actual] at raw
  exact raw

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Winding
