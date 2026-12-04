module

public import Purelib.Geometry.Rational.Polygon.Vertical.Period.SourceBoundary
public import Purelib.Integration.Partition.Interval.Chain.Map
-- The original edge segment builder is reduced to its exact cached axis.
import Purelib.Geometry.Rational.Polygon.Vertical.Exterior
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Polynomial.Geometry.Grid.AxisWalks
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.List.Flatten
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Membership
import Purelib.Data.List.Append
import Purelib.Tactic.Ring

/-! # Original source clocks of the mapped exterior half-side cells -/

namespace Purelib.Geometry.Rational.Polygon.Vertical

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.List
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions renaming Interval → AxisCell
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.Geometry.Plane (Point)
open Purelib.Polynomial.Geometry.Grid.AxisWalks (IncreasingWalk)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

/-- The denominator of the original exterior half-side clock in the segment parameter. -/
@[expose] public def halfClockDenominator (last : Bool) (time : Rational) : Rational :=
  if last then 2 - time else 1 + time

/-- The original projective half clock as a fraction of the whole directed segment. -/
@[expose] public def halfClock (last : Bool) (time : Rational) : Rational :=
  (if last then 1 else time) / halfClockDenominator last time

/-- The derivative of the original projective half clock in the whole segment parameter. -/
@[expose] public def halfClockSpeed (last : Bool) (time : Rational) : Rational :=
  1 / (halfClockDenominator last time * halfClockDenominator last time)

/-- The actual projective half denominators are at least one on their native unit clocks. -/
public theorem halfClockDenominator_ge_one (last : Bool) {time : Rational} (lower : 0 ≤ time) (upper : time ≤ 1) :
    1 ≤ halfClockDenominator last time := by
  cases last
  · exact (show (1 : Rational) = 1 + 0 by decide +kernel).trans_le
      (Arithmetic.add_le_add_direct le_rfl lower)
  · exact (show (1 : Rational) = 2 - 1 by decide +kernel).trans_le
      (Arithmetic.sub_le_sub_left_direct upper 2)

/-- The positive endpoint denominators give the exact signed width of an original mapped time interval. -/
public theorem halfClock_sub (last : Bool) {left right : Rational}
    (leftLow : 0 ≤ left) (leftHigh : left ≤ 1) (rightLow : 0 ≤ right) (rightHigh : right ≤ 1) :
    halfClock last right - halfClock last left =
      (right - left) / (halfClockDenominator last right * halfClockDenominator last left) := by
  have leftPos := (show (0 : Rational) < 1 by decide +kernel).trans_le
    (halfClockDenominator_ge_one last leftLow leftHigh)
  have rightPos := (show (0 : Rational) < 1 by decide +kernel).trans_le
    (halfClockDenominator_ge_one last rightLow rightHigh)
  unfold halfClock
  rw [Fraction.Field.div_sub_div_direct _ _ _ _ rightPos.ne' leftPos.ne']
  congr 1
  cases last
  · change right * (1 + left) - left * (1 + right) = right - left
    ring1
  · change 1 * (2 - left) - 1 * (2 - right) = right - left
    ring1

/-- Every forward interval has a nonnegative mapped width at most its own native width. -/
public theorem halfClock_sub_bounds (last : Bool) {left right : Rational}
    (lower : 0 ≤ left) (ordered : left ≤ right) (upper : right ≤ 1) :
    0 ≤ halfClock last right - halfClock last left ∧
      halfClock last right - halfClock last left ≤ right - left := by
  have onePos : (0 : Rational) < 1 := by decide +kernel
  have a := halfClockDenominator_ge_one last lower (ordered.trans upper)
  have b := halfClockDenominator_ge_one last (lower.trans ordered) upper
  have bottom := Arithmetic.mul_pos_direct (onePos.trans_le b) (onePos.trans_le a)
  have floor : 1 ≤ halfClockDenominator last right * halfClockDenominator last left :=
    (show (1 : Rational) = 1 * 1 by decide +kernel).trans_le
      (Arithmetic.mul_le_mul_direct b a onePos.le (onePos.trans_le b).le)
  have width := Arithmetic.sub_nonneg_direct ordered
  rw [halfClock_sub last lower (ordered.trans upper) (lower.trans ordered) upper]
  refine ⟨Field.div_nonneg_direct width bottom.le, (Field.div_le_iff_pos bottom).mpr ?_⟩
  exact (show right - left = (right - left) * 1 by ring1).trans_le
    (Arithmetic.mul_le_mul_of_nonneg_left_direct floor width)

/-- The original mapped width differs from the left-tag derivative weight by at most the squared native width.

The two exact projective denominators are at least one. Their difference is
the signed original native width, so the bound is uniform over both halves.
-/
public theorem halfClock_remainder (last : Bool) {left right : Rational}
    (lower : 0 ≤ left) (ordered : left ≤ right) (upper : right ≤ 1) :
    Fraction.abs (halfClock last right - halfClock last left - halfClockSpeed last left * (right - left)) ≤
      (right - left) ^ 2 := by
  let first := halfClockDenominator last left
  let final := halfClockDenominator last right
  let width := right - left
  have onePos : (0 : Rational) < 1 := by decide +kernel
  have firstFloor : 1 ≤ first := halfClockDenominator_ge_one last lower (ordered.trans upper)
  have finalFloor : 1 ≤ final := halfClockDenominator_ge_one last (lower.trans ordered) upper
  have firstPos := onePos.trans_le firstFloor
  have finalPos := onePos.trans_le finalFloor
  have widthLow : 0 ≤ width := Arithmetic.sub_nonneg_direct ordered
  have productPos := Arithmetic.mul_pos_direct finalPos firstPos
  have bottomPos := Arithmetic.mul_pos_direct productPos firstPos
  have productFloor : 1 ≤ final * first :=
    (show (1 : Rational) = 1 * 1 by decide +kernel).trans_le
      (Arithmetic.mul_le_mul_direct finalFloor firstFloor onePos.le finalPos.le)
  have bottomFloor : 1 ≤ final * first * first :=
    (show (1 : Rational) = 1 * 1 by decide +kernel).trans_le
      (Arithmetic.mul_le_mul_direct productFloor firstFloor onePos.le productPos.le)
  have derivative : halfClockSpeed last left * width = width / (first * first) := by
    change (1 / (first * first)) * width = _
    rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
    ring1
  have difference : width / (final * first) - width / (first * first) =
      (width * (first - final)) / (final * first * first) := by
    rw [Fraction.Field.div_sub_div_direct _ _ _ _ productPos.ne'
      (Arithmetic.mul_pos_direct firstPos firstPos).ne']
    rw [show width * (first * first) - width * (final * first) = first * (width * (first - final)) by ring1,
      show (final * first) * (first * first) = first * (final * first * first) by ring1,
      Fraction.Field.mul_div_mul_left_direct _ _ _ firstPos.ne']
  have denominatorDifference : Fraction.abs (first - final) = width := by
    cases last
    · change Fraction.abs ((1 + left) - (1 + right)) = width
      rw [show (1 + left) - (1 + right) = -width by dsimp only [width]; ring1,
        Bounds.Abs.abs_neg_direct, Bounds.Abs.abs_of_nonnegative widthLow]
    · change Fraction.abs ((2 - left) - (2 - right)) = width
      rw [show (2 - left) - (2 - right) = width by dsimp only [width]; ring1,
        Bounds.Abs.abs_of_nonnegative widthLow]
  rw [halfClock_sub last lower (ordered.trans upper) (lower.trans ordered) upper]
  change Fraction.abs (width / (final * first) - halfClockSpeed last left * width) ≤ width ^ 2
  rw [derivative, difference, Fraction.Field.div_eq_mul_inv_direct, Bounds.Abs.abs_mul_direct,
    Bounds.Abs.abs_mul_direct, Bounds.Abs.abs_of_nonnegative widthLow, denominatorDifference,
    Bounds.Abs.abs_of_nonnegative (Field.inv_pos_direct bottomPos).le]
  rw [← Fraction.Field.div_eq_mul_inv_direct]
  apply (Field.div_le_iff_pos bottomPos).mpr
  have comparison := Arithmetic.mul_le_mul_of_nonneg_left_direct bottomFloor (Arithmetic.sq_nonneg_direct width)
  refine (show width * width = width ^ 2 * 1 by ring1).trans_le comparison

/-- Read the original scalar interval of a retained source segment. -/
@[expose] public def SourceSegment.sourceInterval (segment : SourceSegment) : Cell :=
  ⟨segment.clock.lower, segment.clock.upper⟩

/-- The original half-side parameter embedded in its containing original edge clock. -/
@[expose] public def SourceSegment.halfParameter (segment : SourceSegment) (last : Bool) (time : Rational) : Rational :=
  segment.clock.lower + (segment.clock.upper - segment.clock.lower) * halfClock last time

/-- Both actual native half-side banks mapped in their original forward order. -/
@[expose] public def SourceSegment.mappedHalfCells (segment : SourceSegment) (clock : Quadrature) (last : Bool) :
    List Cell :=
  clock.cells.map fun cell => ⟨segment.halfParameter last cell.start, segment.halfParameter last cell.finish⟩

/-- The two native half-side banks of the same original source segment, retaining all occurrences. -/
@[expose] public def SourceSegment.mappedCells (segment : SourceSegment) (clock : Quadrature) : List Cell :=
  segment.mappedHalfCells clock false ++ segment.mappedHalfCells clock true

/-- Both actual native half-side banks traverse the whole original subsegment. -/
public theorem SourceSegment.mappedCells_chain (segment : SourceSegment) (clock : Quadrature) :
    Cell.Chain segment.clock.lower segment.clock.upper (segment.mappedCells clock) := by
  have first := clock.chain.map (segment.halfParameter false)
  have last := clock.chain.map (segment.halfParameter true)
  change Cell.Chain (segment.halfParameter false 0) (segment.halfParameter false 1)
    (segment.mappedHalfCells clock false) at first
  change Cell.Chain (segment.halfParameter true 0) (segment.halfParameter true 1)
    (segment.mappedHalfCells clock true) at last
  have start : segment.halfParameter false 0 = segment.clock.lower := by
    dsimp only [SourceSegment.halfParameter]
    rw [show halfClock false 0 = 0 by decide +kernel]
    ring1
  have join : segment.halfParameter false 1 = segment.halfParameter true 0 := by
    dsimp only [SourceSegment.halfParameter]
    rw [show halfClock false 1 = halfClock true 0 by decide +kernel]
  have finish : segment.halfParameter true 1 = segment.clock.upper := by
    dsimp only [SourceSegment.halfParameter]
    rw [show halfClock true 1 = 1 by decide +kernel]
    ring1
  rw [start, join] at first
  rw [finish] at last
  exact first.append last

/-- Mapped cells remain forward and each actual mapped width is bounded by the original native mesh. -/
public theorem SourceSegment.mappedCells_width (segment : SourceSegment) (clock : Quadrature)
    {cell : Cell} (member : cell ∈ segment.mappedCells clock) :
    cell.start ≤ cell.finish ∧ cell.signedLength ≤ (1 / 2 : Rational) ^ clock.depth := by
  have fromHalf (last : Bool) (present : cell ∈ segment.mappedHalfCells clock last) :
      cell.start ≤ cell.finish ∧ cell.signedLength ≤ (1 / 2 : Rational) ^ clock.depth := by
    obtain ⟨native, original, mapped⟩ := Map.mem_map.mp present
    rw [← mapped]
    have contained := clock.contained original
    have ordered := clock.ordered native original
    have bound := halfClock_sub_bounds last contained.1.1 ordered contained.2.2
    let width := segment.clock.upper - segment.clock.lower
    have widthLow : 0 ≤ width := Arithmetic.sub_nonneg_direct segment.clock.ordered.le
    have widthHigh : width ≤ 1 :=
      (Arithmetic.sub_le_sub_direct segment.atMostOne segment.nonnegative).trans_eq (by ring1)
    have mappedWidth :
        segment.halfParameter last native.finish - segment.halfParameter last native.start =
          width * (halfClock last native.finish - halfClock last native.start) := by
      dsimp only [SourceSegment.halfParameter, width]
      ring1
    constructor
    · apply Arithmetic.le_of_sub_nonneg_direct
      change 0 ≤ segment.halfParameter last native.finish - segment.halfParameter last native.start
      rw [mappedWidth]
      exact Arithmetic.mul_nonneg_direct widthLow bound.1
    · change segment.halfParameter last native.finish - segment.halfParameter last native.start ≤ _
      rw [mappedWidth, ← clock.signedLength original]
      exact (Arithmetic.mul_le_mul_direct widthHigh bound.2 bound.1 (by decide +kernel)).trans_eq
        (by change 1 * (native.finish - native.start) = native.finish - native.start; ring1)
  rcases Membership.mem_append.mp member with first | last
  · exact fromHalf false first
  · exact fromHalf true last

/-- Read the cached axis interval in the integration chain's scalar representation. -/
private def axisInterval (cell : AxisCell) : Cell := ⟨cell.lower, cell.upper⟩

/-- A prepared axis walk traverses the same ordered original intervals in the integration representation. -/
private theorem axisChain {cells : List AxisCell} {first last : Rational}
    (walk : IncreasingWalk cells first last) : Cell.Chain first last (walk.edges.map axisInterval) := by
  induction walk with
  | nil point => exact .nil point
  | cons cell _ _ tail => exact .cons tail

/-- The exact positive original source segment list traverses the whole oriented edge clock. -/
public theorem Edge.segments_chain (edge : Edge) (cuts : List Rational) (events : List Canonical) :
    Cell.Chain 0 1 ((edge.segments cuts events).map SourceSegment.sourceInterval) := by
  let partition := AxisPartition.build 0 1 (by decide) (edge.segmentParameters cuts events)
  have fromAxis := axisChain partition.walk
  rw [partition.walk_edges] at fromAxis
  have same : ((edge.segments cuts events).map SourceSegment.sourceInterval) =
      partition.intervals.map axisInterval := by
    unfold Edge.segments
    rw [OfFn.Basic.map_ofFn]
    exact OfFn.Basic.ofFn_map_cast partition.intervals rfl axisInterval
  rw [same]
  exact fromAxis

/-- Refine a retained source-segment chain with the same ordered native half-side banks. -/
private theorem mappedChain (clock : Quadrature) {segments : List SourceSegment} {first last : Rational}
    (chain : Cell.Chain first last (segments.map SourceSegment.sourceInterval)) :
    Cell.Chain first last (segments.flatMap (fun segment => segment.mappedCells clock)) := by
  induction segments generalizing first with
  | nil => cases chain; exact .nil _
  | cons segment rest ih =>
      have firstEq : segment.clock.lower = first :=
        Cell.Chain.first_start chain (Nat.zero_lt_succ _)
      have tail := chain.tail
      rw [Flatten.flatMap_cons]
      exact firstEq ▸ (segment.mappedCells_chain clock).append (ih tail)

/-- Map the original positive source pieces and both native half-side banks in their directed order. -/
@[expose] public def Edge.mappedCells (edge : Edge) (cuts : List Rational) (events : List Canonical)
    (clock : Quadrature) : List Cell :=
  (edge.segments cuts events).flatMap (fun segment => segment.mappedCells clock)

/-- The retained mapped half-side cells form one forward chain across the original directed edge. -/
public theorem Edge.mappedCells_chain (edge : Edge) (cuts : List Rational) (events : List Canonical)
    (clock : Quadrature) : Cell.Chain 0 1 (edge.mappedCells cuts events clock) :=
  mappedChain clock (edge.segments_chain cuts events)

/-- The retained edge-wide mesh uses the original native depth bound at every mapped occurrence. -/
public theorem Edge.mappedCells_width (edge : Edge) (cuts : List Rational) (events : List Canonical)
    (clock : Quadrature) {cell : Cell} (member : cell ∈ edge.mappedCells cuts events clock) :
    cell.start ≤ cell.finish ∧ cell.signedLength ≤ (1 / 2 : Rational) ^ clock.depth := by
  obtain ⟨segment, _, found⟩ := Flatten.mem_flatMap.mp member
  exact segment.mappedCells_width clock found

/-- Each original directed source segment appears once as the incoming segment, in its original loop order. -/
public theorem Triangles.sourceTransitions_incoming {loops : List (List (Point Rational))}
    {saved : Prepared loops} (triangles : Triangles saved) :
    triangles.sourceTransitions.map Prod.fst = triangles.sourceLoops.flatten := by
  unfold Triangles.sourceTransitions
  induction triangles.sourceLoops with
  | nil => rfl
  | cons head tail ih =>
      change ((steps head ++ tail.flatMap steps).map Prod.fst) = head ++ tail.flatten
      rw [Map.map_append, steps_first, ih]

/-- The exact original source-segment occurrences of a single component retain its prepared directed edge order. -/
public theorem Triangles.sourceTransitions_single {loops : List (List (Point Rational))}
    {saved : Prepared loops} (triangles : Triangles saved) (single : loops.length = 1) :
    triangles.sourceTransitions.map Prod.fst =
      (saved.edges.filter fun edge => decide (edge.component = 0)).flatMap
        (fun edge => edge.segments saved.axis.coordinates triangles.events) := by
  rw [triangles.sourceTransitions_incoming, Triangles.sourceLoops, single,
    OfFn.Basic.ofFn_succ, List.ofFn_zero]
  change _ ++ [] = _
  exact Purelib.Data.List.Append.append_nil _

end Purelib.Geometry.Rational.Polygon.Vertical
