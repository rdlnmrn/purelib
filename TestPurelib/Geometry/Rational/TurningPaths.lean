module
import Purelib.Algebra.Quadratic.Pair.Scale
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Segment
import Purelib.Tactic.Ring

import Purelib.Geometry.Rational.Polygon.Turning
import Purelib.Geometry.Rational.Polygon.Turning.Reversal
import Purelib.Geometry.Rational.Polygon.Turning.Realization
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Reversal
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Geometry.Rational.Plane.Turn.Path.Branch
import Purelib.Geometry.Rational.Plane.Turn.Path.Branch.Sum
import Purelib.Geometry.Rational.Plane.Turn.Path.Cover
import Purelib.Geometry.Rational.Plane.Turn.Path.CoordinateBound
import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid
import Purelib.Geometry.Plane.Point.Vector.Pivot
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Events.Prepare
import Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate
import Purelib.Polynomial.Dense.Gaussian.Path.Segment
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Polynomial.Dense.Rational.Basic
import Purelib.Polynomial.Winding.Polygon.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Interval.Basic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Rational.Polygon.Chain
import Purelib.Polynomial.Clearance.Pair.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Basic

/-!
# Original-path winding regressions

Actual original affine-edge scanner certificates retain the square loop,
its reverse and axis endpoints. A nonconstant polynomial arch with the same
closed endpoint values retains zero winding. The comparisons consume the
whole certified path and preserve both the factor four and original L1 scales.
-/

namespace TestPurelib.Geometry.Rational.TurningPaths

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat (Interval)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Polynomial
open Purelib.Polynomial.Dense
open Dense.Basic (DensePolynomial)
open Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Polygon
open Path.Winding (Comparison)
open Dense.Rational.CauchyIndex.Events

/-- The original closed parameter interval of every fixture edge. -/
private def interval : Interval.Bounds := ⟨0, 1, by decide⟩

/-- Adopt the exact successful scanner result for the supplied original forward edge. -/
private def checkedEdge (edge : PolynomialEdge) (source : interval.lower = edge.start)
    (target : interval.upper = edge.stop)
    (checked : (Prepare.cauchyEventResolution? edge.realPart edge.imagPart interval).isSome = true) :
    Comparison edge (2 : Rational) :=
  Comparison.ofResolution (by decide) source target
    (.cell ((Prepare.cauchyEventResolution? edge.realPart edge.imagPart interval).get checked))

/-- The displayed lower-right source belongs to the original coordinate polygon. -/
private def base : Canonical := ⟨1, -1⟩

/-- The upper-right target retains its original Gaussian coordinates. -/
private def upperRight : Canonical := ⟨1, 1⟩

/-- The upper-left target retains its original Gaussian coordinates. -/
private def upperLeft : Canonical := ⟨-1, 1⟩

/-- The lower-left target retains its original Gaussian coordinates. -/
private def lowerLeft : Canonical := ⟨-1, -1⟩

/-- The original coordinate polynomial is retained by every square edge. -/
private def polynomial := Dense.Gaussian.Monomial.Coordinate.coordinatePolynomial

/-- Adopt the original affine segment's retained whole-cell scanner branch. -/
private def checkedSegment (start finish : Canonical)
    (checked : (Prepare.cauchyEventResolution?
      (Gaussian.Path.Segment.segment polynomial start finish).realPart
      (Gaussian.Path.Segment.segment polynomial start finish).imagPart interval).isSome = true) :
    Turning.EdgeComparison polynomial (2 : Rational) start finish :=
  checkedEdge (Gaussian.Path.Segment.segment polynomial start finish) rfl rfl checked

/-- The original right edge crosses the included positive-real cut once. -/
private def right := checkedSegment base upperRight (by decide)

/-- The original upper edge stays in the strict upper half-plane. -/
private def upper := checkedSegment upperRight upperLeft (by decide)

/-- The original left edge stays in the strict left half-plane. -/
private def left := checkedSegment upperLeft lowerLeft (by decide)

/-- The original lower edge stays in the strict lower half-plane. -/
private def lower := checkedSegment lowerLeft base (by decide)

/-- The actual original square path retains all four compared edges and its closing source. -/
private def square : Turning.Chain polynomial (2 : Rational) (by decide) base
    [upperRight, upperLeft, lowerLeft, base] :=
  .cons right (.cons upper (.cons left (.cons lower (.nil base (by decide)))))

/-- The independently computed original square path crossing sum is one. -/
private theorem square_crossings : square.crossings = 1 := by decide

/-- Whole original edge certificates exclude zero at every parameter on the cut-crossing edge. -/
theorem right_nonzero (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    (Gaussian.Path.Segment.segment polynomial base upperRight).realPart.eval time ≠ 0 ∨
      (Gaussian.Path.Segment.segment polynomial base upperRight).imagPart.eval time ≠ 0 :=
  right.eval_ne_zero inside

/-- The square's original raw polygon index is four times its actual whole-path lifted winding. -/
theorem square_raw_agreement :
    Winding.Polygon.Basic.closedRaw polynomial base [upperRight, upperLeft, lowerLeft] =
      4 * square.turn.winding :=
  Turning.Chain.closed_raw_eq_four_mul (vertices := [upperRight, upperLeft, lowerLeft]) square

/-- The actual composed square path turn retains one full winding at its original closing ray. -/
theorem square_full_turn : square.turn = Lifted.fullTurn (by decide) := by
  have closed := square.turn_of_closed (by rfl)
  rewrite [square_crossings] at closed
  exact closed

/-- A closed original path with one retained full winding differs from the zero turn despite identical rays. -/
theorem square_not_zero : square.turn ≠ Lifted.zero (by decide) := by
  rewrite [square_full_turn]
  exact Lifted.fullTurn_ne_zero (by decide)

/-- Traverse the same cached original square path twice, retaining its original intermediate return. -/
private def twice := Turning.Chain.append square square

/-- Two actual traversals retain two complete signed windings, despite the same final original ray. -/
theorem two_full_turns : twice.turn = Lifted.integerTurns (by decide) 2 := by
  calc
    _ = Lifted.compose square.turn square.turn := square.turn_append square
    _ = Lifted.compose (Lifted.integerTurns (by decide) 1) (Lifted.integerTurns (by decide) 1) :=
      congrArg₂ Lifted.compose square_full_turn square_full_turn
    _ = _ := Lifted.integerTurns_compose (by decide) 1 1

/-- The original twice-traversed polygon raw index retains the factor four and winding two. -/
theorem twice_raw_agreement : Winding.Polygon.Basic.closedRaw polynomial base
    [upperRight, upperLeft, lowerLeft, base, upperRight, upperLeft, lowerLeft] = 4 * twice.turn.winding :=
  Turning.Chain.closed_raw_eq_four_mul
    (vertices := [upperRight, upperLeft, lowerLeft, base, upperRight, upperLeft, lowerLeft]) twice

/-- The original first vertex retains its L1 normalization factor two. -/
theorem original_normalization : right.traversal.initial.length = 2 := by decide

/-- The original normalization readback uses that retained factor and original source value. -/
theorem original_source_readback :
    Path.value (Gaussian.Path.Segment.segment polynomial base upperRight) (2 : Rational)
      right.interval.lower = Pair.scale right.traversal.initial.length
        right.traversal.initial.direction.value := right.traversal.initial.source_eq

/-- The actual opposite right edge retains winding minus one at the positive-real cut. -/
private def reverseRight := checkedSegment upperRight base (by decide)

/-- The actual reversed original square retains its four independently checked whole-edge paths. -/
private def reversedSquare : Turning.Chain polynomial (2 : Rational) (by decide) base
    [lowerLeft, upperLeft, upperRight, base] :=
  .cons (checkedSegment base lowerLeft (by decide))
    (.cons (checkedSegment lowerLeft upperLeft (by decide))
      (.cons (checkedSegment upperLeft upperRight (by decide))
        (.cons reverseRight (.nil base (by decide)))))

/-- The original clockwise closed path retains one negative complete winding. -/
theorem reversed_full_turn : reversedSquare.turn = Lifted.integerTurns (by decide) (-1) := by
  have closed := reversedSquare.turn_of_closed (by rfl)
  have crossings : reversedSquare.crossings = -1 := by decide
  rewrite [crossings] at closed
  exact closed

/-- The reversed original closedRaw has the same normalization factor and actual negative signed lift. -/
theorem reversed_raw_agreement : Winding.Polygon.Basic.closedRaw polynomial base
    [lowerLeft, upperLeft, upperRight] = 4 * reversedSquare.turn.winding :=
  Turning.Chain.closed_raw_eq_four_mul (vertices := [lowerLeft, upperLeft, upperRight]) reversedSquare

/-- Reversing the actual path reverses its geometric cut crossing, without an inferred winding candidate. -/
theorem reversed_crossing : reverseRight.traversal.crossings = -1 := by decide

/-- The included positive-real-axis endpoint is an actual original target. -/
private def axis : Canonical := ⟨1, 0⟩

/-- The incoming path retains the original included cut endpoint. -/
private def incoming := checkedSegment base axis (by decide)

/-- The outgoing path retains the original included cut source. -/
private def outgoing := checkedSegment axis base (by decide)

/-- Incoming and outgoing cut endpoints carry opposite signed crossings with their axis included once. -/
theorem cut_endpoint_crossings : incoming.traversal.crossings = 1 ∧ outgoing.traversal.crossings = -1 := by
  constructor <;> decide

/-- The open incoming original path has its actual endpoint correction, so its raw index is one. -/
theorem incoming_raw : (Gaussian.Path.Segment.segment polynomial base axis).doubledWinding = 1 := by
  have identity := incoming.raw_eq
  have crossings : incoming.traversal.crossings = 1 := cut_endpoint_crossings.1
  rewrite [crossings] at identity
  exact identity

/-- A nonconstant original polynomial arch stays in the strict right half-plane and returns to its source value. -/
private def arch : PolynomialEdge := ⟨⟨[1]⟩, ⟨[-4, 4, 0]⟩, 0, 1⟩

/-- The original scanner retains the arch's whole-cell strict real-coordinate certificate. -/
private def archComparison := checkedEdge arch rfl rfl (by decide)

/-- The original arch returns to the same value at the two distinct interval endpoints. -/
theorem arch_same_endpoints : Path.value arch (2 : Rational) 0 = Path.value arch 2 1 := by decide

/-- The original arch is not a constant path: its midpoint has a different value. -/
theorem arch_midpoint_differs : Path.value arch (2 : Rational) 0 ≠ Path.value arch 2 (1 / 2) := by decide

/-- The comparison excludes zero throughout the same original nonconstant arch. -/
theorem arch_nonzero (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    arch.realPart.eval time ≠ 0 ∨ arch.imagPart.eval time ≠ 0 :=
  archComparison.eval_ne_zero inside

/-- The closed nonconstant arch has zero geometric cut crossings. -/
theorem arch_crossings : archComparison.traversal.crossings = 0 := by decide

/-- The actual original arch retains zero signed turn despite coincident endpoints shared by complete-loop examples. -/
theorem arch_zero : archComparison.traversal.turn = Lifted.zero (by decide) := by
  have closed := archComparison.turn_of_closed (by decide)
  rewrite [arch_crossings] at closed
  exact closed

/-- The same original nonconstant arch has raw index four times its actual zero signed winding. -/
theorem arch_raw_agreement : arch.doubledWinding = 4 * archComparison.traversal.turn.winding :=
  archComparison.closed_raw_eq_four_mul (by decide)

/-- The original arch's constant real coordinate has square at least one throughout its unit interval. -/
private theorem arch_coordinate_floor (time : Rational) (_inside : interval.Contains time) :
    (1 : Rational) ≤ arch.realPart.eval time ^ 2 := by
  change (1 : Rational) ≤ (DensePolynomial.constant (1 : Rational)).eval time ^ 2
  rewrite [DensePolynomial.eval_constant]
  decide

/-- The original arch is covered using its retained whole-interval real-coordinate floor. -/
private def archCoordinateCover : Path.Cover arch interval :=
  Path.Cover.ofCoordinateFloor false 1 (by decide) arch_coordinate_floor (by decide)

/-- An affine original path stays to the right of zero while crossing the positive real axis. -/
private def affineFloorEdge : PolynomialEdge := ⟨⟨[1, 1]⟩, ⟨[2, -1]⟩, 0, 1⟩

/-- The affine edge's actual real coordinate has square at least one on its unit interval. -/
private theorem affine_coordinate_floor (time : Rational) (inside : interval.Contains time) :
    (1 : Rational) ≤ affineFloorEdge.realPart.eval time ^ 2 := by
  have lower : (1 : Rational) ≤ 1 + time :=
    Arithmetic.add_le_add_direct
      (Basic.le_refl 1) inside.1
  have square := Arithmetic.pow_le_pow_direct
    (by decide : (0 : Rational) ≤ 1) lower 2
  exact square.trans_eq (by
    change (1 + time) ^ 2 = ((0 * time + 1) * time + 1) ^ 2
    ring1)

/-- The affine cover retains the original path and its whole-unit-interval coordinate floor. -/
private def affineCoordinateCover : Path.Cover affineFloorEdge interval :=
  Path.Cover.ofCoordinateFloor false 1 (by decide) affine_coordinate_floor (by decide)

/-- This path crosses the positive real axis while its real coordinate starts well above its floor. -/
private def marginEdge : PolynomialEdge := ⟨⟨[1, 3]⟩, ⟨[2, -1]⟩, 0, 1⟩

/-- The real coordinate stays at least one in square on the whole original interval. -/
private theorem margin_coordinate_floor (time : Rational) (inside : interval.Contains time) :
    (1 : Rational) ≤ marginEdge.realPart.eval time ^ 2 := by
  have lower : (1 : Rational) ≤ 3 + time :=
    Arithmetic.add_le_add_direct
      (by decide : (1 : Rational) ≤ 3) inside.1
  have square := Arithmetic.pow_le_pow_direct
    (by decide : (0 : Rational) ≤ 1) lower 2
  exact square.trans_eq (by
    change (3 + time) ^ 2 = ((0 * time + 1) * time + 3) ^ 2
    ring1)

/-- The cover retains the original path and the certified whole-interval floor one. -/
private def marginCoordinateCover : Path.Cover marginEdge interval :=
  Path.Cover.ofCoordinateFloor false 1 (by decide) margin_coordinate_floor (by decide)

/-- Inspect the actual adaptive covers and their geometric crossing readings. -/
public def checkCoordinateCovers : IO Unit := do
  match archCoordinateCover with
  | .cell (.real certificate) =>
      unless certificate.sample = 0 do
        throw (IO.userError "adaptive cover changed the original arch's endpoint sample")
  | _ => throw (IO.userError "adaptive cover failed to retain the whole arch as one real cell")
  match affineCoordinateCover with
  | .split cut _ _ _ _ =>
      unless cut = (1 / 3 : Rational) do
        throw (IO.userError "coordinate cover changed the original central-third subdivision")
  | .cell _ => throw (IO.userError "coordinate cover skipped the necessary affine subdivision")
  match marginCoordinateCover with
  | .cell (.real certificate) =>
      unless certificate.sample = 0 ∧ marginEdge.realPart.eval certificate.sample ^ 2 = 9 do
        throw (IO.userError "coordinate cover changed the endpoint value above the certified floor")
  | _ => throw (IO.userError "coordinate cover failed to retain the margin path as one real cell")
  unless archCoordinateCover.crossings = 0 ∧ affineCoordinateCover.crossings = 1 ∧
      marginCoordinateCover.crossings = 1 do
    throw (IO.userError "adaptive covers changed the original paths' geometric crossing readings")


/-- The original antipodal segment has an actual zero at its interior midpoint. -/
private def throughZero : PolynomialEdge := Gaussian.Path.Segment.segment polynomial ⟨-1, 0⟩ ⟨1, 0⟩

/-- No whole-path comparison can certify the original segment that actually crosses zero. -/
theorem interior_zero_obstruction (comparison : Comparison throughZero (2 : Rational)) : False := by
  have excluded := comparison.eval_ne_zero (time := 1 / 2) (by constructor <;> decide)
  have real : throughZero.realPart.eval (1 / 2) = 0 := by decide
  have imaginary : throughZero.imagPart.eval (1 / 2) = 0 := by decide
  rcases excluded with nonzero | nonzero
  · exact nonzero real
  · exact nonzero imaginary

/-- The actual zero-crossing fixture does not pass the original finite whole-cell scanner. -/
theorem interior_zero_scanner :
    (Prepare.cauchyEventResolution? throughZero.realPart throughZero.imagPart interval).isSome = false := by decide

/-- A short original constant polynomial edge admits automatically constructed finite clearance resolution. -/
private def constantEdge : PolynomialEdge := ⟨⟨[1]⟩, ⟨[]⟩, 0, (1 / 2) ^ 10⟩

/-- Positive uniform clearance concerns every original parameter, independent of any proposed winding. -/
private def constantClearance : Clearance.Pair.Basic.Certificate constantEdge.realPart constantEdge.imagPart
    ⟨constantEdge.start, constantEdge.stop, by decide⟩ :=
  ⟨1, by decide, by
    intro time inside
    change (1 : Rational) ≤ (DensePolynomial.constant (1 : Rational)).eval time ^ 2 +
      (0 : Dense.Rational.Basic.CoordinatePolynomial).eval time ^ 2
    rewrite [DensePolynomial.eval_constant, DensePolynomial.eval_zero]
    decide⟩

/-- The positive original coordinate gives the same short path a direct whole-cell bound. -/
private def positiveDirectBound : Path.CoordinateBound constantEdge
    ⟨constantEdge.start, constantEdge.stop, by decide⟩ false :=
  .lower 1 (by decide) (by
    intro time _inside
    change (1 : Rational) ≤ (DensePolynomial.constant (1 : Rational)).eval time
    rewrite [DensePolynomial.eval_constant]
    decide)

/-- The original negative constant path retains its own edge and interval. -/
private def negativeEdge : PolynomialEdge := ⟨⟨[-1]⟩, ⟨[]⟩, 0, (1 / 2) ^ 10⟩

/-- Its real coordinate is bounded above by minus one throughout the original interval. -/
private def negativeDirectBound : Path.CoordinateBound negativeEdge
    ⟨negativeEdge.start, negativeEdge.stop, by decide⟩ false :=
  .upper 1 (by decide) (by
    intro time _inside
    change (DensePolynomial.constant (-1 : Rational)).eval time ≤ (-1 : Rational)
    rewrite [DensePolynomial.eval_constant]
    decide)

/-- The negative path has independent whole-interval clearance for its original coordinates. -/
private def negativeClearance : Clearance.Pair.Basic.Certificate negativeEdge.realPart negativeEdge.imagPart
    ⟨negativeEdge.start, negativeEdge.stop, by decide⟩ :=
  ⟨1, by decide, by
    intro time _inside
    change (1 : Rational) ≤ (DensePolynomial.constant (-1 : Rational)).eval time ^ 2 +
      (0 : Dense.Rational.Basic.CoordinatePolynomial).eval time ^ 2
    rewrite [DensePolynomial.eval_constant, DensePolynomial.eval_zero]
    decide⟩

/-- Direct positive and negative covers adopt the original paths and independently retained clearances. -/
private def directPositiveComparison : Comparison constantEdge (2 : Rational) :=
  Comparison.ofCoordinateCover (by decide) (by decide) (.cell (.realBound positiveDirectBound)) constantClearance

/-- The negative bound uses the same direct construction without replacing its original path. -/
private def directNegativeComparison : Comparison negativeEdge (2 : Rational) :=
  Comparison.ofCoordinateCover (by decide) (by decide) (.cell (.realBound negativeDirectBound)) negativeClearance

/-- The original imaginary-axis path lies strictly below the real axis throughout its interval. -/
private def negativeImaginaryEdge : PolynomialEdge := ⟨⟨[]⟩, ⟨[-1]⟩, 0, (1 / 2) ^ 10⟩

/-- Its negative imaginary-coordinate bound retains the same original path. -/
private def negativeImaginaryBound : Path.CoordinateBound negativeImaginaryEdge
    ⟨negativeImaginaryEdge.start, negativeImaginaryEdge.stop, by decide⟩ true :=
  .upper 1 (by decide) (by
    intro time _inside
    change (DensePolynomial.constant (-1 : Rational)).eval time ≤ (-1 : Rational)
    rewrite [DensePolynomial.eval_constant]
    decide)

/-- The actual imaginary-axis path also has independently supplied whole-interval clearance. -/
private def negativeImaginaryClearance : Clearance.Pair.Basic.Certificate
    negativeImaginaryEdge.realPart negativeImaginaryEdge.imagPart
    ⟨negativeImaginaryEdge.start, negativeImaginaryEdge.stop, by decide⟩ :=
  ⟨1, by decide, by
    intro time _inside
    change (1 : Rational) ≤ (0 : Dense.Rational.Basic.CoordinatePolynomial).eval time ^ 2 +
      (DensePolynomial.constant (-1 : Rational)).eval time ^ 2
    rewrite [DensePolynomial.eval_zero, DensePolynomial.eval_constant]
    decide⟩

/-- The direct imaginary half-plane comparison keeps its original clearance and edge. -/
private def directImaginaryComparison : Comparison negativeImaginaryEdge (2 : Rational) :=
  Comparison.ofCoordinateCover (by decide) (by decide) (.cell (.imaginaryBound negativeImaginaryBound))
    negativeImaginaryClearance

/-- The direct positive cover agrees with the original independently computed raw winding and endpoint phases. -/
theorem direct_positive_raw : constantEdge.doubledWinding =
    Path.Winding.quarterPhase constantEdge constantEdge.stop -
      Path.Winding.quarterPhase constantEdge constantEdge.start +
      4 * directPositiveComparison.traversal.crossings := directPositiveComparison.raw_eq

/-- The negative direct cover has the same independent raw-winding guarantee on its original path. -/
theorem direct_negative_raw : negativeEdge.doubledWinding =
    Path.Winding.quarterPhase negativeEdge negativeEdge.stop -
      Path.Winding.quarterPhase negativeEdge negativeEdge.start +
      4 * directNegativeComparison.traversal.crossings := directNegativeComparison.raw_eq

/-- Both direct signed covers retain their original one-cell paths and independently computed crossings. -/
public def checkDirectCoordinateCovers : IO Unit := do
  match directPositiveComparison.traversal.cover with
  | .cell (.realBound (.lower magnitude _ _)) =>
      unless magnitude = 1 do throw (IO.userError "positive direct bound changed magnitude")
  | _ => throw (IO.userError "positive direct bound did not retain one original cell")
  match directNegativeComparison.traversal.cover with
  | .cell (.realBound (.upper magnitude _ _)) =>
      unless magnitude = 1 do throw (IO.userError "negative direct bound changed magnitude")
  | _ => throw (IO.userError "negative direct bound did not retain one original cell")
  match directImaginaryComparison.traversal.cover with
  | .cell (.imaginaryBound (.upper magnitude _ _)) =>
      unless magnitude = 1 do throw (IO.userError "imaginary direct bound changed magnitude")
  | _ => throw (IO.userError "imaginary direct bound did not retain one original cell")
  unless directPositiveComparison.traversal.crossings = 0 ∧ directNegativeComparison.traversal.crossings = 0 ∧
      directImaginaryComparison.traversal.crossings = 0 do
    throw (IO.userError "direct original-coordinate crossings changed")

/-- The finite original-clearance producer constructs its actual retained scanner and geometric path data. -/
private def automatic : Comparison constantEdge (2 : Rational) :=
  Comparison.ofClearance constantEdge (by decide) (by decide) constantClearance

/-- The automatically constructed original path has no geometric cut crossings. -/
theorem automatic_crossings : automatic.traversal.crossings = 0 := by decide

/-- The automatic original-clearance constructor preserves the exact original normalization factor one. -/
theorem automatic_normalization : automatic.traversal.initial.length = 1 := by decide

/-- The automatically resolved whole path retains its actual zero lifted turn. -/
theorem automatic_zero : automatic.traversal.turn = Lifted.zero (by decide) := by
  have closed := automatic.turn_of_closed (by decide)
  rewrite [automatic_crossings] at closed
  exact closed

/-- Adopt the original square chain without rescanning any reversed segment or endpoint normalization. -/
private def adoptedReverse := square.reverse

/-- The named reversal retains the complete original owner and all original edge caches literally. -/
theorem reversal_retains_original : adoptedReverse.original = square := rfl

/-- The actual reversed original vertex word retains its closing source and every original occurrence. -/
theorem reversed_targets : adoptedReverse.targets = [lowerLeft, upperLeft, upperRight, base] := by decide

/-- Reversal reads the original final-edge terminal direction cache directly. -/
theorem reversal_source_cache : adoptedReverse.initial = lower.traversal.terminal.direction := rfl

/-- Reversal reads the original first-edge initial direction cache directly. -/
theorem reversal_target_cache : adoptedReverse.terminal = right.traversal.initial.direction := rfl

/-- The named whole-chain reversal retains the actual negative full turn from the original certified path. -/
theorem adopted_negative_turn : adoptedReverse.turn = Lifted.integerTurns (by decide) (-1) := by
  have closed := adoptedReverse.turn_of_closed (by rfl)
  have crossings : adoptedReverse.crossings = -1 := by
    have retained := adoptedReverse.crossings_eq
    change adoptedReverse.crossings = -square.crossings at retained
    rewrite [square_crossings] at retained
    exact retained
  rewrite [crossings] at closed
  exact closed

/-- The same cached reversed original word retains the exact raw normalization factor four. -/
theorem adopted_raw_agreement : Winding.Polygon.Basic.chainRaw polynomial adoptedReverse.source
    adoptedReverse.targets = 4 * adoptedReverse.turn.winding := adoptedReverse.closed_raw_eq_four_mul (by rfl)

/-- Reversal of the twice-traversed original path keeps both copies and their distinct ordered occurrences. -/
theorem reversed_repeated_targets : twice.reverse.targets =
    [lowerLeft, upperLeft, upperRight, base, lowerLeft, upperLeft, upperRight, base] := by decide

/-- Named reversal of an original concatenation composes its actual cached inverses in reverse order. -/
theorem reversed_concatenation : twice.reverse.turn = Lifted.compose square.reverse.turn square.reverse.turn :=
  Turning.Chain.Reversal.reverse_append_turn square square

/-- The supplied whole-chain branch keeps the exact original terminal cache and five complete turns. -/
private def reversedInitial : Lifted (2 : Rational) := ⟨by decide, adoptedReverse.initial, 5⟩

/-- A forward source branch retains the original first-edge cache and seven complete turns. -/
private def forwardInitial : Lifted (2 : Rational) := ⟨by decide, square.initialDirection, 7⟩

/-- Construct a forward branch from the original complete square chain without rescanning. -/
private def forwardBranch := Turning.Chain.Branch.ofInitial square forwardInitial rfl

/-- The original positive square crossing transports winding seven to eight. -/
theorem forward_branch_winding : forwardBranch.final.winding = 8 :=
  forwardBranch.winding_eq.trans (congrArg (forwardInitial.winding + ·) square_crossings)

/-- An independently supplied intermediate lift has the first traversal's original ray and eight turns. -/
private def middleBranch : Lifted (2 : Rational) := ⟨by decide, square.initialDirection, 8⟩

/-- The second original traversal starts from the independently retained intermediate lift. -/
private def secondBranch := Turning.Chain.Branch.ofInitial square middleBranch rfl

/-- The original first traversal reaches the separately supplied second source lift. -/
private theorem forward_matches_middle : forwardBranch.final = middleBranch := by
  apply Lifted.ext
  · exact forwardBranch.terminal_eq.trans (square.terminalDirection_eq.trans square.initialDirection_eq.symm)
  · exact forward_branch_winding

/-- Concatenate the independently constructed square branches at their actual shared lift. -/
private def appendedBranch := forwardBranch.append secondBranch forward_matches_middle

/-- The concatenated branch adopts the exact final lift of the original second branch. -/
theorem appended_branch_retains_final : appendedBranch.final = secondBranch.final := rfl

/-- Two original cut-crossing traversals carry seven complete turns to nine. -/
theorem appended_branch_winding : appendedBranch.final.winding = 9 :=
  secondBranch.winding_eq.trans (congrArg (middleBranch.winding + ·) square_crossings)

/-- Any two admitted original branches retain both independently computed crossing sums. -/
theorem appended_branch_crossings
    {p : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
    {d : Rational} {positive : 0 < d} {start : Canonical} {vertices remaining : List Canonical}
    {firstChain : Turning.Chain p d positive start vertices}
    {secondChain : Turning.Chain p d positive (Chain.terminal start vertices) remaining}
    {initial middle : Lifted d} (first : Turning.Chain.Branch firstChain initial)
    (second : Turning.Chain.Branch secondChain middle) (matching : first.final = middle) :
    (first.append second matching).final.winding =
      initial.winding + (firstChain.crossings + secondChain.crossings) :=
  (first.append second matching).winding_eq.trans
    (congrArg (initial.winding + ·) (firstChain.crossings_append secondChain))

/-- The original raw chain reading agrees with the actual transported forward branch. -/
theorem forward_branch_raw : Winding.Polygon.Basic.chainRaw polynomial base
    [upperRight, upperLeft, lowerLeft, base] =
      Turning.vertexQuarterPhase polynomial base - Turning.vertexQuarterPhase polynomial base +
        4 * (forwardBranch.final.winding - forwardInitial.winding) := forwardBranch.raw_eq

/-- The canonical terminal branch has correction minus eight from the actual original forward geometry. -/
theorem forward_branch_correction :
    (forwardBranch.correction (Lifted.positiveTurn (by decide) square.terminalDirection) rfl).value = -8 := by
  change 0 - forwardBranch.final.winding = -8
  rewrite [forward_branch_winding]
  decide

/-- Reverse the original forward branch using the retained square reversal. -/
private def returnedBranch := Turning.Chain.Reversal.Branch.ofBranch adoptedReverse forwardBranch

/-- Reversal returns the original initial lift without constructing a replacement cache. -/
theorem returned_branch_initial : returnedBranch.final = forwardInitial := rfl

/-- The actual cut-crossing round trip returns from eight complete turns to seven. -/
theorem returned_branch_winding : returnedBranch.final.winding = 7 := rfl

/-- Any retained original branch returns its exact initial lift under its cached reversal. -/
theorem returned_branch_arbitrary
    {p : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
    {d : Rational} {positive : 0 < d} {start : Canonical} {vertices : List Canonical}
    (reversal : Turning.Chain.Reversal p d positive start vertices)
    {initial : Lifted d} (forward : Turning.Chain.Branch reversal.original initial) :
    (Turning.Chain.Reversal.Branch.ofBranch reversal forward).final = initial :=
  Turning.Chain.Reversal.Branch.ofBranch_final reversal forward

/-- The independently computed reversed raw word retains its open endpoint phases on a branch round trip. -/
theorem returned_branch_raw
    {p : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
    {d : Rational} {positive : 0 < d} {start : Canonical} {vertices : List Canonical}
    (reversal : Turning.Chain.Reversal p d positive start vertices)
    {initial : Lifted d} (forward : Turning.Chain.Branch reversal.original initial) :
    Winding.Polygon.Basic.chainRaw p reversal.source reversal.targets =
      Turning.vertexQuarterPhase p start - Turning.vertexQuarterPhase p reversal.source +
        4 * (initial.winding - forward.final.winding) :=
  (Turning.Chain.Reversal.Branch.ofBranch reversal forward).raw_eq

/-- The whole-chain branch constructor adopts the exact cached reversal and its admitted original source branch. -/
private def reversedBranch := Turning.Chain.Reversal.Branch.ofInitial adoptedReverse reversedInitial rfl

/-- Reversing the original square transports the supplied branch from five complete turns to four. -/
theorem reversed_branch_winding : reversedBranch.final.winding = 4 := by
  have crossings := adoptedReverse.crossings_eq
  change adoptedReverse.crossings = -square.crossings at crossings
  rewrite [square_crossings] at crossings
  exact reversedBranch.winding_eq.trans (congrArg (reversedInitial.winding + ·) crossings)

/-- The actual whole-chain branch returns to the original first-edge normalization cache. -/
theorem reversed_branch_endpoint : reversedBranch.final.direction = right.traversal.initial.direction :=
  reversedBranch.terminal_eq.trans reversal_target_cache

/-- The original raw program on the reversed word reads its computed branch change and original endpoint phases. -/
theorem reversed_branch_raw : Winding.Polygon.Basic.chainRaw polynomial adoptedReverse.source adoptedReverse.targets =
    Turning.vertexQuarterPhase polynomial base - Turning.vertexQuarterPhase polynomial adoptedReverse.source +
      4 * (reversedBranch.final.winding - reversedInitial.winding) := reversedBranch.raw_eq

/-- The canonical original endpoint branch retains correction minus four from the actual reversed whole-chain lift. -/
theorem reversed_branch_correction :
    (reversedBranch.correction (Lifted.positiveTurn (by decide) adoptedReverse.terminal) rfl).value = -4 := by
  change 0 - reversedBranch.final.winding = -4
  rewrite [reversed_branch_winding]
  decide

/-- The actual descending original incoming segment reuses its original forward comparison and normalization caches. -/
private def descending := Path.Winding.Reversal.ofComparison incoming

/-- The descending source reads the original axis endpoint's norm one directly from its original cache. -/
theorem descending_source_norm : descending.original.traversal.terminal.length = 1 := by decide

/-- The descending target reads the original non-axis endpoint's norm two directly from its original cache. -/
theorem descending_target_norm : descending.original.traversal.initial.length = 2 := by decide

/-- The descending actual edge negates its original independently computed cut crossing. -/
theorem descending_crossing : descending.crossings = -1 := by decide

/-- A nonzero incoming branch retains three original complete turns on the original included source ray. -/
private def initialBranch : Lifted (2 : Rational) := Lifted.integerTurns (by decide) 3

/-- The descending branch constructor consumes the exact original axis direction cache. -/
private def descendingBranch := Path.Winding.Reversal.Branch.ofInitial descending initialBranch (by
  apply Direction.ext
  apply Pair.ext <;> decide)

/-- The actual reversed path changes the retained branch winding from three to two. -/
theorem descending_branch_winding : descendingBranch.final.winding = 2 :=
  descendingBranch.winding_eq.trans (congrArg (initialBranch.winding + ·) descending_crossing)

/-- The descending branch reaches the same original terminal direction cache without renormalizing its endpoint. -/
theorem descending_branch_endpoint : descendingBranch.final.direction = descending.terminal :=
  descendingBranch.terminal_eq

/-- The independent raw reading of the actual descending edge agrees with its constructed signed branch change. -/
theorem descending_branch_raw :
    (Gaussian.Path.Segment.segment polynomial base axis).reverse.doubledWinding =
      Path.Winding.quarterPhase (Gaussian.Path.Segment.segment polynomial base axis).reverse 0 -
        Path.Winding.quarterPhase (Gaussian.Path.Segment.segment polynomial base axis).reverse 1 +
          4 * (descendingBranch.final.winding - initialBranch.winding) := descendingBranch.raw_eq

/-- Adopt the same original polynomial resolution in the Gaussian turning parameter one. -/
private def gaussianIncoming : Comparison (Gaussian.Path.Segment.segment polynomial base axis) (1 : Rational) :=
  Comparison.ofResolution (by decide) incoming.start_eq incoming.stop_eq incoming.resolution

/-- Reverse the actual Gaussian path by retaining that exact original comparison and its endpoint caches. -/
private def gaussianDescending := Path.Winding.Reversal.ofComparison gaussianIncoming

/-- The Gaussian source branch retains four original complete turns on the included cut ray. -/
private def gaussianInitial : Lifted (1 : Rational) := Lifted.integerTurns (by decide) 4

/-- Construct the Gaussian descending branch from the actual original direction cache and negative path crossing. -/
private def gaussianBranch := Path.Winding.Reversal.Branch.ofInitial gaussianDescending gaussianInitial (by
  apply Direction.ext
  apply Pair.ext <;> decide)

/-- The actual Gaussian branch loses one complete cut crossing, preserving the computed signed integer three. -/
theorem gaussian_branch_winding : gaussianBranch.final.winding = 3 := by
  have crossings : gaussianDescending.crossings = -1 := by decide
  exact gaussianBranch.winding_eq.trans (congrArg (gaussianInitial.winding + ·) crossings)

/-- The selected canonical Gaussian endpoint branch has correction minus three from the actual descending geometry. -/
theorem gaussian_branch_correction :
    (gaussianBranch.correction (Lifted.positiveTurn (by decide) gaussianDescending.terminal) rfl).value = -3 := by
  have value := gaussianBranch.correction_value (Lifted.positiveTurn (by decide) gaussianDescending.terminal) rfl
  change (gaussianBranch.correction (Lifted.positiveTurn (by decide) gaussianDescending.terminal) rfl).value =
    0 - (gaussianInitial.winding + gaussianDescending.crossings) at value
  have crossings : gaussianDescending.crossings = -1 := by decide
  exact value.trans (congrArg (fun count => 0 - (gaussianInitial.winding + count)) crossings)

/-- Selecting the same actual descending Gaussian branch gives a retained zero correction. -/
theorem gaussian_actual_correction_zero :
    (gaussianBranch.correction gaussianBranch.final gaussianBranch.terminal_eq).value = 0 :=
  (gaussianBranch.correction_zero_iff gaussianBranch.final gaussianBranch.terminal_eq).mpr rfl

/-- The outgoing Gaussian comparison adopts the original saved outgoing resolution. -/
private def gaussianOutgoing : Comparison (Gaussian.Path.Segment.segment polynomial axis base) (1 : Rational) :=
  Comparison.ofResolution (by decide) outgoing.start_eq outgoing.stop_eq outgoing.resolution

/-- The two original polynomial edges occur in chronological order. -/
private def sequentialEdges : Bool → PolynomialEdge
  | false => Gaussian.Path.Segment.segment polynomial base axis
  | true => Gaussian.Path.Segment.segment polynomial axis base

/-- Both original independent comparisons are retained in the ordered bank. -/
private def sequentialComparisons : ∀ item, Comparison (sequentialEdges item) (1 : Rational)
  | false => gaussianIncoming
  | true => gaussianOutgoing

/-- The original incoming terminal direction is the original outgoing initial direction. -/
private theorem sequential_meeting : gaussianIncoming.traversal.terminal.direction =
    gaussianOutgoing.traversal.initial.direction := by
  apply Path.Sample.direction_eq_of_source_eq
  rewrite [gaussianIncoming.stop_eq, gaussianOutgoing.start_eq]
  apply Pair.ext <;> decide

/-- The first branch starts with three retained complete turns at the actual incoming source. -/
private def sequentialInitial : Lifted (1 : Rational) :=
  Lifted.compose (Lifted.positiveTurn (by decide) gaussianIncoming.traversal.initial.direction)
    (Lifted.integerTurns (by decide) 3)

/-- The finite source word uses the actual normalized endpoint meeting. -/
private theorem sequential_path : Purelib.Topology.Chain.PathBoundary.PathEndpoints
    (fun item => (sequentialComparisons item).traversal.initial.direction)
    (fun item => (sequentialComparisons item).traversal.terminal.direction)
    [false, true] sequentialInitial.direction gaussianOutgoing.traversal.terminal.direction := by
  have tail : Purelib.Topology.Chain.PathBoundary.PathEndpoints
      (fun item => (sequentialComparisons item).traversal.initial.direction)
      (fun item => (sequentialComparisons item).traversal.terminal.direction)
      [true] gaussianIncoming.traversal.terminal.direction gaussianOutgoing.traversal.terminal.direction := by
    apply Purelib.Topology.Chain.PathBoundary.PathEndpoints.castStart sequential_meeting.symm
    exact .cons (.nil _)
  have whole : Purelib.Topology.Chain.PathBoundary.PathEndpoints
      (fun item => (sequentialComparisons item).traversal.initial.direction)
      (fun item => (sequentialComparisons item).traversal.terminal.direction)
      [false, true] gaussianIncoming.traversal.initial.direction gaussianOutgoing.traversal.terminal.direction :=
    .cons tail
  apply whole.castStart
  rewrite [sequentialInitial, Lifted.compose_integerTurns]
  rfl

/-- The sequential constructor adopts the same two original scans and their actual meeting. -/
private def sequentialBranches := Path.Branch.Sequential.prepare sequentialComparisons
  [false, true] sequentialInitial sequential_path

/-- The two opposite original cut crossings return the actual saved winding to three. -/
theorem sequential_final_winding : sequentialBranches.final.winding = 3 := by
  have reading := sequentialBranches.final_winding (by decide) sequential_path
  have crossings : ([false, true].map (fun item => (sequentialComparisons item).traversal.crossings)).foldl
      Int.add 0 = 0 := by decide
  rewrite [crossings] at reading
  exact reading

/-- The canonical target differs from the retained final lift by minus three complete turns. -/
theorem sequential_correction :
    (sequentialBranches.correction (by decide) sequential_path
      (Lifted.positiveTurn (by decide) gaussianOutgoing.traversal.terminal.direction) rfl).value = -3 := by
  have reading := (sequentialBranches.correction (by decide) sequential_path
    (Lifted.positiveTurn (by decide) gaussianOutgoing.traversal.terminal.direction) rfl).value_eq
  change _ = 0 - sequentialBranches.final.winding at reading
  rewrite [sequential_final_winding] at reading
  exact reading

/-- Selecting the actual saved final lift gives zero sequential correction. -/
theorem sequential_actual_correction_zero :
    (sequentialBranches.correction (by decide) sequential_path sequentialBranches.final
      (sequentialBranches.terminal_eq (by decide) sequential_path)).value = 0 :=
  (sequentialBranches.correction_zero_iff (by decide) sequential_path sequentialBranches.final
    (sequentialBranches.terminal_eq (by decide) sequential_path)).mpr rfl

/-- The original forward branch uses the comparison retained by the same descending owner. -/
private def reversalForward := Path.Branch.ofComparison gaussianDescending.original
  (Lifted.compose (Lifted.positiveTurn (by decide) gaussianDescending.terminal)
    (Lifted.integerTurns (by decide) 3)) (by
      rewrite [Lifted.compose_integerTurns]
      rfl)

/-- The reversed branch starts at the actual saved final forward lift. -/
private def reversalRoundtrip := Path.Winding.Reversal.Branch.ofBranch gaussianDescending reversalForward

/-- Reversal returns the actual original initial lift, including its complete turns. -/
theorem reversal_roundtrip : reversalRoundtrip.final =
    Lifted.compose (Lifted.positiveTurn (by decide) gaussianDescending.terminal)
      (Lifted.integerTurns (by decide) 3) :=
  Path.Winding.Reversal.Branch.ofBranch_final gaussianDescending reversalForward

/-- Execute the retained chronological Gaussian branch construction. -/
public def checkSequentialBranches : IO Unit := do
  unless sequentialBranches.final.winding = 3 ∧ reversalRoundtrip.final.winding = 3 ∧
      (sequentialBranches.correction (by decide) sequential_path
        (Lifted.positiveTurn (by decide) gaussianOutgoing.traversal.terminal.direction) rfl).value = -3 do
    throw (IO.userError "sequential Gaussian branches changed their signed winding")

/-- The original Gaussian positive imaginary ray supplies a quarter-turn construction input. -/
private def gaussianQuarter : Lifted (1 : Rational) :=
  Lifted.positiveTurn (by decide) (Direction.ofPair ⟨0, 1⟩ (by
    intro zero
    exact (by decide : (1 : Rational) ≠ 0) (congrArg Pair.im zero)))

/-- Construct four actual original coordinate segments from the same ordered Gaussian quarter turns. -/
private def gaussianRealization := Turning.Realization.ofTurns (by decide : (0 : Rational) < 1)
  (fun _ : Unit => gaussianQuarter) Direction.one [(), (), (), ()]
  (by intro entry member; exact ⟨rfl, by decide⟩)

/-- The actual original vertices retain all four axis endpoints, including the closing positive-real ray. -/
theorem gaussian_realized_vertices : gaussianRealization.points =
    [⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨1, 0⟩] := by decide

/-- The independently computed traversal of the constructed Gaussian path retains one complete signed turn. -/
theorem gaussian_realized_turn : gaussianRealization.chain.turn = Lifted.fullTurn (by decide) := by
  have reading := gaussianRealization.chain_turn
  have repeated := Lifted.sum_constant gaussianQuarter ([(), (), (), ()] : List Unit)
  have two : Lifted.compose gaussianQuarter gaussianQuarter = Lifted.halfTurn (by decide) := by
    apply Lifted.ext
    · apply Direction.ext
      apply Pair.ext <;> decide
    · decide
  have half : Lifted.naturalMultiple gaussianQuarter 2 = Lifted.halfTurn (by decide) :=
    (Lifted.naturalMultiple_add gaussianQuarter 1 1).trans
      ((congrArg₂ Lifted.compose (Lifted.naturalMultiple_one gaussianQuarter)
        (Lifted.naturalMultiple_one gaussianQuarter)).trans two)
  have complete : Lifted.naturalMultiple gaussianQuarter (2 + 2) = Lifted.fullTurn (by decide) := by
    rewrite [Lifted.naturalMultiple_add, half]
    exact Lifted.halfTurn_compose (by decide)
  exact reading.trans (repeated.trans complete)

/-- The same actual Gaussian coordinate path retains the raw winding normalization factor four. -/
theorem gaussian_realized_raw : Winding.Polygon.Basic.closedRaw polynomial ⟨1, 0⟩
    [⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, -1⟩] = 4 * gaussianRealization.chain.turn.winding := by
  have closed : Purelib.Geometry.Rational.Polygon.Chain.terminal
      (Turning.point (Direction.one : Direction (1 : Rational))) gaussianRealization.points =
        Turning.point (Direction.one : Direction (1 : Rational)) := by
    rewrite [gaussian_realized_vertices]
    rfl
  have raw := gaussianRealization.chain.raw_eq_four_mul_of_closed closed
  have values := congrArg (Winding.Polygon.Basic.chainRaw polynomial
    (Turning.point (Direction.one : Direction (1 : Rational)))) gaussian_realized_vertices
  exact values.symm.trans raw

/-- Reversal adopts the same constructed Gaussian chain and negates its complete signed winding. -/
theorem gaussian_realized_reverse : gaussianRealization.chain.reverse.turn =
    Lifted.integerTurns (by decide) (-1) := by
  have reading := gaussianRealization.chain.reverse.turn_eq
  change gaussianRealization.chain.reverse.turn = gaussianRealization.chain.turn.inverse at reading
  rewrite [gaussian_realized_turn] at reading
  apply reading.trans
  apply Lifted.ext
  · apply Direction.ext
    apply Pair.ext <;> decide
  · decide

/-- The original reversed Gaussian axis word has independent raw winding minus four. -/
theorem gaussian_realized_reverse_raw :
    Winding.Polygon.Basic.chainRaw polynomial gaussianRealization.chain.reverse.source
      gaussianRealization.chain.reverse.targets = -4 := by
  have closed : Turning.vertexValue polynomial (1 : Rational)
      (Purelib.Geometry.Rational.Polygon.Chain.terminal
        (Turning.point (Direction.one : Direction (1 : Rational))) gaussianRealization.points) =
      Turning.vertexValue polynomial 1 (Turning.point (Direction.one : Direction (1 : Rational))) := by
    rewrite [gaussian_realized_vertices]
    rfl
  have raw := gaussianRealization.chain.reverse.closed_raw_eq_four_mul closed
  rewrite [gaussian_realized_reverse] at raw
  exact raw.trans (by decide)

/-- Construct the original cut-crossing affine path directly from its endpoint determinant in parameter two. -/
private def constructedRight := Comparison.ofSegment (by decide : (0 : Rational) < 2)
  base upperRight (by decide)

/-- The general constructor retains whole-path zero exclusion on the same original cut-crossing edge. -/
theorem constructed_right_nonzero (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    (Gaussian.Path.Segment.segment polynomial base upperRight).realPart.eval time ≠ 0 ∨
      (Gaussian.Path.Segment.segment polynomial base upperRight).imagPart.eval time ≠ 0 :=
  constructedRight.eval_ne_zero inside

/-- The actual constructor's independently computed traversal has the canonical positive endpoint displacement. -/
theorem constructed_right_turn : constructedRight.traversal.turn =
    Lifted.positiveTurn constructedRight.traversal.positive
      (Direction.multiply constructedRight.traversal.positive constructedRight.traversal.initial.direction.conjugate
        constructedRight.traversal.terminal.direction) :=
  Comparison.turn_of_segment base upperRight constructedRight (by decide)

namespace Products

open Purelib.Data.Rat.Fraction.Order

/-- The actual product of the retained forward and backward parameter-two paths has its own polynomial owner. -/
private def edge : PolynomialEdge := ⟨⟨[8, -8, 3]⟩, ⟨[]⟩, 0, 1⟩

/-- The same original coefficient tables derive the true quadratic-parameter product on the whole interval. -/
private theorem value (time : Rational) : Path.value edge (2 : Rational) time =
    Path.value (Gaussian.Path.Segment.segment polynomial base upperRight) 2 time *
      Path.value (Gaussian.Path.Segment.segment polynomial upperRight base) 2 time := by
  have first := Comparison.segment_value (parameter := (2 : Rational)) base upperRight time
  have last := Comparison.segment_value (parameter := (2 : Rational)) upperRight base time
  apply Eq.trans ?_ (congrArg₂ (fun a b : Pair Rational 2 => a * b) first last).symm
  apply Pair.ext
  · change ((0 * time + 8) * time + -8) * time + 3 = _
    dsimp only [base, upperRight, Pair.mul_re]
    ring1
  · change (0 : Rational) = _
    dsimp only [base, upperRight, Pair.mul_im]
    ring1

/-- The retained real product coordinate is at least one at every original parameter. -/
private theorem real_lower (time : Rational) : 1 ≤ edge.realPart.eval time := by
  have square := Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2)
    (Arithmetic.sq_nonneg_direct (2 * time - 1))
  exact (Arithmetic.add_le_add_direct (Basic.le_refl 1) square).trans_eq (by
    change _ = ((0 * time + 8) * time + -8) * time + 3
    ring1)

/-- The true product polynomial retains a uniform whole-interval clearance from its original coefficients. -/
private def clearance : Clearance.Pair.Basic.Certificate edge.realPart edge.imagPart interval :=
  ⟨1, by decide, by
    intro time _
    have square := Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1) (real_lower time) 2
    exact square.trans_eq (by
      change edge.realPart.eval time ^ 2 = edge.realPart.eval time ^ 2 + (0 : Rational) ^ 2
      ring1)⟩

/-- Only the missing actual product path is scanned once; both original forward and reverse scans remain retained. -/
private def compared : Comparison edge (2 : Rational) :=
  Comparison.scan edge (by decide) (by decide) clearance

/-- All three retained original scan intervals are the same unit interval. -/
private theorem intervals : right.interval = interval ∧ reverseRight.interval = interval ∧
    compared.interval = interval :=
  ⟨rfl, rfl, rfl⟩

/-- The product's saved cover has zero crossings because its actual imaginary polynomial is identically zero. -/
private theorem crossings : compared.traversal.crossings = 0 :=
  compared.traversal.crossings_eq.trans
    (compared.traversal.cover.crossings_zero_of_imaginary_sign .zero (by
      intro time _
      change Purelib.Data.Sign.ofCoordinate (0 : Rational) = .zero
      rfl))

/-- The nonunit product derives its full turn and both positive-cut endpoint carries from the old scans. -/
private theorem readings :
    compared.traversal.turn = Lifted.compose right.traversal.turn reverseRight.traversal.turn ∧
      compared.traversal.crossings = right.traversal.crossings + reverseRight.traversal.crossings +
        Direction.carry right.traversal.positive right.traversal.terminal.direction
          reverseRight.traversal.terminal.direction -
        Direction.carry right.traversal.positive right.traversal.initial.direction
          reverseRight.traversal.initial.direction := by
  have proper : right.interval.lower < right.interval.upper := by
    rewrite [intervals.1]
    decide
  have sameReverse := intervals.2.1.trans intervals.1.symm
  have sameImage := intervals.2.2.trans intervals.1.symm
  have actual (time : Rational) (_inside : right.interval.Contains time) :
      Path.value edge (2 : Rational) time = Pair.scale 1
        (Path.value (Gaussian.Path.Segment.segment polynomial base upperRight) 2 time *
          Path.value (Gaussian.Path.Segment.segment polynomial upperRight base) 2 time) :=
    (value time).trans (Pair.scale_one _).symm
  exact ⟨(right.quadratic_product_turn reverseRight compared sameReverse sameImage proper (fun _ => 1)
      (fun _ _ => by decide) actual).symm,
    right.quadratic_product_crossings reverseRight compared sameReverse sameImage proper (fun _ => 1)
      (fun _ _ => by decide) actual⟩

/-- Each actual parameter-two scan retains its independent raw normalization and original open endpoints. -/
private theorem raw_normalizations :
    edge.doubledWinding = Path.Winding.quarterPhase edge 1 - Path.Winding.quarterPhase edge 0 +
        4 * compared.traversal.crossings ∧
      (Gaussian.Path.Segment.segment polynomial base upperRight).doubledWinding =
        Path.Winding.quarterPhase (Gaussian.Path.Segment.segment polynomial base upperRight) 1 -
          Path.Winding.quarterPhase (Gaussian.Path.Segment.segment polynomial base upperRight) 0 +
            4 * right.traversal.crossings ∧
      (Gaussian.Path.Segment.segment polynomial upperRight base).doubledWinding =
        Path.Winding.quarterPhase (Gaussian.Path.Segment.segment polynomial upperRight base) 1 -
          Path.Winding.quarterPhase (Gaussian.Path.Segment.segment polynomial upperRight base) 0 +
            4 * reverseRight.traversal.crossings :=
  ⟨compared.raw_eq, right.raw_eq, reverseRight.raw_eq⟩

/-- The computed product scan retains its genuine zero full turn while the two old cut crossings remain opposite. -/
private theorem zero_turn_and_original_counts : compared.traversal.turn = Lifted.zero (by decide) ∧
    right.traversal.crossings = 1 ∧ reverseRight.traversal.crossings = -1 := by
  have closed := compared.turn_of_closed (by decide)
  rewrite [crossings] at closed
  exact ⟨closed, by decide, reversed_crossing⟩

/-- The original right-edge initial ray retains three complete turns. -/
private def leftSeed : Lifted (2 : Rational) :=
  Lifted.compose (Lifted.positiveTurn right.traversal.positive right.traversal.initial.direction)
    (Lifted.integerTurns right.traversal.positive 3)

/-- The independently scanned reverse edge's initial ray retains two negative complete turns. -/
private def rightSeed : Lifted (2 : Rational) :=
  Lifted.compose (Lifted.positiveTurn reverseRight.traversal.positive reverseRight.traversal.initial.direction)
    (Lifted.integerTurns reverseRight.traversal.positive (-2))

/-- Materialize the actual two original initial lifts' product once. -/
private def initialProduct := Lifted.compose leftSeed rightSeed

/-- The saved initial product points along the original product scan's initial ray. -/
private theorem initial_projection :
    initialProduct.direction = compared.traversal.initial.direction := by decide

/-- Follow each original scan using its existing cover and endpoint samples. -/
private def leftBranch := Path.Branch.ofComparison right leftSeed (by
  change (Lifted.compose _ _).direction = _
  rewrite [Lifted.compose_integerTurns]
  rfl)

/-- Follow the independently scanned reverse edge from its own original initial ray. -/
private def rightBranch := Path.Branch.ofComparison reverseRight rightSeed (by
  change (Lifted.compose _ _).direction = _
  rewrite [Lifted.compose_integerTurns]
  rfl)

/-- Retain one materialized terminal product for both image-branch cases. -/
private def terminalProduct := Lifted.compose leftBranch.final rightBranch.final

/-- The original product path's canonical initial branch. -/
private def imageSeed : Lifted (2 : Rational) :=
  Lifted.positiveTurn compared.traversal.positive compared.traversal.initial.direction

/-- The original image scan transports its own canonical initial branch. -/
private def imageBranch := Path.Branch.ofComparison compared imageSeed rfl

/-- The initial discrepancy adopts the actual retained factor product and image seed. -/
private def initialCorrection := Lifted.ProductCorrection.ofProduct leftSeed rightSeed initialProduct imageSeed rfl
  initial_projection

/-- The actual initial factor product crosses the included positive-real cut once. -/
private theorem initial_carry :
    Direction.carry right.traversal.positive right.traversal.initial.direction
      reverseRight.traversal.initial.direction = 1 := by decide

/-- The canonical image seed is two complete turns below that original initial product. -/
private theorem initial_nonzero : initialCorrection.value = -2 := by decide

/-- The same original right scan has a proper unit parameter interval. -/
private theorem product_proper : right.interval.lower < right.interval.upper := by
  rewrite [intervals.1]
  decide

/-- The three original polynomial owners satisfy the product identity at every original parameter. -/
private theorem product_actual (time : Rational) (_inside : right.interval.Contains time) :
    Path.value edge (2 : Rational) time = Pair.scale 1
      (Path.value (Gaussian.Path.Segment.segment polynomial base upperRight) 2 time *
        Path.value (Gaussian.Path.Segment.segment polynomial upperRight base) 2 time) :=
  (value time).trans (Pair.scale_one _).symm

/-- Transport the nonzero initial correction through the three original scan branches. -/
private def terminalCorrection := Path.Branch.productOfComparisons right reverseRight compared
  leftBranch rightBranch imageBranch initialCorrection terminalProduct rfl
  (intervals.2.1.trans intervals.1.symm) (intervals.2.2.trans intervals.1.symm)
  product_proper (fun _ => 1) (fun _ _ => by decide) product_actual

/-- The original nonzero correction remains minus two after the actual three paths. -/
theorem terminal_nonzero : terminalCorrection.val.value = -2 :=
  terminalCorrection.property.trans initial_nonzero

/-- The nonzero correction is not replaced by equality of projected endpoint rays. -/
theorem terminal_nonzero_apart : terminalCorrection.val.value ≠ 0 := by
  rewrite [terminal_nonzero]
  decide

/-- The retained terminal correction reads its actual final-product carry. -/
theorem terminal_carry_readback : terminalCorrection.val.value = imageBranch.final.winding -
    (leftBranch.final.winding + rightBranch.final.winding +
      Direction.carry leftBranch.final.positive leftBranch.final.direction rightBranch.final.direction) :=
  Path.Branch.retainedProduct_carry right reverseRight compared leftBranch rightBranch imageBranch
    initialCorrection terminalProduct terminalCorrection

/-- A second image branch starts at the same retained actual initial factor product. -/
private def imageBranchZero := Path.Branch.ofComparison compared initialProduct initial_projection

/-- Selecting that exact initial product gives a genuinely zero original discrepancy. -/
private def initialCorrectionZero :=
  Lifted.ProductCorrection.ofProduct leftSeed rightSeed initialProduct initialProduct rfl rfl

/-- The original same-lift correction vanishes without computing another product. -/
private theorem initial_zero : initialCorrectionZero.value = 0 :=
  initialCorrectionZero.value_eq_zero_iff.mpr rfl

/-- Transport the zero correction through the same three original scans and saved terminal product. -/
private def terminalCorrectionZero := Path.Branch.productOfComparisons right reverseRight compared
  leftBranch rightBranch imageBranchZero initialCorrectionZero terminalProduct rfl
  (intervals.2.1.trans intervals.1.symm) (intervals.2.2.trans intervals.1.symm)
  product_proper (fun _ => 1) (fun _ _ => by decide) product_actual

/-- The transported same-product correction remains zero. -/
theorem terminal_zero : terminalCorrectionZero.val.value = 0 :=
  terminalCorrectionZero.property.trans initial_zero

/-- Zero correction identifies the actual terminal product with the transported image lift. -/
theorem terminal_zero_sound : terminalProduct = imageBranchZero.final :=
  terminalCorrectionZero.val.value_eq_zero_iff.mp terminal_zero

/-- Execute both retained product-correction constructions on the original scanned paths. -/
public def checkProductBranches : IO Unit := do
  unless terminalCorrection.val.value = -2 ∧ terminalCorrectionZero.val.value = 0 do
    throw (IO.userError "original product branches changed their signed corrections")

end Products

namespace GaussianProducts

/-- The Gaussian forward comparison retains the original right-edge resolution and cover. -/
private def forward := right.withParameter (by decide : (0 : Rational) < 1)

/-- The Gaussian reverse comparison retains its independently scanned original resolution and cover. -/
private def backward := reverseRight.withParameter (by decide : (0 : Rational) < 1)

/-- Parameter adoption retains both original scanner resolutions. -/
theorem original_resolutions : HEq forward.resolution right.resolution ∧
    HEq backward.resolution reverseRight.resolution :=
  ⟨(right.withParameter_caches (by decide)).1, (reverseRight.withParameter_caches (by decide)).1⟩

/-- The actual product of the original forward and reverse Gaussian paths. -/
private def edge : PolynomialEdge := ⟨⟨[4, -4, 2]⟩, ⟨[]⟩, 0, 1⟩

/-- The original product path is nonconstant, as witnessed by its midpoint. -/
theorem product_nonconstant : Path.value edge (1 : Rational) 0 ≠ Path.value edge 1 (1 / 2) := by decide

/-- The product polynomial equals the two original path values at every parameter. -/
private theorem value (time : Rational) : Path.value edge (1 : Rational) time =
    Path.value (Gaussian.Path.Segment.segment polynomial base upperRight) 1 time *
      Path.value (Gaussian.Path.Segment.segment polynomial upperRight base) 1 time := by
  have first := Comparison.segment_value (parameter := (1 : Rational)) base upperRight time
  have last := Comparison.segment_value (parameter := (1 : Rational)) upperRight base time
  apply Eq.trans ?_ (congrArg₂ (fun a b : Pair Rational 1 => a * b) first last).symm
  apply Pair.ext
  · change ((0 * time + 4) * time + -4) * time + 2 = _
    dsimp only [base, upperRight, Pair.mul_re]
    ring1
  · change (0 : Rational) = _
    dsimp only [base, upperRight, Pair.mul_im]
    ring1

/-- The product's real coordinate is at least one throughout the original interval. -/
private theorem real_lower (time : Rational) : 1 ≤ edge.realPart.eval time := by
  have square := Arithmetic.sq_nonneg_direct (2 * time - 1)
  exact (Arithmetic.add_le_add_direct (Basic.le_refl 1) square).trans_eq (by
    change _ = ((0 * time + 4) * time + -4) * time + 2
    ring1)

/-- The genuine product polynomial has a whole-interval zero-exclusion certificate. -/
private def clearance : Clearance.Pair.Basic.Certificate edge.realPart edge.imagPart interval :=
  ⟨1, by decide, by
    intro time _
    have square := Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1) (real_lower time) 2
    exact square.trans_eq (by
      change edge.realPart.eval time ^ 2 = edge.realPart.eval time ^ 2 + (0 : Rational) ^ 2
      ring1)⟩

/-- The product owns its own comparison, constructed from its whole-path clearance. -/
private def image : Comparison edge (1 : Rational) :=
  Comparison.scan edge (by decide) (by decide) clearance

/-- The three retained original path intervals coincide. -/
private theorem intervals : forward.interval = interval ∧ backward.interval = interval ∧
    image.interval = interval :=
  ⟨right.withParameter_interval (by decide), reverseRight.withParameter_interval (by decide), rfl⟩

/-- The original lower-right ray, normalized in the Gaussian parameter. -/
private def lowRay : Direction (1 : Rational) := Direction.ofPair ⟨1, -1⟩ (by decide)

/-- The original upper-right ray, normalized in the Gaussian parameter. -/
private def highRay : Direction (1 : Rational) := Direction.ofPair ⟨1, 1⟩ (by decide)

/-- Parameter adoption retains the two original forward endpoint rays. -/
private theorem forward_endpoints : forward.traversal.initial.direction = lowRay ∧
    forward.traversal.terminal.direction = highRay := by
  constructor
  · change (right.withParameter (by decide : (0 : Rational) < 1)).traversal.initial.direction = lowRay
    apply Direction.ext
    rewrite [(right.withParameter_endpoints (by decide : (0 : Rational) < 1)).2.2.1,
      Direction.withParameter_value]
    apply Pair.ext <;> decide
  · change (right.withParameter (by decide : (0 : Rational) < 1)).traversal.terminal.direction = highRay
    apply Direction.ext
    rewrite [(right.withParameter_endpoints (by decide : (0 : Rational) < 1)).2.2.2,
      Direction.withParameter_value]
    apply Pair.ext <;> decide

/-- Parameter adoption retains the independent reverse endpoint rays. -/
private theorem backward_endpoints : backward.traversal.initial.direction = highRay ∧
    backward.traversal.terminal.direction = lowRay := by
  constructor
  · change (reverseRight.withParameter (by decide : (0 : Rational) < 1)).traversal.initial.direction = highRay
    apply Direction.ext
    rewrite [(reverseRight.withParameter_endpoints (by decide : (0 : Rational) < 1)).2.2.1,
      Direction.withParameter_value]
    apply Pair.ext <;> decide
  · change (reverseRight.withParameter (by decide : (0 : Rational) < 1)).traversal.terminal.direction = lowRay
    apply Direction.ext
    rewrite [(reverseRight.withParameter_endpoints (by decide : (0 : Rational) < 1)).2.2.2,
      Direction.withParameter_value]
    apply Pair.ext <;> decide

/-- Each of the three original polynomial owners excludes zero on its whole path. -/
theorem paths_nonzero (time : Rational) (inside : interval.Contains time) :
    ((Gaussian.Path.Segment.segment polynomial base upperRight).realPart.eval time ≠ 0 ∨
      (Gaussian.Path.Segment.segment polynomial base upperRight).imagPart.eval time ≠ 0) ∧
    ((Gaussian.Path.Segment.segment polynomial upperRight base).realPart.eval time ≠ 0 ∨
      (Gaussian.Path.Segment.segment polynomial upperRight base).imagPart.eval time ≠ 0) ∧
    (edge.realPart.eval time ≠ 0 ∨ edge.imagPart.eval time ≠ 0) :=
  ⟨forward.eval_ne_zero inside, backward.eval_ne_zero inside, image.eval_ne_zero inside⟩

/-- The original forward branch starts three turns above its cached source ray. -/
private def leftSeed : Lifted (1 : Rational) :=
  ⟨forward.traversal.positive, forward.traversal.initial.direction, 3⟩

/-- The independent reverse branch starts two turns below its cached source ray. -/
private def rightSeed : Lifted (1 : Rational) :=
  ⟨backward.traversal.positive, backward.traversal.initial.direction, -2⟩

/-- The actual initial factor product is materialized once for both comparisons. -/
private def initialProduct := Lifted.compose leftSeed rightSeed

/-- The initial product projects to the product path's original cached ray. -/
private theorem initial_projection : initialProduct.direction = image.traversal.initial.direction := by
  change Direction.multiply forward.traversal.positive forward.traversal.initial.direction
    backward.traversal.initial.direction = image.traversal.initial.direction
  rewrite [forward_endpoints.1, backward_endpoints.1]
  decide

/-- Transport the original forward branch along its retained path. -/
private def leftBranch := Path.Branch.ofComparison forward leftSeed rfl

/-- Transport the independent reverse branch along its retained path. -/
private def rightBranch := Path.Branch.ofComparison backward rightSeed rfl

/-- The two factor branches retain their original terminal path directions. -/
theorem branch_parents : leftBranch.final.direction = forward.traversal.terminal.direction ∧
    rightBranch.final.direction = backward.traversal.terminal.direction :=
  ⟨leftBranch.terminal_eq, rightBranch.terminal_eq⟩

/-- The materialized product of the actual two terminal branches. -/
private def terminalProduct := Lifted.compose leftBranch.final rightBranch.final

/-- The canonical image branch starts at the original product scan's source. -/
private def imageSeed : Lifted (1 : Rational) :=
  Lifted.positiveTurn image.traversal.positive image.traversal.initial.direction

/-- The image scan transports its own canonical branch. -/
private def imageBranch := Path.Branch.ofComparison image imageSeed rfl

/-- The image branch retains its original product path's terminal ray. -/
theorem image_parent : imageBranch.final.direction = image.traversal.terminal.direction :=
  imageBranch.terminal_eq

/-- The actual initial product and image seed determine their signed correction. -/
private def initialCorrection := Lifted.ProductCorrection.ofProduct leftSeed rightSeed initialProduct imageSeed rfl
  initial_projection

/-- The actual initial factor directions carry across the included positive cut. -/
theorem initial_carry : Direction.carry forward.traversal.positive forward.traversal.initial.direction
    backward.traversal.initial.direction = 1 := by
  rewrite [forward_endpoints.1, backward_endpoints.1]
  decide

/-- The independent canonical image seed is two turns below the actual factor product. -/
private theorem initial_nonzero : initialCorrection.value = -2 := by
  change 0 - (3 + -2 + Direction.carry forward.traversal.positive
    forward.traversal.initial.direction backward.traversal.initial.direction) = -2
  rewrite [initial_carry]
  rfl

/-- The original common interval is proper. -/
private theorem proper : forward.interval.lower < forward.interval.upper := by
  rewrite [intervals.1]
  decide

/-- The actual product identity holds throughout the common original interval. -/
private theorem actual (time : Rational) (_inside : forward.interval.Contains time) :
    Path.value edge (1 : Rational) time = Pair.scale 1
      (Path.value (Gaussian.Path.Segment.segment polynomial base upperRight) 1 time *
        Path.value (Gaussian.Path.Segment.segment polynomial upperRight base) 1 time) :=
  (value time).trans (Pair.scale_one _).symm

/-- Transport the original nonzero correction through all three retained scans. -/
private def terminalCorrection := Path.Branch.productOfComparisons forward backward image
  leftBranch rightBranch imageBranch initialCorrection terminalProduct rfl
  (intervals.2.1.trans intervals.1.symm) (intervals.2.2.trans intervals.1.symm)
  proper (fun _ => 1) (fun _ _ => by decide) actual

/-- The nonzero transported correction retains its actual initial value. -/
theorem terminal_nonzero : terminalCorrection.val.value = -2 :=
  terminalCorrection.property.trans initial_nonzero

/-- The actual terminal factor directions carry across the included positive cut. -/
theorem terminal_carry : Direction.carry leftBranch.final.positive leftBranch.final.direction
    rightBranch.final.direction = 1 :=
  (congrArg₂ (Direction.carry leftBranch.final.positive)
    (leftBranch.terminal_eq.trans forward_endpoints.2)
    (rightBranch.terminal_eq.trans backward_endpoints.2)).trans (by decide)

/-- The terminal correction reads the actual terminal factor carry. -/
theorem terminal_carry_readback : terminalCorrection.val.value = imageBranch.final.winding -
    (leftBranch.final.winding + rightBranch.final.winding +
      Direction.carry leftBranch.final.positive leftBranch.final.direction rightBranch.final.direction) :=
  Path.Branch.retainedProduct_carry forward backward image leftBranch rightBranch imageBranch
    initialCorrection terminalProduct terminalCorrection

/-- The image branch can instead start at the actual retained factor product. -/
private def imageBranchZero := Path.Branch.ofComparison image initialProduct initial_projection

/-- The original same-product initial correction. -/
private def initialCorrectionZero :=
  Lifted.ProductCorrection.ofProduct leftSeed rightSeed initialProduct initialProduct rfl rfl

/-- Transport the zero initial correction through the same original three scans. -/
private def terminalCorrectionZero := Path.Branch.productOfComparisons forward backward image
  leftBranch rightBranch imageBranchZero initialCorrectionZero terminalProduct rfl
  (intervals.2.1.trans intervals.1.symm) (intervals.2.2.trans intervals.1.symm)
  proper (fun _ => 1) (fun _ _ => by decide) actual

/-- The transported correction vanishes for the actual same-product initial lift. -/
theorem terminal_zero : terminalCorrectionZero.val.value = 0 :=
  terminalCorrectionZero.property.trans (initialCorrectionZero.value_eq_zero_iff.mpr rfl)

/-- The zero correction identifies the actual terminal product and image branch. -/
theorem terminal_zero_sound : terminalProduct = imageBranchZero.final :=
  terminalCorrectionZero.val.value_eq_zero_iff.mp terminal_zero

/-- Execute both parameter-one product-correction constructions. -/
public def checkProductBranches : IO Unit := do
  unless terminalCorrection.val.value = -2 ∧ terminalCorrectionZero.val.value = 0 ∧
      Direction.carry leftBranch.final.positive leftBranch.final.direction rightBranch.final.direction = 1 do
    throw (IO.userError "Gaussian original product branches changed their signed corrections or carry")

end GaussianProducts

namespace MidpointGrid

open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational
open Purelib.Polynomial.Multivariate (Sparse)
open Path.Filling
open Path.Filling.Grid
open Purelib.Topology.Surface.Triangulation

/-- The horizontal image crosses zero on the original unit box. -/
private def horizontal : Sparse Rational 2 :=
  Sparse.sub (Sparse.mul (Sparse.constant 4) (Sparse.atom 0)) (Sparse.constant 2)

/-- The vertical image has the constant positive value one. -/
private def vertical : Sparse Rational 2 := Sparse.constant 1

/-- The exact original polynomial image has horizontal reading `4x - 2` and vertical reading one. -/
private theorem image_reading (point : Canonical) :
    image horizontal vertical point = (⟨4 * point.re - 2, 1⟩ : Point Rational) := by
  apply Point.ext
  · change (Sparse.sub (Sparse.mul (Sparse.constant 4) (Sparse.atom 0))
      (Sparse.constant 2)).eval (Point.environment (⟨point.re, point.im⟩ : Point Rational)) = _
    rewrite [Sparse.eval_sub, Sparse.eval_mul, Sparse.eval_constant, Sparse.eval_atom,
      Point.environment_zero, Sparse.eval_constant]
    rfl
  · change (Sparse.constant 1).eval (Point.environment (⟨point.re, point.im⟩ : Point Rational)) = 1
    exact Sparse.eval_constant _ _

/-- The midpoint belongs to the shared original lower-left to upper-right diagonal. -/
private theorem midpoint_on_diagonal :
    DiagonalPoint (vertices Box.unit) (⟨1 / 2, 1 / 2⟩ : Canonical) := by
  refine ⟨1 / 2, by decide, by decide, ?_⟩
  rewrite [vertices_get Box.unit 0, vertices_get Box.unit 1]
  decide

/-- The midpoint image selects the uniformly positive imaginary coordinate. -/
private theorem midpoint_pivot :
    Point.Vector.Pivot.axis (image horizontal vertical (⟨1 / 2, 1 / 2⟩ : Canonical)) = true := by
  rewrite [image_reading]
  apply Point.Vector.Pivot.axis_eq_true_of_le
  decide

/-- The imaginary coordinate is bounded below on the entire original box. -/
private theorem vertical_floor (point : Canonical) (_inside : Box.unit.Contains point) :
    (1 : Rational) ≤ Point.Vector.Pivot.coordinate true (image horizontal vertical point) := by
  rewrite [image_reading]
  exact Basic.le_refl 1

/-- The lower-left image selects the horizontal coordinate instead of the midpoint's vertical coordinate. -/
private theorem lower_left_pivot :
    Point.Vector.Pivot.axis (image horizontal vertical (vertices Box.unit 0)) = false := by
  have origin : vertices Box.unit 0 = (⟨0, 0⟩ : Canonical) := vertices_get Box.unit 0
  rewrite [origin, image_reading]
  change Point.Vector.Pivot.axis (⟨4 * 0 - 2, 1⟩ : Point Rational) = false
  have arithmetic : (4 : Rational) * 0 - 2 = -2 := by decide
  rewrite [arithmetic]
  have bound := Point.Vector.Pivot.normSq_le_twice_selected (⟨-2, 1⟩ : Point Rational)
  cases chosen : Point.Vector.Pivot.axis (⟨-2, 1⟩ : Point Rational) with
  | false => rfl
  | true =>
    rewrite [chosen] at bound
    exact False.elim ((by decide : ¬ ((-2 : Rational) ^ 2 + 1 ^ 2 ≤ 2 * 1 ^ 2)) bound)

/-- The lower-left selected coordinate changes sign between the actual opposite box vertices. -/
private theorem lower_left_coordinate_crosses :
    Point.Vector.Pivot.coordinate (Point.Vector.Pivot.axis (image horizontal vertical (vertices Box.unit 0)))
        (image horizontal vertical (vertices Box.unit 0)) < 0 ∧
      0 < Point.Vector.Pivot.coordinate (Point.Vector.Pivot.axis (image horizontal vertical (vertices Box.unit 0)))
        (image horizontal vertical (vertices Box.unit 1)) := by
  have origin : vertices Box.unit 0 = (⟨0, 0⟩ : Canonical) := vertices_get Box.unit 0
  have opposite : vertices Box.unit 1 = (⟨1, 1⟩ : Canonical) := vertices_get Box.unit 1
  rewrite [lower_left_pivot, origin, opposite, image_reading, image_reading]
  constructor <;> decide

/-- The genuine midpoint-centered leaf retains its original six paths and independently constructed scans. -/
private def leaf : LeafData horizontal vertical Box.unit (1 ^ 2) :=
  ofCoordinateLowerCenter horizontal vertical Box.unit true 1 (by decide)
    ⟨1 / 2, 1 / 2⟩ midpoint_on_diagonal midpoint_pivot vertical_floor

/-- The same certified leaf retains the canonical vertices and original ordered path bank. -/
private theorem original_owners : leaf.vertices = vertices Box.unit ∧
    leaf.originalPaths = paths horizontal vertical (vertices Box.unit) :=
  ⟨ofCoordinateLowerCenter_vertices horizontal vertical Box.unit true 1 (by decide)
      ⟨1 / 2, 1 / 2⟩ midpoint_on_diagonal midpoint_pivot vertical_floor,
    ofCoordinateLowerCenter_paths horizontal vertical Box.unit true 1 (by decide)
      ⟨1 / 2, 1 / 2⟩ midpoint_on_diagonal midpoint_pivot vertical_floor⟩

/-- Every retained original scan is indexed by its own original path occurrence. -/
private def originalScan (slot : Slot Quadrilateral.disk) :
    Path.Winding.Comparison (path leaf.originalPaths slot) (1 : Rational) :=
  comparison leaf.originalComparisons slot

/-- The actual scan bank derives zero boundary crossings without a proposed winding. -/
private theorem original_crossings : boundaryCrossings leaf.originalComparisons = 0 :=
  (leaf_readings_of_comparisons leaf (by decide) leaf.originalComparisons).2.1

end MidpointGrid

end TestPurelib.Geometry.Rational.TurningPaths
