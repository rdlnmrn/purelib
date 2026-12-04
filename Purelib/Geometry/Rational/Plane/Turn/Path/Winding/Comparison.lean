module
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Comparison.Basic
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Affine
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Product.Assembly
import Purelib.Polynomial.Dense.Rational.Pair.Product
import Purelib.Polynomial.Clearance.Pair.Product
import Purelib.Geometry.Rational.Plane.Turn.Direction.Carry
import Purelib.Data.Rat.Sign.CauchyIndex.Endpoint
import Purelib.Data.Rat.List.Minimum
import Purelib.Algebra.Quadratic.Pair.Scale
import Purelib.Algebra.Quadratic.Pair.Norm.Positive
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Gaussian.Sign.CauchyComparison
import Purelib.Tactic.Ring

public import Purelib.Topology.Chain.PathBoundary

public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Resolution
public import Purelib.Polynomial.Dense.Rational.CauchyIndex.Path
import Purelib.Polynomial.Clearance.Pair.Operations
import Purelib.Geometry.Rational.Plane.Turn.Path
import Purelib.Geometry.Rational.Plane.Turn.Lifted
public import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Geometry.Rational.Plane.Turn.Path.Cover
import Purelib.Data.Rat.Sign.Typed
import Purelib.Data.Rat.Sign.Typed.Compatibility
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Events.Resolution.Basic
import Purelib.Data.Sign.Pair.Cut
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Data.List.Fold
import Purelib.Data.Int.Arithmetic
import Purelib.Tactic.QuotientFreeOmega
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Original-path comparison certificates

The original polynomial edge owns its coordinate functions and oriented
endpoints. The finite resolution retains the actual whole path; its cached
geometric traversal uses the same cover and normalization samples. The
raw-index reading is compared with that independent signed lifted traversal.
-/

public section

namespace Purelib.Geometry.Rational.Plane.Turn.Path.Winding

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat (Interval)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Polynomial.Dense.Rational.CauchyIndex
open Purelib.Polynomial.Dense.Rational.CauchyIndex.Events.Resolution.Basic (CauchyEventResolution)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data (Sign)
open Purelib.Data.Sign.Pair

set_option genInjectivity false in
/-- A retained comparison between one original forward polynomial edge and its actual geometric lifted traversal.

The interval has the original source and target parameters. The scanner
resolution retains every whole-cell certificate; the cached traversal
adopts that same half-plane cover and original endpoint normalization data.
-/
structure Comparison (edge : PolynomialEdge) (parameter : Rational) where
  /-- The covered rational parameter interval. -/
  interval : Interval.Bounds
  /-- The retained source parameter is the original edge source. -/
  start_eq : interval.lower = edge.start
  /-- The retained target parameter is the original edge target. -/
  stop_eq : interval.upper = edge.stop
  /-- Actual strict whole-cell and signed-chain certificates for this original path. -/
  resolution : Resolution edge interval
  /-- The retained geometric path traversal and its original normalization caches. -/
  traversal : Traversal edge parameter interval
  /-- The traversal consumes the exact cover read from the retained resolution. -/
  cover_eq : traversal.cover = resolution.cover

constructive_injectivity Comparison

set_option genInjectivity false in
/-- A reflected target traversal over one retained source comparison.

The source owns its original finite cover and cuts. The target owns its
clearance and endpoint samples; the positive reflection relates actual
values throughout that same interval. Its raw-index equality is proved for
the target's independently evaluated index and geometric crossing fold.
-/
structure Reflected (sourceEdge targetEdge : PolynomialEdge) (parameter : Rational) where
  /-- The original source comparison and its finite cover. -/
  source : Comparison sourceEdge parameter
  /-- The source interval starts at the actual target edge's source. -/
  start_eq : source.interval.lower = targetEdge.start
  /-- The source interval ends at the actual target edge's target. -/
  stop_eq : source.interval.upper = targetEdge.stop
  /-- The actual target polynomial pair has whole-interval positive clearance. -/
  clearance : Clearance.Pair.Basic.Certificate targetEdge.realPart targetEdge.imagPart
    source.interval
  /-- The positive scalar relating the two actual paths. -/
  factor : Rational → Rational
  /-- The retained reflection scalar is positive throughout the original interval. -/
  factor_positive : ∀ time, source.interval.Contains time → 0 < factor time
  /-- The actual target value is the positively scaled reflected source value. -/
  value_eq : ∀ time, source.interval.Contains time → value targetEdge parameter time =
    Pair.scale (factor time) (⟨-1, 0⟩ * (value sourceEdge parameter time).conjugate)
  /-- The actual target's normalized initial value. -/
  initial : Sample targetEdge parameter source.interval.lower
  /-- The actual target's normalized terminal value. -/
  terminal : Sample targetEdge parameter source.interval.upper
  /-- The target's independent raw index agrees with its actual reflected crossing fold. -/
  raw_eq : targetEdge.doubledWinding = quarterPhase targetEdge targetEdge.stop -
    quarterPhase targetEdge targetEdge.start + 4 * source.traversal.cover.reflectedCrossings targetEdge

constructive_injectivity Reflected

namespace Reflected

/-- Compute the target crossings from its actual signs on the original source cover. -/
@[expose] def crossings {sourceEdge targetEdge : PolynomialEdge}
    (comparison : Reflected sourceEdge targetEdge parameter) : Int :=
  comparison.source.traversal.cover.reflectedCrossings targetEdge

/-- Compute the target lifted displacement using its retained endpoint samples and source-cover cuts. -/
@[expose] def turn {sourceEdge targetEdge : PolynomialEdge} (comparison : Reflected sourceEdge targetEdge parameter) :
    Lifted parameter :=
  let positive := comparison.source.traversal.positive
  Lifted.compose
    (Lifted.compose (Lifted.positiveTurn positive comparison.initial.direction).inverse
      (Lifted.positiveTurn positive comparison.terminal.direction))
    (Lifted.integerTurns positive comparison.crossings)

/-- Each retained source cell gives the actual target pivot one strict whole-cell sign.

The leaf and its interval are members of the original source cover. The
target polynomial and positive factor are those retained by this comparison.
-/
theorem target_pivot_stable {sourceEdge targetEdge : PolynomialEdge}
    (comparison : Reflected sourceEdge targetEdge parameter)
    (leaf : Cover.Leaf sourceEdge) (member : leaf ∈ comparison.source.traversal.cover.leaves)
    {first last : Rational} (firstInside : leaf.1.Contains first) (lastInside : leaf.1.Contains last) :
    0 < (leaf.2.reflectedPivot targetEdge).eval first * (leaf.2.reflectedPivot targetEdge).eval last := by
  have bounds := comparison.source.traversal.cover.leaves_bounds leaf member
  have root (time : Rational) (inside : leaf.1.Contains time) : comparison.source.interval.Contains time :=
    ⟨bounds.1.trans inside.1, inside.2.trans bounds.2⟩
  apply leaf.2.reflectedPivot_stable comparison.factor
    (fun time inside => comparison.factor_positive time (root time inside))
  · intro time inside
    have actual := congrArg (fun pair : Pair Rational parameter => pair.re)
      (comparison.value_eq time (root time inside))
    change targetEdge.realPart.eval time = _ at actual
    exact actual.trans (by dsimp only [Pair.scale, Pair.mul_re, Pair.conjugate, value]; ring1)
  · intro time inside
    have actual := congrArg (fun pair : Pair Rational parameter => pair.im)
      (comparison.value_eq time (root time inside))
    change targetEdge.imagPart.eval time = _ at actual
    exact actual.trans (by dsimp only [Pair.scale, Pair.mul_im, Pair.conjugate, value]; ring1)
  · exact firstInside
  · exact lastInside

/-- The retained target displacement carries its original initial lift to its terminal lift and crossing count. -/
theorem initial_compose_turn {sourceEdge targetEdge : PolynomialEdge}
    (comparison : Reflected sourceEdge targetEdge parameter) :
    Lifted.compose (Lifted.positiveTurn comparison.source.traversal.positive comparison.initial.direction)
        comparison.turn =
      Lifted.compose (Lifted.positiveTurn comparison.source.traversal.positive comparison.terminal.direction)
        (Lifted.integerTurns comparison.source.traversal.positive comparison.crossings) := by
  dsimp only [turn]
  rewrite [← Lifted.compose_assoc, ← Lifted.compose_assoc, Lifted.compose_inverse, Lifted.zero_compose]
  rfl

/-- The target's final absolute lift retains the geometric crossing count from the source cover. -/
theorem final_winding {sourceEdge targetEdge : PolynomialEdge}
    (comparison : Reflected sourceEdge targetEdge parameter) :
    (Lifted.compose (Lifted.positiveTurn comparison.source.traversal.positive comparison.initial.direction)
      comparison.turn).winding = comparison.crossings := by
  rewrite [initial_compose_turn, Lifted.compose_winding]
  change 0 + comparison.crossings +
    Direction.carry comparison.source.traversal.positive comparison.terminal.direction Direction.one = _
  rewrite [Direction.carry_one_right]
  omega0

/-- The target's whole-cover crossing count retains the endpoint cut carry and complete-turn winding. -/
theorem crossings_eq_winding_add_cut {sourceEdge targetEdge : PolynomialEdge}
    (comparison : Reflected sourceEdge targetEdge parameter) :
    comparison.crossings = comparison.turn.winding +
      Direction.branchCarry comparison.initial.direction comparison.terminal.direction := by
  have product := congrArg Lifted.direction comparison.initial_compose_turn
  change Direction.multiply comparison.source.traversal.positive comparison.initial.direction
      comparison.turn.direction =
    Direction.multiply comparison.source.traversal.positive comparison.terminal.direction Direction.one at product
  have actual := product.trans (Direction.multiply_one comparison.source.traversal.positive _)
  have carry := Direction.carry_of_product comparison.source.traversal.positive comparison.initial.direction
    comparison.turn.direction comparison.terminal.direction actual.symm
  have winding := comparison.final_winding
  change 0 + comparison.turn.winding + Direction.carry comparison.source.traversal.positive
    comparison.initial.direction comparison.turn.direction = comparison.crossings at winding
  rewrite [carry] at winding
  omega0

end Reflected

namespace Comparison

/-- Heterogeneous retention of the same original edge and parameter preserves its complete lifted turn.

Both supplied comparisons retain their original resolutions, covers and
endpoint normalization caches. Edge identity and actual record retention
transport the same traversal; endpoint direction agreement alone would
not determine its full winding.
-/
theorem turn_eq_of_heq {parameter : Rational} {firstEdge lastEdge : PolynomialEdge}
    (sameEdge : firstEdge = lastEdge)
    (first : Comparison firstEdge parameter) (last : Comparison lastEdge parameter)
    (retained : HEq first last) : first.traversal.turn = last.traversal.turn := by
  cases sameEdge
  exact congrArg (fun comparison : Comparison firstEdge parameter => comparison.traversal.turn)
    (eq_of_heq retained)

/-- Transport the exact original comparison through equality of its retained turning parameter.

Only the parameter index changes. The original interval, resolution,
whole-path certificates and all normalization caches remain the same
stored record; no scanner or endpoint factory is evaluated.
-/
def castParameter {first last : Rational} {edge : PolynomialEdge} (same : first = last)
    (comparison : Comparison edge first) : Comparison edge last := by
  cases same
  exact comparison

/-- Equal-parameter adoption retains the complete same original comparison record. -/
theorem castParameter_original {first last : Rational} {edge : PolynomialEdge} (same : first = last)
    (comparison : Comparison edge first) : HEq (comparison.castParameter same) comparison := by
  cases same
  rfl

/-- Equal-parameter adoption keeps the exact same original covered interval. -/
theorem castParameter_interval {first last : Rational} {edge : PolynomialEdge} (same : first = last)
    (comparison : Comparison edge first) : (comparison.castParameter same).interval = comparison.interval := by
  cases same
  rfl

/-- Equal-parameter adoption retains the same complete lifted displacement through its actual parameter index. -/
theorem castParameter_turn {first last : Rational} {edge : PolynomialEdge} (same : first = last)
    (comparison : Comparison edge first) : HEq (comparison.castParameter same).traversal.turn
      comparison.traversal.turn := by
  cases same
  rfl

/-- Change the displayed original edge index while retaining its same computed comparison and all caches. -/
@[expose] def cast {first last : PolynomialEdge} (edge_eq : first = last)
    (comparison : Comparison first parameter) : Comparison last parameter := by
  cases edge_eq
  exact comparison

/-- Original-edge equality transport preserves the same actual cached lifted traversal. -/
theorem cast_turn {first last : PolynomialEdge} (edge_eq : first = last)
    (comparison : Comparison first parameter) : (comparison.cast edge_eq).traversal.turn =
    comparison.traversal.turn := by
  cases edge_eq
  rfl

/-- Edge-equality adoption retains the complete original comparison record through its exact owner relation. -/
theorem cast_original {edge target : PolynomialEdge} (comparison : Comparison edge parameter)
    (same : edge = target) : HEq (comparison.cast same) comparison := by
  cases same
  rfl

/-- Edge-equality adoption retains the original covered parameter interval. -/
theorem cast_interval {edge target : PolynomialEdge} (comparison : Comparison edge parameter)
    (same : edge = target) : (comparison.cast same).interval = comparison.interval := by
  cases same
  rfl

/-- Edge-equality adoption preserves the actual original resolution and all its retained whole-cell certificates. -/
theorem cast_resolution {edge target : PolynomialEdge} (comparison : Comparison edge parameter)
    (same : edge = target) : HEq (comparison.cast same).resolution comparison.resolution := by
  cases same
  rfl

/-- Edge-equality adoption preserves the original traversal and all its retained normalization caches. -/
theorem cast_traversal {edge target : PolynomialEdge} (comparison : Comparison edge parameter)
    (same : edge = target) : HEq (comparison.cast same).traversal comparison.traversal := by
  cases same
  rfl

/-- Edge-equality adoption preserves the independently computed original signed cut crossing count. -/
theorem cast_crossings {edge target : PolynomialEdge} (comparison : Comparison edge parameter)
    (same : edge = target) : (comparison.cast same).traversal.crossings = comparison.traversal.crossings := by
  cases same
  rfl

/-- Edge-equality adoption keeps the same original cached initial direction without constructing another sample. -/
theorem cast_initial_direction {edge target : PolynomialEdge} (comparison : Comparison edge parameter)
    (same : edge = target) :
    (comparison.cast same).traversal.initial.direction = comparison.traversal.initial.direction := by
  cases same
  rfl

/-- Edge-equality adoption keeps the same original cached terminal direction without constructing another sample. -/
theorem cast_terminal_direction {edge target : PolynomialEdge} (comparison : Comparison edge parameter)
    (same : edge = target) :
    (comparison.cast same).traversal.terminal.direction = comparison.traversal.terminal.direction := by
  cases same
  rfl

/-- Adopt a supplied original-edge resolution and materialize its actual geometric traversal once. -/
@[expose] def ofResolution {edge : PolynomialEdge} {interval : Interval.Bounds}
    (positive : 0 < parameter) (start_eq : interval.lower = edge.start) (stop_eq : interval.upper = edge.stop)
    (resolution : Resolution edge interval) : Comparison edge parameter :=
  let cover := resolution.cover
  let traversal := Traversal.ofCover positive cover
  ⟨interval, start_eq, stop_eq, resolution, traversal, rfl⟩

/-- Resolution adoption retains the same original interval without evaluating its scanner or geometric cover. -/
theorem ofResolution_interval {edge : PolynomialEdge} {interval : Interval.Bounds}
    (positive : 0 < parameter) (start_eq : interval.lower = edge.start) (stop_eq : interval.upper = edge.stop)
    (resolution : Resolution edge interval) :
    (ofResolution positive start_eq stop_eq resolution).interval = interval := rfl

/-- Adopt the original resolution together with supplied original endpoint normalization caches. -/
@[expose] def ofResolutionAndSamples {edge : PolynomialEdge} {interval : Interval.Bounds}
    (positive : 0 < parameter) (start_eq : interval.lower = edge.start) (stop_eq : interval.upper = edge.stop)
    (resolution : Resolution edge interval) (initial : Sample edge parameter interval.lower)
    (terminal : Sample edge parameter interval.upper) : Comparison edge parameter :=
  let cover := resolution.cover
  let traversal := Traversal.ofSamples positive cover initial terminal
  ⟨interval, start_eq, stop_eq, resolution, traversal, rfl⟩

/-- Construct a comparison from positive clearance over the original proper forward edge.

The finite depth and every actual scanner branch are constructed from the
retained clearance. No proposed winding or raw-index normalization is an
input, and no nonvanishing claim is inferred from endpoint samples.
-/
@[expose] def ofClearance (edge : PolynomialEdge) (positive : 0 < parameter)
    (proper : edge.start < edge.stop)
    (clearance : Clearance.Pair.Basic.Certificate edge.realPart edge.imagPart
      ⟨edge.start, edge.stop, proper.le⟩) : Comparison edge parameter :=
  let resolution := Resolution.ofClearance clearance proper
  ofResolution positive rfl rfl resolution

/-- Construct a comparison by retaining successful original event scans before refining unresolved cells.

The actual supplied path and whole-interval clearance remain the inputs.
The scanner retains each successful certificate and its central-third
children, and the traversal consumes that same resulting resolution once.
An exhausted branch uses the existing clearance-backed total constructor.
-/
@[expose] def scan (edge : PolynomialEdge) (positive : 0 < parameter)
    (proper : edge.start < edge.stop)
    (clearance : Clearance.Pair.Basic.Certificate edge.realPart edge.imagPart
      ⟨edge.start, edge.stop, proper.le⟩) : Comparison edge parameter :=
  let resolution := Resolution.scan clearance proper
  ofResolution positive rfl rfl resolution

/-- The early-success comparison retains the exact original scanned resolution rather than rebuilding it. -/
theorem scan_resolution (edge : PolynomialEdge) (positive : 0 < parameter)
    (proper : edge.start < edge.stop)
    (clearance : Clearance.Pair.Basic.Certificate edge.realPart edge.imagPart
      ⟨edge.start, edge.stop, proper.le⟩) :
    (scan edge positive proper clearance).resolution = Resolution.scan clearance proper := rfl

/-- Every original parameter of the compared path is certified nonzero. -/
theorem eval_ne_zero {edge : PolynomialEdge} (comparison : Comparison edge parameter) {time : Rational}
    (inside : edge.start ≤ time ∧ time ≤ edge.stop) :
    edge.realPart.eval time ≠ 0 ∨ edge.imagPart.eval time ≠ 0 := by
  apply comparison.traversal.cover.eval_ne_zero
  change comparison.interval.lower ≤ time ∧ time ≤ comparison.interval.upper
  rewrite [comparison.start_eq, comparison.stop_eq]
  exact inside

/-- The actual open path raw index retains its two original positive-cut endpoint phases and signed geometric lift. -/
theorem raw_eq {edge : PolynomialEdge} (comparison : Comparison edge parameter) :
    edge.doubledWinding = quarterPhase edge edge.stop - quarterPhase edge edge.start +
      4 * comparison.traversal.crossings := by
  have identity := comparison.resolution.raw_eq
  have crossings := comparison.traversal.crossings_eq
  rewrite [comparison.cover_eq] at crossings
  rewrite [comparison.start_eq, comparison.stop_eq, ← crossings] at identity
  exact identity

/-- An original geometric cover reads the independently computed raw index under a genuine clearance.

The comparison uses the same polynomial edge and interval. Its geometric
crossings are compared with the clearance-backed signed-chain resolution;
the latter is used only to prove the original raw-index identity.
-/
theorem cover_raw_eq {edge : PolynomialEdge} {interval : Interval.Bounds}
    (cover : Cover edge interval)
    (clearance : Clearance.Pair.Basic.Certificate edge.realPart edge.imagPart interval)
    (proper : interval.lower < interval.upper) :
    Basic.Sturm.cauchyIndex2 edge.realPart edge.imagPart interval.lower interval.upper =
      quarterPhase edge interval.upper - quarterPhase edge interval.lower + 4 * cover.crossings := by
  let reference := Resolution.ofClearance clearance proper
  have same := cover.crossings_eq_of_signs reference.cover rfl (fun _ _ => ⟨rfl, rfl⟩)
  rewrite [same]
  exact reference.raw_eq

/-- The open path raw index agrees with the actual final absolute lifted endpoint, including the cut correction. -/
theorem raw_eq_final_winding {edge : PolynomialEdge} (comparison : Comparison edge parameter) :
    edge.doubledWinding = quarterPhase edge edge.stop - quarterPhase edge edge.start +
      4 * (Lifted.compose
        (Lifted.positiveTurn comparison.traversal.positive comparison.traversal.initial.direction)
        comparison.traversal.turn).winding := by
  rewrite [comparison.traversal.final_winding]
  exact comparison.raw_eq

/-- Reversing the original polynomial edge reverses its raw index, signed path crossings and endpoint convention. -/
theorem reverse_raw_eq {edge : PolynomialEdge} (comparison : Comparison edge parameter) :
    edge.reverse.doubledWinding = quarterPhase edge edge.start - quarterPhase edge edge.stop +
      4 * (-comparison.traversal.crossings) := by
  have original := comparison.raw_eq
  have reversed := edge.doubledWinding_reverse
  omega0

/-- Equal actual original endpoint values make the independent lifted traversal an integer number of full turns. -/
theorem turn_of_closed {edge : PolynomialEdge} (comparison : Comparison edge parameter)
    (closed : value edge parameter edge.stop = value edge parameter edge.start) :
    comparison.traversal.turn = Lifted.integerTurns comparison.traversal.positive comparison.traversal.crossings := by
  apply comparison.traversal.turn_of_closed_values
  rewrite [comparison.start_eq, comparison.stop_eq]
  exact closed

/-- A closed original nonvanishing path has raw index four times its actual retained signed lifted winding.

Both quarter phases cancel because the actual polynomial endpoint values
agree. The whole-path cut crossing sum remains, so coincident endpoint rays
alone never erase one or several complete turns.
-/
theorem closed_raw_eq_four_mul {edge : PolynomialEdge} (comparison : Comparison edge parameter)
    (closed : value edge parameter edge.stop = value edge parameter edge.start) :
    edge.doubledWinding = 4 * comparison.traversal.turn.winding := by
  have real := congrArg Pair.re closed
  have imaginary := congrArg Pair.im closed
  change edge.realPart.eval edge.stop = edge.realPart.eval edge.start at real
  change edge.imagPart.eval edge.stop = edge.imagPart.eval edge.start at imaginary
  have phases : quarterPhase edge edge.stop = quarterPhase edge edge.start := by
    unfold quarterPhase
    rewrite [real, imaginary]
    rfl
  have raw := comparison.raw_eq
  rewrite [phases] at raw
  rewrite [comparison.turn_of_closed closed]
  change edge.doubledWinding = 4 * comparison.traversal.crossings
  omega0

/-- Any two valid original-path resolutions compute the same signed geometric cut crossings. -/
theorem crossings_eq {edge : PolynomialEdge}
    (first : Comparison edge firstParameter) (second : Comparison edge secondParameter) :
    first.traversal.crossings = second.traversal.crossings := by
  have firstRaw := first.raw_eq
  have secondRaw := second.raw_eq
  omega0

/-- Two independently retained comparisons of the same original path read the same endpoint rays.

Both original samples retain their own normalization caches. Their actual
source and target parameters identify the original polynomial values;
neither sample nor independent scanner is reconstructed.
-/
theorem directions_eq {edge : PolynomialEdge} (first second : Comparison edge parameter) :
    first.traversal.initial.direction = second.traversal.initial.direction ∧
      first.traversal.terminal.direction = second.traversal.terminal.direction :=
  ⟨Sample.direction_eq_of_value_eq first.traversal.initial second.traversal.initial
      (congrArg (value edge parameter) (first.start_eq.trans second.start_eq.symm)),
    Sample.direction_eq_of_value_eq first.traversal.terminal second.traversal.terminal
      (congrArg (value edge parameter) (first.stop_eq.trans second.stop_eq.symm))⟩

/-- Independent retained scans of the same original path have the same complete lifted displacement.

Actual endpoint-sample agreement and the original raw-normalized crossing
law identify the whole turn, including every circuit. No endpoint-only
winding inference or desired turn equality is supplied.
-/
theorem turn_eq {edge : PolynomialEdge} (first second : Comparison edge parameter) :
    first.traversal.turn = second.traversal.turn := by
  have endpoints := first.directions_eq second
  dsimp only [Traversal.turn]
  rewrite [endpoints.1, endpoints.2, first.crossings_eq second]
  rfl

/-- Consecutive retained restrictions derive the whole original scan's actual signed crossing sum.

All three independent comparisons keep their covers and normalization
caches. The original additive raw index and its endpoint phases derive
the crossing equality, including a split on an axis or the included cut.
No scanner, midpoint normalization or candidate count is constructed.
-/
theorem crossings_restrict_add {edge : PolynomialEdge} (whole : Comparison edge parameter)
    (cut : Rational) (left : Comparison (edge.restrict edge.start cut) parameter)
    (right : Comparison (edge.restrict cut edge.stop) parameter) :
    left.traversal.crossings + right.traversal.crossings = whole.traversal.crossings := by
  have additive := edge.doubledWinding_restrict_add edge.start cut edge.stop
  have original : edge.restrict edge.start edge.stop = edge := by cases edge; rfl
  rewrite [original] at additive
  have wholeRaw := whole.raw_eq
  have leftRaw := left.raw_eq
  have rightRaw := right.raw_eq
  change (edge.restrict edge.start cut).doubledWinding =
    quarterPhase edge cut - quarterPhase edge edge.start + 4 * left.traversal.crossings at leftRaw
  change (edge.restrict cut edge.stop).doubledWinding =
    quarterPhase edge edge.stop - quarterPhase edge cut + 4 * right.traversal.crossings at rightRaw
  omega0

/-- The same whole original path is the composition of its two independently scanned retained restrictions.

Actual source, cut and target parameters identify the three retained
endpoint-sample pairs. The derived crossing sum telescopes their full
signed lifted displacements, so complete winding is preserved rather
than inferred from endpoint directions alone.
-/
theorem turn_restrict_add {edge : PolynomialEdge} (whole : Comparison edge parameter)
    (cut : Rational) (left : Comparison (edge.restrict edge.start cut) parameter)
    (right : Comparison (edge.restrict cut edge.stop) parameter) :
    Lifted.compose left.traversal.turn right.traversal.turn = whole.traversal.turn := by
  have initial := Sample.direction_eq_of_source_eq left.traversal.initial whole.traversal.initial
    (show value (edge.restrict edge.start cut) parameter left.interval.lower =
      value edge parameter whole.interval.lower from
        congrArg (value edge parameter) (left.start_eq.trans whole.start_eq.symm))
  have middle := Sample.direction_eq_of_source_eq left.traversal.terminal right.traversal.initial
    (show value (edge.restrict edge.start cut) parameter left.interval.upper =
      value (edge.restrict cut edge.stop) parameter right.interval.lower from
        congrArg (value edge parameter) (left.stop_eq.trans right.start_eq.symm))
  have terminal := Sample.direction_eq_of_source_eq right.traversal.terminal whole.traversal.terminal
    (show value (edge.restrict cut edge.stop) parameter right.interval.upper =
      value edge parameter whole.interval.upper from
        congrArg (value edge parameter) (right.stop_eq.trans whole.stop_eq.symm))
  dsimp only [Traversal.turn]
  rewrite [initial, middle, terminal, Lifted.compose_interchange, Lifted.displacement_compose,
    Lifted.integerTurns_compose, crossings_restrict_add whole cut left right]
  rfl

set_option genInjectivity false in
/-- A requested subdivision retains the original whole comparison and its two actual restricted edge/scan caches.

The nominal structure identifies its same supplied whole record, both
original polynomial restrictions and their independently resolved scans.
It adds neither a winding field nor a proposed composition equality.
-/
structure Split {edge : PolynomialEdge} {parameter : Rational}
    (whole : Comparison edge parameter) (cut : Rational) where
  /-- The retained original whole comparison. -/
  retained : Comparison edge parameter
  /-- The left restricted polynomial edge. -/
  left : PolynomialEdge
  /-- The right restricted polynomial edge. -/
  right : PolynomialEdge
  /-- The independently resolved comparison on the left restriction. -/
  leftComparison : Comparison left parameter
  /-- The independently resolved comparison on the right restriction. -/
  rightComparison : Comparison right parameter
  /-- The retained comparison equals the original whole comparison. -/
  retained_eq : retained = whole
  /-- The left edge equals the original edge restricted to start..cut. -/
  left_eq : left = edge.restrict edge.start cut
  /-- The right edge equals the original edge restricted to cut..stop. -/
  right_eq : right = edge.restrict cut edge.stop

/-- Build a requested original-path split from genuine uniform clearance, adopting the SAME whole endpoint samples.

The two new original edge restrictions and resolutions are constructed
once. One new cut sample is shared by both children. The old whole
comparison and both old endpoint normalization caches are adopted through
erased time/edge transports; the original whole scanner is never rerun.
-/
def splitOfClearance {edge : PolynomialEdge} (whole : Comparison edge parameter)
    (cut : Rational) (afterStart : edge.start < cut) (beforeStop : cut < edge.stop)
    (clearance : Clearance.Pair.Basic.Certificate
      edge.realPart edge.imagPart whole.interval) : Split whole cut :=
  let left := edge.restrict edge.start cut
  let right := edge.restrict cut edge.stop
  have leftRefines : (⟨left.start, left.stop, afterStart.le⟩ : Interval.Bounds).Refines whole.interval := by
    constructor
    · exact whole.start_eq.le
    · exact beforeStop.le.trans_eq whole.stop_eq.symm
  have rightRefines : (⟨right.start, right.stop, beforeStop.le⟩ : Interval.Bounds).Refines whole.interval := by
    constructor
    · exact whole.start_eq.le.trans afterStart.le
    · exact whole.stop_eq.symm.le
  have cutInside : whole.interval.Contains cut :=
    ⟨whole.start_eq.le.trans afterStart.le, beforeStop.le.trans_eq whole.stop_eq.symm⟩
  let middle := Sample.ofCover whole.traversal.cover parameter cut cutInside
  let initial : Sample left parameter left.start := Eq.ndrec
    (motive := fun time => Sample left parameter time)
    (whole.traversal.initial.withEndpoints edge.start cut) whole.start_eq
  let terminal : Sample right parameter right.stop := Eq.ndrec
    (motive := fun time => Sample right parameter time)
    (whole.traversal.terminal.withEndpoints cut edge.stop) whole.stop_eq
  let leftResolution : Resolution left ⟨left.start, left.stop, afterStart.le⟩ :=
    Resolution.ofClearance (clearance.restrict leftRefines) afterStart
  let rightResolution : Resolution right ⟨right.start, right.stop, beforeStop.le⟩ :=
    Resolution.ofClearance (clearance.restrict rightRefines) beforeStop
  let leftComparison := ofResolutionAndSamples whole.traversal.positive rfl rfl leftResolution initial
    (middle.withEndpoints edge.start cut)
  let rightComparison := ofResolutionAndSamples whole.traversal.positive rfl rfl rightResolution
    (middle.withEndpoints cut edge.stop) terminal
  ⟨whole, left, right, leftComparison, rightComparison, rfl, rfl, rfl⟩

/-- A genuine retained subdivision derives full signed composition from its three original scan owners. -/
theorem split_turn {edge : PolynomialEdge} (whole : Comparison edge parameter) (cut : Rational)
    (retained : Split whole cut) :
    Lifted.compose retained.leftComparison.traversal.turn retained.rightComparison.traversal.turn =
      whole.traversal.turn := by
  have actual := whole.turn_restrict_add cut
    (retained.leftComparison.cast retained.left_eq)
    (retained.rightComparison.cast retained.right_eq)
  rewrite [cast_turn, cast_turn] at actual
  exact actual

/-- A heterogeneous original comparison bank retains its endpoint inventories and complete signed crossing fold.

Every supplied comparison keeps its own polynomial path, interval,
normalization samples, cover and independent scanner count. The same
ordered word is folded throughout; no geometric closure or winding
conclusion is supplied.
-/
theorem sum_turns {Item : Type _} {edges : Item → PolynomialEdge}
    (comparisons : ∀ item, Comparison (edges item) parameter) (positive : 0 < parameter) (items : List Item) :
    Lifted.sum positive (fun item => (comparisons item).traversal.turn) items =
      Lifted.compose
        (Lifted.compose
          (Lifted.sum positive
            (fun item => Lifted.positiveTurn positive (comparisons item).traversal.initial.direction) items).inverse
          (Lifted.sum positive
            (fun item => Lifted.positiveTurn positive (comparisons item).traversal.terminal.direction) items))
        (Lifted.integerTurns positive
          ((items.map (fun item => (comparisons item).traversal.crossings)).foldl Int.add 0)) := by
  let initial := fun item => Lifted.positiveTurn positive (comparisons item).traversal.initial.direction
  let terminal := fun item => Lifted.positiveTurn positive (comparisons item).traversal.terminal.direction
  let phase := fun item => Lifted.compose (initial item).inverse (terminal item)
  let count := fun item => Lifted.integerTurns positive (comparisons item).traversal.crossings
  have each (item : Item) (_member : item ∈ items) :
      (comparisons item).traversal.turn = Lifted.compose (phase item) (count item) := rfl
  have phases : Lifted.sum positive phase items =
      Lifted.compose (Lifted.sum positive initial items).inverse (Lifted.sum positive terminal items) :=
    (Lifted.sum_compose positive (fun item => (initial item).inverse) terminal items).trans
      (congrArg (fun actual => Lifted.compose actual (Lifted.sum positive terminal items))
        (Lifted.inverse_sum positive initial items).symm)
  exact (Lifted.sum_congr positive items (fun item => (comparisons item).traversal.turn)
    (fun item => Lifted.compose (phase item) (count item)) each).trans
      ((Lifted.sum_compose positive phase count items).trans
        (congrArg₂ Lifted.compose phases
          (Lifted.sum_integerTurns positive (fun item => (comparisons item).traversal.crossings) items)))

/-- True endpoint-direction incidence leaves exactly the same retained bank's full signed crossing turns.

The actual initial and terminal sample inventories are related by the
supplied finite occurrence permutation. Only those endpoint lifts cancel;
all original independent crossing counts and their complete signed word
remain in the resulting integer lift.
-/
theorem sum_turns_of_endpoints {Item : Type _} {edges : Item → PolynomialEdge}
    (comparisons : ∀ item, Comparison (edges item) parameter) (positive : 0 < parameter) (items : List Item)
    (ordering : List.Perm
      (items.map (fun item => (comparisons item).traversal.initial.direction))
      (items.map (fun item => (comparisons item).traversal.terminal.direction))) :
    Lifted.sum positive (fun item => (comparisons item).traversal.turn) items =
      Lifted.integerTurns positive
        ((items.map (fun item => (comparisons item).traversal.crossings)).foldl Int.add 0) := by
  have endpoints :
      Lifted.sum positive (fun item => Lifted.positiveTurn positive (comparisons item).traversal.initial.direction)
          items =
        Lifted.sum positive
          (fun item => Lifted.positiveTurn positive (comparisons item).traversal.terminal.direction) items :=
    (Lifted.sum_map positive (Lifted.positiveTurn positive)
      (fun item => (comparisons item).traversal.initial.direction) items).symm.trans
      ((Lifted.sum_permutation positive (Lifted.positiveTurn positive) ordering).trans
        (Lifted.sum_map positive (Lifted.positiveTurn positive)
          (fun item => (comparisons item).traversal.terminal.direction) items))
  have actual := sum_turns comparisons positive items
  rewrite [endpoints, Lifted.inverse_compose, Lifted.zero_compose] at actual
  exact actual

/-- Compose the retained turns along their exact path from the supplied entry laws.

The endpoint maps, turns and signed crossings are read from the same ordered
word. Each occurrence transfers its own lifted turn to its terminal lift and
its integer crossing turn.
-/
private theorem sum_initial_compose_entries {Item : Type} {parameter : Rational} (positive : 0 < parameter)
    (initial terminal : Item → Direction parameter) (turn : Item → Lifted parameter) (crossings : Item → Int)
    (entry : ∀ item, Lifted.compose (Lifted.positiveTurn positive (initial item)) (turn item) =
      Lifted.compose (Lifted.positiveTurn positive (terminal item)) (Lifted.integerTurns positive (crossings item)))
    {items : List Item} {first last : Direction parameter}
    (path : Purelib.Topology.Chain.PathBoundary.PathEndpoints initial terminal items first last) :
    Lifted.compose (Lifted.positiveTurn positive first) (Lifted.sum positive turn items) =
      Lifted.compose (Lifted.positiveTurn positive last)
        (Lifted.sum positive (fun item => Lifted.integerTurns positive (crossings item)) items) := by
  induction path with
  | nil vertex => rfl
  | @cons item remaining finish tail retained =>
    change Lifted.compose (Lifted.positiveTurn positive (initial item))
      (Lifted.compose (turn item) (Lifted.sum positive turn remaining)) = _
    rewrite [← Lifted.compose_assoc, entry item, Lifted.compose_assoc,
      Lifted.compose_comm (Lifted.integerTurns positive (crossings item)),
      ← Lifted.compose_assoc, retained, Lifted.compose_assoc,
      Lifted.compose_comm _ (Lifted.integerTurns positive (crossings item))]
    rfl

/-- Actual ordered endpoint incidence telescopes the complete original turns and their signed crossing fold.

Each occurrence retains its independent polynomial edge, traversal and
both normalization samples. The empty word retains its identical endpoint;
nonempty words use their genuine sample-direction meetings. No path scan,
normalization or proposed total turn or crossing count is constructed.
-/
theorem sum_initial_compose_turn {Item : Type} {edges : Item → PolynomialEdge}
    (comparisons : ∀ item, Comparison (edges item) parameter) (positive : 0 < parameter)
    (items : List Item) {first last : Direction parameter}
    (path : Purelib.Topology.Chain.PathBoundary.PathEndpoints
      (fun item => (comparisons item).traversal.initial.direction)
      (fun item => (comparisons item).traversal.terminal.direction) items first last) :
    Lifted.compose (Lifted.positiveTurn positive first)
      (Lifted.sum positive (fun item => (comparisons item).traversal.turn) items) =
    Lifted.compose (Lifted.positiveTurn positive last)
      (Lifted.integerTurns positive
        ((items.map (fun item => (comparisons item).traversal.crossings)).foldl Int.add 0)) := by
  let initial (item : Item) : Direction parameter := (comparisons item).traversal.initial.direction
  let terminal (item : Item) : Direction parameter := (comparisons item).traversal.terminal.direction
  let turn (item : Item) : Lifted parameter := (comparisons item).traversal.turn
  let crossings (item : Item) : Int := (comparisons item).traversal.crossings
  have entry (item : Item) : Lifted.compose (Lifted.positiveTurn positive (initial item)) (turn item) =
      Lifted.compose (Lifted.positiveTurn positive (terminal item)) (Lifted.integerTurns positive (crossings item)) :=
    (comparisons item).traversal.initial_compose_turn
  have incidence := sum_initial_compose_entries positive initial terminal turn crossings entry path
  exact incidence.trans (congrArg (Lifted.compose (Lifted.positiveTurn positive last))
    (Lifted.sum_integerTurns positive crossings items))

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Rational.CauchyIndex
open Purelib.Polynomial.Dense.Rational.Pair
open Purelib.Data.Rat.List

/-- The original finite cover supplies a positive clearance for its same coordinate pair. -/
def retained_clearance {edge : PolynomialEdge} (original : Comparison edge parameter) :
    Clearance.Pair.Basic.Certificate edge.realPart edge.imagPart original.interval :=
  let cover := original.traversal.cover
  let floors := cover.leaves.map (fun leaf => leaf.2.pivotCertificate.squaredFloor)
  ⟨Minimum.positiveMinimum floors, cover.leaves_floor_positive floors rfl, by
    intro time inside
    have lower := cover.norm_one_lower floors rfl inside
    exact lower.trans_eq (by dsimp only [value, Pair.norm]; ring1)⟩

/-- Positive ray geometry transfers the original raw index without constructing another scanner. -/
theorem raw_positive_scale
    {A B U V : Dense.Rational.Basic.CoordinatePolynomial} {root : Interval.Bounds}
    (source : Clearance.Pair.Basic.Certificate A B root)
    (target : Clearance.Pair.Basic.Certificate U V root)
    (proper : root.lower < root.upper) (factor : Rational → Rational)
    (positive : ∀ time, root.Contains time → 0 < factor time)
    (real : ∀ time, root.Contains time → U.eval time = factor time * A.eval time)
    (imaginary : ∀ time, root.Contains time → V.eval time = factor time * B.eval time) :
    Basic.Sturm.cauchyIndex2 U V root.lower root.upper =
      Basic.Sturm.cauchyIndex2 A B root.lower root.upper := by
  have crossZero (time : Rational) (inside : root.Contains time) :
      A.eval time * V.eval time - B.eval time * U.eval time = 0 := by
    rewrite [real time inside, imaginary time inside]
    ring1
  have comparison := Comparison.Basic.LineData.of_positiveDot source target proper (by
    intro time inside
    have normPositive := source.positive.trans_le (source.lower time inside)
    exact (Arithmetic.mul_pos_direct (positive time inside) normPositive).trans_eq (by
      rewrite [real time inside, imaginary time inside]
      ring1))
  have correction (time : Rational) (inside : root.Contains time) :
      Purelib.Data.Gaussian.Sign.CauchyComparison.vertexHomotopyCorrection2
        ⟨A.eval time, B.eval time⟩ ⟨U.eval time, V.eval time⟩ = 2 := by
    dsimp only [Purelib.Data.Gaussian.Sign.CauchyComparison.vertexHomotopyCorrection2]
    rewrite [crossZero time inside]
    rewrite [Fraction.Field.mul_zero_direct, Fraction.Field.zero_mul_direct]
    decide
  have actual := comparison.index_eq
    (source.eval_ne_zero ⟨Basic.le_refl _, root.valid⟩)
    (source.eval_ne_zero ⟨root.valid, Basic.le_refl _⟩)
  rewrite [correction _ ⟨Basic.le_refl _, root.valid⟩,
    correction _ ⟨root.valid, Basic.le_refl _⟩] at actual
  omega0

/-- The actual positive product relation identifies the three retained endpoint directions and cut phases. -/
private theorem product_endpoint
    {leftEdge rightEdge imageEdge : PolynomialEdge} {leftTime rightTime imageTime : Rational}
    (left : Sample leftEdge 1 leftTime) (right : Sample rightEdge 1 rightTime)
    (image : Sample imageEdge 1 imageTime) (factor : Rational) (positive : 0 < factor)
    (actual : value imageEdge 1 imageTime =
      Pair.scale factor (value leftEdge 1 leftTime * value rightEdge 1 rightTime)) :
    image.direction = Direction.multiply (by decide) left.direction right.direction ∧
    quarterPhase leftEdge leftTime + quarterPhase rightEdge rightTime - quarterPhase imageEdge imageTime +
      (Sign.Jump.signJump 1 ((value leftEdge 1 leftTime * value rightEdge 1 rightTime).im *
        ((value leftEdge 1 leftTime).im * (value rightEdge 1 rightTime).im)) : Int) =
      1 + 4 * Direction.carry (by decide) left.direction right.direction := by
  have nonzero := Pair.mul_ne_zero_of_pos_parameter (show (0 : Rational) < 1 by decide)
    (value leftEdge 1 leftTime) (value rightEdge 1 rightTime) left.nonzero right.nonzero
  have directions : image.direction = Direction.multiply (by decide) left.direction right.direction :=
    image.direction_eq.symm.trans ((Direction.ext (congrArg Direction.normalizedPair actual)).trans
      ((Direction.ofPair_scale factor positive _ nonzero).trans
        ((Direction.ofPair_mul (by decide) _ _ left.nonzero right.nonzero).symm.trans
          (congrArg₂ (Direction.multiply (by decide)) left.direction_eq right.direction_eq))))
  refine ⟨directions, ?_⟩
  have correction := Direction.carry_phase_correction left.direction right.direction image.direction directions
  have imagActual := congrArg Pair.im actual
  change (value imageEdge 1 imageTime).im = factor *
    (value leftEdge 1 leftTime * value rightEdge 1 rightTime).im at imagActual
  have imageSign : Sign.ofCoordinate (value leftEdge 1 leftTime * value rightEdge 1 rightTime).im =
      Sign.ofCoordinate image.direction.value.im :=
    ((congrArg Sign.ofCoordinate imagActual).trans
      (Purelib.Data.Rat.Sign.Typed.Compatibility.ofCoordinate_mul_pos_left _ _ positive)).symm.trans
        image.imaginary_sign
  rewrite [left.quarterPhase_readback, right.quarterPhase_readback, image.quarterPhase_readback]
  have jump := Purelib.Data.Rat.Sign.CauchyIndex.Endpoint.sign_productCorrection2_ofCoordinate
    (value leftEdge 1 leftTime * value rightEdge 1 rightTime).im
    (value leftEdge 1 leftTime).im (value rightEdge 1 rightTime).im
  rewrite [← jump, imageSign]
  change _ + (Sign.productCorrection2 _ (Sign.ofCoordinate (leftEdge.imagPart.eval leftTime))
    (Sign.ofCoordinate (rightEdge.imagPart.eval rightTime)) : Int) = _
  rewrite [left.imaginary_sign, right.imaginary_sign]
  exact correction

/-- Three independent original scans of a positive-scaled product derive their signed crossing and endpoint carries.

The same actual interval and whole-time product geometry retain all three
coordinate pairs, covers and normalization caches. The original raw product
formula and positive-ray comparison derive the integer relation, including
stationary factors, axes and the included positive-real cut.
-/
theorem complex_product_crossings
    {leftEdge rightEdge imageEdge : PolynomialEdge}
    (left : Comparison leftEdge 1) (right : Comparison rightEdge 1) (image : Comparison imageEdge 1)
    (rightInterval : right.interval = left.interval) (imageInterval : image.interval = left.interval)
    (proper : left.interval.lower < left.interval.upper) (factor : Rational → Rational)
    (positive : ∀ time, left.interval.Contains time → 0 < factor time)
    (actual : ∀ time, left.interval.Contains time → value imageEdge 1 time =
      Pair.scale (factor time) (value leftEdge 1 time * value rightEdge 1 time)) :
    image.traversal.crossings = left.traversal.crossings + right.traversal.crossings +
      Direction.carry (by decide) left.traversal.terminal.direction right.traversal.terminal.direction -
      Direction.carry (by decide) left.traversal.initial.direction right.traversal.initial.direction := by
  let A := leftEdge.realPart
  let B := leftEdge.imagPart
  let C := rightEdge.realPart
  let D := rightEdge.imagPart
  let E := Product.productReal A B C D
  let H := Product.productImag A B C D
  let leftClearance := left.retained_clearance
  let rightClearance : Clearance.Pair.Basic.Certificate C D left.interval :=
    rightInterval ▸ right.retained_clearance
  let imageClearance : Clearance.Pair.Basic.Certificate imageEdge.realPart imageEdge.imagPart left.interval :=
    imageInterval ▸ image.retained_clearance
  have rightLower := congrArg Interval.Bounds.lower rightInterval
  have rightUpper := congrArg Interval.Bounds.upper rightInterval
  have imageLower := congrArg Interval.Bounds.lower imageInterval
  have imageUpper := congrArg Interval.Bounds.upper imageInterval
  have re (time : Rational) := Product.eval_productReal A B C D time
  have im (time : Rational) := Product.eval_productImag A B C D time
  let productClearance : Clearance.Pair.Basic.Certificate E H left.interval :=
    leftClearance.complexProduct rightClearance re im
  have real (time : Rational) (inside : left.interval.Contains time) :
      imageEdge.realPart.eval time = factor time * E.eval time := by
    have component := congrArg Pair.re (actual time inside)
    change _ = factor time * (A.eval time * C.eval time - 1 * B.eval time * D.eval time) at component
    exact component.trans (by rewrite [re time]; ring1)
  have imaginary (time : Rational) (inside : left.interval.Contains time) :
      imageEdge.imagPart.eval time = factor time * H.eval time := by
    exact (congrArg Pair.im (actual time inside)).trans (congrArg (fun x => factor time * x) (im time).symm)
  have transported := raw_positive_scale productClearance imageClearance proper factor positive real imaginary
  have product := Product.Assembly.auxiliaryProductFormula_of_clearances proper leftClearance rightClearance re im
  have initialActual := actual left.interval.lower ⟨Basic.le_refl _, left.interval.valid⟩
  have terminalActual := actual left.interval.upper ⟨left.interval.valid, Basic.le_refl _⟩
  have initial := product_endpoint left.traversal.initial right.traversal.initial image.traversal.initial
    (factor left.interval.lower) (positive _ ⟨Basic.le_refl _, left.interval.valid⟩) (by
      rewrite [rightLower, imageLower]
      exact initialActual)
  have terminal := product_endpoint left.traversal.terminal right.traversal.terminal image.traversal.terminal
    (factor left.interval.upper) (positive _ ⟨left.interval.valid, Basic.le_refl _⟩) (by
      rewrite [rightUpper, imageUpper]
      exact terminalActual)
  have leftRaw := left.raw_eq
  have rightRaw := right.raw_eq
  have imageRaw := image.raw_eq
  dsimp only [PolynomialEdge.doubledWinding] at leftRaw rightRaw imageRaw
  dsimp only [Product.Basic.AuxiliaryProductFormula, Product.Basic.auxiliaryEndpointCorrection2] at product
  rewrite [← transported] at product
  change Basic.Sturm.cauchyIndex2 _ _ left.interval.lower left.interval.upper = _ at product
  rewrite [← left.start_eq, ← left.stop_eq] at leftRaw
  rewrite [← right.start_eq, ← right.stop_eq, rightLower, rightUpper] at rightRaw
  rewrite [← image.start_eq, ← image.stop_eq, imageLower, imageUpper] at imageRaw
  change Basic.Sturm.cauchyIndex2 A B left.interval.lower left.interval.upper = _ at leftRaw
  change Basic.Sturm.cauchyIndex2 C D left.interval.lower left.interval.upper = _ at rightRaw
  change Basic.Sturm.cauchyIndex2 imageEdge.realPart imageEdge.imagPart
    left.interval.lower left.interval.upper = _ at imageRaw
  have initialPhase := initial.2
  have terminalPhase := terminal.2
  conv_lhs at initialPhase => rewrite [rightLower, imageLower]
  conv_lhs at terminalPhase => rewrite [rightUpper, imageUpper]
  have initialImag : (value leftEdge 1 left.interval.lower * value rightEdge 1 left.interval.lower).im =
      H.eval left.interval.lower :=
    (im _).symm
  have terminalImag : (value leftEdge 1 left.interval.upper * value rightEdge 1 left.interval.upper).im =
      H.eval left.interval.upper :=
    (im _).symm
  rewrite [initialImag] at initialPhase
  rewrite [terminalImag] at terminalPhase
  change quarterPhase leftEdge left.interval.lower + quarterPhase rightEdge left.interval.lower -
    quarterPhase imageEdge left.interval.lower +
      (Sign.Jump.signJump 1 (H.eval left.interval.lower *
        (B.eval left.interval.lower * D.eval left.interval.lower)) : Int) = _ at initialPhase
  change quarterPhase leftEdge left.interval.upper + quarterPhase rightEdge left.interval.upper -
    quarterPhase imageEdge left.interval.upper +
      (Sign.Jump.signJump 1 (H.eval left.interval.upper *
        (B.eval left.interval.upper * D.eval left.interval.upper)) : Int) = _ at terminalPhase
  clear initial terminal initialActual terminalActual
  dsimp only [A, B, C, D, E, H] at product initialPhase terminalPhase leftRaw rightRaw
  omega0

/-- Actual endpoint product rays retain the normalized lifted branches and their original cut carry. -/
private theorem product_branches {parameter : Rational} (positive : 0 < parameter)
    (first last result : Direction parameter)
      (product : result = Direction.multiply positive first last) :
      Lifted.compose (Lifted.positiveTurn positive first) (Lifted.positiveTurn
        positive last) =
        Lifted.compose (Lifted.positiveTurn positive result)
          (Lifted.integerTurns positive (Direction.carry positive first last)) := by
    rewrite [Lifted.compose_integerTurns]
    apply Lifted.ext
    · exact product.symm
    · change 0 + 0 + Direction.carry positive first last =
        0 + Direction.carry positive first last
      omega0

/-- Positive-scaled whole-time product geometry identifies the complete turns of three original complex scans.

Both endpoint product rays and their included-cut carries are derived from
the original samples. The raw-normalized crossing relation preserves every
complete circuit before the retained lifted group laws compose the turns.
-/
theorem complex_product_turn
    {leftEdge rightEdge imageEdge : PolynomialEdge}
    (left : Comparison leftEdge 1) (right : Comparison rightEdge 1) (image : Comparison imageEdge 1)
    (rightInterval : right.interval = left.interval) (imageInterval : image.interval = left.interval)
    (proper : left.interval.lower < left.interval.upper) (factor : Rational → Rational)
    (positive : ∀ time, left.interval.Contains time → 0 < factor time)
    (actual : ∀ time, left.interval.Contains time → value imageEdge 1 time =
      Pair.scale (factor time) (value leftEdge 1 time * value rightEdge 1 time)) :
    Lifted.compose left.traversal.turn right.traversal.turn = image.traversal.turn := by
  have counts := left.complex_product_crossings right image rightInterval imageInterval proper factor positive actual
  have rightLower := congrArg Interval.Bounds.lower rightInterval
  have rightUpper := congrArg Interval.Bounds.upper rightInterval
  have imageLower := congrArg Interval.Bounds.lower imageInterval
  have imageUpper := congrArg Interval.Bounds.upper imageInterval
  have initial := (product_endpoint left.traversal.initial right.traversal.initial image.traversal.initial
    (factor left.interval.lower) (positive _ ⟨Basic.le_refl _, left.interval.valid⟩) (by
      rewrite [rightLower, imageLower]
      exact actual _ ⟨Basic.le_refl _, left.interval.valid⟩)).1
  have terminal := (product_endpoint left.traversal.terminal right.traversal.terminal image.traversal.terminal
    (factor left.interval.upper) (positive _ ⟨left.interval.valid, Basic.le_refl _⟩) (by
      rewrite [rightUpper, imageUpper]
      exact actual _ ⟨left.interval.valid, Basic.le_refl _⟩)).1
  have canonical (first last result : Direction 1)
      (product : result = Direction.multiply (by decide) first last) :
      Lifted.compose (Lifted.positiveTurn (by decide) first) (Lifted.positiveTurn (by decide) last) =
        Lifted.compose (Lifted.positiveTurn (by decide) result)
          (Lifted.integerTurns (by decide) (Direction.carry (by decide) first last)) := by
    rewrite [Lifted.compose_integerTurns]
    apply Lifted.ext
    · exact product.symm
    · change 0 + 0 + Direction.carry (by decide) first last = 0 + Direction.carry (by decide) first last
      omega0
  have initialLifts := canonical _ _ _ initial
  have terminalLifts := canonical _ _ _ terminal
  let initialCarry := Direction.carry (by decide) left.traversal.initial.direction right.traversal.initial.direction
  let finalCarry := Direction.carry (by decide) left.traversal.terminal.direction right.traversal.terminal.direction
  have total : finalCarry + (left.traversal.crossings + right.traversal.crossings) =
      image.traversal.crossings + initialCarry := by
    dsimp only [initialCarry, finalCarry]
    omega0
  apply Lifted.compose_left_cancel
    (Lifted.compose (Lifted.positiveTurn (by decide) left.traversal.initial.direction)
      (Lifted.positiveTurn (by decide) right.traversal.initial.direction))
  calc
    _ = Lifted.compose
        (Lifted.compose (Lifted.positiveTurn (by decide) left.traversal.initial.direction) left.traversal.turn)
        (Lifted.compose (Lifted.positiveTurn (by decide) right.traversal.initial.direction) right.traversal.turn) :=
      Lifted.compose_interchange _ _ _ _
    _ = Lifted.compose
        (Lifted.compose (Lifted.positiveTurn (by decide) left.traversal.terminal.direction)
          (Lifted.integerTurns (by decide) left.traversal.crossings))
        (Lifted.compose (Lifted.positiveTurn (by decide) right.traversal.terminal.direction)
          (Lifted.integerTurns (by decide) right.traversal.crossings)) :=
      congrArg₂ Lifted.compose left.traversal.initial_compose_turn right.traversal.initial_compose_turn
    _ = Lifted.compose
        (Lifted.compose (Lifted.positiveTurn (by decide) left.traversal.terminal.direction)
          (Lifted.positiveTurn (by decide) right.traversal.terminal.direction))
        (Lifted.integerTurns (by decide) (left.traversal.crossings + right.traversal.crossings)) := by
      rewrite [Lifted.compose_interchange, Lifted.integerTurns_compose]
      rfl
    _ = Lifted.compose (Lifted.positiveTurn (by decide) image.traversal.terminal.direction)
        (Lifted.integerTurns (by decide) (image.traversal.crossings + initialCarry)) := by
      rewrite [terminalLifts, Lifted.compose_assoc, Lifted.integerTurns_compose, total]
      rfl
    _ = Lifted.compose
        (Lifted.compose (Lifted.positiveTurn (by decide) image.traversal.initial.direction) image.traversal.turn)
        (Lifted.integerTurns (by decide) initialCarry) := by
      rewrite [image.traversal.initial_compose_turn, Lifted.compose_assoc, Lifted.integerTurns_compose]
      rfl
    _ = _ := by
      rewrite [initialLifts]
      exact (Lifted.compose_assoc _ _ _).trans
        ((congrArg (Lifted.compose (Lifted.positiveTurn (by decide) image.traversal.initial.direction))
          (Lifted.compose_comm image.traversal.turn (Lifted.integerTurns (by decide) initialCarry))).trans
            (Lifted.compose_assoc _ _ _).symm)

/-- Three actual positive-product sample values retain their original directions and weighted endpoint phase. -/
theorem quadratic_product_endpoint {parameter : Rational} (parameterPositive : 0 < parameter)
    {leftEdge rightEdge imageEdge : PolynomialEdge} {leftTime rightTime imageTime : Rational}
    (left : Sample leftEdge parameter leftTime) (right : Sample rightEdge parameter rightTime)
    (image : Sample imageEdge parameter imageTime) (factor : Rational) (positive : 0 < factor)
    (actual : value imageEdge parameter imageTime =
      Pair.scale factor (value leftEdge parameter leftTime * value rightEdge parameter rightTime)) :
    image.direction = Direction.multiply parameterPositive left.direction right.direction ∧
    quarterPhase leftEdge leftTime + quarterPhase rightEdge rightTime - quarterPhase imageEdge imageTime +
      (Sign.Jump.signJump 1 ((value imageEdge parameter imageTime).im *
        ((value leftEdge parameter leftTime).im * (value rightEdge parameter rightTime).im)) : Int) =
      1 + 4 * Direction.carry parameterPositive left.direction right.direction := by
  have nonzero := Pair.mul_ne_zero_of_pos_parameter parameterPositive
    (value leftEdge parameter leftTime) (value rightEdge parameter rightTime) left.nonzero right.nonzero
  have directions : image.direction = Direction.multiply parameterPositive left.direction right.direction :=
    image.direction_eq.symm.trans ((Direction.ext (congrArg Direction.normalizedPair actual)).trans
      ((Direction.ofPair_scale factor positive _ nonzero).trans
        ((Direction.ofPair_mul parameterPositive _ _ left.nonzero right.nonzero).symm.trans
          (congrArg₂ (Direction.multiply parameterPositive) left.direction_eq right.direction_eq))))
  refine ⟨directions, ?_⟩
  have correction := Direction.carry_phase_correction_of_positive_parameter
    parameterPositive left.direction right.direction image.direction directions
  rewrite [left.quarterPhase_readback, right.quarterPhase_readback, image.quarterPhase_readback]
  have jump := Purelib.Data.Rat.Sign.CauchyIndex.Endpoint.sign_productCorrection2_ofCoordinate
    (value imageEdge parameter imageTime).im
    (value leftEdge parameter leftTime).im (value rightEdge parameter rightTime).im
  rewrite [← jump]
  change _ + (Sign.productCorrection2 (Sign.ofCoordinate (imageEdge.imagPart.eval imageTime))
    (Sign.ofCoordinate (leftEdge.imagPart.eval leftTime))
    (Sign.ofCoordinate (rightEdge.imagPart.eval rightTime)) : Int) = _
  rewrite [image.imaginary_sign, left.imaginary_sign, right.imaginary_sign]
  exact correction

/-- Three original positive-parameter scans derive the signed crossing relation of their actual weighted product.

The supplied comparisons keep their common original quadratic parameter,
coordinate polynomials, whole-path zero exclusions and endpoint samples.
The true positive-scaled product throughout their common interval derives
both endpoint carries and all complete turns through the original raw index;
no parameter change, square root or new scanner is used.
-/
theorem quadratic_product_crossings {parameter : Rational}
    {leftEdge rightEdge imageEdge : PolynomialEdge}
    (left : Comparison leftEdge parameter) (right : Comparison rightEdge parameter)
    (image : Comparison imageEdge parameter)
    (rightInterval : right.interval = left.interval) (imageInterval : image.interval = left.interval)
    (proper : left.interval.lower < left.interval.upper) (factor : Rational → Rational)
    (positive : ∀ time, left.interval.Contains time → 0 < factor time)
    (actual : ∀ time, left.interval.Contains time → value imageEdge parameter time =
      Pair.scale (factor time) (value leftEdge parameter time * value rightEdge parameter time)) :
    image.traversal.crossings = left.traversal.crossings + right.traversal.crossings +
      Direction.carry left.traversal.positive left.traversal.terminal.direction right.traversal.terminal.direction -
      Direction.carry left.traversal.positive left.traversal.initial.direction right.traversal.initial.direction := by
  let leftClearance := left.retained_clearance
  let rightClearance : Clearance.Pair.Basic.Certificate rightEdge.realPart rightEdge.imagPart left.interval :=
    rightInterval ▸ right.retained_clearance
  let imageClearance : Clearance.Pair.Basic.Certificate imageEdge.realPart imageEdge.imagPart left.interval :=
    imageInterval ▸ image.retained_clearance
  have rightLower := congrArg Interval.Bounds.lower rightInterval
  have rightUpper := congrArg Interval.Bounds.upper rightInterval
  have imageLower := congrArg Interval.Bounds.lower imageInterval
  have imageUpper := congrArg Interval.Bounds.upper imageInterval
  have real (time : Rational) (inside : left.interval.Contains time) :
      imageEdge.realPart.eval time = factor time *
        (leftEdge.realPart.eval time * rightEdge.realPart.eval time -
          parameter * leftEdge.imagPart.eval time * rightEdge.imagPart.eval time) :=
    congrArg Pair.re (actual time inside)
  have imaginary (time : Rational) (inside : left.interval.Contains time) :
      imageEdge.imagPart.eval time = factor time *
        (leftEdge.realPart.eval time * rightEdge.imagPart.eval time +
          leftEdge.imagPart.eval time * rightEdge.realPart.eval time) :=
    congrArg Pair.im (actual time inside)
  have product := Comparison.Basic.auxiliaryProductFormula_of_positive_parameter parameter left.traversal.positive
    proper leftClearance rightClearance imageClearance factor positive real imaginary
  have initial := (quadratic_product_endpoint left.traversal.positive
    left.traversal.initial right.traversal.initial image.traversal.initial
    (factor left.interval.lower) (positive _ ⟨Basic.le_refl _, left.interval.valid⟩) (by
      rewrite [rightLower, imageLower]
      exact actual _ ⟨Basic.le_refl _, left.interval.valid⟩)).2
  have terminal := (quadratic_product_endpoint left.traversal.positive
    left.traversal.terminal right.traversal.terminal image.traversal.terminal
    (factor left.interval.upper) (positive _ ⟨left.interval.valid, Basic.le_refl _⟩) (by
      rewrite [rightUpper, imageUpper]
      exact actual _ ⟨left.interval.valid, Basic.le_refl _⟩)).2
  have leftRaw := left.raw_eq
  have rightRaw := right.raw_eq
  have imageRaw := image.raw_eq
  dsimp only [PolynomialEdge.doubledWinding] at leftRaw rightRaw imageRaw
  rewrite [← left.start_eq, ← left.stop_eq] at leftRaw
  rewrite [← right.start_eq, ← right.stop_eq, rightLower, rightUpper] at rightRaw
  rewrite [← image.start_eq, ← image.stop_eq, imageLower, imageUpper] at imageRaw
  conv_lhs at initial => rewrite [rightLower, imageLower]
  conv_lhs at terminal => rewrite [rightUpper, imageUpper]
  change quarterPhase leftEdge left.interval.lower + quarterPhase rightEdge left.interval.lower -
    quarterPhase imageEdge left.interval.lower +
      (Sign.Jump.signJump 1 (imageEdge.imagPart.eval left.interval.lower *
        (leftEdge.imagPart.eval left.interval.lower * rightEdge.imagPart.eval left.interval.lower)) : Int) = _
      at initial
  change quarterPhase leftEdge left.interval.upper + quarterPhase rightEdge left.interval.upper -
    quarterPhase imageEdge left.interval.upper +
      (Sign.Jump.signJump 1 (imageEdge.imagPart.eval left.interval.upper *
        (leftEdge.imagPart.eval left.interval.upper * rightEdge.imagPart.eval left.interval.upper)) : Int) = _
      at terminal
  dsimp only [Product.Basic.AuxiliaryProductFormula, Product.Basic.auxiliaryEndpointCorrection2] at product
  omega0

/-- Positive-scaled whole-time product geometry identifies the complete turns of three original complex scans.

Both endpoint product rays and their included-cut carries are derived from
the original samples. The raw-normalized crossing relation preserves every
complete circuit before the retained lifted group laws compose the turns.
-/
theorem quadratic_product_turn {parameter : Rational}
    {leftEdge rightEdge imageEdge : PolynomialEdge}
    (left : Comparison leftEdge parameter) (right : Comparison rightEdge parameter) (image : Comparison
      imageEdge parameter)
    (rightInterval : right.interval = left.interval) (imageInterval : image.interval = left.interval)
    (proper : left.interval.lower < left.interval.upper) (factor : Rational → Rational)
    (positive : ∀ time, left.interval.Contains time → 0 < factor time)
    (actual : ∀ time, left.interval.Contains time → value imageEdge parameter time =
      Pair.scale (factor time) (value leftEdge parameter time * value rightEdge parameter time)) :
    Lifted.compose left.traversal.turn right.traversal.turn = image.traversal.turn := by
  have counts := left.quadratic_product_crossings right image rightInterval imageInterval proper factor positive actual
  have rightLower := congrArg Interval.Bounds.lower rightInterval
  have rightUpper := congrArg Interval.Bounds.upper rightInterval
  have imageLower := congrArg Interval.Bounds.lower imageInterval
  have imageUpper := congrArg Interval.Bounds.upper imageInterval
  have initial := (quadratic_product_endpoint left.traversal.positive left.traversal.initial
    right.traversal.initial image.traversal.initial
    (factor left.interval.lower) (positive _ ⟨Basic.le_refl _, left.interval.valid⟩) (by
      rewrite [rightLower, imageLower]
      exact actual _ ⟨Basic.le_refl _, left.interval.valid⟩)).1
  have terminal := (quadratic_product_endpoint left.traversal.positive left.traversal.terminal
    right.traversal.terminal image.traversal.terminal
    (factor left.interval.upper) (positive _ ⟨left.interval.valid, Basic.le_refl _⟩) (by
      rewrite [rightUpper, imageUpper]
      exact actual _ ⟨left.interval.valid, Basic.le_refl _⟩)).1
  have initialLifts := product_branches left.traversal.positive _ _ _ initial
  have terminalLifts := product_branches left.traversal.positive _ _ _ terminal
  let initialCarry := Direction.carry left.traversal.positive left.traversal.initial.direction
    right.traversal.initial.direction
  let finalCarry := Direction.carry left.traversal.positive left.traversal.terminal.direction
    right.traversal.terminal.direction
  have total : finalCarry + (left.traversal.crossings + right.traversal.crossings) =
      image.traversal.crossings + initialCarry := by
    dsimp only [initialCarry, finalCarry]
    omega0
  apply Lifted.compose_left_cancel
    (Lifted.compose (Lifted.positiveTurn left.traversal.positive left.traversal.initial.direction)
      (Lifted.positiveTurn left.traversal.positive right.traversal.initial.direction))
  calc
    _ = Lifted.compose
        (Lifted.compose (Lifted.positiveTurn left.traversal.positive left.traversal.initial.direction)
          left.traversal.turn)
        (Lifted.compose (Lifted.positiveTurn left.traversal.positive right.traversal.initial.direction)
          right.traversal.turn) :=
      Lifted.compose_interchange _ _ _ _
    _ = Lifted.compose
        (Lifted.compose (Lifted.positiveTurn left.traversal.positive left.traversal.terminal.direction)
          (Lifted.integerTurns left.traversal.positive left.traversal.crossings))
        (Lifted.compose (Lifted.positiveTurn left.traversal.positive right.traversal.terminal.direction)
          (Lifted.integerTurns left.traversal.positive right.traversal.crossings)) :=
      congrArg₂ Lifted.compose left.traversal.initial_compose_turn right.traversal.initial_compose_turn
    _ = Lifted.compose
        (Lifted.compose (Lifted.positiveTurn left.traversal.positive left.traversal.terminal.direction)
          (Lifted.positiveTurn left.traversal.positive right.traversal.terminal.direction))
        (Lifted.integerTurns left.traversal.positive (left.traversal.crossings + right.traversal.crossings)) := by
      rewrite [Lifted.compose_interchange, Lifted.integerTurns_compose]
      rfl
    _ = Lifted.compose (Lifted.positiveTurn left.traversal.positive image.traversal.terminal.direction)
        (Lifted.integerTurns left.traversal.positive (image.traversal.crossings + initialCarry)) := by
      rewrite [terminalLifts, Lifted.compose_assoc, Lifted.integerTurns_compose, total]
      rfl
    _ = Lifted.compose
        (Lifted.compose (Lifted.positiveTurn left.traversal.positive image.traversal.initial.direction)
          image.traversal.turn)
        (Lifted.integerTurns left.traversal.positive initialCarry) := by
      rewrite [image.traversal.initial_compose_turn, Lifted.compose_assoc, Lifted.integerTurns_compose]
      rfl
    _ = _ := by
      rewrite [initialLifts]
      exact (Lifted.compose_assoc _ _ _).trans
        ((congrArg (Lifted.compose (Lifted.positiveTurn left.traversal.positive image.traversal.initial.direction))
          (Lifted.compose_comm image.traversal.turn (Lifted.integerTurns left.traversal.positive initialCarry))).trans
            (Lifted.compose_assoc _ _ _).symm)

end Comparison

namespace Resolution

open Purelib.Data.List

/-- Adopt every original geometric cover cell with its separately proved raw-index reading.

The same original edge, ordered cuts and half-plane payloads are retained.
The independent clearance-backed resolution occurs only in the erased
raw-index proofs; no signed-chain scanner is executed by this constructor.
-/
def ofCover {edge : PolynomialEdge} {interval : Interval.Bounds}
    (cover : Cover edge interval)
    (clearance : Clearance.Pair.Basic.Certificate edge.realPart edge.imagPart interval)
    (proper : interval.lower < interval.upper) : Resolution edge interval :=
  match cover with
  | .cell geometry => .geometric geometry (Comparison.cover_raw_eq (.cell geometry) clearance proper)
  | .split cut afterStart beforeStop left right =>
      .split cut afterStart beforeStop
        (ofCover left (clearance.restrict ⟨le_rfl, beforeStop.le⟩) afterStart)
        (ofCover right (clearance.restrict ⟨afterStart.le, le_rfl⟩) beforeStop)

/-- The resolution reconstructed from a cover retains exactly that original geometric cover. -/
theorem ofCover_cover {edge : PolynomialEdge} {interval : Interval.Bounds}
    (cover : Cover edge interval)
    (clearance : Clearance.Pair.Basic.Certificate edge.realPart edge.imagPart interval)
    (proper : interval.lower < interval.upper) :
    (ofCover cover clearance proper).cover = cover := by
  induction cover with
  | cell geometry => rfl
  | @split interval cut afterStart beforeStop left right leftIH rightIH =>
      change Cover.split cut afterStart beforeStop
        (ofCover left _ _).cover (ofCover right _ _).cover =
          Cover.split cut afterStart beforeStop left right
      rewrite [leftIH, rightIH]
      rfl

/-- One original resolved leaf is paired with its actual endpoint-view comparison and normalization caches. -/
abbrev LeafComparison (edge : PolynomialEdge) (parameter : Rational) :=
  (leaf : Leaf edge) × Comparison (edge.restrict leaf.1.lower leaf.1.upper) parameter

/-- Adopt a resolved tree and its two retained endpoint samples, sharing each missing cut sample between its children.

Every cell retains its original event certificate or geometric half-plane.
Only a missing normalization at an actual retained interior cut is constructed,
once, before both child calls. The supplied original root samples remain
unchanged and the existing endpoint-view constructors retain all their
cache fields. Bounds are materialized from the same supplied root and cuts;
no scanner, checker or original curve is reconstructed.
-/
def comparedLeaves {edge : PolynomialEdge} {interval : Interval.Bounds}
    (resolution : Resolution edge interval) (positive : 0 < parameter)
    (initial : Sample edge parameter interval.lower) (terminal : Sample edge parameter interval.upper) :
    List (LeafComparison edge parameter) :=
  match resolution with
  | .cell certificate =>
      let leaf : Leaf edge := ⟨interval, .event certificate⟩
      let localResolution := (Resolution.cell certificate).withEndpoints interval.lower interval.upper
      let comparison := Comparison.ofResolutionAndSamples positive rfl rfl localResolution
        (initial.withEndpoints interval.lower interval.upper) (terminal.withEndpoints interval.lower interval.upper)
      [⟨leaf, comparison⟩]
  | .geometric geometry raw =>
      let leaf : Leaf edge := ⟨interval, .geometric geometry raw⟩
      let localResolution := (Resolution.geometric geometry raw).withEndpoints interval.lower interval.upper
      let comparison := Comparison.ofResolutionAndSamples positive rfl rfl localResolution
        (initial.withEndpoints interval.lower interval.upper) (terminal.withEndpoints interval.lower interval.upper)
      [⟨leaf, comparison⟩]
  | .split cut afterStart beforeStop left right =>
      let middle := Sample.ofNonzero edge parameter cut
        (value_ne_zero resolution.cover parameter ⟨afterStart.le, beforeStop.le⟩)
      comparedLeaves left positive initial middle ++ comparedLeaves right positive middle terminal

/-- A supplied resolved cell adopts the same event payload and the exact two original endpoint sample views. -/
theorem comparedLeaves_cell {edge : PolynomialEdge} {interval : Interval.Bounds}
    (certificate : CauchyEventResolution edge.realPart edge.imagPart interval) (positive : 0 < parameter)
    (initial : Sample edge parameter interval.lower) (terminal : Sample edge parameter interval.upper) :
    comparedLeaves (.cell certificate) positive initial terminal =
      [⟨⟨interval, .event certificate⟩,
        Comparison.ofResolutionAndSamples positive rfl rfl
          ((Resolution.cell certificate).withEndpoints interval.lower interval.upper)
          (initial.withEndpoints interval.lower interval.upper)
          (terminal.withEndpoints interval.lower interval.upper)⟩] :=
  Eq.trans rfl rfl

/-- A geometric cell adopts its exact original half-plane and both supplied endpoint sample views. -/
theorem comparedLeaves_geometric {edge : PolynomialEdge} {interval : Interval.Bounds}
    (cell : HalfPlane edge interval)
    (raw : Basic.Sturm.cauchyIndex2 edge.realPart edge.imagPart interval.lower interval.upper =
      quarterPhase edge interval.upper - quarterPhase edge interval.lower + 4 * cell.crossings)
    (positive : 0 < parameter) (initial : Sample edge parameter interval.lower)
    (terminal : Sample edge parameter interval.upper) :
    comparedLeaves (.geometric cell raw) positive initial terminal =
      [⟨⟨interval, .geometric cell raw⟩,
        Comparison.ofResolutionAndSamples positive rfl rfl
          ((Resolution.geometric cell raw).withEndpoints interval.lower interval.upper)
          (initial.withEndpoints interval.lower interval.upper)
          (terminal.withEndpoints interval.lower interval.upper)⟩] :=
  Eq.trans rfl rfl

/-- The compared occurrence inventory retains exactly the same original ordered resolved leaves. -/
theorem comparedLeaves_original {edge : PolynomialEdge} {interval : Interval.Bounds}
    (resolution : Resolution edge interval) (positive : 0 < parameter)
    (initial : Sample edge parameter interval.lower) (terminal : Sample edge parameter interval.upper) :
    (resolution.comparedLeaves positive initial terminal).map (fun entry => entry.1) = resolution.leaves := by
  induction resolution with
  | cell certificate =>
      rewrite [comparedLeaves_cell, leaves_cell]
      rfl
  | geometric cell raw =>
      rewrite [comparedLeaves_geometric, leaves_geometric]
      rfl
  | split cut afterStart beforeStop left right leftIH rightIH =>
      dsimp only [comparedLeaves]
      rewrite [Map.map_append, leftIH, rightIH, leaves_split]
      rfl

/-- The actual compared leaf inventory keeps precisely the same original cover occurrences and half-plane payloads. -/
theorem comparedLeaves_cover {edge : PolynomialEdge} {interval : Interval.Bounds}
    (resolution : Resolution edge interval) (positive : 0 < parameter)
    (initial : Sample edge parameter interval.lower) (terminal : Sample edge parameter interval.upper) :
    (resolution.comparedLeaves positive initial terminal).map (fun entry => entry.1.coverLeaf) =
      resolution.cover.leaves := by
  have actual := congrArg (fun leaves : List (Leaf edge) => leaves.map Leaf.coverLeaf)
    (resolution.comparedLeaves_original positive initial terminal)
  rewrite [Map.map_map] at actual
  exact actual.trans resolution.leaves_cover

/-- Each compared occurrence adopts its actual bounds and the same retained whole-cell resolution payload. -/
theorem comparedLeaves_entry {edge : PolynomialEdge} {interval : Interval.Bounds}
    (resolution : Resolution edge interval) (positive : 0 < parameter)
    (initial : Sample edge parameter interval.lower) (terminal : Sample edge parameter interval.upper)
    (entry : LeafComparison edge parameter)
    (member : entry ∈ resolution.comparedLeaves positive initial terminal) :
    entry.2.interval = entry.1.1 ∧
      HEq entry.2.resolution
        (entry.1.2.toResolution.withEndpoints entry.1.1.lower entry.1.1.upper) := by
  induction resolution with
  | @cell interval certificate =>
      rewrite [comparedLeaves_cell] at member
      have same := (Membership.mem_cons.mp member).resolve_right (fun impossible => by nomatch impossible)
      cases same
      exact ⟨rfl, HEq.rfl⟩
  | @geometric interval cell raw =>
      rewrite [comparedLeaves_geometric] at member
      have same := (Membership.mem_cons.mp member).resolve_right (fun impossible => by nomatch impossible)
      cases same
      exact ⟨rfl, HEq.rfl⟩
  | @split interval cut afterStart beforeStop left right leftIH rightIH =>
      dsimp only [comparedLeaves] at member
      rcases Membership.mem_append.mp member with first | last
      · exact leftIH initial _ first
      · exact rightIH _ terminal last

/-- The actual compared leaf traversals preserve the original scanner's ordered signed crossing sum.

Each local comparison adopts its original whole-cell payload. Structural
addition consumes both retained child results and their shared cut sample;
no count, raw index or endpoint-only winding is supplied as an input.
-/
theorem comparedLeaves_crossings {edge : PolynomialEdge} {interval : Interval.Bounds}
    (resolution : Resolution edge interval) (positive : 0 < parameter)
    (initial : Sample edge parameter interval.lower) (terminal : Sample edge parameter interval.upper) :
    ((resolution.comparedLeaves positive initial terminal).map
      (fun entry => entry.2.traversal.crossings)).foldr Int.add 0 = resolution.cover.crossings := by
  induction resolution with
  | @cell interval certificate =>
      rewrite [comparedLeaves_cell, withEndpoints_cell]
      dsimp only [List.map, List.foldr, Comparison.ofResolutionAndSamples, Traversal.ofSamples]
      cases certificate <;> exact _root_.Int.add_zero _
  | @geometric interval cell raw =>
      rewrite [comparedLeaves_geometric]
      dsimp only [List.map, List.foldr, Comparison.ofResolutionAndSamples, Traversal.ofSamples]
      change (cell.withEndpoints interval.lower interval.upper).crossings + 0 = cell.crossings
      rewrite [cell.withEndpoints_crossings]
      exact _root_.Int.add_zero _
  | split cut afterStart beforeStop left right leftIH rightIH =>
      dsimp only [comparedLeaves]
      rewrite [Map.map_append]
      exact (@Fold.sum_append Int Int.instAdd ⟨0⟩
        Purelib.Data.Int.Arithmetic.zero_add Purelib.Data.Int.Arithmetic.add_assoc _ _).trans
        (congrArg₂ Int.add (leftIH initial _) (rightIH _ terminal))

end Resolution

namespace Comparison

/-- Adopt an original proper edge cover and its genuine positive clearance.

The traversal consumes the supplied cover itself, while the resolution
retains its same cells and cuts with independently proved raw-index readings.
The two original endpoint samples are normalized once from that cover.
-/
def ofCoordinateCover {edge : PolynomialEdge} (positive : 0 < parameter)
    (proper : edge.start < edge.stop) (cover : Cover edge ⟨edge.start, edge.stop, proper.le⟩)
    (clearance : Clearance.Pair.Basic.Certificate edge.realPart edge.imagPart
      ⟨edge.start, edge.stop, proper.le⟩) : Comparison edge parameter :=
  let resolution := Resolution.ofCover cover clearance proper
  let traversal := Traversal.ofCover positive cover
  ⟨_, rfl, rfl, resolution, traversal, (Resolution.ofCover_cover cover clearance proper).symm⟩

/-- The adopted whole-path cover supplies its same signed crossing count. -/
theorem ofCoordinateCover_crossings {edge : PolynomialEdge} (positive : 0 < parameter)
    (proper : edge.start < edge.stop) (cover : Cover edge ⟨edge.start, edge.stop, proper.le⟩)
    (clearance : Clearance.Pair.Basic.Certificate edge.realPart edge.imagPart
      ⟨edge.start, edge.stop, proper.le⟩) :
    (ofCoordinateCover positive proper cover clearance).traversal.crossings = cover.crossings := (rfl)

open Purelib.Geometry.Rational.Plane
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Rational.CauchyIndex
open Purelib.Data.Rat.Sign.Typed.Compatibility (ofCoordinate_mul_pos_left)

/-- The original open cut count is the full-turn winding plus the carry of its retained endpoint phases. -/
theorem crossings_eq_winding_add_cut {edge : PolynomialEdge} (comparison : Comparison edge parameter) :
    comparison.traversal.crossings = comparison.traversal.turn.winding +
      Turn.Direction.branchCarry comparison.traversal.initial.direction comparison.traversal.terminal.direction := by
  have product := congrArg Turn.Lifted.direction comparison.traversal.initial_compose_turn
  change Turn.Direction.multiply comparison.traversal.positive comparison.traversal.initial.direction
      comparison.traversal.turn.direction =
    Turn.Direction.multiply comparison.traversal.positive comparison.traversal.terminal.direction Turn.Direction.one
      at product
  have actualProduct := product.trans (Turn.Direction.multiply_one comparison.traversal.positive _)
  have carry := Turn.Direction.carry_of_product comparison.traversal.positive comparison.traversal.initial.direction
    comparison.traversal.turn.direction comparison.traversal.terminal.direction actualProduct.symm
  have winding := comparison.traversal.final_winding
  change 0 + comparison.traversal.turn.winding +
    Turn.Direction.carry comparison.traversal.positive comparison.traversal.initial.direction
      comparison.traversal.turn.direction = comparison.traversal.crossings at winding
  rewrite [carry] at winding
  omega0

/-- Positive triangular geometry preserves each actual endpoint quarter phase, including both real axes. -/
private theorem triangular_phase {firstEdge secondEdge : PolynomialEdge} {parameter : Rational}
    (time first mixed last factor : Rational) (firstPositive : 0 < first)
    (lastPositive : 0 < last) (factorPositive : 0 < factor)
    (actual : value secondEdge parameter time = Pair.scale factor
      ⟨first * (value firstEdge parameter time).re + mixed * (value firstEdge parameter time).im,
        last * (value firstEdge parameter time).im⟩) :
    quarterPhase secondEdge time = quarterPhase firstEdge time := by
  have real := congrArg Pair.re actual
  have imaginary := congrArg Pair.im actual
  change secondEdge.realPart.eval time =
    factor * (first * firstEdge.realPart.eval time + mixed * firstEdge.imagPart.eval time) at real
  change secondEdge.imagPart.eval time = factor * (last * firstEdge.imagPart.eval time) at imaginary
  have imaginaryScale : secondEdge.imagPart.eval time = (factor * last) * firstEdge.imagPart.eval time :=
    imaginary.trans (by ring1)
  have imaginarySign := (congrArg Sign.ofCoordinate imaginaryScale).trans
    (ofCoordinate_mul_pos_left _ _ (Arithmetic.mul_pos_direct factorPositive lastPositive))
  dsimp only [quarterPhase]
  rewrite [imaginarySign]
  by_cases zero : firstEdge.imagPart.eval time = 0
  · have realScale : secondEdge.realPart.eval time = (factor * first) * firstEdge.realPart.eval time :=
      real.trans (by rewrite [zero]; ring1)
    have realSign := (congrArg Sign.ofCoordinate realScale).trans
      (ofCoordinate_mul_pos_left _ _ (Arithmetic.mul_pos_direct factorPositive firstPositive))
    rewrite [realSign]
    rfl
  · have nonzero := Sign.ofCoordinate_ne_zero_iff.mpr zero
    cases sign : Sign.ofCoordinate (firstEdge.imagPart.eval time) with
    | zero => exact False.elim (nonzero sign)
    | positive => rfl
    | negative => rfl

/-- Two supplied original scans retain raw and cut readings under varying positive triangular coordinates.

The actual whole-time action, positive diagonal floors and mixed-entry
bound derive the raw equality through the original finite Cauchy engine.
Both original endpoint directions and their branch carries remain in the
open full-turn relation. Genuine closing data yields winding agreement;
no vanishing frame charge, count relation or replacement scan is supplied.
-/
theorem positive_triangular_readings {firstEdge secondEdge : PolynomialEdge} {parameter : Rational}
    (firstComparison : Comparison firstEdge parameter) (secondComparison : Comparison secondEdge parameter)
    (interval : secondComparison.interval = firstComparison.interval)
    (proper : firstComparison.interval.lower < firstComparison.interval.upper)
    (first mixed last factor : Rational → Rational)
    (lowerA lowerD ceiling : Rational) (positiveA : 0 < lowerA) (positiveD : 0 < lowerD)
    (ceilingNonnegative : 0 ≤ ceiling)
    (bounds : ∀ time, firstComparison.interval.Contains time →
      lowerA ≤ first time ∧ lowerD ≤ last time ∧ (mixed time) ^ 2 ≤ ceiling)
    (factorPositive : ∀ time, firstComparison.interval.Contains time → 0 < factor time)
    (actual : ∀ time, firstComparison.interval.Contains time → value secondEdge parameter time =
      Pair.scale (factor time)
        ⟨first time * (value firstEdge parameter time).re + mixed time * (value firstEdge parameter time).im,
          last time * (value firstEdge parameter time).im⟩) :
    secondComparison.traversal.crossings = firstComparison.traversal.crossings ∧
      secondEdge.doubledWinding = firstEdge.doubledWinding ∧
      secondComparison.traversal.turn.winding - firstComparison.traversal.turn.winding =
        Direction.branchCarry firstComparison.traversal.initial.direction firstComparison.traversal.terminal.direction -
          Direction.branchCarry secondComparison.traversal.initial.direction
            secondComparison.traversal.terminal.direction ∧
      (firstComparison.traversal.terminal.direction = firstComparison.traversal.initial.direction →
        secondComparison.traversal.terminal.direction = secondComparison.traversal.initial.direction →
        secondComparison.traversal.turn = firstComparison.traversal.turn) := by
  let source := firstComparison.retained_clearance
  let target : Clearance.Pair.Basic.Certificate secondEdge.realPart secondEdge.imagPart firstComparison.interval :=
    interval ▸ secondComparison.retained_clearance
  have raw := Comparison.Basic.raw_eq_of_positive_triangular source target proper first mixed last factor
    lowerA lowerD ceiling positiveA positiveD ceilingNonnegative bounds factorPositive
    (fun time inside => congrArg Pair.re (actual time inside))
    (fun time inside => (congrArg Pair.im (actual time inside)).trans (by dsimp only [Pair.scale, value]; ring1))
  have firstRaw := firstComparison.raw_eq
  have lastRaw := secondComparison.raw_eq
  have initial := congrArg Interval.Bounds.lower interval
  have terminal := congrArg Interval.Bounds.upper interval
  have phases (time : Rational) (inside : firstComparison.interval.Contains time) :
      quarterPhase secondEdge time = quarterPhase firstEdge time :=
    triangular_phase time (first time) (mixed time) (last time) (factor time)
      (positiveA.trans_le (bounds time inside).1) (positiveD.trans_le (bounds time inside).2.1)
      (factorPositive time inside) (actual time inside)
  have initialPhase := phases firstComparison.interval.lower
    ⟨Basic.le_refl _, firstComparison.interval.valid⟩
  have terminalPhase := phases firstComparison.interval.upper
    ⟨firstComparison.interval.valid, Basic.le_refl _⟩
  have rawOriginal : secondEdge.doubledWinding = firstEdge.doubledWinding := by
    dsimp only [PolynomialEdge.doubledWinding]
    rewrite [← secondComparison.start_eq, ← secondComparison.stop_eq, initial, terminal,
      ← firstComparison.start_eq, ← firstComparison.stop_eq]
    exact raw
  rewrite [← firstComparison.start_eq, ← firstComparison.stop_eq] at firstRaw
  rewrite [← secondComparison.start_eq, ← secondComparison.stop_eq, initial, terminal,
    initialPhase, terminalPhase] at lastRaw
  have crossings : secondComparison.traversal.crossings = firstComparison.traversal.crossings := by omega0
  have sourceCount := firstComparison.crossings_eq_winding_add_cut
  have targetCount := secondComparison.crossings_eq_winding_add_cut
  refine ⟨crossings, rawOriginal, ?_, ?_⟩
  · omega0
  · intro sourceClosed targetClosed
    exact (secondComparison.traversal.turn_of_closed targetClosed).trans
      ((congrArg (Lifted.integerTurns firstComparison.traversal.positive) crossings).trans
        (firstComparison.traversal.turn_of_closed sourceClosed).symm)

open Purelib.Polynomial.Dense.Basic (DensePolynomial)

/-- Fixed nonzero quadratic multiplication transports two original scans with their exact open-cut correction.

Both paths keep their supplied covers, zero exclusions and normalization
samples in the same positive parameter. The actual whole-interval product
may have any positive scalar clearing. A proof-local constant coefficient
clearance and the finite Cauchy product formula derive the raw identity and
both endpoint carries; no factor scan or replacement comparison is built.
-/
theorem similarity_readings {firstEdge secondEdge : PolynomialEdge} {parameter : Rational}
    (first : Comparison firstEdge parameter) (second : Comparison secondEdge parameter)
    (interval : second.interval = first.interval) (proper : first.interval.lower < first.interval.upper)
    (phase : Pair Rational parameter) (phaseNonzero : phase ≠ 0) (factor : Rational → Rational)
    (positive : ∀ time, first.interval.Contains time → 0 < factor time)
    (actual : ∀ time, first.interval.Contains time → value secondEdge parameter time =
      Pair.scale (factor time) (phase * value firstEdge parameter time)) :
    second.traversal.turn = first.traversal.turn ∧
      second.traversal.crossings - first.traversal.crossings =
        Direction.branchCarry second.traversal.initial.direction second.traversal.terminal.direction -
          Direction.branchCarry first.traversal.initial.direction first.traversal.terminal.direction ∧
      secondEdge.doubledWinding = firstEdge.doubledWinding -
        (Sign.Jump.signJump 1 (secondEdge.imagPart.eval first.interval.lower *
          (phase.im * firstEdge.imagPart.eval first.interval.lower)) : Int) +
        Sign.Jump.signJump 1 (secondEdge.imagPart.eval first.interval.upper *
          (phase.im * firstEdge.imagPart.eval first.interval.upper)) := by
  let fixed : PolynomialEdge := ⟨DensePolynomial.constant phase.re,
    DensePolynomial.constant phase.im, first.interval.lower, first.interval.upper⟩
  have fixedValue (time : Rational) : value fixed parameter time = phase := by
    apply Pair.ext
    all_goals
      dsimp only [value, fixed]
      rewrite [DensePolynomial.eval_constant]
      rfl
  have fixedNorm : 0 < phase.re ^ 2 + phase.im ^ 2 := by
    by_cases realZero : phase.re = 0
    · have imagNonzero : phase.im ≠ 0 := by
        intro imagZero
        exact phaseNonzero (Pair.ext realZero imagZero)
      exact (Arithmetic.add_pos_of_pos_of_nonneg_direct
        (Arithmetic.exact_rational_sq_pos imagNonzero) (Arithmetic.sq_nonneg_direct phase.re)).trans_eq
          (Fraction.Field.add_comm _ _)
    · exact Arithmetic.add_pos_of_pos_of_nonneg_direct
        (Arithmetic.exact_rational_sq_pos realZero) (Arithmetic.sq_nonneg_direct phase.im)
  let fixedClearance : Clearance.Pair.Basic.Certificate fixed.realPart fixed.imagPart first.interval :=
    ⟨phase.re ^ 2 + phase.im ^ 2, fixedNorm, by
      intro time _
      dsimp only [fixed]
      rewrite [DensePolynomial.eval_constant, DensePolynomial.eval_constant]
      exact Basic.le_refl _⟩
  let sourceClearance := first.retained_clearance
  let targetClearance : Clearance.Pair.Basic.Certificate secondEdge.realPart secondEdge.imagPart first.interval :=
    interval ▸ second.retained_clearance
  have scalarReal (time : Rational) (inside : first.interval.Contains time) :
      secondEdge.realPart.eval time = factor time *
        (fixed.realPart.eval time * firstEdge.realPart.eval time -
          parameter * fixed.imagPart.eval time * firstEdge.imagPart.eval time) := by
    have reading := congrArg Pair.re (actual time inside)
    dsimp only [fixed]
    rewrite [DensePolynomial.eval_constant, DensePolynomial.eval_constant]
    exact reading
  have scalarImaginary (time : Rational) (inside : first.interval.Contains time) :
      secondEdge.imagPart.eval time = factor time *
        (fixed.realPart.eval time * firstEdge.imagPart.eval time +
          fixed.imagPart.eval time * firstEdge.realPart.eval time) := by
    have reading := congrArg Pair.im (actual time inside)
    dsimp only [fixed]
    rewrite [DensePolynomial.eval_constant, DensePolynomial.eval_constant]
    exact reading
  have product := Comparison.Basic.auxiliaryProductFormula_of_positive_parameter parameter first.traversal.positive
    proper fixedClearance sourceClearance targetClearance factor positive scalarReal scalarImaginary
  have fixedIndex : Basic.Sturm.cauchyIndex2 fixed.realPart fixed.imagPart
      first.interval.lower first.interval.upper = 0 :=
    Basic.cauchyIndex2_constants phase.re phase.im _ _
  have sourceRaw := first.raw_eq
  have targetRaw := second.raw_eq
  have initial := congrArg Interval.Bounds.lower interval
  have terminal := congrArg Interval.Bounds.upper interval
  have raw : secondEdge.doubledWinding = firstEdge.doubledWinding -
      (Sign.Jump.signJump 1 (secondEdge.imagPart.eval first.interval.lower *
        (phase.im * firstEdge.imagPart.eval first.interval.lower)) : Int) +
      Sign.Jump.signJump 1 (secondEdge.imagPart.eval first.interval.upper *
        (phase.im * firstEdge.imagPart.eval first.interval.upper)) := by
    dsimp only [Product.Basic.AuxiliaryProductFormula, Product.Basic.auxiliaryEndpointCorrection2] at product
    rewrite [fixedIndex] at product
    dsimp only [fixed] at product
    simp only [DensePolynomial.eval_constant, -eq_self, -iff_self] at product
    dsimp only [PolynomialEdge.doubledWinding]
    rewrite [← first.start_eq, ← first.stop_eq, ← second.start_eq, ← second.stop_eq, initial, terminal]
    exact product.trans (by ring1)
  let firstFixed : Sample fixed parameter first.interval.lower :=
    Sample.ofNonzero fixed parameter first.interval.lower (by rewrite [fixedValue]; exact phaseNonzero)
  let lastFixed : Sample fixed parameter first.interval.upper :=
    firstFixed.ofScale 1 (by decide) (by rewrite [fixedValue, fixedValue, Pair.scale_one]; rfl)
  have sameDirection : lastFixed.direction = firstFixed.direction :=
    firstFixed.ofScale_direction 1 (by decide) _
  have fixedPhases : quarterPhase fixed first.interval.upper = quarterPhase fixed first.interval.lower := by
    dsimp only [quarterPhase, fixed]
    simp only [DensePolynomial.eval_constant, -eq_self, -iff_self]
    rfl
  have firstEndpoint := quadratic_product_endpoint first.traversal.positive firstFixed first.traversal.initial
    second.traversal.initial (factor first.interval.lower)
    (positive _ ⟨Basic.le_refl _, first.interval.valid⟩) (by
      rewrite [initial, fixedValue]
      exact actual _ ⟨Basic.le_refl _, first.interval.valid⟩)
  have lastEndpoint := quadratic_product_endpoint first.traversal.positive lastFixed first.traversal.terminal
    second.traversal.terminal (factor first.interval.upper)
    (positive _ ⟨first.interval.valid, Basic.le_refl _⟩) (by
      rewrite [terminal, fixedValue]
      exact actual _ ⟨first.interval.valid, Basic.le_refl _⟩)
  have initialCorrection := firstEndpoint.2
  have terminalCorrection := lastEndpoint.2
  rewrite [sameDirection, fixedPhases] at terminalCorrection
  dsimp only [PolynomialEdge.doubledWinding] at sourceRaw targetRaw
  rewrite [← first.start_eq, ← first.stop_eq] at sourceRaw
  rewrite [← second.start_eq, ← second.stop_eq, initial, terminal] at targetRaw
  have initialValue := congrArg Pair.im (fixedValue first.interval.lower)
  have terminalValue := congrArg Pair.im (fixedValue first.interval.upper)
  rewrite [initial, initialValue] at initialCorrection
  rewrite [terminal, terminalValue] at terminalCorrection
  dsimp only [value] at initialCorrection terminalCorrection
  have rawCounts := raw
  rewrite [first.raw_eq, second.raw_eq, ← first.start_eq, ← first.stop_eq,
    ← second.start_eq, ← second.stop_eq, initial, terminal] at rawCounts
  have count : second.traversal.crossings = first.traversal.crossings +
      Direction.carry first.traversal.positive firstFixed.direction first.traversal.terminal.direction -
        Direction.carry first.traversal.positive firstFixed.direction first.traversal.initial.direction := by
    omega0
  have canonical (left right image : Direction parameter)
      (reading : image = Direction.multiply first.traversal.positive left right) :
      Lifted.compose (Lifted.positiveTurn first.traversal.positive left)
        (Lifted.positiveTurn first.traversal.positive right) =
      Lifted.compose (Lifted.positiveTurn first.traversal.positive image)
        (Lifted.integerTurns first.traversal.positive (Direction.carry first.traversal.positive left right)) := by
    rewrite [Lifted.compose_integerTurns]
    apply Lifted.ext
    · exact reading.symm
    · change 0 + 0 + Direction.carry first.traversal.positive left right =
        0 + Direction.carry first.traversal.positive left right
      omega0
  have initialLifts := canonical _ _ _ firstEndpoint.1
  have terminalLifts := canonical _ _ _ lastEndpoint.1
  rewrite [sameDirection] at terminalLifts
  let initialCarry := Direction.carry first.traversal.positive firstFixed.direction first.traversal.initial.direction
  let finalCarry := Direction.carry first.traversal.positive firstFixed.direction first.traversal.terminal.direction
  have total : finalCarry + first.traversal.crossings = second.traversal.crossings + initialCarry := by
    dsimp only [initialCarry, finalCarry]
    omega0
  have turn : first.traversal.turn = second.traversal.turn := by
    apply Lifted.compose_left_cancel
      (Lifted.compose (Lifted.positiveTurn first.traversal.positive firstFixed.direction)
        (Lifted.positiveTurn first.traversal.positive first.traversal.initial.direction))
    calc
      _ = Lifted.compose (Lifted.positiveTurn first.traversal.positive firstFixed.direction)
          (Lifted.compose (Lifted.positiveTurn first.traversal.positive first.traversal.initial.direction)
            first.traversal.turn) := Lifted.compose_assoc _ _ _
      _ = Lifted.compose
          (Lifted.compose (Lifted.positiveTurn first.traversal.positive firstFixed.direction)
            (Lifted.positiveTurn first.traversal.positive first.traversal.terminal.direction))
          (Lifted.integerTurns first.traversal.positive first.traversal.crossings) := by
        rewrite [first.traversal.initial_compose_turn, Lifted.compose_assoc]
        rfl
      _ = Lifted.compose (Lifted.positiveTurn first.traversal.positive second.traversal.terminal.direction)
          (Lifted.integerTurns first.traversal.positive (second.traversal.crossings + initialCarry)) := by
        rewrite [terminalLifts, Lifted.compose_assoc, Lifted.integerTurns_compose, total]
        rfl
      _ = Lifted.compose
          (Lifted.compose (Lifted.positiveTurn first.traversal.positive second.traversal.initial.direction)
            second.traversal.turn) (Lifted.integerTurns first.traversal.positive initialCarry) := by
        rewrite [second.traversal.initial_compose_turn, Lifted.compose_assoc, Lifted.integerTurns_compose]
        rfl
      _ = _ := by
        rewrite [initialLifts]
        exact (Lifted.compose_assoc _ _ _).trans
          ((congrArg (Lifted.compose
            (Lifted.positiveTurn first.traversal.positive second.traversal.initial.direction))
            (Lifted.compose_comm second.traversal.turn
              (Lifted.integerTurns first.traversal.positive initialCarry))).trans
              (Lifted.compose_assoc _ _ _).symm)
  have sourceCount := first.crossings_eq_winding_add_cut
  have targetCount := second.crossings_eq_winding_add_cut
  have winding := congrArg Lifted.winding turn
  exact ⟨turn.symm, by omega0, raw⟩

end Comparison

namespace Reflected

open Purelib.Geometry.Rational.Plane
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Rational.CauchyIndex
open Purelib.Data.Rat.Sign.Typed.Compatibility (ofCoordinate_mul_pos_left)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)

/-- Fixed nonzero multiplication compares a reflected source with an independently covered target.

The reflected source keeps its original cover, target samples and signed
crossings; the target keeps its own comparison. Positive clearing preserves
the complete turn, endpoint cut correction and raw index correction.
-/
theorem similarity_readings {ownerEdge firstEdge secondEdge : PolynomialEdge} {parameter : Rational}
    (first : Reflected ownerEdge firstEdge parameter) (second : Comparison secondEdge parameter)
    (interval : second.interval = first.source.interval)
    (proper : first.source.interval.lower < first.source.interval.upper)
    (phase : Pair Rational parameter) (phaseNonzero : phase ≠ 0) (factor : Rational → Rational)
    (positive : ∀ time, first.source.interval.Contains time → 0 < factor time)
    (actual : ∀ time, first.source.interval.Contains time → value secondEdge parameter time =
      Pair.scale (factor time) (phase * value firstEdge parameter time)) :
    second.traversal.turn = first.turn ∧
      second.traversal.crossings - first.crossings =
        Direction.branchCarry second.traversal.initial.direction second.traversal.terminal.direction -
          Direction.branchCarry first.initial.direction first.terminal.direction ∧
      secondEdge.doubledWinding = firstEdge.doubledWinding -
        (Sign.Jump.signJump 1 (secondEdge.imagPart.eval first.source.interval.lower *
          (phase.im * firstEdge.imagPart.eval first.source.interval.lower)) : Int) +
        Sign.Jump.signJump 1 (secondEdge.imagPart.eval first.source.interval.upper *
          (phase.im * firstEdge.imagPart.eval first.source.interval.upper)) := by
  let fixed : PolynomialEdge := ⟨DensePolynomial.constant phase.re,
    DensePolynomial.constant phase.im, first.source.interval.lower, first.source.interval.upper⟩
  have fixedValue (time : Rational) : value fixed parameter time = phase := by
    apply Pair.ext
    all_goals
      dsimp only [value, fixed]
      rewrite [DensePolynomial.eval_constant]
      rfl
  have fixedNorm : 0 < phase.re ^ 2 + phase.im ^ 2 := by
    by_cases realZero : phase.re = 0
    · have imagNonzero : phase.im ≠ 0 := by
        intro imagZero
        exact phaseNonzero (Pair.ext realZero imagZero)
      exact (Arithmetic.add_pos_of_pos_of_nonneg_direct
        (Arithmetic.exact_rational_sq_pos imagNonzero) (Arithmetic.sq_nonneg_direct phase.re)).trans_eq
          (Fraction.Field.add_comm _ _)
    · exact Arithmetic.add_pos_of_pos_of_nonneg_direct
        (Arithmetic.exact_rational_sq_pos realZero) (Arithmetic.sq_nonneg_direct phase.im)
  let fixedClearance : Clearance.Pair.Basic.Certificate fixed.realPart fixed.imagPart first.source.interval :=
    ⟨phase.re ^ 2 + phase.im ^ 2, fixedNorm, by
      intro time _
      dsimp only [fixed]
      rewrite [DensePolynomial.eval_constant, DensePolynomial.eval_constant]
      exact Basic.le_refl _⟩
  let sourceClearance := first.clearance
  let targetClearance : Clearance.Pair.Basic.Certificate secondEdge.realPart secondEdge.imagPart
      first.source.interval :=
    interval ▸ second.retained_clearance
  have scalarReal (time : Rational) (inside : first.source.interval.Contains time) :
      secondEdge.realPart.eval time = factor time *
        (fixed.realPart.eval time * firstEdge.realPart.eval time -
          parameter * fixed.imagPart.eval time * firstEdge.imagPart.eval time) := by
    have reading := congrArg Pair.re (actual time inside)
    dsimp only [fixed]
    rewrite [DensePolynomial.eval_constant, DensePolynomial.eval_constant]
    exact reading
  have scalarImaginary (time : Rational) (inside : first.source.interval.Contains time) :
      secondEdge.imagPart.eval time = factor time *
        (fixed.realPart.eval time * firstEdge.imagPart.eval time +
          fixed.imagPart.eval time * firstEdge.realPart.eval time) := by
    have reading := congrArg Pair.im (actual time inside)
    dsimp only [fixed]
    rewrite [DensePolynomial.eval_constant, DensePolynomial.eval_constant]
    exact reading
  have product := Comparison.Basic.auxiliaryProductFormula_of_positive_parameter parameter
    first.source.traversal.positive proper fixedClearance sourceClearance targetClearance factor positive
    scalarReal scalarImaginary
  have fixedIndex : Basic.Sturm.cauchyIndex2 fixed.realPart fixed.imagPart
      first.source.interval.lower first.source.interval.upper = 0 :=
    Basic.cauchyIndex2_constants phase.re phase.im _ _
  have sourceRaw := first.raw_eq
  have targetRaw := second.raw_eq
  have initial := congrArg Interval.Bounds.lower interval
  have terminal := congrArg Interval.Bounds.upper interval
  have raw : secondEdge.doubledWinding = firstEdge.doubledWinding -
      (Sign.Jump.signJump 1 (secondEdge.imagPart.eval first.source.interval.lower *
        (phase.im * firstEdge.imagPart.eval first.source.interval.lower)) : Int) +
      Sign.Jump.signJump 1 (secondEdge.imagPart.eval first.source.interval.upper *
        (phase.im * firstEdge.imagPart.eval first.source.interval.upper)) := by
    dsimp only [Product.Basic.AuxiliaryProductFormula, Product.Basic.auxiliaryEndpointCorrection2] at product
    rewrite [fixedIndex] at product
    dsimp only [fixed] at product
    simp only [DensePolynomial.eval_constant, -eq_self, -iff_self] at product
    dsimp only [PolynomialEdge.doubledWinding]
    rewrite [← first.start_eq, ← first.stop_eq, ← second.start_eq, ← second.stop_eq, initial, terminal]
    exact product.trans (by ring1)
  let firstFixed : Sample fixed parameter first.source.interval.lower :=
    Sample.ofNonzero fixed parameter first.source.interval.lower (by rewrite [fixedValue]; exact phaseNonzero)
  let lastFixed : Sample fixed parameter first.source.interval.upper :=
    firstFixed.ofScale 1 (by decide) (by rewrite [fixedValue, fixedValue, Pair.scale_one]; rfl)
  have sameDirection : lastFixed.direction = firstFixed.direction :=
    firstFixed.ofScale_direction 1 (by decide) _
  have fixedPhases : quarterPhase fixed first.source.interval.upper =
      quarterPhase fixed first.source.interval.lower := by
    dsimp only [quarterPhase, fixed]
    simp only [DensePolynomial.eval_constant, -eq_self, -iff_self]
    rfl
  have firstEndpoint := Comparison.quadratic_product_endpoint first.source.traversal.positive firstFixed first.initial
    second.traversal.initial (factor first.source.interval.lower)
    (positive _ ⟨Basic.le_refl _, first.source.interval.valid⟩) (by
      rewrite [initial, fixedValue]
      exact actual _ ⟨Basic.le_refl _, first.source.interval.valid⟩)
  have lastEndpoint := Comparison.quadratic_product_endpoint first.source.traversal.positive lastFixed first.terminal
    second.traversal.terminal (factor first.source.interval.upper)
    (positive _ ⟨first.source.interval.valid, Basic.le_refl _⟩) (by
      rewrite [terminal, fixedValue]
      exact actual _ ⟨first.source.interval.valid, Basic.le_refl _⟩)
  have initialCorrection := firstEndpoint.2
  have terminalCorrection := lastEndpoint.2
  rewrite [sameDirection, fixedPhases] at terminalCorrection
  dsimp only [PolynomialEdge.doubledWinding] at sourceRaw targetRaw
  rewrite [← first.start_eq, ← first.stop_eq] at sourceRaw
  rewrite [← second.start_eq, ← second.stop_eq, initial, terminal] at targetRaw
  have initialValue := congrArg Pair.im (fixedValue first.source.interval.lower)
  have terminalValue := congrArg Pair.im (fixedValue first.source.interval.upper)
  rewrite [initial, initialValue] at initialCorrection
  rewrite [terminal, terminalValue] at terminalCorrection
  dsimp only [value] at initialCorrection terminalCorrection
  have rawCounts := raw
  rewrite [first.raw_eq, second.raw_eq, ← first.start_eq, ← first.stop_eq,
    ← second.start_eq, ← second.stop_eq, initial, terminal] at rawCounts
  have count : second.traversal.crossings = first.crossings +
      Direction.carry first.source.traversal.positive firstFixed.direction first.terminal.direction -
        Direction.carry first.source.traversal.positive firstFixed.direction first.initial.direction := by
    dsimp only [crossings]
    omega0
  have canonical (left right image : Direction parameter)
      (reading : image = Direction.multiply first.source.traversal.positive left right) :
      Lifted.compose (Lifted.positiveTurn first.source.traversal.positive left)
        (Lifted.positiveTurn first.source.traversal.positive right) =
      Lifted.compose (Lifted.positiveTurn first.source.traversal.positive image)
        (Lifted.integerTurns first.source.traversal.positive
          (Direction.carry first.source.traversal.positive left right)) := by
    rewrite [Lifted.compose_integerTurns]
    apply Lifted.ext
    · exact reading.symm
    · change 0 + 0 + Direction.carry first.source.traversal.positive left right =
        0 + Direction.carry first.source.traversal.positive left right
      omega0
  have initialLifts := canonical _ _ _ firstEndpoint.1
  have terminalLifts := canonical _ _ _ lastEndpoint.1
  rewrite [sameDirection] at terminalLifts
  let initialCarry := Direction.carry first.source.traversal.positive firstFixed.direction first.initial.direction
  let finalCarry := Direction.carry first.source.traversal.positive firstFixed.direction first.terminal.direction
  have total : finalCarry + first.crossings = second.traversal.crossings + initialCarry := by
    dsimp only [initialCarry, finalCarry]
    omega0
  have turn : first.turn = second.traversal.turn := by
    apply Lifted.compose_left_cancel
      (Lifted.compose (Lifted.positiveTurn first.source.traversal.positive firstFixed.direction)
        (Lifted.positiveTurn first.source.traversal.positive first.initial.direction))
    calc
      _ = Lifted.compose (Lifted.positiveTurn first.source.traversal.positive firstFixed.direction)
          (Lifted.compose (Lifted.positiveTurn first.source.traversal.positive first.initial.direction)
            first.turn) := Lifted.compose_assoc _ _ _
      _ = Lifted.compose
          (Lifted.compose (Lifted.positiveTurn first.source.traversal.positive firstFixed.direction)
            (Lifted.positiveTurn first.source.traversal.positive first.terminal.direction))
          (Lifted.integerTurns first.source.traversal.positive first.crossings) := by
        rewrite [first.initial_compose_turn, Lifted.compose_assoc]
        rfl
      _ = Lifted.compose (Lifted.positiveTurn first.source.traversal.positive second.traversal.terminal.direction)
          (Lifted.integerTurns first.source.traversal.positive (second.traversal.crossings + initialCarry)) := by
        rewrite [terminalLifts, Lifted.compose_assoc, Lifted.integerTurns_compose, total]
        rfl
      _ = Lifted.compose
          (Lifted.compose (Lifted.positiveTurn first.source.traversal.positive second.traversal.initial.direction)
            second.traversal.turn) (Lifted.integerTurns first.source.traversal.positive initialCarry) := by
        rewrite [second.traversal.initial_compose_turn, Lifted.compose_assoc, Lifted.integerTurns_compose]
        rfl
      _ = _ := by
        rewrite [initialLifts]
        exact (Lifted.compose_assoc _ _ _).trans
          ((congrArg (Lifted.compose
            (Lifted.positiveTurn first.source.traversal.positive second.traversal.initial.direction))
            (Lifted.compose_comm second.traversal.turn
              (Lifted.integerTurns first.source.traversal.positive initialCarry))).trans
              (Lifted.compose_assoc _ _ _).symm)
  have sourceCount := first.crossings_eq_winding_add_cut
  have targetCount := second.crossings_eq_winding_add_cut
  have winding := congrArg Lifted.winding turn
  exact ⟨turn.symm, by omega0, raw⟩

end Reflected

namespace Comparison

open Purelib.Geometry.Rational.Plane
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Rational.CauchyIndex
open Purelib.Data.Rat.Sign.Typed.Compatibility (ofCoordinate_mul_pos_left)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)

open Purelib.Polynomial.Dense.Rational.Substitution.Affine (subst subst_eval)

/-- Original normalized phase data derives the reflected product without constructing a phase comparison. -/
private theorem reflected_product_of_phase
    {parameter : Rational} {phaseEdge sourceEdge imageEdge : PolynomialEdge}
    (source : Comparison sourceEdge parameter) (image : Comparison imageEdge parameter)
    (phaseBounds : Interval.Bounds)
    (phaseClearance : Clearance.Pair.Basic.Certificate phaseEdge.realPart phaseEdge.imagPart phaseBounds)
    (phaseInitial : Sample phaseEdge parameter phaseBounds.lower)
    (phaseTerminal : Sample phaseEdge parameter phaseBounds.upper)
    (phaseTurn : Lifted parameter) (phaseCount : Int)
    (phaseStart : phaseBounds.lower = phaseEdge.start) (phaseStop : phaseBounds.upper = phaseEdge.stop)
    (phaseRaw : phaseEdge.doubledWinding = quarterPhase phaseEdge phaseBounds.upper -
      quarterPhase phaseEdge phaseBounds.lower + 4 * phaseCount)
    (phaseReading : Lifted.compose (Lifted.positiveTurn image.traversal.positive phaseInitial.direction) phaseTurn =
      Lifted.compose (Lifted.positiveTurn image.traversal.positive phaseTerminal.direction)
        (Lifted.integerTurns image.traversal.positive phaseCount))
    (interval : phaseBounds = image.interval)
    (proper : image.interval.lower < image.interval.upper) (origin : Rational)
    (initial : origin - image.interval.lower = source.interval.upper)
    (terminal : origin - image.interval.upper = source.interval.lower)
    (factor : Rational → Rational) (positive : ∀ time, image.interval.Contains time → 0 < factor time)
    (actual : ∀ time, image.interval.Contains time → value imageEdge parameter time =
      Pair.scale (factor time) (value phaseEdge parameter time * value sourceEdge parameter (origin - time))) :
    image.traversal.turn = Lifted.compose phaseTurn source.traversal.turn.inverse ∧
      image.traversal.crossings = phaseCount - source.traversal.crossings +
        Direction.carry image.traversal.positive phaseTerminal.direction source.traversal.initial.direction -
        Direction.carry image.traversal.positive phaseInitial.direction source.traversal.terminal.direction ∧
      imageEdge.doubledWinding = phaseEdge.doubledWinding - sourceEdge.doubledWinding -
        (Sign.Jump.signJump 1 (imageEdge.imagPart.eval image.interval.lower *
          (phaseEdge.imagPart.eval image.interval.lower * sourceEdge.imagPart.eval source.interval.upper)) : Int) +
        Sign.Jump.signJump 1 (imageEdge.imagPart.eval image.interval.upper *
          (phaseEdge.imagPart.eval image.interval.upper * sourceEdge.imagPart.eval source.interval.lower)) := by
  let real := subst sourceEdge.realPart origin (-1)
  let imaginary := subst sourceEdge.imagPart origin (-1)
  have reflectedTime (time : Rational) : origin + (-1 : Rational) * time = origin - time := by ring1
  have realValue (time : Rational) : real.eval time = sourceEdge.realPart.eval (origin - time) :=
    (subst_eval sourceEdge.realPart origin (-1) time).trans (congrArg sourceEdge.realPart.eval (reflectedTime time))
  have imaginaryValue (time : Rational) : imaginary.eval time = sourceEdge.imagPart.eval (origin - time) :=
    (subst_eval sourceEdge.imagPart origin (-1) time).trans (congrArg sourceEdge.imagPart.eval (reflectedTime time))
  have reflectedInside (time : Rational) (inside : image.interval.Contains time) :
      source.interval.Contains (origin - time) :=
    ⟨terminal.symm.trans_le (Arithmetic.sub_le_sub_left_direct inside.2 origin),
      (Arithmetic.sub_le_sub_left_direct inside.1 origin).trans_eq initial⟩
  let sourceClearance := source.retained_clearance
  let reflectedClearance : Clearance.Pair.Basic.Certificate real imaginary image.interval :=
    ⟨sourceClearance.bound, sourceClearance.positive, by
      intro time inside
      rewrite [realValue, imaginaryValue]
      exact sourceClearance.lower _ (reflectedInside time inside)⟩
  let rootPhaseClearance : Clearance.Pair.Basic.Certificate phaseEdge.realPart phaseEdge.imagPart image.interval :=
    interval ▸ phaseClearance
  let imageClearance := image.retained_clearance
  have scalarReal (time : Rational) (inside : image.interval.Contains time) :
      imageEdge.realPart.eval time = factor time *
        (phaseEdge.realPart.eval time * real.eval time -
          parameter * phaseEdge.imagPart.eval time * imaginary.eval time) := by
    rewrite [realValue, imaginaryValue]
    exact congrArg Pair.re (actual time inside)
  have scalarImaginary (time : Rational) (inside : image.interval.Contains time) :
      imageEdge.imagPart.eval time = factor time *
        (phaseEdge.realPart.eval time * imaginary.eval time +
          phaseEdge.imagPart.eval time * real.eval time) := by
    rewrite [realValue, imaginaryValue]
    exact congrArg Pair.im (actual time inside)
  have product := Comparison.Basic.auxiliaryProductFormula_of_positive_parameter parameter image.traversal.positive
    proper rootPhaseClearance reflectedClearance imageClearance factor positive scalarReal scalarImaginary
  have reflectedIndex := Dense.Rational.CauchyIndex.Affine.cauchyIndex2_affine
    sourceEdge.realPart sourceEdge.imagPart origin (-1) image.interval.lower image.interval.upper (by decide)
  change Basic.Sturm.cauchyIndex2 real imaginary image.interval.lower image.interval.upper = _ at reflectedIndex
  rewrite [reflectedTime, reflectedTime, initial, terminal,
    Basic.cauchyIndex2_reverse sourceEdge.realPart sourceEdge.imagPart] at reflectedIndex
  have lower := congrArg Interval.Bounds.lower interval
  have upper := congrArg Interval.Bounds.upper interval
  have raw : imageEdge.doubledWinding = phaseEdge.doubledWinding - sourceEdge.doubledWinding -
      (Sign.Jump.signJump 1 (imageEdge.imagPart.eval image.interval.lower *
        (phaseEdge.imagPart.eval image.interval.lower * sourceEdge.imagPart.eval source.interval.upper)) : Int) +
      Sign.Jump.signJump 1 (imageEdge.imagPart.eval image.interval.upper *
        (phaseEdge.imagPart.eval image.interval.upper * sourceEdge.imagPart.eval source.interval.lower)) := by
    dsimp only [Product.Basic.AuxiliaryProductFormula, Product.Basic.auxiliaryEndpointCorrection2] at product
    rewrite [reflectedIndex, imaginaryValue, imaginaryValue, initial, terminal] at product
    dsimp only [PolynomialEdge.doubledWinding]
    rewrite [← phaseStart, ← phaseStop, lower, upper,
      ← source.start_eq, ← source.stop_eq, ← image.start_eq, ← image.stop_eq]
    exact product.trans (by ring1)
  have firstEndpoint := quadratic_product_endpoint image.traversal.positive phaseInitial
    source.traversal.terminal image.traversal.initial (factor image.interval.lower)
    (positive _ ⟨Basic.le_refl _, image.interval.valid⟩) (by
      rewrite [lower, ← initial]
      exact actual _ ⟨Basic.le_refl _, image.interval.valid⟩)
  have lastEndpoint := quadratic_product_endpoint image.traversal.positive phaseTerminal
    source.traversal.initial image.traversal.terminal (factor image.interval.upper)
    (positive _ ⟨image.interval.valid, Basic.le_refl _⟩) (by
      rewrite [upper, ← terminal]
      exact actual _ ⟨image.interval.valid, Basic.le_refl _⟩)
  have firstCorrection := firstEndpoint.2
  have lastCorrection := lastEndpoint.2
  dsimp only [value] at firstCorrection lastCorrection
  conv_lhs at firstCorrection => rewrite [lower]
  conv_lhs at lastCorrection => rewrite [upper]
  have rawCounts := raw
  rewrite [phaseRaw, source.raw_eq, image.raw_eq, lower, upper, ← source.start_eq,
    ← source.stop_eq, ← image.start_eq, ← image.stop_eq] at rawCounts
  have count : image.traversal.crossings = phaseCount - source.traversal.crossings +
      Direction.carry image.traversal.positive phaseTerminal.direction source.traversal.initial.direction -
      Direction.carry image.traversal.positive
        phaseInitial.direction source.traversal.terminal.direction := by
    omega0
  have canonical (first last result : Direction parameter)
      (reading : result = Direction.multiply image.traversal.positive first last) :
      Lifted.compose (Lifted.positiveTurn image.traversal.positive first)
        (Lifted.positiveTurn image.traversal.positive last) =
      Lifted.compose (Lifted.positiveTurn image.traversal.positive result)
        (Lifted.integerTurns image.traversal.positive (Direction.carry image.traversal.positive first last)) := by
    rewrite [Lifted.compose_integerTurns]
    apply Lifted.ext
    · exact reading.symm
    · change 0 + 0 + Direction.carry image.traversal.positive first last =
        0 + Direction.carry image.traversal.positive first last
      omega0
  have initialLifts := canonical _ _ _ firstEndpoint.1
  have terminalLifts := canonical _ _ _ lastEndpoint.1
  have reversedSource :
      Lifted.compose (Lifted.positiveTurn image.traversal.positive source.traversal.terminal.direction)
        source.traversal.turn.inverse =
      Lifted.compose (Lifted.positiveTurn image.traversal.positive source.traversal.initial.direction)
        (Lifted.integerTurns image.traversal.positive (-source.traversal.crossings)) := by
    apply Lifted.compose_right_cancel _ _ (Lifted.integerTurns image.traversal.positive source.traversal.crossings)
    calc
      _ = Lifted.compose
          (Lifted.compose (Lifted.positiveTurn image.traversal.positive source.traversal.terminal.direction)
            (Lifted.integerTurns image.traversal.positive source.traversal.crossings))
          source.traversal.turn.inverse := by
        rewrite [Lifted.compose_assoc, Lifted.compose_comm source.traversal.turn.inverse,
          ← Lifted.compose_assoc]
        rfl
      _ = Lifted.positiveTurn image.traversal.positive source.traversal.initial.direction := by
        rewrite [← source.traversal.initial_compose_turn, Lifted.compose_assoc,
          Lifted.compose_inverse, Lifted.compose_zero]
        rfl
      _ = _ := by
        rewrite [Lifted.compose_assoc, Lifted.integerTurns_compose,
          Purelib.Data.Int.Arithmetic.neg_add_cancel]
        exact (Lifted.compose_zero image.traversal.positive
          (Lifted.positiveTurn image.traversal.positive source.traversal.initial.direction)).symm
  let initialCarry := Direction.carry image.traversal.positive
    phaseInitial.direction source.traversal.terminal.direction
  let finalCarry := Direction.carry image.traversal.positive
    phaseTerminal.direction source.traversal.initial.direction
  have total : finalCarry + (phaseCount + -source.traversal.crossings) =
      image.traversal.crossings + initialCarry := by
    dsimp only [initialCarry, finalCarry]
    omega0
  have turn : Lifted.compose phaseTurn source.traversal.turn.inverse = image.traversal.turn := by
    apply Lifted.compose_left_cancel
      (Lifted.compose (Lifted.positiveTurn image.traversal.positive phaseInitial.direction)
        (Lifted.positiveTurn image.traversal.positive source.traversal.terminal.direction))
    calc
      _ = Lifted.compose
          (Lifted.compose (Lifted.positiveTurn image.traversal.positive phaseInitial.direction)
            phaseTurn)
          (Lifted.compose (Lifted.positiveTurn image.traversal.positive source.traversal.terminal.direction)
            source.traversal.turn.inverse) := Lifted.compose_interchange _ _ _ _
      _ = Lifted.compose
          (Lifted.compose (Lifted.positiveTurn image.traversal.positive phaseTerminal.direction)
            (Lifted.integerTurns image.traversal.positive phaseCount))
          (Lifted.compose (Lifted.positiveTurn image.traversal.positive source.traversal.initial.direction)
            (Lifted.integerTurns image.traversal.positive (-source.traversal.crossings))) :=
        congrArg₂ Lifted.compose phaseReading reversedSource
      _ = Lifted.compose
          (Lifted.compose (Lifted.positiveTurn image.traversal.positive phaseTerminal.direction)
            (Lifted.positiveTurn image.traversal.positive source.traversal.initial.direction))
          (Lifted.integerTurns image.traversal.positive
            (phaseCount + -source.traversal.crossings)) := by
        rewrite [Lifted.compose_interchange, Lifted.integerTurns_compose]
        rfl
      _ = Lifted.compose (Lifted.positiveTurn image.traversal.positive image.traversal.terminal.direction)
          (Lifted.integerTurns image.traversal.positive (image.traversal.crossings + initialCarry)) := by
        rewrite [terminalLifts, Lifted.compose_assoc, Lifted.integerTurns_compose, total]
        rfl
      _ = Lifted.compose
          (Lifted.compose (Lifted.positiveTurn image.traversal.positive image.traversal.initial.direction)
            image.traversal.turn) (Lifted.integerTurns image.traversal.positive initialCarry) := by
        rewrite [image.traversal.initial_compose_turn, Lifted.compose_assoc, Lifted.integerTurns_compose]
        rfl
      _ = _ := by
        rewrite [initialLifts]
        exact (Lifted.compose_assoc _ _ _).trans
          ((congrArg (Lifted.compose
            (Lifted.positiveTurn image.traversal.positive image.traversal.initial.direction))
            (Lifted.compose_comm image.traversal.turn
              (Lifted.integerTurns image.traversal.positive initialCarry))).trans
                (Lifted.compose_assoc _ _ _).symm)
  exact ⟨turn.symm, count, raw⟩

/-- A true reflected product derives three original scans' complete signed turns and both product carries.

The transition phase may vary and retain any full winding. Affine
substitution transports the original source's finite raw index through the
actual reflection, while the weighted product formula retains both other
scans and their endpoint normalizations. No reflected comparison or scanner
is constructed, and no source, phase or output count is assumed.
-/
theorem reflected_product_readings {parameter : Rational} {phaseEdge sourceEdge imageEdge : PolynomialEdge}
    (phase : Comparison phaseEdge parameter) (source : Comparison sourceEdge parameter)
    (image : Comparison imageEdge parameter) (interval : phase.interval = image.interval)
    (proper : image.interval.lower < image.interval.upper) (origin : Rational)
    (initial : origin - image.interval.lower = source.interval.upper)
    (terminal : origin - image.interval.upper = source.interval.lower)
    (factor : Rational → Rational) (positive : ∀ time, image.interval.Contains time → 0 < factor time)
    (actual : ∀ time, image.interval.Contains time → value imageEdge parameter time =
      Pair.scale (factor time) (value phaseEdge parameter time * value sourceEdge parameter (origin - time))) :
    image.traversal.turn = Lifted.compose phase.traversal.turn source.traversal.turn.inverse ∧
      image.traversal.crossings = phase.traversal.crossings - source.traversal.crossings +
        Direction.carry image.traversal.positive phase.traversal.terminal.direction source.traversal.initial.direction -
        Direction.carry image.traversal.positive phase.traversal.initial.direction source.traversal.terminal.direction ∧
      imageEdge.doubledWinding = phaseEdge.doubledWinding - sourceEdge.doubledWinding -
        (Sign.Jump.signJump 1 (imageEdge.imagPart.eval image.interval.lower *
          (phaseEdge.imagPart.eval image.interval.lower * sourceEdge.imagPart.eval source.interval.upper)) : Int) +
        Sign.Jump.signJump 1 (imageEdge.imagPart.eval image.interval.upper *
          (phaseEdge.imagPart.eval image.interval.upper * sourceEdge.imagPart.eval source.interval.lower)) := by
  have raw := phase.raw_eq
  rewrite [← phase.start_eq, ← phase.stop_eq] at raw
  exact reflected_product_of_phase source image phase.interval phase.retained_clearance
    phase.traversal.initial phase.traversal.terminal phase.traversal.turn phase.traversal.crossings
    phase.start_eq phase.stop_eq raw phase.traversal.initial_compose_turn
    interval proper origin initial terminal factor positive actual

/-- A fixed nonzero phase and genuine reflection identify two original scans' inverse turns and complete cut correction.

The original intervals meet the actual reflected endpoints. Both supplied
scans and their normalized samples remain unchanged. Constant coefficient
clearance and exact one-step raw normalization specialize the reflected
product proof without creating a factor or reflected comparison.
-/
theorem reflected_similarity_readings {parameter : Rational} {sourceEdge imageEdge : PolynomialEdge}
    (source : Comparison sourceEdge parameter) (image : Comparison imageEdge parameter)
    (proper : image.interval.lower < image.interval.upper) (origin : Rational)
    (initial : origin - image.interval.lower = source.interval.upper)
    (terminal : origin - image.interval.upper = source.interval.lower)
    (phase : Pair Rational parameter) (phaseNonzero : phase ≠ 0)
    (factor : Rational → Rational) (positive : ∀ time, image.interval.Contains time → 0 < factor time)
    (actual : ∀ time, image.interval.Contains time → value imageEdge parameter time =
      Pair.scale (factor time) (phase * value sourceEdge parameter (origin - time))) :
    image.traversal.turn = source.traversal.turn.inverse ∧
      image.traversal.crossings + source.traversal.crossings =
        Direction.branchCarry image.traversal.initial.direction image.traversal.terminal.direction +
          Direction.branchCarry source.traversal.initial.direction source.traversal.terminal.direction -
            Direction.branchCarry source.traversal.turn.direction Direction.one ∧
      imageEdge.doubledWinding = -sourceEdge.doubledWinding -
        (Sign.Jump.signJump 1 (imageEdge.imagPart.eval image.interval.lower *
          (phase.im * sourceEdge.imagPart.eval source.interval.upper)) : Int) +
        Sign.Jump.signJump 1 (imageEdge.imagPart.eval image.interval.upper *
          (phase.im * sourceEdge.imagPart.eval source.interval.lower)) := by
  let fixed : PolynomialEdge := ⟨DensePolynomial.constant phase.re,
    DensePolynomial.constant phase.im, image.interval.lower, image.interval.upper⟩
  have fixedValue (time : Rational) : value fixed parameter time = phase := by
    apply Pair.ext
    all_goals
      dsimp only [value, fixed]
      rewrite [DensePolynomial.eval_constant]
      rfl
  have fixedNorm : 0 < phase.re ^ 2 + phase.im ^ 2 := by
    by_cases realZero : phase.re = 0
    · have imaginaryNonzero : phase.im ≠ 0 := by
        intro imaginaryZero
        exact phaseNonzero (Pair.ext realZero imaginaryZero)
      exact (Arithmetic.add_pos_of_pos_of_nonneg_direct
        (Arithmetic.exact_rational_sq_pos imaginaryNonzero) (Arithmetic.sq_nonneg_direct phase.re)).trans_eq
          (Fraction.Field.add_comm _ _)
    · exact Arithmetic.add_pos_of_pos_of_nonneg_direct
        (Arithmetic.exact_rational_sq_pos realZero) (Arithmetic.sq_nonneg_direct phase.im)
  let clearance : Clearance.Pair.Basic.Certificate fixed.realPart fixed.imagPart image.interval :=
    ⟨phase.re ^ 2 + phase.im ^ 2, fixedNorm, by
      intro time _
      dsimp only [fixed]
      rewrite [DensePolynomial.eval_constant, DensePolynomial.eval_constant]
      exact Basic.le_refl _⟩
  let firstFixed : Sample fixed parameter image.interval.lower :=
    Sample.ofNonzero fixed parameter image.interval.lower (by rewrite [fixedValue]; exact phaseNonzero)
  let lastFixed : Sample fixed parameter image.interval.upper :=
    firstFixed.ofScale 1 (by decide) (by rewrite [fixedValue, fixedValue, Pair.scale_one]; rfl)
  have sameDirection : lastFixed.direction = firstFixed.direction :=
    firstFixed.ofScale_direction 1 (by decide) _
  have phases : quarterPhase fixed image.interval.upper = quarterPhase fixed image.interval.lower := by
    dsimp only [quarterPhase, fixed]
    simp only [DensePolynomial.eval_constant, -eq_self, -iff_self]
    rfl
  have index : fixed.doubledWinding = 0 := Basic.cauchyIndex2_constants phase.re phase.im _ _
  have raw : fixed.doubledWinding = quarterPhase fixed image.interval.upper -
      quarterPhase fixed image.interval.lower + 4 * (0 : Int) := by
    rewrite [index, phases]
    ring1
  have reading : Lifted.compose (Lifted.positiveTurn image.traversal.positive firstFixed.direction)
      (Lifted.zero image.traversal.positive) =
      Lifted.compose (Lifted.positiveTurn image.traversal.positive lastFixed.direction)
        (Lifted.integerTurns image.traversal.positive 0) := by
    rewrite [sameDirection]
    rfl
  have completed := reflected_product_of_phase source image image.interval clearance firstFixed lastFixed
    (Lifted.zero image.traversal.positive) 0 rfl rfl raw reading rfl proper origin initial terminal
    factor positive (by
      intro time inside
      rewrite [fixedValue]
      exact actual time inside)
  have turn : image.traversal.turn = source.traversal.turn.inverse :=
    completed.1.trans (Lifted.zero_compose image.traversal.positive source.traversal.turn.inverse)
  have rawResult := completed.2.2
  rewrite [index] at rawResult
  dsimp only [fixed] at rawResult
  simp only [DensePolynomial.eval_constant, -eq_self, -iff_self] at rawResult
  have sourceCount := source.crossings_eq_winding_add_cut
  have imageCount := image.crossings_eq_winding_add_cut
  have winding := congrArg Lifted.winding turn
  change image.traversal.turn.winding = -source.traversal.turn.winding -
    Direction.branchCarry source.traversal.turn.direction Direction.one at winding
  exact ⟨turn, by omega0, rawResult.trans (by ring1)⟩

/-- Same-time conjugate geometry transports two original scans with their full signed inverse and cut readings.

Both original covers, endpoint samples, positive quadratic parameter and
raw indices remain supplied. Positive whole-path clearing and a fixed
nonzero phase derive a constant norm-product identity. Its finite Cauchy
product proof uses no third comparison or scanner; all endpoint carries
and signed raw corrections are retained.
-/
theorem conjugate_similarity_readings {parameter : Rational} {sourceEdge imageEdge : PolynomialEdge}
    (source : Comparison sourceEdge parameter) (image : Comparison imageEdge parameter)
    (interval : image.interval = source.interval) (proper : source.interval.lower < source.interval.upper)
    (phase : Pair Rational parameter) (phaseNonzero : phase ≠ 0) (factor : Rational → Rational)
    (positive : ∀ time, source.interval.Contains time → 0 < factor time)
    (actual : ∀ time, source.interval.Contains time → value imageEdge parameter time =
      Pair.scale (factor time) (phase * (value sourceEdge parameter time).conjugate)) :
    image.traversal.turn = source.traversal.turn.inverse ∧
      image.traversal.crossings+source.traversal.crossings =
        Direction.branchCarry image.traversal.initial.direction image.traversal.terminal.direction+
        Direction.branchCarry source.traversal.initial.direction source.traversal.terminal.direction-
        Direction.branchCarry source.traversal.turn.direction Direction.one ∧
      imageEdge.doubledWinding = -sourceEdge.doubledWinding+
        (Sign.Jump.signJump 1 (phase.im*(sourceEdge.imagPart.eval source.interval.lower*
          imageEdge.imagPart.eval source.interval.lower)) : Int)-
        Sign.Jump.signJump 1 (phase.im*(sourceEdge.imagPart.eval source.interval.upper*
          imageEdge.imagPart.eval source.interval.upper)) := by
  let fixed : PolynomialEdge := ⟨DensePolynomial.constant phase.re,DensePolynomial.constant phase.im,
    source.interval.lower,source.interval.upper⟩
  have fixedValue (time : Rational) : value fixed parameter time = phase := by
    apply Pair.ext
    all_goals
      dsimp only [value,fixed]
      rewrite [DensePolynomial.eval_constant]
      rfl
  have fixedNorm : 0 < phase.re^2+phase.im^2 := by
    by_cases realZero : phase.re = 0
    · have imaginaryNonzero : phase.im ≠ 0 := by
        intro imaginaryZero
        exact phaseNonzero (Pair.ext realZero imaginaryZero)
      exact (Arithmetic.add_pos_of_pos_of_nonneg_direct
        (Arithmetic.exact_rational_sq_pos imaginaryNonzero) (Arithmetic.sq_nonneg_direct phase.re)).trans_eq
          (Fraction.Field.add_comm _ _)
    · exact Arithmetic.add_pos_of_pos_of_nonneg_direct
        (Arithmetic.exact_rational_sq_pos realZero) (Arithmetic.sq_nonneg_direct phase.im)
  let fixedClearance : Clearance.Pair.Basic.Certificate fixed.realPart fixed.imagPart source.interval :=
    ⟨phase.re^2+phase.im^2,fixedNorm,by
      intro time _
      dsimp only [fixed]
      rewrite [DensePolynomial.eval_constant,DensePolynomial.eval_constant]
      exact Basic.le_refl _⟩
  let sourceClearance := source.retained_clearance
  let imageClearance : Clearance.Pair.Basic.Certificate imageEdge.realPart imageEdge.imagPart source.interval :=
    interval ▸ image.retained_clearance
  have normPositive (time : Rational) (inside : source.interval.Contains time) :
      0 < (value sourceEdge parameter time).norm :=
    Pair.norm_pos source.traversal.positive _ (Path.value_ne_zero source.traversal.cover parameter inside)
  let scalar := fun time => factor time*(value sourceEdge parameter time).norm
  have scalarPositive (time : Rational) (inside : source.interval.Contains time) : 0 < scalar time :=
    Arithmetic.mul_pos_direct (positive time inside) (normPositive time inside)
  have constantProduct (time : Rational) (inside : source.interval.Contains time) :
      value sourceEdge parameter time*value imageEdge parameter time = Pair.scale (scalar time) phase := by
    rewrite [actual time inside]
    apply Pair.ext
    all_goals
      dsimp only [Pair.mul_re,Pair.mul_im,Pair.conjugate,Pair.scale,scalar,Pair.norm]
      ring1
  let payment := fun time => (scalar time)⁻¹
  have paymentPositive (time : Rational) (inside : source.interval.Contains time) : 0 < payment time :=
    Fraction.Order.Field.inv_pos_direct (scalarPositive time inside)
  have productValue (time : Rational) (inside : source.interval.Contains time) :
      value fixed parameter time = Pair.scale (payment time)
        (value sourceEdge parameter time*value imageEdge parameter time) := by
    rewrite [fixedValue,constantProduct time inside,Pair.scale_scale]
    rewrite [Fraction.Field.inv_mul_cancel (scalar time) (scalarPositive time inside).ne',Pair.scale_one]
    rfl
  have scalarReal (time : Rational) (inside : source.interval.Contains time) :
      fixed.realPart.eval time = payment time*
        (sourceEdge.realPart.eval time*imageEdge.realPart.eval time-
          parameter*sourceEdge.imagPart.eval time*imageEdge.imagPart.eval time) :=
    congrArg Pair.re (productValue time inside)
  have scalarImaginary (time : Rational) (inside : source.interval.Contains time) :
      fixed.imagPart.eval time = payment time*
        (sourceEdge.realPart.eval time*imageEdge.imagPart.eval time+
          sourceEdge.imagPart.eval time*imageEdge.realPart.eval time) :=
    congrArg Pair.im (productValue time inside)
  have product := Comparison.Basic.auxiliaryProductFormula_of_positive_parameter parameter source.traversal.positive
    proper sourceClearance imageClearance fixedClearance payment paymentPositive scalarReal scalarImaginary
  have fixedIndex : Basic.Sturm.cauchyIndex2 fixed.realPart fixed.imagPart
      source.interval.lower source.interval.upper = 0 := Basic.cauchyIndex2_constants phase.re phase.im _ _
  have lower := congrArg Interval.Bounds.lower interval
  have upper := congrArg Interval.Bounds.upper interval
  have raw : imageEdge.doubledWinding = -sourceEdge.doubledWinding+
      (Sign.Jump.signJump 1 (phase.im*(sourceEdge.imagPart.eval source.interval.lower*
        imageEdge.imagPart.eval source.interval.lower)) : Int)-
      Sign.Jump.signJump 1 (phase.im*(sourceEdge.imagPart.eval source.interval.upper*
        imageEdge.imagPart.eval source.interval.upper)) := by
    dsimp only [Product.Basic.AuxiliaryProductFormula,Product.Basic.auxiliaryEndpointCorrection2] at product
    rewrite [fixedIndex] at product
    dsimp only [fixed] at product
    simp only [DensePolynomial.eval_constant,-eq_self,-iff_self] at product
    dsimp only [PolynomialEdge.doubledWinding]
    rewrite [← source.start_eq,← source.stop_eq,← image.start_eq,← image.stop_eq,lower,upper]
    omega0
  let firstFixed : Sample fixed parameter source.interval.lower :=
    Sample.ofNonzero fixed parameter source.interval.lower (by rewrite [fixedValue]; exact phaseNonzero)
  let lastFixed : Sample fixed parameter source.interval.upper :=
    firstFixed.ofScale 1 (by decide) (by rewrite [fixedValue,fixedValue,Pair.scale_one]; rfl)
  have sameDirection : lastFixed.direction = firstFixed.direction := firstFixed.ofScale_direction 1 (by decide) _
  have firstEndpoint := quadratic_product_endpoint source.traversal.positive source.traversal.initial
    image.traversal.initial firstFixed (payment source.interval.lower)
    (paymentPositive _ ⟨Basic.le_refl _,source.interval.valid⟩) (by
      rewrite [lower]
      exact productValue _ ⟨Basic.le_refl _,source.interval.valid⟩)
  have lastEndpoint := quadratic_product_endpoint source.traversal.positive source.traversal.terminal
    image.traversal.terminal lastFixed (payment source.interval.upper)
    (paymentPositive _ ⟨source.interval.valid,Basic.le_refl _⟩) (by
      rewrite [upper]
      exact productValue _ ⟨source.interval.valid,Basic.le_refl _⟩)
  have firstCorrection := firstEndpoint.2
  have lastCorrection := lastEndpoint.2
  have fixedPhases : quarterPhase fixed source.interval.upper = quarterPhase fixed source.interval.lower := by
    dsimp only [quarterPhase,fixed]
    simp only [DensePolynomial.eval_constant,-eq_self,-iff_self]
    rfl
  rewrite [fixedPhases] at lastCorrection
  dsimp only [value] at firstCorrection lastCorrection
  conv_lhs at firstCorrection => rewrite [lower]
  conv_lhs at lastCorrection => rewrite [upper]
  dsimp only [fixed] at firstCorrection lastCorrection
  simp only [DensePolynomial.eval_constant,-eq_self,-iff_self] at firstCorrection lastCorrection
  have counts := raw
  rewrite [source.raw_eq,image.raw_eq,← source.start_eq,← source.stop_eq,
    ← image.start_eq,← image.stop_eq,lower,upper] at counts
  have count : source.traversal.crossings+image.traversal.crossings =
      Direction.carry source.traversal.positive source.traversal.initial.direction image.traversal.initial.direction-
        Direction.carry source.traversal.positive source.traversal.terminal.direction
          image.traversal.terminal.direction := by omega0
  have initialLifts := product_branches source.traversal.positive _ _ _ firstEndpoint.1
  have terminalLifts := product_branches source.traversal.positive _ _ _ lastEndpoint.1
  rewrite [sameDirection] at terminalLifts
  let initialCarry := Direction.carry source.traversal.positive
    source.traversal.initial.direction image.traversal.initial.direction
  let finalCarry := Direction.carry source.traversal.positive
    source.traversal.terminal.direction image.traversal.terminal.direction
  have total : finalCarry+(source.traversal.crossings+image.traversal.crossings) = initialCarry := by
    dsimp only [initialCarry,finalCarry]
    omega0
  let original := Lifted.compose (Lifted.positiveTurn source.traversal.positive source.traversal.initial.direction)
    (Lifted.positiveTurn source.traversal.positive image.traversal.initial.direction)
  have productZero : Lifted.compose source.traversal.turn image.traversal.turn =
      Lifted.zero source.traversal.positive := by
    apply Lifted.compose_left_cancel original
    calc
      _ = Lifted.compose
          (Lifted.compose (Lifted.positiveTurn source.traversal.positive source.traversal.initial.direction)
            source.traversal.turn)
          (Lifted.compose (Lifted.positiveTurn source.traversal.positive image.traversal.initial.direction)
            image.traversal.turn) := Lifted.compose_interchange _ _ _ _
      _ = Lifted.compose
          (Lifted.compose (Lifted.positiveTurn source.traversal.positive source.traversal.terminal.direction)
            (Lifted.integerTurns source.traversal.positive source.traversal.crossings))
          (Lifted.compose (Lifted.positiveTurn source.traversal.positive image.traversal.terminal.direction)
            (Lifted.integerTurns source.traversal.positive image.traversal.crossings)) :=
        congrArg₂ Lifted.compose source.traversal.initial_compose_turn image.traversal.initial_compose_turn
      _ = Lifted.compose
          (Lifted.compose (Lifted.positiveTurn source.traversal.positive source.traversal.terminal.direction)
            (Lifted.positiveTurn source.traversal.positive image.traversal.terminal.direction))
          (Lifted.integerTurns source.traversal.positive
            (source.traversal.crossings+image.traversal.crossings)) := by
        rewrite [Lifted.compose_interchange,Lifted.integerTurns_compose]
        rfl
      _ = Lifted.compose (Lifted.positiveTurn source.traversal.positive firstFixed.direction)
          (Lifted.integerTurns source.traversal.positive initialCarry) := by
        rewrite [terminalLifts,Lifted.compose_assoc,Lifted.integerTurns_compose,total]
        rfl
      _ = original := initialLifts.symm
      _ = _ := (Lifted.compose_zero source.traversal.positive original).symm
  have turn : image.traversal.turn = source.traversal.turn.inverse := by
    apply Lifted.compose_left_cancel source.traversal.turn
    exact productZero.trans (Lifted.compose_inverse source.traversal.turn).symm
  have sourceCount := source.crossings_eq_winding_add_cut
  have imageCount := image.crossings_eq_winding_add_cut
  have winding := congrArg Lifted.winding turn
  change image.traversal.turn.winding = -source.traversal.turn.winding-
    Direction.branchCarry source.traversal.turn.direction Direction.one at winding
  exact ⟨turn,by omega0,raw⟩

/-- Same-time conjugate similarity compares an original source with its reflected target.

The target retains its actual endpoint samples, raw index and crossings on
the reflected certificate's cover. The signed inverse turn and both endpoint
cut corrections follow from the same finite product identity.
-/
theorem conjugate_reflected_readings {parameter : Rational} {ownerEdge sourceEdge imageEdge : PolynomialEdge}
    (source : Comparison sourceEdge parameter) (image : Reflected ownerEdge imageEdge parameter)
    (interval : image.source.interval = source.interval) (proper : source.interval.lower < source.interval.upper)
    (phase : Pair Rational parameter) (phaseNonzero : phase ≠ 0) (factor : Rational → Rational)
    (positive : ∀ time, source.interval.Contains time → 0 < factor time)
    (actual : ∀ time, source.interval.Contains time → value imageEdge parameter time =
      Pair.scale (factor time) (phase * (value sourceEdge parameter time).conjugate)) :
    image.turn = source.traversal.turn.inverse ∧
      image.crossings+source.traversal.crossings =
        Direction.branchCarry image.initial.direction image.terminal.direction+
        Direction.branchCarry source.traversal.initial.direction source.traversal.terminal.direction-
        Direction.branchCarry source.traversal.turn.direction Direction.one ∧
      imageEdge.doubledWinding = -sourceEdge.doubledWinding+
        (Sign.Jump.signJump 1 (phase.im*(sourceEdge.imagPart.eval source.interval.lower*
          imageEdge.imagPart.eval source.interval.lower)) : Int)-
        Sign.Jump.signJump 1 (phase.im*(sourceEdge.imagPart.eval source.interval.upper*
          imageEdge.imagPart.eval source.interval.upper)) := by
  let fixed : PolynomialEdge := ⟨DensePolynomial.constant phase.re,DensePolynomial.constant phase.im,
    source.interval.lower,source.interval.upper⟩
  have fixedValue (time : Rational) : value fixed parameter time = phase := by
    apply Pair.ext
    all_goals
      dsimp only [value,fixed]
      rewrite [DensePolynomial.eval_constant]
      rfl
  have fixedNorm : 0 < phase.re^2+phase.im^2 := by
    by_cases realZero : phase.re = 0
    · have imaginaryNonzero : phase.im ≠ 0 := by
        intro imaginaryZero
        exact phaseNonzero (Pair.ext realZero imaginaryZero)
      exact (Arithmetic.add_pos_of_pos_of_nonneg_direct
        (Arithmetic.exact_rational_sq_pos imaginaryNonzero) (Arithmetic.sq_nonneg_direct phase.re)).trans_eq
          (Fraction.Field.add_comm _ _)
    · exact Arithmetic.add_pos_of_pos_of_nonneg_direct
        (Arithmetic.exact_rational_sq_pos realZero) (Arithmetic.sq_nonneg_direct phase.im)
  let fixedClearance : Clearance.Pair.Basic.Certificate fixed.realPart fixed.imagPart source.interval :=
    ⟨phase.re^2+phase.im^2,fixedNorm,by
      intro time _
      dsimp only [fixed]
      rewrite [DensePolynomial.eval_constant,DensePolynomial.eval_constant]
      exact Basic.le_refl _⟩
  let sourceClearance := source.retained_clearance
  let imageClearance : Clearance.Pair.Basic.Certificate imageEdge.realPart imageEdge.imagPart source.interval :=
    interval ▸ image.clearance
  have normPositive (time : Rational) (inside : source.interval.Contains time) :
      0 < (value sourceEdge parameter time).norm :=
    Pair.norm_pos source.traversal.positive _ (Path.value_ne_zero source.traversal.cover parameter inside)
  let scalar := fun time => factor time*(value sourceEdge parameter time).norm
  have scalarPositive (time : Rational) (inside : source.interval.Contains time) : 0 < scalar time :=
    Arithmetic.mul_pos_direct (positive time inside) (normPositive time inside)
  have constantProduct (time : Rational) (inside : source.interval.Contains time) :
      value sourceEdge parameter time*value imageEdge parameter time = Pair.scale (scalar time) phase := by
    rewrite [actual time inside]
    apply Pair.ext
    all_goals
      dsimp only [Pair.mul_re,Pair.mul_im,Pair.conjugate,Pair.scale,scalar,Pair.norm]
      ring1
  let payment := fun time => (scalar time)⁻¹
  have paymentPositive (time : Rational) (inside : source.interval.Contains time) : 0 < payment time :=
    Fraction.Order.Field.inv_pos_direct (scalarPositive time inside)
  have productValue (time : Rational) (inside : source.interval.Contains time) :
      value fixed parameter time = Pair.scale (payment time)
        (value sourceEdge parameter time*value imageEdge parameter time) := by
    rewrite [fixedValue,constantProduct time inside,Pair.scale_scale]
    rewrite [Fraction.Field.inv_mul_cancel (scalar time) (scalarPositive time inside).ne',Pair.scale_one]
    rfl
  have scalarReal (time : Rational) (inside : source.interval.Contains time) :
      fixed.realPart.eval time = payment time*
        (sourceEdge.realPart.eval time*imageEdge.realPart.eval time-
          parameter*sourceEdge.imagPart.eval time*imageEdge.imagPart.eval time) :=
    congrArg Pair.re (productValue time inside)
  have scalarImaginary (time : Rational) (inside : source.interval.Contains time) :
      fixed.imagPart.eval time = payment time*
        (sourceEdge.realPart.eval time*imageEdge.imagPart.eval time+
          sourceEdge.imagPart.eval time*imageEdge.realPart.eval time) :=
    congrArg Pair.im (productValue time inside)
  have product := Comparison.Basic.auxiliaryProductFormula_of_positive_parameter parameter source.traversal.positive
    proper sourceClearance imageClearance fixedClearance payment paymentPositive scalarReal scalarImaginary
  have fixedIndex : Basic.Sturm.cauchyIndex2 fixed.realPart fixed.imagPart
      source.interval.lower source.interval.upper = 0 := Basic.cauchyIndex2_constants phase.re phase.im _ _
  have lower := congrArg Interval.Bounds.lower interval
  have upper := congrArg Interval.Bounds.upper interval
  have raw : imageEdge.doubledWinding = -sourceEdge.doubledWinding+
      (Sign.Jump.signJump 1 (phase.im*(sourceEdge.imagPart.eval source.interval.lower*
        imageEdge.imagPart.eval source.interval.lower)) : Int)-
      Sign.Jump.signJump 1 (phase.im*(sourceEdge.imagPart.eval source.interval.upper*
        imageEdge.imagPart.eval source.interval.upper)) := by
    dsimp only [Product.Basic.AuxiliaryProductFormula,Product.Basic.auxiliaryEndpointCorrection2] at product
    rewrite [fixedIndex] at product
    dsimp only [fixed] at product
    simp only [DensePolynomial.eval_constant,-eq_self,-iff_self] at product
    dsimp only [PolynomialEdge.doubledWinding]
    rewrite [← source.start_eq,← source.stop_eq,← image.start_eq,← image.stop_eq,lower,upper]
    omega0
  let firstFixed : Sample fixed parameter source.interval.lower :=
    Sample.ofNonzero fixed parameter source.interval.lower (by rewrite [fixedValue]; exact phaseNonzero)
  let lastFixed : Sample fixed parameter source.interval.upper :=
    firstFixed.ofScale 1 (by decide) (by rewrite [fixedValue,fixedValue,Pair.scale_one]; rfl)
  have sameDirection : lastFixed.direction = firstFixed.direction := firstFixed.ofScale_direction 1 (by decide) _
  have firstEndpoint := quadratic_product_endpoint source.traversal.positive source.traversal.initial
    image.initial firstFixed (payment source.interval.lower)
    (paymentPositive _ ⟨Basic.le_refl _,source.interval.valid⟩) (by
      rewrite [lower]
      exact productValue _ ⟨Basic.le_refl _,source.interval.valid⟩)
  have lastEndpoint := quadratic_product_endpoint source.traversal.positive source.traversal.terminal
    image.terminal lastFixed (payment source.interval.upper)
    (paymentPositive _ ⟨source.interval.valid,Basic.le_refl _⟩) (by
      rewrite [upper]
      exact productValue _ ⟨source.interval.valid,Basic.le_refl _⟩)
  have firstCorrection := firstEndpoint.2
  have lastCorrection := lastEndpoint.2
  have fixedPhases : quarterPhase fixed source.interval.upper = quarterPhase fixed source.interval.lower := by
    dsimp only [quarterPhase,fixed]
    simp only [DensePolynomial.eval_constant,-eq_self,-iff_self]
    rfl
  rewrite [fixedPhases] at lastCorrection
  dsimp only [value] at firstCorrection lastCorrection
  conv_lhs at firstCorrection => rewrite [lower]
  conv_lhs at lastCorrection => rewrite [upper]
  dsimp only [fixed] at firstCorrection lastCorrection
  simp only [DensePolynomial.eval_constant,-eq_self,-iff_self] at firstCorrection lastCorrection
  have counts := raw
  rewrite [source.raw_eq,image.raw_eq,← source.start_eq,← source.stop_eq,
    ← image.start_eq,← image.stop_eq,lower,upper] at counts
  have count : source.traversal.crossings+image.crossings =
      Direction.carry source.traversal.positive source.traversal.initial.direction image.initial.direction-
        Direction.carry source.traversal.positive source.traversal.terminal.direction
          image.terminal.direction := by
    dsimp only [Reflected.crossings]
    omega0
  have initialLifts := product_branches source.traversal.positive _ _ _ firstEndpoint.1
  have terminalLifts := product_branches source.traversal.positive _ _ _ lastEndpoint.1
  rewrite [sameDirection] at terminalLifts
  let initialCarry := Direction.carry source.traversal.positive
    source.traversal.initial.direction image.initial.direction
  let finalCarry := Direction.carry source.traversal.positive
    source.traversal.terminal.direction image.terminal.direction
  have total : finalCarry+(source.traversal.crossings+image.crossings) = initialCarry := by
    dsimp only [initialCarry,finalCarry]
    omega0
  let original := Lifted.compose (Lifted.positiveTurn source.traversal.positive source.traversal.initial.direction)
    (Lifted.positiveTurn source.traversal.positive image.initial.direction)
  have productZero : Lifted.compose source.traversal.turn image.turn =
      Lifted.zero source.traversal.positive := by
    apply Lifted.compose_left_cancel original
    calc
      _ = Lifted.compose
          (Lifted.compose (Lifted.positiveTurn source.traversal.positive source.traversal.initial.direction)
            source.traversal.turn)
          (Lifted.compose (Lifted.positiveTurn source.traversal.positive image.initial.direction)
            image.turn) := Lifted.compose_interchange _ _ _ _
      _ = Lifted.compose
          (Lifted.compose (Lifted.positiveTurn source.traversal.positive source.traversal.terminal.direction)
            (Lifted.integerTurns source.traversal.positive source.traversal.crossings))
          (Lifted.compose (Lifted.positiveTurn source.traversal.positive image.terminal.direction)
            (Lifted.integerTurns source.traversal.positive image.crossings)) :=
        congrArg₂ Lifted.compose source.traversal.initial_compose_turn image.initial_compose_turn
      _ = Lifted.compose
          (Lifted.compose (Lifted.positiveTurn source.traversal.positive source.traversal.terminal.direction)
            (Lifted.positiveTurn source.traversal.positive image.terminal.direction))
          (Lifted.integerTurns source.traversal.positive
            (source.traversal.crossings+image.crossings)) := by
        rewrite [Lifted.compose_interchange,Lifted.integerTurns_compose]
        rfl
      _ = Lifted.compose (Lifted.positiveTurn source.traversal.positive firstFixed.direction)
          (Lifted.integerTurns source.traversal.positive initialCarry) := by
        rewrite [terminalLifts,Lifted.compose_assoc,Lifted.integerTurns_compose,total]
        rfl
      _ = original := initialLifts.symm
      _ = _ := (Lifted.compose_zero source.traversal.positive original).symm
  have turn : image.turn = source.traversal.turn.inverse := by
    apply Lifted.compose_left_cancel source.traversal.turn
    exact productZero.trans (Lifted.compose_inverse source.traversal.turn).symm
  have sourceCount := source.crossings_eq_winding_add_cut
  have imageCount := image.crossings_eq_winding_add_cut
  have winding := congrArg Lifted.winding turn
  change image.turn.winding = -source.traversal.turn.winding-
    Direction.branchCarry source.traversal.turn.direction Direction.one at winding
  exact ⟨turn,by omega0,raw⟩

/-- Adopt the original whole scanner at a new positive quadratic parameter.

The exact interval, resolution, cover and cached signed crossing integer
remain the original owners. Endpoint lengths and normalized coordinates
are adopted from their saved samples. No scanner, resolution, cover fold
or endpoint normalization is replayed, and no pair-algebra map is assumed.
-/
def withParameter {edge : PolynomialEdge} {source target : Rational}
    (comparison : Comparison edge source) (positive : 0 < target) : Comparison edge target :=
  let traversal := comparison.traversal.withParameter positive
  ⟨comparison.interval, comparison.start_eq, comparison.stop_eq, comparison.resolution, traversal,
    (Traversal.withParameter_caches comparison.traversal positive).1.trans comparison.cover_eq⟩

/-- Internal proof of exact interval retention by parameter adoption. -/
private theorem withParameter_interval_proof {edge : PolynomialEdge} {source target : Rational}
    (comparison : Comparison edge source) (positive : 0 < target) :
    (comparison.withParameter positive).interval = comparison.interval := rfl

/-- The adopted whole comparison retains its exact original forward interval. -/
theorem withParameter_interval {edge : PolynomialEdge} {source target : Rational}
    (comparison : Comparison edge source) (positive : 0 < target) :
    (comparison.withParameter positive).interval = comparison.interval :=
  withParameter_interval_proof comparison positive

/-- Internal proof that the complete resolution and adopted traversal remain original constructor fields. -/
private theorem withParameter_caches_proof {edge : PolynomialEdge} {source target : Rational}
    (comparison : Comparison edge source) (positive : 0 < target) :
    HEq (comparison.withParameter positive).resolution comparison.resolution ∧
      HEq (comparison.withParameter positive).traversal (comparison.traversal.withParameter positive) :=
  ⟨HEq.rfl, HEq.rfl⟩

/-- The adopted comparison retains the complete original resolution and the same cache-adopted traversal. -/
theorem withParameter_caches {edge : PolynomialEdge} {source target : Rational}
    (comparison : Comparison edge source) (positive : 0 < target) :
    HEq (comparison.withParameter positive).resolution comparison.resolution ∧
      HEq (comparison.withParameter positive).traversal (comparison.traversal.withParameter positive) :=
  withParameter_caches_proof comparison positive

/-- Internal proof of whole-cover retention under the exact original interval equation. -/
private theorem withParameter_cover_proof {edge : PolynomialEdge} {source target : Rational}
    (comparison : Comparison edge source) (positive : 0 < target) :
    Eq.ndrec (motive := fun span => Cover edge span) (comparison.withParameter positive).traversal.cover
      (comparison.withParameter_interval positive) = comparison.traversal.cover := by
  change (comparison.traversal.withParameter positive).cover = comparison.traversal.cover
  exact (Traversal.withParameter_caches comparison.traversal positive).1

/-- Exact interval transport recovers the same original whole-path cover and every strict cell certificate. -/
theorem withParameter_cover {edge : PolynomialEdge} {source target : Rational}
    (comparison : Comparison edge source) (positive : 0 < target) :
    Eq.ndrec (motive := fun span => Cover edge span) (comparison.withParameter positive).traversal.cover
      (comparison.withParameter_interval positive) = comparison.traversal.cover :=
  withParameter_cover_proof comparison positive

/-- Internal proof of exact cached crossing retention. -/
private theorem withParameter_crossings_proof {edge : PolynomialEdge} {source target : Rational}
    (comparison : Comparison edge source) (positive : 0 < target) :
    (comparison.withParameter positive).traversal.crossings = comparison.traversal.crossings :=
  (Traversal.withParameter_caches comparison.traversal positive).2.2.2

/-- The adopted whole comparison retains its actual independently computed signed crossing integer. -/
theorem withParameter_crossings {edge : PolynomialEdge} {source target : Rational}
    (comparison : Comparison edge source) (positive : 0 < target) :
    (comparison.withParameter positive).traversal.crossings = comparison.traversal.crossings :=
  withParameter_crossings_proof comparison positive

/-- Internal proof of retained endpoint lengths and adopted normalized coordinate caches. -/
private theorem withParameter_endpoints_proof {edge : PolynomialEdge} {source target : Rational}
    (comparison : Comparison edge source) (positive : 0 < target) :
    (comparison.withParameter positive).traversal.initial.length = comparison.traversal.initial.length ∧
      (comparison.withParameter positive).traversal.terminal.length = comparison.traversal.terminal.length ∧
      (comparison.withParameter positive).traversal.initial.direction =
        comparison.traversal.initial.direction.withParameter target ∧
      (comparison.withParameter positive).traversal.terminal.direction =
        comparison.traversal.terminal.direction.withParameter target := by
  dsimp only [withParameter]
  have caches := Traversal.withParameter_caches comparison.traversal positive
  rewrite [caches.2.1, caches.2.2.1]
  exact ⟨(Sample.withParameter_caches _ _).1, (Sample.withParameter_caches _ _).1,
    (Sample.withParameter_caches _ _).2, (Sample.withParameter_caches _ _).2⟩

/-- Both original endpoint normalizations retain their lengths and actual ray coordinates in the new parameter. -/
theorem withParameter_endpoints {edge : PolynomialEdge} {source target : Rational}
    (comparison : Comparison edge source) (positive : 0 < target) :
    (comparison.withParameter positive).traversal.initial.length = comparison.traversal.initial.length ∧
      (comparison.withParameter positive).traversal.terminal.length = comparison.traversal.terminal.length ∧
      (comparison.withParameter positive).traversal.initial.direction =
        comparison.traversal.initial.direction.withParameter target ∧
      (comparison.withParameter positive).traversal.terminal.direction =
        comparison.traversal.terminal.direction.withParameter target :=
  withParameter_endpoints_proof comparison positive

/-- Internal complete-value agreement at the original positive parameter. -/
private theorem withParameter_self_proof {edge : PolynomialEdge} {source : Rational}
    (comparison : Comparison edge source) (positive : 0 < source) :
    comparison.withParameter positive = comparison := by
  have align (first last : Comparison edge source) (intervals : first.interval = last.interval)
      (resolutions : HEq first.resolution last.resolution) (traversals : HEq first.traversal last.traversal) :
      first = last := by
    cases first
    cases last
    cases intervals
    cases eq_of_heq resolutions
    cases eq_of_heq traversals
    rfl
  exact align _ comparison (comparison.withParameter_interval positive)
    (comparison.withParameter_caches positive).1
    ((comparison.withParameter_caches positive).2.trans
      (heq_of_eq (comparison.traversal.withParameter_self positive)))

/-- Adoption at the original parameter preserves the complete original comparison record. -/
theorem withParameter_self {edge : PolynomialEdge} {source : Rational}
    (comparison : Comparison edge source) (positive : 0 < source) : comparison.withParameter positive = comparison :=
  withParameter_self_proof comparison positive

end Comparison

end Purelib.Geometry.Rational.Plane.Turn.Path.Winding

namespace Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Data (Sign)
open Purelib.Data.Sign.Pair
open Purelib.Geometry.Rational.Plane.Turn (Direction)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)

/-- An original sample-direction path retains both endpoint quarter phases in its raw signed index fold.

Each independent comparison supplies its actual polynomial edge, two
normalization samples and signed crossings. The original endpoint path
telescopes exactly their included-positive-cut phases, including axis
endpoints and every chronological multiplicity; it imposes no closure,
turn, count or replacement path.
-/
theorem sum_raw_of_path {Item : Type} {parameter : Rational} {edges : Item → PolynomialEdge}
    (comparisons : ∀ item, Comparison (edges item) parameter) (items : List Item)
    {first last : Direction parameter}
    (path : PathEndpoints
      (fun item => (comparisons item).traversal.initial.direction)
      (fun item => (comparisons item).traversal.terminal.direction) items first last) :
    (items.map (fun item => (edges item).doubledWinding)).foldl Int.add 0 =
      Cut.quarterPhase (Sign.ofCoordinate last.value.re) (Sign.ofCoordinate last.value.im) -
        Cut.quarterPhase (Sign.ofCoordinate first.value.re) (Sign.ofCoordinate first.value.im) +
          4 * (items.map (fun item => (comparisons item).traversal.crossings)).foldl Int.add 0 := by
  let phase := fun direction : Direction parameter => Cut.quarterPhase
    (Sign.ofCoordinate direction.value.re) (Sign.ofCoordinate direction.value.im)
  have each (item : Item) : (edges item).doubledWinding =
      phase (comparisons item).traversal.terminal.direction -
        phase (comparisons item).traversal.initial.direction + 4 * (comparisons item).traversal.crossings := by
    have initial := (comparisons item).traversal.initial.quarterPhase_readback
    have terminal := (comparisons item).traversal.terminal.quarterPhase_readback
    have first := (congrArg (quarterPhase (edges item)) (comparisons item).start_eq).symm.trans initial
    have last := (congrArg (quarterPhase (edges item)) (comparisons item).stop_eq).symm.trans terminal
    exact (comparisons item).raw_eq.trans (congrArg₂
      (fun stop start : Int => stop - start + 4 * (comparisons item).traversal.crossings) last first)
  have telescope {word : List Item} {initial terminal : Direction parameter}
      (actual : PathEndpoints
        (fun item => (comparisons item).traversal.initial.direction)
        (fun item => (comparisons item).traversal.terminal.direction) word initial terminal) :
      ∀ rawInitial countInitial : Int,
        (word.map (fun item => (edges item).doubledWinding)).foldl Int.add rawInitial =
          rawInitial + phase terminal - phase initial + 4 *
            ((word.map (fun item => (comparisons item).traversal.crossings)).foldl Int.add countInitial -
              countInitial) := by
    induction actual with
    | nil point =>
      intro rawInitial countInitial
      change rawInitial = rawInitial + phase point - phase point + 4 * (countInitial - countInitial)
      omega0
    | @cons item remaining finish tail previous =>
      intro rawInitial countInitial
      change (remaining.map (fun item => (edges item).doubledWinding)).foldl Int.add
          (rawInitial + (edges item).doubledWinding) =
        rawInitial + phase finish - phase (comparisons item).traversal.initial.direction + 4 *
          ((remaining.map (fun item => (comparisons item).traversal.crossings)).foldl Int.add
            (countInitial + (comparisons item).traversal.crossings) - countInitial)
      have raw := each item
      have retained := previous (rawInitial + (edges item).doubledWinding)
        (countInitial + (comparisons item).traversal.crossings)
      omega0
  have original := telescope path 0 0
  change (items.map (fun item => (edges item).doubledWinding)).foldl Int.add 0 =
    phase last - phase first +
      4 * (items.map (fun item => (comparisons item).traversal.crossings)).foldl Int.add 0
  omega0

/-- A closed original sample-direction word has raw index four times its retained signed crossing fold.

The open-path law cancels only the equal endpoint quarter phases. All
original edges, comparisons, sample caches and chronological occurrences
remain unchanged; no total turn or count is supplied.
-/
theorem closed_sum_raw {Item : Type} {parameter : Rational} {edges : Item → PolynomialEdge}
    (comparisons : ∀ item, Comparison (edges item) parameter) (items : List Item)
    {first : Direction parameter}
    (path : PathEndpoints
      (fun item => (comparisons item).traversal.initial.direction)
      (fun item => (comparisons item).traversal.terminal.direction) items first first) :
    (items.map (fun item => (edges item).doubledWinding)).foldl Int.add 0 =
      4 * (items.map (fun item => (comparisons item).traversal.crossings)).foldl Int.add 0 := by
  have original := sum_raw_of_path comparisons items path
  omega0

end Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison

public section

namespace Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)

/-- An ordered original comparison path retains its open endpoint branch correction in the complete lifted sum.

The same actual sample directions telescope through the supplied occurrence
path. Its independent signed crossings determine the winding only after
subtracting the branch carry from the original first ray to the final ray;
no closure, total count or replacement scan is supplied.
-/
theorem sum_winding_of_path {Item : Type} {parameter : Rational} {edges : Item → PolynomialEdge}
    (comparisons : ∀ item, Comparison (edges item) parameter) (positive : 0 < parameter) (items : List Item)
    {first last : Direction parameter}
    (path : PathEndpoints
      (fun item => (comparisons item).traversal.initial.direction)
      (fun item => (comparisons item).traversal.terminal.direction) items first last) :
    (Lifted.sum positive (fun item => (comparisons item).traversal.turn) items).winding =
      (items.map (fun item => (comparisons item).traversal.crossings)).foldl Int.add 0 -
        Direction.branchCarry first last := by
  have actual := sum_initial_compose_turn comparisons positive items path
  have projected := congrArg Lifted.direction actual
  change Direction.multiply positive first
      (Lifted.sum positive (fun item => (comparisons item).traversal.turn) items).direction =
    Direction.multiply positive last Direction.one at projected
  rewrite [Direction.multiply_one] at projected
  have counted := congrArg Lifted.winding actual
  change 0 + (Lifted.sum positive (fun item => (comparisons item).traversal.turn) items).winding +
      Direction.branchCarry first (Direction.multiply positive first
        (Lifted.sum positive (fun item => (comparisons item).traversal.turn) items).direction) =
    0 + (items.map (fun item => (comparisons item).traversal.crossings)).foldl Int.add 0 +
      Direction.carry positive last Direction.one at counted
  rewrite [projected, Direction.carry_one_right] at counted
  omega0

/-- Ordered phase and image paths telescope the original local product crossing corrections to their two outer cuts.

All four independent comparison banks retain their original edges and
crossings. The supplied local product readings keep both endpoint carries;
actual phase/image sample incidence cancels only matching internal carries.
No closed path, total crossing count or source-output equality is supplied.
-/
theorem sum_product_crossings_of_paths {Item : Type} {parameter : Rational}
    {phaseEdges imageEdges sourceEdges targetEdges : Item → PolynomialEdge}
    (phase : ∀ item, Comparison (phaseEdges item) parameter)
    (image : ∀ item, Comparison (imageEdges item) parameter)
    (source : ∀ item, Comparison (sourceEdges item) parameter)
    (target : ∀ item, Comparison (targetEdges item) parameter) (positive : 0 < parameter)
    (localCounts : ∀ item, (target item).traversal.crossings =
      (phase item).traversal.crossings + (source item).traversal.crossings +
        Direction.carry positive (phase item).traversal.terminal.direction (image item).traversal.terminal.direction -
        Direction.carry positive (phase item).traversal.initial.direction (image item).traversal.initial.direction)
    (items : List Item) {phaseFirst phaseLast imageFirst imageLast : Direction parameter}
    (phasePath : PathEndpoints
      (fun item => (phase item).traversal.initial.direction)
      (fun item => (phase item).traversal.terminal.direction) items phaseFirst phaseLast)
    (imagePath : PathEndpoints
      (fun item => (image item).traversal.initial.direction)
      (fun item => (image item).traversal.terminal.direction) items imageFirst imageLast) :
    (items.map (fun item => (target item).traversal.crossings)).foldl Int.add 0 =
      (items.map (fun item => (phase item).traversal.crossings)).foldl Int.add 0 +
        (items.map (fun item => (source item).traversal.crossings)).foldl Int.add 0 +
        Direction.carry positive phaseLast imageLast - Direction.carry positive phaseFirst imageFirst := by
  have telescope {word : List Item} {first last : Direction parameter}
      (path : PathEndpoints
        (fun item => (phase item).traversal.initial.direction)
        (fun item => (phase item).traversal.terminal.direction) word first last) :
      ∀ {initial terminal : Direction parameter},
        PathEndpoints
          (fun item => (image item).traversal.initial.direction)
          (fun item => (image item).traversal.terminal.direction) word initial terminal →
        ∀ oldStart phaseStart sourceStart : Int,
          (word.map (fun item => (target item).traversal.crossings)).foldl Int.add oldStart =
            (word.map (fun item => (phase item).traversal.crossings)).foldl Int.add phaseStart +
              (word.map (fun item => (source item).traversal.crossings)).foldl Int.add sourceStart +
              oldStart - phaseStart - sourceStart +
              Direction.carry positive last terminal - Direction.carry positive first initial := by
    induction path with
    | nil point =>
        intro initial terminal held oldStart phaseStart sourceStart
        have same := held.nil_eq
        cases same
        change oldStart = phaseStart + sourceStart + oldStart - phaseStart - sourceStart +
          Direction.carry positive point initial - Direction.carry positive point initial
        omega0
    | @cons item remaining finish tail previous =>
        intro initial terminal held oldStart phaseStart sourceStart
        have begin := held.cons_start
        have rest := held.cons_tail
        have retained := previous rest (oldStart + (target item).traversal.crossings)
          (phaseStart + (phase item).traversal.crossings) (sourceStart + (source item).traversal.crossings)
        have each := localCounts item
        have start := congrArg (Direction.carry positive (phase item).traversal.initial.direction) begin
        change (remaining.map (fun item => (target item).traversal.crossings)).foldl Int.add
            (oldStart + (target item).traversal.crossings) =
          (remaining.map (fun item => (phase item).traversal.crossings)).foldl Int.add
            (phaseStart + (phase item).traversal.crossings) +
          (remaining.map (fun item => (source item).traversal.crossings)).foldl Int.add
            (sourceStart + (source item).traversal.crossings) + oldStart - phaseStart - sourceStart +
          Direction.carry positive finish terminal -
            Direction.carry positive (phase item).traversal.initial.direction initial
        omega0
  have retained := telescope phasePath imagePath 0 0 0
  omega0

end Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison

end
