module

import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Reparameterization
import Purelib.Geometry.Rational.Plane.Turn.Path.Cover.Inverse
import Purelib.Polynomial.Dense.Rational.Sign.Interval.Inverse
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Events.Prepare
import Purelib.Polynomial.Dense.Derivative
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Square.Check
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Cast
import Mathlib.Data.Nat.Cast.Defs
import Purelib.Tactic.Ring

/-!
# Actual quadratic reparameterization with independent scans

Three original affine paths and their genuine quadratic precompositions
retain separate scanner banks with different cuts. Only the source cut
one quarter requires the rational target witness one half. The interior
positive-real cut crossing has no rational target preimage. Additional
paths put the actual source or target endpoint on that included axis.
-/

namespace TestPurelib.Geometry.Rational.TurningReparameterizations

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Cast (fromInt natCast_eq_fromInt)
open Purelib.Data.Rat.Fraction
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat (Interval)
open Purelib.Data.Rat.Interval.Bisection (Bracket)
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.Polynomial.Dense.Rational.Sign.Interval.Prepare (toleranceSq toleranceSq_pos)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Polynomial.Dense.Rational.CauchyIndex.Events
open Purelib.Polynomial.Dense.Rational.Sign.Interval.Basic renaming Certificate → StrictSign
open Purelib.Geometry.Rational.Plane.Turn
open Path.Winding (Comparison Resolution)

/-- All original source and target polynomial edges retain the complete unit interval. -/
private def interval : Interval.Bounds := ⟨0, 1, by decide⟩

/-- Retain the same actual nonlinear scalar polynomial coefficient table once. -/
private def parameterPolynomial : DensePolynomial Rational := ⟨[1, 0, 0]⟩

/-- Evaluate that exact original parameter polynomial at the original target parameter. -/
private def parameterMap (time : Rational) : Rational := parameterPolynomial.eval time

/-- The actual retained coefficient fold evaluates to the original rational square. -/
private theorem parameter_value (time : Rational) : parameterMap time = time * time := by
  change ((0 * time + 1) * time + 0) * time + 0 = time * time
  ring1

/-- Retain the genuine derivative cache of the same original nonlinear coefficient table. -/
private def parameterDerivative := Derivative.derivative parameterPolynomial

/-- The retained original derivative has its true scalar value, including zero at the initial endpoint. -/
theorem parameter_derivative (time : Rational) : parameterDerivative.eval time = 2 * time := by
  change (0 * time + 2) * time + 0 = 2 * time
  ring1

/-- A source crossing, included-axis source endpoint and included-axis target endpoint retain different offsets. -/
private def offset (index : Fin 3) : Rational := if index.val = 0 then -1 else if index.val = 1 then 0 else -2

/-- Store the three original affine polynomial path owners once in the existing finite vector. -/
private def sourceEdges : VectorData PolynomialEdge 3 :=
  vectorOfFn fun index => ⟨⟨[4]⟩, ⟨[2, offset index]⟩, 0, 1⟩

/-- Store the distinct original quadratic precomposed path owners once with the same occurrence indices. -/
private def targetEdges : VectorData PolynomialEdge 3 :=
  vectorOfFn fun index => ⟨⟨[4]⟩, ⟨[2, 0, offset index]⟩, 0, 1⟩

/-- Read the same supplied original affine path owner at its retained occurrence. -/
private def sourceEdge (index : Fin 3) : PolynomialEdge := sourceEdges index

/-- Read the same distinct original quadratic path owner at its retained occurrence. -/
private def targetEdge (index : Fin 3) : PolynomialEdge := targetEdges index

/-- The original affine cache retains its actual coefficient tables and parameter endpoints. -/
private theorem source_edge (index : Fin 3) : sourceEdge index = ⟨⟨[4]⟩, ⟨[2, offset index]⟩, 0, 1⟩ :=
  vectorOfFn_apply _ index

/-- The original nonlinear cache retains its actual precomposed coefficient tables and endpoints. -/
private theorem target_edge (index : Fin 3) : targetEdge index = ⟨⟨[4]⟩, ⟨[2, 0, offset index]⟩, 0, 1⟩ :=
  vectorOfFn_apply _ index

/-- The same actual affine cache has the original unit parameter endpoints. -/
private theorem source_parameters (index : Fin 3) :
    interval.lower = (sourceEdge index).start ∧ interval.upper = (sourceEdge index).stop := by
  rewrite [source_edge]
  exact ⟨rfl, rfl⟩

/-- The same actual quadratic cache has the original unit parameter endpoints. -/
private theorem target_parameters (index : Fin 3) :
    interval.lower = (targetEdge index).start ∧ interval.upper = (targetEdge index).stop := by
  rewrite [target_edge]
  exact ⟨rfl, rfl⟩

/-- The two actual original polynomial owners agree on the whole target interval after their genuine parameter map. -/
private theorem mapped_values (index : Fin 3) (time : Rational) :
    Path.value (targetEdge index) (1 : Rational) time =
      Pair.scale 1 (Path.value (sourceEdge index) 1 (parameterMap time)) := by
  rewrite [source_edge, target_edge]
  apply Pair.ext
  · change 0 * time + 4 = 1 * (0 * parameterMap time + 4)
    ring1
  · change ((0 * time + 2) * time + 0) * time + offset index =
      1 * ((0 * parameterMap time + 2) * parameterMap time + offset index)
    rewrite [parameter_value]
    ring1

/-- Both original finite scanner outcomes retain their actual original subinterval indices. -/
private abbrev ScanPair (edge : PolynomialEdge) (middle : Rational) (lower : 0 < middle) (upper : middle < 1) :=
  Option (Resolution.Basic.CauchyEventResolution edge.realPart edge.imagPart ⟨0, middle, lower.le⟩) ×
    Option (Resolution.Basic.CauchyEventResolution edge.realPart edge.imagPart ⟨middle, 1, upper.le⟩)

/-- Compute each actual original subinterval scanner once without replacing unresolved outcomes. -/
private def scan (edge : PolynomialEdge) (middle : Rational) (lower : 0 < middle) (upper : middle < 1) :
    ScanPair edge middle lower upper :=
  (Prepare.cauchyEventResolution? edge.realPart edge.imagPart ⟨0, middle, lower.le⟩,
    Prepare.cauchyEventResolution? edge.realPart edge.imagPart ⟨middle, 1, upper.le⟩)

/-- Retain all original source scanner outcomes at the actual source cut one quarter. -/
private def sourceAttempts := DependentVector.ofFn fun index : Fin 3 =>
  scan (sourceEdge index) (1 / 4) (by decide) (by decide)

/-- Retain all independently computed target scanner outcomes at the different actual target cut one third. -/
private def targetAttempts := DependentVector.ofFn fun index : Fin 3 =>
  scan (targetEdge index) (1 / 3) (by decide) (by decide)

/-- All actual source outcomes contain their own original whole-cell scanner certificates. -/
private theorem source_success : ∀ index : Fin 3,
    (sourceAttempts.get index).1.isSome = true ∧ (sourceAttempts.get index).2.isSome = true := by decide

/-- All actual independent target outcomes contain their own original whole-cell scanner certificates. -/
private theorem target_success : ∀ index : Fin 3,
    (targetAttempts.get index).1.isSome = true ∧ (targetAttempts.get index).2.isSome = true := by decide

/-- Adopt supplied original successful scanner payloads in one comparison without another scanner call. -/
private def certify (edge : PolynomialEdge) (source : interval.lower = edge.start)
    (target : interval.upper = edge.stop) (middle : Rational) (lower : 0 < middle) (upper : middle < 1)
    (outcomes : ScanPair edge middle lower upper) (left : outcomes.1.isSome = true) (right : outcomes.2.isSome = true) :
    Comparison edge (1 : Rational) :=
  Comparison.ofResolution (interval := interval) (by decide) source target
    (.split middle lower upper (.cell (outcomes.1.get left)) (.cell (outcomes.2.get right)))

/-- Materialize each original source comparison once from its supplied independent outcome bank. -/
private def sourceComparisons := DependentVector.ofFn fun index : Fin 3 =>
  certify (sourceEdge index) (source_parameters index).1 (source_parameters index).2
    (1 / 4) (by decide) (by decide) (sourceAttempts.get index)
    (source_success index).1 (source_success index).2

/-- Materialize each independent original target comparison once from its same retained outcomes. -/
private def targetComparisons := DependentVector.ofFn fun index : Fin 3 =>
  certify (targetEdge index) (target_parameters index).1 (target_parameters index).2
    (1 / 3) (by decide) (by decide) (targetAttempts.get index)
    (target_success index).1 (target_success index).2

/-- Read the original comparison cache for the supplied original source path occurrence. -/
private def sourceComparison (index : Fin 3) := sourceComparisons.get index

/-- Read the distinct retained comparison cache for the same actual target path occurrence. -/
private def targetComparison (index : Fin 3) := targetComparisons.get index

/-- All actual source comparisons keep their original complete unit interval. -/
private theorem source_interval (index : Fin 3) : (sourceComparison index).interval = interval := by
  dsimp only [sourceComparison, sourceComparisons]
  rewrite [DependentVector.ofFn_get]
  rfl

/-- All actual target comparisons keep their original complete unit interval. -/
private theorem target_interval (index : Fin 3) : (targetComparison index).interval = interval := by
  dsimp only [targetComparison, targetComparisons]
  rewrite [DependentVector.ofFn_get]
  rfl

/-- The actual scalar square is nondecreasing on the original complete target interval, despite its stationary start. -/
private theorem parameter_monotone (first last : Rational) (firstInside : interval.Contains first)
    (_lastInside : interval.Contains last) (ordered : first ≤ last) : parameterMap first ≤ parameterMap last := by
  rewrite [parameter_value, parameter_value]
  have powered := Arithmetic.pow_le_pow_direct firstInside.1 ordered 2
  rewrite [show first ^ 2 = first * first by ring1, show last ^ 2 = last * last by ring1] at powered
  exact powered

/-- The four original cells of a source partition whose three cuts are rational squares. -/
private def squareCutAttempts :=
  (Prepare.cauchyEventResolution? (sourceEdge 0).realPart (sourceEdge 0).imagPart ⟨0, 1 / 16, by decide⟩,
    Prepare.cauchyEventResolution? (sourceEdge 0).realPart (sourceEdge 0).imagPart ⟨1 / 16, 1 / 4, by decide⟩,
    Prepare.cauchyEventResolution? (sourceEdge 0).realPart (sourceEdge 0).imagPart ⟨1 / 4, 9 / 16, by decide⟩,
    Prepare.cauchyEventResolution? (sourceEdge 0).realPart (sourceEdge 0).imagPart ⟨9 / 16, 1, by decide⟩)

/-- The four independently retained original scanner attempts succeeded. -/
private theorem squareCut_success : squareCutAttempts.1.isSome = true ∧ squareCutAttempts.2.1.isSome = true ∧
    squareCutAttempts.2.2.1.isSome = true ∧ squareCutAttempts.2.2.2.isSome = true := by decide

/-- The original source cover has three cuts and retains the four scanner payloads. -/
private def squareCutComparison : Comparison (sourceEdge 0) (1 : Rational) :=
  Comparison.ofResolution (interval := interval) (by decide) (source_parameters 0).1 (source_parameters 0).2
    (.split (1 / 4) (by decide) (by decide)
      (.split (1 / 16) (by decide) (by decide)
        (.cell (squareCutAttempts.1.get squareCut_success.1))
        (.cell (squareCutAttempts.2.1.get squareCut_success.2.1)))
      (.split (9 / 16) (by decide) (by decide)
        (.cell (squareCutAttempts.2.2.1.get squareCut_success.2.2.1))
        (.cell (squareCutAttempts.2.2.2.get squareCut_success.2.2.2))))

/-- Whole-interval coverage supplies the same original three-cut cover's finite witnesses. -/
theorem square_cut_preimages_from_coverage :
    Path.Cover.CutPreimages squareCutComparison.traversal.cover (fun time => time) interval :=
  Path.Cover.CutPreimages.ofCoverage _ _ _ (fun time inside => ⟨time, inside, rfl⟩)

/-- Global exact preimages lift all three original cuts of the square-map comparison. -/
theorem square_cut_lift : Path.Cover.CutLift squareCutComparison.traversal.cover parameterMap 0 1 := by
  apply Path.Cover.CutLift.ofCutPreimages _ _ interval (by decide) (by decide) parameter_monotone
  exact ⟨1 / 2, ⟨by decide, by decide⟩, by decide,
    ⟨1 / 4, ⟨by decide, by decide⟩, by decide, True.intro, True.intro⟩,
    ⟨3 / 4, ⟨by decide, by decide⟩, by decide, True.intro, True.intro⟩⟩

/-- The finite original source cut has its actual rational target preimage; no other source value needs an inverse. -/
private theorem source_cut_lift (index : Fin 3) : Path.Cover.CutLift (sourceComparison index).traversal.cover
    parameterMap (targetComparison index).interval.lower (targetComparison index).interval.upper := by
  rewrite [target_interval]
  dsimp only [sourceComparison, sourceComparisons]
  rewrite [DependentVector.ofFn_get]
  exact ⟨1 / 2, by decide, by decide, by decide, True.intro, True.intro⟩

/-- Both retained original cut counts agree by actual mapped values, monotonicity and the derived finite cut witness. -/
theorem crossings_agree (index : Fin 3) :
    (targetComparison index).traversal.crossings = (sourceComparison index).traversal.crossings :=
  (sourceComparison index).crossings_eq_of_reparameterization (targetComparison index) parameterMap (fun _ => 1)
    (by rewrite [source_interval, target_interval]; decide)
    (by rewrite [source_interval, target_interval]; decide)
    (fun first last firstInside lastInside ordered => parameter_monotone first last
      (by rewrite [target_interval] at firstInside; exact firstInside)
      (by rewrite [target_interval] at lastInside; exact lastInside) ordered)
    (fun _ _ => by decide) (fun time _ => mapped_values index time) (source_cut_lift index)

/-- All original open raw readings retain their original factor four under the genuine nonlinear parameter change. -/
theorem raw_agree (index : Fin 3) : (targetEdge index).doubledWinding = (sourceEdge index).doubledWinding :=
  (sourceComparison index).raw_eq_of_reparameterization (targetComparison index) parameterMap (fun _ => 1)
    (by rewrite [source_interval, target_interval]; decide)
    (by rewrite [source_interval, target_interval]; decide)
    (fun first last firstInside lastInside ordered => parameter_monotone first last
      (by rewrite [target_interval] at firstInside; exact firstInside)
      (by rewrite [target_interval] at lastInside; exact lastInside) ordered)
    (fun _ _ => by decide) (fun time _ => mapped_values index time) (source_cut_lift index)

/-- Both complete original signed lifted turns agree while retaining their separate normalization and scan caches. -/
theorem turns_agree (index : Fin 3) :
    (targetComparison index).traversal.turn = (sourceComparison index).traversal.turn :=
  (sourceComparison index).turn_eq_of_reparameterization (targetComparison index) parameterMap (fun _ => 1)
    (by rewrite [source_interval, target_interval]; decide)
    (by rewrite [source_interval, target_interval]; decide)
    (fun first last firstInside lastInside ordered => parameter_monotone first last
      (by rewrite [target_interval] at firstInside; exact firstInside)
      (by rewrite [target_interval] at lastInside; exact lastInside) ordered)
    (fun _ _ => by decide) (fun time _ => mapped_values index time) (source_cut_lift index)

/-- Both actual original endpoint phases agree, including the included-axis source and target fixtures. -/
theorem endpoint_phases_agree (index : Fin 3) :
    Path.Winding.quarterPhase (targetEdge index) (targetEdge index).start =
        Path.Winding.quarterPhase (sourceEdge index) (sourceEdge index).start ∧
      Path.Winding.quarterPhase (targetEdge index) (targetEdge index).stop =
        Path.Winding.quarterPhase (sourceEdge index) (sourceEdge index).stop :=
  (sourceComparison index).quarterPhases_eq_of_reparameterization (targetComparison index) parameterMap (fun _ => 1)
    (by rewrite [source_interval, target_interval]; decide)
    (by rewrite [source_interval, target_interval]; decide)
    (fun _ _ => by decide) (fun time _ => mapped_values index time)

/-- The source crossing value one half has no rational target preimage under the actual scalar polynomial. -/
theorem crossing_has_no_rational_preimage (time : Rational) : parameterMap time ≠ 1 / 2 := by
  intro inverse
  exact (Square.inspect (1 / 2 : Rational)).not_square_of_missing (by decide +kernel) time
    ((parameter_value time).symm.trans inverse)

/-- Both actual original paths exclude zero throughout their own independently scanned complete intervals. -/
theorem whole_path_zero_exclusion (index : Fin 3) (time : Rational) (inside : interval.Contains time) :
    Path.value (sourceEdge index) (1 : Rational) time ≠ 0 ∧ Path.value (targetEdge index) 1 time ≠ 0 := by
  constructor
  · apply Path.value_ne_zero (sourceComparison index).traversal.cover
    rewrite [source_interval]
    exact inside
  · apply Path.value_ne_zero (targetComparison index).traversal.cover
    rewrite [target_interval]
    exact inside

/-- The actual interior-crossing fixture retains its original positive signed count under the non-affine map. -/
theorem original_crossing_value : (targetComparison 0).traversal.crossings = 1 :=
  (crossings_agree 0).trans (by decide)

/-- Both actual included-axis endpoint cases preserve their original source or terminal cut phase. -/
theorem original_axis_endpoints :
    Path.value (targetEdge 1) (1 : Rational) 0 = ⟨4, 0⟩ ∧
      Path.value (targetEdge 2) (1 : Rational) 1 = ⟨4, 0⟩ := by
  constructor <;> decide

/-- The two original paths have different actual midpoint values; the parameter change is genuinely nonlinear. -/
theorem distinct_original_midpoints :
    Path.value (targetEdge 0) (1 : Rational) (1 / 2) ≠ Path.value (sourceEdge 0) 1 (1 / 2) := by decide

/-- The actual original nonlinear parameter derivative vanishes at the initial endpoint. -/
theorem stationary_initial_parameter : parameterDerivative.eval 0 = 0 := by decide

/-- The two actual scan partitions differ from the constructed finite lift of the original source cut. -/
theorem actual_finite_cut_witness : parameterMap (1 / 2) = 1 / 4 ∧ parameterMap (1 / 3) ≠ 1 / 4 := by
  constructor <;> decide

/-- Original endpoint normalization caches remain literal readings of their same original stored path values. -/
theorem original_normalization_caches :
    (targetComparison 1).traversal.initial.length = 4 ∧
      (targetComparison 1).traversal.terminal.length = 6 ∧
        (targetComparison 2).traversal.initial.length = 6 ∧
          (targetComparison 2).traversal.terminal.length = 4 := by
  constructor
  · decide
  · constructor
    · decide
    · constructor <;> decide

/-- Actual original raw programs retain their source-derived interior and endpoint-cut readings. -/
theorem original_raw_readings : (targetEdge 0).doubledWinding = 2 ∧
    (targetEdge 1).doubledWinding = 1 ∧ (targetEdge 2).doubledWinding = 1 :=
  ⟨(raw_agree 0).trans (by decide), (raw_agree 1).trans (by decide), (raw_agree 2).trans (by decide)⟩

/-- Retain new original source outcomes at the actual crossing cut, which has no rational target preimage. -/
private def bracketSourceAttempts := DependentVector.ofFn fun index : Fin 3 =>
  scan (sourceEdge index) (1 / 2) (by decide) (by decide)

/-- Every new source outcome contains its own genuine original whole-cell certificate. -/
private theorem bracket_source_success : ∀ index : Fin 3,
    (bracketSourceAttempts.get index).1.isSome = true ∧ (bracketSourceAttempts.get index).2.isSome = true := by decide

/-- Adopt the retained source outcomes once while leaving the original independent target comparisons unchanged. -/
private def bracketSourceComparisons := DependentVector.ofFn fun index : Fin 3 =>
  certify (sourceEdge index) (source_parameters index).1 (source_parameters index).2
    (1 / 2) (by decide) (by decide) (bracketSourceAttempts.get index)
    (bracket_source_success index).1 (bracket_source_success index).2

/-- Read the same original source comparison cache whose actual cut needs an inverse bracket. -/
private def bracketSourceComparison (index : Fin 3) := bracketSourceComparisons.get index

/-- The source comparison keeps its complete original parameter interval. -/
private theorem bracket_source_interval (index : Fin 3) : (bracketSourceComparison index).interval = interval := by
  dsimp only [bracketSourceComparison, bracketSourceComparisons]
  rewrite [DependentVector.ofFn_get]
  rfl

/-- The additional strict-sign certificates retain the actual mapped bracket without restricting a scan cell. -/
private def bridgeInterval : Interval.Bounds := ⟨parameterMap (2 / 3), parameterMap (3 / 4), by decide⟩

/-- Store the separately constructed source-polynomial margin certificates on the actual whole mapped bracket.

Each original source real polynomial is constant four. Its actual finite
Lipschitz bound is zero, so its original squared sample margin certifies
the entire bracket without assuming semantic nonvanishing implies a
strict-sign certificate. Neither scanner is called here.
-/
private def bridgeCertificates : DependentVector (fun index : Fin 3 =>
    StrictSign (sourceEdge index).realPart bridgeInterval) :=
  DependentVector.ofFn fun index =>
    ⟨parameterMap (2 / 3), ⟨Basic.le_refl _, bridgeInterval.valid⟩, by
      rewrite [source_edge]
      change 0 * Interval.Radius.sampleRadiusSq bridgeInterval (parameterMap (2 / 3)) < (4 : Rational) ^ 2
      decide⟩

/-- The actual source cover admits a certified inverse bracket despite its cut having no rational preimage. -/
private theorem source_cut_bridge (index : Fin 3) : Path.Cover.CutBridge
    (bracketSourceComparison index).traversal.cover parameterMap
    (targetComparison index).interval.lower (targetComparison index).interval.upper := by
  rewrite [target_interval]
  dsimp only [bracketSourceComparison, bracketSourceComparisons]
  rewrite [DependentVector.ofFn_get]
  exact Path.Cover.CutBridge.ofBracket _ _ _ _ _ parameterMap 0 1 (2 / 3) (3 / 4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (.real (bridgeCertificates.get index)) True.intro True.intro

/-- Exact cut lifting genuinely fails for these retained original source covers. -/
theorem original_cut_has_no_exact_lift (index : Fin 3) : ¬ Path.Cover.CutLift
    (bracketSourceComparison index).traversal.cover parameterMap 0 1 := by
  intro lift
  dsimp only [bracketSourceComparison, bracketSourceComparisons] at lift
  rewrite [DependentVector.ofFn_get] at lift
  rcases lift with ⟨middle, _, _, image, _, _⟩
  exact crossing_has_no_rational_preimage middle image

/-- Both original independent geometric crossing sums agree by the genuine finite bracket, without an inverse cut. -/
theorem bracket_crossings_agree (index : Fin 3) :
    (targetComparison index).traversal.crossings = (bracketSourceComparison index).traversal.crossings :=
  (bracketSourceComparison index).crossings_eq_of_cutBridge (targetComparison index) parameterMap (fun _ => 1)
    (by rewrite [bracket_source_interval, target_interval]; decide)
    (by rewrite [bracket_source_interval, target_interval]; decide)
    (fun first last firstInside lastInside ordered => parameter_monotone first last
      (by rewrite [target_interval] at firstInside; exact firstInside)
      (by rewrite [target_interval] at lastInside; exact lastInside) ordered)
    (fun _ _ => by decide) (fun time _ => mapped_values index time) (source_cut_bridge index)

/-- Original open raw readings agree with the source crossing-cut conventions and their original factor four. -/
theorem bracket_raw_agree (index : Fin 3) : (targetEdge index).doubledWinding = (sourceEdge index).doubledWinding :=
  (bracketSourceComparison index).raw_eq_of_cutBridge (targetComparison index) parameterMap (fun _ => 1)
    (by rewrite [bracket_source_interval, target_interval]; decide)
    (by rewrite [bracket_source_interval, target_interval]; decide)
    (fun first last firstInside lastInside ordered => parameter_monotone first last
      (by rewrite [target_interval] at firstInside; exact firstInside)
      (by rewrite [target_interval] at lastInside; exact lastInside) ordered)
    (fun _ _ => by decide) (fun time _ => mapped_values index time) (source_cut_bridge index)

/-- Complete original signed lifts agree through the bracket and preserve both supplied endpoint caches. -/
theorem bracket_turns_agree (index : Fin 3) :
    (targetComparison index).traversal.turn = (bracketSourceComparison index).traversal.turn :=
  (bracketSourceComparison index).turn_eq_of_cutBridge (targetComparison index) parameterMap (fun _ => 1)
    (by rewrite [bracket_source_interval, target_interval]; decide)
    (by rewrite [bracket_source_interval, target_interval]; decide)
    (fun first last firstInside lastInside ordered => parameter_monotone first last
      (by rewrite [target_interval] at firstInside; exact firstInside)
      (by rewrite [target_interval] at lastInside; exact lastInside) ordered)
    (fun _ _ => by decide) (fun time _ => mapped_values index time) (source_cut_bridge index)

/-- The actual bracket encloses the original source crossing strictly, and neither target endpoint is its preimage. -/
theorem actual_inverse_bracket : parameterMap (2 / 3) < 1 / 2 ∧ 1 / 2 < parameterMap (3 / 4) ∧
    bridgeInterval.lower = 4 / 9 ∧ bridgeInterval.upper = 9 / 16 := by
  constructor
  · decide
  · constructor
    · decide
    · constructor <;> decide

/-- The same separately retained sample gives whole-bracket nonzero source values, including the enclosed cut. -/
theorem bridge_whole_interval (index : Fin 3) (time : Rational) (inside : bridgeInterval.Contains time) :
    (sourceEdge index).realPart.eval time ≠ 0 :=
  (bridgeCertificates.get index).eval_ne_zero inside

/-- Both actual original independently scanned paths keep their whole-interval zero exclusions through the bridge. -/
theorem bracket_zero_exclusion (index : Fin 3) (time : Rational) (inside : interval.Contains time) :
    Path.value (sourceEdge index) (1 : Rational) time ≠ 0 ∧ Path.value (targetEdge index) 1 time ≠ 0 := by
  constructor
  · apply Path.value_ne_zero (bracketSourceComparison index).traversal.cover
    rewrite [bracket_source_interval]
    exact inside
  · exact (whole_path_zero_exclusion index time inside).2

/-- Both original endpoint cut phases remain those of their retained samples in all three crossing and axis cases. -/
theorem bracket_endpoint_phases (index : Fin 3) :
    Path.Winding.quarterPhase (targetEdge index) (targetEdge index).start =
        Path.Winding.quarterPhase (sourceEdge index) (sourceEdge index).start ∧
      Path.Winding.quarterPhase (targetEdge index) (targetEdge index).stop =
        Path.Winding.quarterPhase (sourceEdge index) (sourceEdge index).stop :=
  (bracketSourceComparison index).quarterPhases_eq_of_reparameterization
    (targetComparison index) parameterMap (fun _ => 1)
    (by rewrite [bracket_source_interval, target_interval]; decide)
    (by rewrite [bracket_source_interval, target_interval]; decide)
    (fun _ _ => by decide) (fun time _ => mapped_values index time)

/-- The actual crossing fixture retains its positive scanned count despite its cut having no rational preimage. -/
theorem bracket_original_crossing : (targetComparison 0).traversal.crossings = 1 :=
  (bracket_crossings_agree 0).trans (by decide)

/-- Initialize the same original square map once with its actual endpoint values around the irrational inverse cut. -/
private def inverseInitial : Bracket parameterPolynomial.eval (1 / 2) :=
  Bracket.ofInterval parameterPolynomial.eval (1 / 2) interval (by decide) (by decide)

/-- Retain the original parameter polynomial's full paired coefficient bound once. -/
private def parameterModulus := Lipschitz.denseHornerSqBounds parameterPolynomial interval

/-- Retain the same original source real polynomial's full paired coefficient bound once. -/
private def sourceModulus := Lipschitz.denseHornerSqBounds (sourceEdge 0).realPart interval

/-- Retain the actual original source real value at its cut once. -/
private def sourceCutValue := (sourceEdge 0).realPart.eval (1 / 2)

/-- Retain the requested dyadic square radius through the original direct integer cast. -/
private def inverseRequest : Rational := 1 / fromInt 64

/-- The direct original cast retains exactly the displayed dyadic squared request. -/
theorem inverse_request_reading : inverseRequest = 1 / 64 := by
  have reading : (64 : Rational) = fromInt 64 := by
    simpa only [Nat.cast_ofNat] using natCast_eq_fromInt 64
  exact congrArg (fun denominator : Rational => 1 / denominator) reading.symm

/-- Compute a squared image-width request from the same retained nonzero source observation and source modulus. -/
private def inverseTolerance := toleranceSq sourceModulus.slope sourceCutValue inverseRequest

/-- Compute sufficient finite depth from the same original square-map modulus and actual squared tolerance. -/
private def inverseDepth := inverseInitial.sufficientDepth parameterModulus.slope inverseTolerance

/-- The original computed depth indexes this exact stored state-vector type. -/
private abbrev InverseStates := VectorData (Bracket parameterPolynomial.eval (1 / 2)) (inverseDepth + 1)

/-- Materialize every original finite inverse-bracket state once, with its cached midpoint observations. -/
private def inverseStates : InverseStates := inverseInitial.refine inverseDepth

/-- Read the same supplied newest state without another refinement or endpoint evaluation. -/
private def inverseFinal : Bracket parameterPolynomial.eval (1 / 2) :=
  Bracket.latest (depth := inverseDepth) inverseStates

/-- The actual source-cut observation is nonzero. -/
private theorem source_cut_nonzero : sourceCutValue ≠ 0 := by decide

/-- The original user request is a positive squared tolerance. -/
private theorem inverse_request_positive : 0 < inverseRequest := by decide

/-- The cached original source coefficient bound is nonnegative. -/
private theorem source_modulus_nonnegative : 0 ≤ sourceModulus.slope :=
  (Lipschitz.denseHornerSqBounds_nonneg (sourceEdge 0).realPart interval).2

/-- The actual computed tolerance is positive from those same original scalar observations. -/
private theorem inverse_tolerance_positive : 0 < inverseTolerance :=
  toleranceSq_pos source_modulus_nonnegative source_cut_nonzero inverse_request_positive

/-- Construct a genuine original source certificate on the actual computed image bracket from retained caches. -/
private def inverseCertificate : StrictSign (sourceEdge 0).realPart inverseFinal.image :=
  StrictSign.ofInverseBracket (parameterPolynomial := parameterPolynomial)
    (sourcePolynomial := (sourceEdge 0).realPart) (cut := 1 / 2) (root := interval)
    inverseInitial parameterModulus sourceModulus rfl rfl
    sourceCutValue rfl source_cut_nonzero inverseRequest inverseTolerance inverse_request_positive rfl inverseStates rfl
    ⟨by decide, by decide⟩
    (fun first last firstInside lastInside ordered => parameter_monotone first last firstInside lastInside ordered)

/-- Actual parameter refinement puts the new original bracket endpoints in the retained complete target interval. -/
private theorem inverse_parameters : inverseFinal.interval.Refines interval :=
  inverseInitial.refine_latest_refines inverseDepth

/-- Retained endpoint observations identify this same original square-map bracket with its actual image values. -/
private theorem inverse_images :
    inverseFinal.lowerValue = parameterMap inverseFinal.interval.lower ∧
      inverseFinal.upperValue = parameterMap inverseFinal.interval.upper :=
  ⟨inverseFinal.lower_eq, inverseFinal.upper_eq⟩

/-- Adopt a genuine original source half-plane on the same computed bracket without changing either retained scan. -/
private theorem computed_cut_bridge_of_halfPlane (index : Fin 3)
    (cell : Path.HalfPlane (sourceEdge index) inverseFinal.image) :
    Path.Cover.CutBridge (bracketSourceComparison index).traversal.cover
      parameterMap (targetComparison index).interval.lower (targetComparison index).interval.upper := by
  rewrite [target_interval]
  dsimp only [bracketSourceComparison, bracketSourceComparisons]
  rewrite [DependentVector.ofFn_get]
  apply Path.Cover.CutBridge.ofBracket _ _ _ _ _ parameterMap 0 1
    inverseFinal.interval.lower inverseFinal.interval.upper
    (parameter_monotone _ _
      ⟨inverse_parameters.1, inverseFinal.interval.valid.trans inverse_parameters.2⟩
      ⟨inverse_parameters.1.trans inverseFinal.interval.valid, inverse_parameters.2⟩ inverseFinal.interval.valid)
    inverse_parameters.1 inverseFinal.interval.valid inverse_parameters.2
    (by rewrite [← inverse_images.1]; exact inverseFinal.below)
    (by rewrite [← inverse_images.2]; exact inverseFinal.above)
  · exact (inverseFinal.image_eq _) ▸ cell
  · exact True.intro
  · exact True.intro

/-- The finite constructor produces a genuine source-cover bridge without any exact rational preimage. -/
private theorem computed_cut_bridge : Path.Cover.CutBridge (bracketSourceComparison 0).traversal.cover
    parameterMap (targetComparison 0).interval.lower (targetComparison 0).interval.upper :=
  computed_cut_bridge_of_halfPlane 0 (.real inverseCertificate)

/-- The original two independent scans agree through the automatically computed finite bracket and source margin. -/
theorem computed_crossings_agree :
    (targetComparison 0).traversal.crossings = (bracketSourceComparison 0).traversal.crossings :=
  (bracketSourceComparison 0).crossings_eq_of_cutBridge (targetComparison 0) parameterMap (fun _ => 1)
    (by rewrite [bracket_source_interval, target_interval]; decide)
    (by rewrite [bracket_source_interval, target_interval]; decide)
    (fun first last firstInside lastInside ordered => parameter_monotone first last
      (by rewrite [target_interval] at firstInside; exact firstInside)
      (by rewrite [target_interval] at lastInside; exact lastInside) ordered)
    (fun _ _ => by decide) (fun time _ => mapped_values 0 time) computed_cut_bridge

/-- The original raw readings retain their actual factor four after the finite automatically computed bridge. -/
theorem computed_raw_agree : (targetEdge 0).doubledWinding = (sourceEdge 0).doubledWinding :=
  (bracketSourceComparison 0).raw_eq_of_cutBridge (targetComparison 0) parameterMap (fun _ => 1)
    (by rewrite [bracket_source_interval, target_interval]; decide)
    (by rewrite [bracket_source_interval, target_interval]; decide)
    (fun first last firstInside lastInside ordered => parameter_monotone first last
      (by rewrite [target_interval] at firstInside; exact firstInside)
      (by rewrite [target_interval] at lastInside; exact lastInside) ordered)
    (fun _ _ => by decide) (fun time _ => mapped_values 0 time) computed_cut_bridge

/-- The original lifted turns agree from the computed geometric bridge before any source-period interpretation. -/
theorem computed_turn_agree : (targetComparison 0).traversal.turn = (bracketSourceComparison 0).traversal.turn :=
  (bracketSourceComparison 0).turn_eq_of_cutBridge (targetComparison 0) parameterMap (fun _ => 1)
    (by rewrite [bracket_source_interval, target_interval]; decide)
    (by rewrite [bracket_source_interval, target_interval]; decide)
    (fun first last firstInside lastInside ordered => parameter_monotone first last
      (by rewrite [target_interval] at firstInside; exact firstInside)
      (by rewrite [target_interval] at lastInside; exact lastInside) ordered)
    (fun _ _ => by decide) (fun time _ => mapped_values 0 time) computed_cut_bridge

/-- The actual computed image width square is paid by the retained coefficient modulus and original request. -/
theorem computed_image_width_sq : inverseFinal.image.width ^ 2 ≤ inverseTolerance :=
  Inverse.image_width_sq_le parameterPolynomial inverseInitial parameterModulus rfl inverseTolerance
    inverse_tolerance_positive inverseStates rfl

/-- The same supplied original initial state remains the oldest entry of the complete finite refinement vector. -/
theorem retained_initial_bracket : inverseStates.get ⟨inverseDepth, Nat.lt_succ_self inverseDepth⟩ = inverseInitial :=
  inverseInitial.refine_initial inverseDepth

/-- The generated bracket strictly encloses the irrational inverse by its original cached endpoint values. -/
theorem computed_strict_bracket :
    parameterMap inverseFinal.interval.lower < 1 / 2 ∧ 1 / 2 < parameterMap inverseFinal.interval.upper := by
  have lower : parameterMap inverseFinal.interval.lower ≤ 1 / 2 := by
    rewrite [← inverse_images.1]
    exact inverseFinal.below
  have upper : 1 / 2 ≤ parameterMap inverseFinal.interval.upper := by
    rewrite [← inverse_images.2]
    exact inverseFinal.above
  constructor
  · exact ⟨lower, fun reverse => crossing_has_no_rational_preimage _ (Basic.le_antisymm _ _ lower reverse)⟩
  · exact ⟨upper, fun reverse => crossing_has_no_rational_preimage _ (Basic.le_antisymm _ _ reverse upper)⟩

/-- Actual first and second midpoint decisions retain the opposite original endpoint observations. -/
theorem computed_endpoint_cache_readbacks :
    inverseInitial.bisect.upperValue = inverseInitial.upperValue ∧
      inverseInitial.bisect.bisect.lowerValue = inverseInitial.bisect.lowerValue :=
  ⟨inverseInitial.bisect_upper_of_before (by decide), inverseInitial.bisect.bisect_lower_of_after (by decide)⟩

/-- The unrefined retained state genuinely exceeds the requested image-width square. -/
theorem coarse_state_exceeds_request : inverseTolerance < inverseInitial.image.width ^ 2 := by decide

/-- The generated half-plane certifies the actual original source coordinate throughout its actual image bracket. -/
theorem computed_source_nonzero (time : Rational) (inside : inverseFinal.image.Contains time) :
    (sourceEdge 0).realPart.eval time ≠ 0 := inverseCertificate.eval_ne_zero inside

/-- Retain the nonconstant imaginary source polynomial's actual paired coefficient bound once. -/
private def imaginaryModulus := Lipschitz.denseHornerSqBounds (sourceEdge 1).imagPart interval

/-- Retain its actual nonzero source-cut observation once, despite its original zero initial value. -/
private def imaginaryCutValue := (sourceEdge 1).imagPart.eval (1 / 2)

/-- The same requested square radius also pays this actual nonconstant source-coordinate margin. -/
private theorem imaginary_tolerance_eq :
    inverseTolerance = toleranceSq imaginaryModulus.slope imaginaryCutValue inverseRequest := by decide

/-- Adopt the same computed complete state vector in the genuine nonconstant imaginary-coordinate certificate. -/
private def imaginaryCertificate : StrictSign (sourceEdge 1).imagPart inverseFinal.image :=
  StrictSign.ofInverseBracket (parameterPolynomial := parameterPolynomial)
    (sourcePolynomial := (sourceEdge 1).imagPart) (cut := 1 / 2) (root := interval)
    inverseInitial parameterModulus imaginaryModulus rfl rfl
    imaginaryCutValue rfl (by decide) inverseRequest inverseTolerance inverse_request_positive imaginary_tolerance_eq
    inverseStates rfl ⟨by decide, by decide⟩
    (fun first last firstInside lastInside ordered => parameter_monotone first last firstInside lastInside ordered)

/-- The second original source cover adopts that imaginary half-plane over the exact same original state cache. -/
private theorem computed_imaginary_cut_bridge : Path.Cover.CutBridge (bracketSourceComparison 1).traversal.cover
    parameterMap (targetComparison 1).interval.lower (targetComparison 1).interval.upper :=
  computed_cut_bridge_of_halfPlane 1 (.imaginary imaginaryCertificate)

/-- Independent scans agree through the computed nonconstant-coordinate margin and retain the original axis start. -/
theorem computed_imaginary_turn_agree :
    (targetComparison 1).traversal.turn = (bracketSourceComparison 1).traversal.turn :=
  (bracketSourceComparison 1).turn_eq_of_cutBridge (targetComparison 1) parameterMap (fun _ => 1)
    (by rewrite [bracket_source_interval, target_interval]; decide)
    (by rewrite [bracket_source_interval, target_interval]; decide)
    (fun first last firstInside lastInside ordered => parameter_monotone first last
      (by rewrite [target_interval] at firstInside; exact firstInside)
      (by rewrite [target_interval] at lastInside; exact lastInside) ordered)
    (fun _ _ => by decide) (fun time _ => mapped_values 1 time) computed_imaginary_cut_bridge

/-- The actual imaginary image bracket omits the original zero imaginary endpoint. -/
theorem original_axis_outside_imaginary_cell :
    (sourceEdge 1).imagPart.eval 0 = 0 ∧ ¬inverseFinal.image.Contains 0 := by
  constructor
  · decide
  · intro inside
    exact imaginaryCertificate.eval_ne_zero inside (by decide)

/-- Both original coordinate certificates keep the source cut as their exact retained sample. -/
theorem computed_certificate_samples : inverseCertificate.sample = 1 / 2 ∧ imaginaryCertificate.sample = 1 / 2 :=
  ⟨StrictSign.ofInverseBracket_sample, StrictSign.ofInverseBracket_sample⟩

/-- Retain each original imaginary-coordinate coefficient cache once for the automatic cover constructor. -/
private def automaticImaginaryModuli := vectorOfFn fun index : Fin 3 =>
  Lipschitz.denseHornerSqBounds (sourceEdge index).imagPart interval

/-- All original real-coordinate owners admit the same supplied constant-coordinate coefficient cache. -/
private theorem automatic_real_modulus (index : Fin 3) :
    sourceModulus = Lipschitz.denseHornerSqBounds (sourceEdge index).realPart interval := by
  dsimp only [sourceModulus]
  rewrite [source_edge, source_edge]
  rfl

/-- The exact certified cache type retains the original comparison cover and the original square-map modulus. -/
private abbrev AutomaticResult (index : Fin 3) := Path.Cover.Inverse.Result parameterPolynomial parameterModulus
  sourceModulus (automaticImaginaryModuli index) inverseRequest
  (bracketSourceComparison index).traversal.cover interval

/-- Construct each original cut relation automatically while adopting the same original endpoint observations. -/
private def automaticResults : DependentVector AutomaticResult := DependentVector.ofFn fun index =>
  Path.Cover.Inverse.build parameterPolynomial interval interval
    parameterModulus sourceModulus (automaticImaginaryModuli index) rfl (automatic_real_modulus index)
    (vectorOfFn_apply _ index) inverseRequest inverse_request_positive parameter_monotone
    (bracketSourceComparison index).traversal.cover
    (by rewrite [bracket_source_interval]; exact ⟨Basic.le_refl _, Basic.le_refl _⟩)
    interval ⟨Basic.le_refl _, Basic.le_refl _⟩ inverseInitial.lowerValue inverseInitial.upperValue rfl rfl
    (by rewrite [bracket_source_interval]; exact ⟨by decide, by decide⟩)

/-- The same supplied comparison cover now receives its cut bridge from the general finite constructor. -/
private theorem automatic_cut_bridge (index : Fin 3) : Path.Cover.CutBridge
    (bracketSourceComparison index).traversal.cover parameterMap
    (targetComparison index).interval.lower (targetComparison index).interval.upper := by
  rewrite [target_interval]
  exact (automaticResults.get index).cutBridge

/-- All three original independent scan pairs agree by automatically constructed genuine finite brackets. -/
theorem automatic_crossings_agree (index : Fin 3) :
    (targetComparison index).traversal.crossings = (bracketSourceComparison index).traversal.crossings :=
  (bracketSourceComparison index).crossings_eq_of_cutBridge (targetComparison index) parameterMap (fun _ => 1)
    (by rewrite [bracket_source_interval, target_interval]; decide)
    (by rewrite [bracket_source_interval, target_interval]; decide)
    (fun first last firstInside lastInside ordered => parameter_monotone first last
      (by rewrite [target_interval] at firstInside; exact firstInside)
      (by rewrite [target_interval] at lastInside; exact lastInside) ordered)
    (fun _ _ => by decide) (fun time _ => mapped_values index time) (automatic_cut_bridge index)

/-- Original raw factor-four and signed-lift agreement retain both axis cases. -/
theorem automatic_raw_and_turn (index : Fin 3) :
    (targetEdge index).doubledWinding = (sourceEdge index).doubledWinding ∧
      (targetComparison index).traversal.turn = (bracketSourceComparison index).traversal.turn := by
  constructor
  · exact (bracketSourceComparison index).raw_eq_of_cutBridge (targetComparison index) parameterMap (fun _ => 1)
      (by rewrite [bracket_source_interval, target_interval]; decide)
      (by rewrite [bracket_source_interval, target_interval]; decide)
      (fun first last firstInside lastInside ordered => parameter_monotone first last
        (by rewrite [target_interval] at firstInside; exact firstInside)
        (by rewrite [target_interval] at lastInside; exact lastInside) ordered)
      (fun _ _ => by decide) (fun time _ => mapped_values index time) (automatic_cut_bridge index)
  · exact (bracketSourceComparison index).turn_eq_of_cutBridge (targetComparison index) parameterMap (fun _ => 1)
      (by rewrite [bracket_source_interval, target_interval]; decide)
      (by rewrite [bracket_source_interval, target_interval]; decide)
      (fun first last firstInside lastInside ordered => parameter_monotone first last
        (by rewrite [target_interval] at firstInside; exact firstInside)
        (by rewrite [target_interval] at lastInside; exact lastInside) ordered)
      (fun _ _ => by decide) (fun time _ => mapped_values index time) (automatic_cut_bridge index)

/-- Four actual scanner attempts retain the genuine nested source partition. -/
private def nestedAttempts :=
  (Prepare.cauchyEventResolution? (sourceEdge 0).realPart (sourceEdge 0).imagPart ⟨0, 1 / 4, by decide⟩,
    Prepare.cauchyEventResolution? (sourceEdge 0).realPart (sourceEdge 0).imagPart ⟨1 / 4, 1 / 2, by decide⟩,
    Prepare.cauchyEventResolution? (sourceEdge 0).realPart (sourceEdge 0).imagPart ⟨1 / 2, 3 / 4, by decide⟩,
    Prepare.cauchyEventResolution? (sourceEdge 0).realPart (sourceEdge 0).imagPart ⟨3 / 4, 1, by decide⟩)

/-- Every original nested scanner attempt retains its successful whole-cell payload. -/
private theorem nested_success : nestedAttempts.1.isSome = true ∧ nestedAttempts.2.1.isSome = true ∧
    nestedAttempts.2.2.1.isSome = true ∧ nestedAttempts.2.2.2.isSome = true := by decide

/-- Retain the actual three-cut source comparison without changing either earlier original scan bank. -/
private def nestedComparison : Comparison (sourceEdge 0) (1 : Rational) :=
  Comparison.ofResolution (interval := interval) (by decide) (source_parameters 0).1 (source_parameters 0).2
    (.split (1 / 2) (by decide) (by decide)
      (.split (1 / 4) (by decide) (by decide)
        (.cell (nestedAttempts.1.get nested_success.1)) (.cell (nestedAttempts.2.1.get nested_success.2.1)))
      (.split (3 / 4) (by decide) (by decide)
        (.cell (nestedAttempts.2.2.1.get nested_success.2.2.1))
        (.cell (nestedAttempts.2.2.2.get nested_success.2.2.2))))

/-- Recursively construct every actual nested inverse bracket using the same one supplied square-map fold. -/
private def nestedResult : Path.Cover.Inverse.Result parameterPolynomial parameterModulus sourceModulus
    (automaticImaginaryModuli 0) inverseRequest nestedComparison.traversal.cover interval :=
  Path.Cover.Inverse.build parameterPolynomial interval interval parameterModulus sourceModulus
    (automaticImaginaryModuli 0) rfl rfl (vectorOfFn_apply _ 0)
    inverseRequest inverse_request_positive parameter_monotone nestedComparison.traversal.cover
    ⟨Basic.le_refl _, Basic.le_refl _⟩ interval ⟨Basic.le_refl _, Basic.le_refl _⟩
    inverseInitial.lowerValue inverseInitial.upperValue rfl rfl ⟨by decide, by decide⟩

/-- The original target scan agrees with all three original source cuts through the retained recursive work. -/
theorem nested_crossings_agree : (targetComparison 0).traversal.crossings = nestedComparison.traversal.crossings :=
  nestedComparison.crossings_eq_of_cutBridge (targetComparison 0) parameterMap (fun _ => 1)
    (by rewrite [target_interval]; decide) (by rewrite [target_interval]; decide)
    (fun first last firstInside lastInside ordered => parameter_monotone first last
      (by rewrite [target_interval] at firstInside; exact firstInside)
      (by rewrite [target_interval] at lastInside; exact lastInside) ordered)
    (fun _ _ => by decide) (fun time _ => mapped_values 0 time)
    (by rewrite [target_interval]; exact nestedResult.cutBridge)

/-- Swap the actual source coordinates to force a zero real observation at the irrational inverse cut. -/
private def imaginarySourceEdge : PolynomialEdge :=
  ⟨(sourceEdge 0).imagPart, (sourceEdge 0).realPart, 0, 1⟩

/-- The distinct actual target owner retains the genuine quadratic coordinate swap. -/
private def imaginaryTargetEdge : PolynomialEdge :=
  ⟨(targetEdge 0).imagPart, (targetEdge 0).realPart, 0, 1⟩

/-- Retain the actual independent source and target scanner attempts for the imaginary-coordinate selection client. -/
private def imaginaryAttempts :=
  (scan imaginarySourceEdge (1 / 2) (by decide) (by decide),
    scan imaginaryTargetEdge (1 / 3) (by decide) (by decide))

/-- Both actual independent scan banks retain successful whole-cell payloads. -/
private theorem imaginary_success :
    imaginaryAttempts.1.1.isSome = true ∧ imaginaryAttempts.1.2.isSome = true ∧
      imaginaryAttempts.2.1.isSome = true ∧ imaginaryAttempts.2.2.isSome = true := by decide

/-- Adopt the source scan's exact original certificates and endpoint caches once. -/
private def imaginarySourceComparison := certify imaginarySourceEdge rfl rfl (1 / 2) (by decide) (by decide)
  imaginaryAttempts.1 imaginary_success.1 imaginary_success.2.1

/-- Adopt the distinct target scan's exact original certificates and endpoint caches once. -/
private def imaginaryTargetComparison := certify imaginaryTargetEdge rfl rfl (1 / 3) (by decide) (by decide)
  imaginaryAttempts.2 imaginary_success.2.2.1 imaginary_success.2.2.2

/-- Retain the original nonconstant real-coordinate modulus once, independently of its zero cut sample. -/
private def imaginaryRealModulus := Lipschitz.denseHornerSqBounds imaginarySourceEdge.realPart interval

/-- The finite constructor selects the actual nonzero imaginary coordinate without a requested coordinate premise. -/
private def imaginaryResult : Path.Cover.Inverse.Result parameterPolynomial parameterModulus
    imaginaryRealModulus sourceModulus inverseRequest imaginarySourceComparison.traversal.cover interval :=
  Path.Cover.Inverse.build parameterPolynomial interval interval parameterModulus imaginaryRealModulus sourceModulus
    rfl rfl rfl inverseRequest inverse_request_positive parameter_monotone imaginarySourceComparison.traversal.cover
    ⟨Basic.le_refl _, Basic.le_refl _⟩ interval ⟨Basic.le_refl _, Basic.le_refl _⟩
    inverseInitial.lowerValue inverseInitial.upperValue rfl rfl ⟨by decide, by decide⟩

/-- Both actual coordinate-swapped paths agree under the same nonlinear map on every original parameter. -/
private theorem imaginary_mapped_values (time : Rational) :
    Path.value imaginaryTargetEdge (1 : Rational) time =
      Pair.scale 1 (Path.value imaginarySourceEdge 1 (parameterMap time)) := by
  have source := mapped_values 0 time
  apply Pair.ext
  · exact congrArg Pair.im source
  · exact congrArg Pair.re source

/-- The genuine zero-real-cut client retains both independent crossings and complete signed-lift agreement. -/
theorem imaginary_automatic_agreement :
    imaginaryTargetComparison.traversal.crossings = imaginarySourceComparison.traversal.crossings ∧
      imaginaryTargetComparison.traversal.turn = imaginarySourceComparison.traversal.turn := by
  constructor
  · exact imaginarySourceComparison.crossings_eq_of_cutBridge imaginaryTargetComparison parameterMap (fun _ => 1)
      (by decide) (by decide) parameter_monotone (fun _ _ => by decide)
      (fun time _ => imaginary_mapped_values time) imaginaryResult.cutBridge
  · exact imaginarySourceComparison.turn_eq_of_cutBridge imaginaryTargetComparison parameterMap (fun _ => 1)
      (by decide) (by decide) parameter_monotone (fun _ _ => by decide)
      (fun time _ => imaginary_mapped_values time) imaginaryResult.cutBridge

/-- The automatically selected imaginary-coordinate bridge also preserves the actual original raw reading. -/
theorem imaginary_automatic_raw : imaginaryTargetEdge.doubledWinding = imaginarySourceEdge.doubledWinding :=
  imaginarySourceComparison.raw_eq_of_cutBridge imaginaryTargetComparison parameterMap (fun _ => 1)
    (by decide) (by decide) parameter_monotone (fun _ _ => by decide)
    (fun time _ => imaginary_mapped_values time) imaginaryResult.cutBridge

/-- The selected source cut genuinely has zero real coordinate and nonzero imaginary coordinate. -/
theorem imaginary_actual_cut : imaginarySourceEdge.realPart.eval (1 / 2) = 0 ∧
    imaginarySourceEdge.imagPart.eval (1 / 2) = 4 := by constructor <;> decide

/-- Inspect the actual nested retained cache's three straddled-cut occurrences. -/
private def nestedCacheShape : Bool :=
  match nestedResult.val with
  | Sum.inr ⟨_, _, Sum.inr _, Sum.inr _⟩ => true
  | _ => false

/-- All actual nested work retains its original observation, tolerance and state-vector construction provenance. -/
theorem nested_cache_provenance : Path.Cover.Inverse.Cache.Certified sourceModulus
    (automaticImaginaryModuli 0) inverseRequest nestedComparison.traversal.cover interval.lower interval.upper
    nestedResult.val := nestedResult.property

/-- Inspect the actual coordinate tag retained by the automatically constructed half-plane. -/
private def imaginaryCacheChoice : Bool :=
  match imaginaryResult.val with
  | Sum.inr ⟨_, data, _, _⟩ =>
      match data.cell with
      | .imaginary _ => true
      | .imaginaryBound _ => true
      | .real _ => false
      | .realBound _ => false
  | _ => false

/-- The real-zero client actually retains the computed imaginary half-plane, rather than a requested coordinate. -/
theorem imaginary_selected_coordinate : imaginaryCacheChoice = true := by decide

/-- Read the original second bisection state from the retained complete vector. -/
private def subqueryInitial : Bracket parameterPolynomial.eval (1 / 2) :=
  inverseStates.get ⟨inverseDepth - 2, by decide⟩

/-- The same retained state supplies a genuine smaller query interval. -/
theorem subquery_parameters : subqueryInitial.interval.lower = 1 / 2 ∧
    subqueryInitial.interval.upper = 3 / 4 := by constructor <;> decide

/-- The actual cached endpoint readbacks identify the same retained smaller interval. -/
private theorem subquery_interval : subqueryInitial.interval = ⟨1 / 2, 3 / 4, by decide⟩ := by
  have readback : ∀ query : Interval.Bounds, query.lower = 1 / 2 → query.upper = 3 / 4 →
      query = ⟨1 / 2, 3 / 4, by decide⟩ := by
    intro query first last
    cases query with
    | mk lower upper valid =>
        cases first
        cases last
        rfl
  exact readback _ subquery_parameters.1 subquery_parameters.2

/-- The original complete-root coefficient bound is strictly larger than the fold on this actual smaller query. -/
theorem subquery_modulus_strict :
    (Lipschitz.denseHornerSqBounds parameterPolynomial subqueryInitial.interval).slope < parameterModulus.slope := by
  rewrite [subquery_interval]
  decide

/-- Adopt the same original endpoint caches and global polynomial fold in a genuine smaller recursive query. -/
private def subqueryResult : Path.Cover.Inverse.Result parameterPolynomial parameterModulus sourceModulus
    (automaticImaginaryModuli 0) inverseRequest nestedComparison.traversal.cover subqueryInitial.interval :=
  Path.Cover.Inverse.build parameterPolynomial interval interval parameterModulus sourceModulus
    (automaticImaginaryModuli 0) rfl rfl (vectorOfFn_apply _ 0)
    inverseRequest inverse_request_positive parameter_monotone nestedComparison.traversal.cover
    ⟨Basic.le_refl _, Basic.le_refl _⟩ subqueryInitial.interval
    (by rewrite [subquery_interval]; exact ⟨by decide, by decide⟩)
    subqueryInitial.lowerValue subqueryInitial.upperValue subqueryInitial.lower_eq subqueryInitial.upper_eq
    ⟨by rewrite [subqueryInitial.lower_eq, subquery_parameters.1]; decide,
      by rewrite [subqueryInitial.upper_eq, subquery_parameters.2]; decide⟩

/-- Inspect both actual skipped child branches around the retained smaller root bracket. -/
private def subqueryCacheShape : Bool :=
  match subqueryResult.val with
  | Sum.inr ⟨_, _, Sum.inl (Sum.inr _), Sum.inl (Sum.inl _)⟩ => true
  | _ => false

/-- The actual smaller-query cache retains every original branch decision and local vector provenance. -/
theorem subquery_cache_provenance : Path.Cover.Inverse.Cache.Certified sourceModulus
    (automaticImaginaryModuli 0) inverseRequest nestedComparison.traversal.cover
    subqueryInitial.interval.lower subqueryInitial.interval.upper subqueryResult.val := subqueryResult.property

/-- Read the actual nested, imaginary-coordinate and skipped-child cache shapes for compiled regression execution. -/
public def cacheReadings : Bool × Bool × Bool := (nestedCacheShape, imaginaryCacheChoice, subqueryCacheShape)

/-- Every retained recursive result still gives its original cover relation on the actual smaller query endpoints. -/
theorem subquery_geometric_bridge : Path.Cover.CutBridge nestedComparison.traversal.cover parameterMap
    subqueryInitial.interval.lower subqueryInitial.interval.upper := subqueryResult.cutBridge

end TestPurelib.Geometry.Rational.TurningReparameterizations
