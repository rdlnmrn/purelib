module

import Purelib.RationalFunctions.Curve.Canonical.Circle.Turning
import Purelib.RationalFunctions.Curve.Turning.Join
import Purelib.RationalFunctions.Curve.Turning.Subdivision
import Purelib.RationalFunctions.Curve.Turning.Substitution
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Events.Prepare
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Reversal
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Affine
import Purelib.Data.Rat.Interval.Bisection
import Purelib.Data.Gaussian.Basic
import Purelib.Polynomial.Dense.Gaussian.Substitution.Affine
import Purelib.Polynomial.Dense.Gaussian.Path.Components
import Purelib.RationalFunctions.Path.Polynomial
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Original circle differential and independent winding regressions

Two original opposite stereographic semicircles adopt the same original
turning expression. A bounded private scanner retains the original successful
whole-cell certificates and actual rational cuts. Their signed counts are
computed from those retained original comparisons, without a candidate count.
-/

namespace TestPurelib.RationalFunctions.CircleTurning

open Purelib.Data
open Purelib.Data.Rat (Interval)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Polynomial.Dense.Rational.CauchyIndex.Events
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.RationalFunctions.Curve
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.RationalFunctions
open Purelib.RationalFunctions.Path.Polynomial (quotientEdge quotientPathReal quotientPathImag)
open Purelib.Polynomial.Ascending
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)

/-- The original closed semicircle parameter interval retains its original minus-one and one endpoints. -/
private def interval : Interval.Bounds := ⟨-1, 1, by decide⟩

/-- Retain the actual original right semicircle's derivative and polynomial path caches once. -/
private def right := Turning.Prepared.ofCurve (Circle.circle 1) (-1) 1

/-- Retain the actual original opposite semicircle's own derivative and polynomial path caches once. -/
private def left := Turning.Prepared.ofCurve (Circle.circle (-1)) (-1) 1

/-- Three original affine Horner stages adopt their exact checked intermediate polynomial tables. -/
private theorem compose_three (first second third : Canonical)
    (firstCache secondCache result : DensePolynomial Canonical)
    (first_eq : Substitution.Affine.mulLine 0 1 0 +
      DensePolynomial.constant first = firstCache)
    (second_eq : Substitution.Affine.mulLine 0 1 firstCache +
      DensePolynomial.constant second = secondCache)
    (result_eq : Substitution.Affine.mulLine 0 1 secondCache +
      DensePolynomial.constant third = result) :
    Substitution.Affine.composeLine ⟨[first, second, third]⟩ 0 1 = result := by
  dsimp only [Substitution.Affine.composeLine, Substitution.Affine.composeLineCoeffs, List.foldl]
  rewrite [first_eq, second_eq, result_eq]
  rfl

/-- The actual original unit-circle affine numerator fold has this exact original three-coefficient table. -/
private theorem right_numerator : Substitution.Affine.composeLine (Circle.circle 1).numerator 0 1 =
    (⟨[⟨-1, 0⟩, ⟨0, 2⟩, 1]⟩ : DensePolynomial Canonical) := by
  have coefficients : (Circle.circle 1).numerator = (⟨[⟨-1, 0⟩, ⟨0, 2⟩, 1]⟩ : DensePolynomial Canonical) := by decide
  rewrite [coefficients]
  apply compose_three _ _ _ ⟨[⟨-1, 0⟩]⟩ ⟨[⟨-1, 0⟩, ⟨0, 2⟩]⟩
  all_goals rewrite [Substitution.Affine.mulLine_coordinate]; decide

/-- The actual original opposite-circle affine numerator fold has its own exact three-coefficient table. -/
private theorem left_numerator : Substitution.Affine.composeLine (Circle.circle (-1)).numerator 0 1 =
    (⟨[1, ⟨0, -2⟩, ⟨-1, 0⟩]⟩ : DensePolynomial Canonical) := by
  have coefficients : (Circle.circle (-1)).numerator =
      (⟨[1, ⟨0, -2⟩, ⟨-1, 0⟩]⟩ : DensePolynomial Canonical) := by decide
  rewrite [coefficients]
  apply compose_three _ _ _ ⟨[1]⟩ ⟨[1, ⟨0, -2⟩]⟩
  all_goals rewrite [Substitution.Affine.mulLine_coordinate]; decide

/-- Both original circle denominators have the same exact checked affine Horner table. -/
private theorem denominator (base : Canonical) : Substitution.Affine.composeLine
    (Circle.circle base).denominator 0 1 = (⟨[1, 0, 1]⟩ : DensePolynomial Canonical) := by
  change Substitution.Affine.composeLine ⟨[1, 0, 1]⟩ 0 1 = _
  apply compose_three _ _ _ ⟨[1]⟩ ⟨[1, 0]⟩
  all_goals rewrite [Substitution.Affine.mulLine_coordinate]; decide

/-- The actual retained right-circle path has the checked original degree-four coordinate tables. -/
private theorem right_edge : right.edge =
    (⟨⟨[-1, 0, 0, 0, 1]⟩, ⟨[2, 0, 2, 0]⟩, -1, 1⟩ : PolynomialEdge) := by
  rewrite [right.edge_eq]
  dsimp only [quotientEdge, quotientPathReal, quotientPathImag,
    Gaussian.Path.Components.pathReal, Gaussian.Path.Components.pathImag]
  simp only [right_numerator, denominator]
  decide

/-- The actual retained opposite-circle path has its own checked original coordinate tables. -/
private theorem left_edge : left.edge =
    (⟨⟨[1, 0, 0, 0, -1]⟩, ⟨[-2, 0, -2, 0]⟩, -1, 1⟩ : PolynomialEdge) := by
  rewrite [left.edge_eq]
  dsimp only [quotientEdge, quotientPathReal, quotientPathImag,
    Gaussian.Path.Components.pathReal, Gaussian.Path.Components.pathImag]
  simp only [left_numerator, denominator]
  decide

/-- A bounded private fixture attempt adopts actual scanner certificates and original midpoint cuts.

Failure returns none for this finite attempt and asserts no global zero or
nonvanishing conclusion. Successful nodes retain their exact actual scanner
certificates; recursive calls reuse the original polynomial edge owner.
-/
private def scan (edge : PolynomialEdge) : (fuel : Nat) → (interval : Interval.Bounds) →
    interval.lower < interval.upper → Option (Path.Winding.Resolution edge interval) :=
  Nat.rec
    (fun interval _proper =>
      (Prepare.cauchyEventResolution? edge.realPart edge.imagPart interval).map (fun certificate => .cell certificate))
    (fun _remaining recursive interval proper =>
      let attempt := Prepare.cauchyEventResolution? edge.realPart edge.imagPart interval
      match attempt with
      | some certificate => some (.cell certificate)
      | none =>
          let cut := Interval.Bisection.midpoint interval
          have afterStart := Interval.Bisection.lower_lt_midpoint interval proper
          have beforeStop := Interval.Bisection.midpoint_lt_upper interval proper
          match recursive ⟨interval.lower, cut, afterStart.le⟩ afterStart,
              recursive ⟨cut, interval.upper, beforeStop.le⟩ beforeStop with
          | some first, some second => some (.split cut afterStart beforeStop first second)
          | _, _ => none)

/-- Retain the bounded original right-semicycle scanner outcome. -/
private def rightAttempt := scan right.edge 6 interval (by decide)

/-- Retain the bounded original opposite-semicycle scanner outcome. -/
private def leftAttempt := scan left.edge 6 interval (by decide)

/-- A depth-zero original attempt remains unresolved and makes no zero-exclusion claim. -/
theorem original_coarse_unresolved : (scan right.edge 0 interval (by decide)).isSome = false := by
  rewrite [right_edge]
  decide

/-- The bounded actual right-circle scanner finds original whole-cell certificates. -/
theorem original_right_accepted : rightAttempt.isSome = true := by
  dsimp only [rightAttempt]
  rewrite [right_edge]
  decide

/-- The bounded actual opposite-circle scanner finds its own original whole-cell certificates. -/
theorem original_left_accepted : leftAttempt.isSome = true := by
  dsimp only [leftAttempt]
  rewrite [left_edge]
  decide

/-- Adopt the exact successful right-circle resolution into its original winding comparison. -/
private def rightComparison : Path.Winding.Comparison right.edge (1 : Rational) :=
  Path.Winding.Comparison.ofResolution (by decide) rfl rfl (rightAttempt.get original_right_accepted)

/-- Adopt the exact successful opposite-circle resolution into its own original winding comparison. -/
private def leftComparison : Path.Winding.Comparison left.edge (1 : Rational) :=
  Path.Winding.Comparison.ofResolution (by decide) rfl rfl (leftAttempt.get original_left_accepted)

/-- Retain the actual original right-curve differential identity alongside its independent original comparison. -/
private def rightReduction : Turning.Reduction right Circle.kernel (1 : Rational) :=
  Turning.Reduction.ofComparison rightComparison (Circle.pullback 1 (by decide) right rightComparison.interval)

/-- Retain the actual opposite-curve differential identity alongside its own independent original comparison. -/
private def leftReduction : Turning.Reduction left Circle.kernel (1 : Rational) :=
  Turning.Reduction.ofComparison leftComparison (Circle.pullback (-1) (by decide) left leftComparison.interval)

/-- The two original whole-path covers independently compute one positive-cut crossing and no left-cut crossing. -/
theorem original_crossings : rightReduction.1.traversal.crossings = 1 ∧ leftReduction.1.traversal.crossings = 0 := by
  constructor <;> decide

/-- The actual lower-axis direction retains its own original normalized pair. -/
private def south : Direction (1 : Rational) := Direction.ofPair ⟨0, -1⟩ (by decide)

/-- The actual upper-axis direction retains its own original normalized pair. -/
private def north : Direction (1 : Rational) := Direction.ofPair ⟨0, 1⟩ (by decide)

/-- The original right comparison adopts its actual lower and upper endpoint directions through the positive scale. -/
private theorem right_directions : rightReduction.1.traversal.initial.direction = south ∧
    rightReduction.1.traversal.terminal.direction = north := by
  constructor
  · apply rightReduction.2.sample_direction_eq_of_position_eq _
      ⟨Rat.Fraction.Order.Basic.le_refl _, rightReduction.1.interval.valid⟩
    change (⟨((Circle.circle 1).point (-1)).re, ((Circle.circle 1).point (-1)).im⟩ : Pair Rational 1) = south.value
    apply Pair.ext <;> decide
  · apply rightReduction.2.sample_direction_eq_of_position_eq _
      ⟨rightReduction.1.interval.valid, Rat.Fraction.Order.Basic.le_refl _⟩
    change (⟨((Circle.circle 1).point 1).re, ((Circle.circle 1).point 1).im⟩ : Pair Rational 1) = north.value
    apply Pair.ext <;> decide

/-- The original opposite comparison adopts its actual upper and lower endpoint directions through its own scale. -/
private theorem left_directions : leftReduction.1.traversal.initial.direction = north ∧
    leftReduction.1.traversal.terminal.direction = south := by
  constructor
  · apply leftReduction.2.sample_direction_eq_of_position_eq _
      ⟨Rat.Fraction.Order.Basic.le_refl _, leftReduction.1.interval.valid⟩
    change (⟨((Circle.circle (-1)).point (-1)).re,
      ((Circle.circle (-1)).point (-1)).im⟩ : Pair Rational 1) = north.value
    apply Pair.ext <;> decide
  · apply leftReduction.2.sample_direction_eq_of_position_eq _
      ⟨leftReduction.1.interval.valid, Rat.Fraction.Order.Basic.le_refl _⟩
    change (⟨((Circle.circle (-1)).point 1).re,
      ((Circle.circle (-1)).point 1).im⟩ : Pair Rational 1) = south.value
    apply Pair.ext <;> decide

/-- Read an original retained endpoint phase from its exact cached direction and a checked scalar phase. -/
private theorem sample_phase {edge : PolynomialEdge} {time : Rational} (sample : Path.Sample edge (1 : Rational) time)
    (direction : Direction (1 : Rational)) (same : sample.direction = direction) (phase : Int)
    (computed : Sign.Pair.Cut.quarterPhase
      (Sign.ofCoordinate direction.value.re) (Sign.ofCoordinate direction.value.im) = phase) :
    Path.Winding.quarterPhase edge time = phase :=
  sample.quarterPhase_readback.trans
    ((congrArg (fun value : Direction (1 : Rational) => Sign.Pair.Cut.quarterPhase
      (Sign.ofCoordinate value.value.re) (Sign.ofCoordinate value.value.im)) same).trans computed)

/-- The actual original axis endpoints retain phases three and one in their original positive-real cut. -/
theorem original_axis_phases : Path.Winding.quarterPhase right.edge right.edge.start = 3 ∧
    Path.Winding.quarterPhase right.edge right.edge.stop = 1 ∧
    Path.Winding.quarterPhase left.edge left.edge.start = 1 ∧
    Path.Winding.quarterPhase left.edge left.edge.stop = 3 := by
  have first := sample_phase rightReduction.1.traversal.initial south right_directions.1 3 (by decide)
  have second := sample_phase rightReduction.1.traversal.terminal north right_directions.2 1 (by decide)
  have third := sample_phase leftReduction.1.traversal.initial north left_directions.1 1 (by decide)
  have fourth := sample_phase leftReduction.1.traversal.terminal south left_directions.2 3 (by decide)
  rewrite [rightReduction.1.start_eq] at first
  rewrite [rightReduction.1.stop_eq] at second
  rewrite [leftReduction.1.start_eq] at third
  rewrite [leftReduction.1.stop_eq] at fourth
  exact ⟨first, second, third, fourth⟩

/-- The two actual open semicircle raw programs each read two with their own original cut endpoint corrections. -/
theorem original_open_raw : right.edge.doubledWinding = 2 ∧ left.edge.doubledWinding = 2 := by
  have first := rightReduction.raw_eq
  have second := leftReduction.raw_eq
  rewrite [original_axis_phases.1, original_axis_phases.2.1, original_crossings.1] at first
  rewrite [original_axis_phases.2.2.1, original_axis_phases.2.2.2, original_crossings.2] at second
  exact ⟨first, second⟩
/-- Both original semicircles compute positive half turns from their actual endpoint caches and whole-path counts. -/
theorem original_half_turns : rightReduction.turn = Lifted.halfTurn (by decide) ∧
    leftReduction.turn = Lifted.halfTurn (by decide) := by
  constructor
  · dsimp only [Turning.Reduction.turn, Path.Traversal.turn]
    rewrite [right_directions.1, right_directions.2, original_crossings.1]
    apply Lifted.ext
    · apply Direction.ext
      apply Pair.ext <;> decide
    · decide
  · dsimp only [Turning.Reduction.turn, Path.Traversal.turn]
    rewrite [left_directions.1, left_directions.2, original_crossings.2]
    apply Lifted.ext
    · apply Direction.ext
      apply Pair.ext <;> decide
    · decide

/-- The actual original quotient charts meet at the upper axis and close at the lower axis. -/
theorem original_curve_meetings : (Circle.circle 1).point 1 = (Circle.circle (-1)).point (-1) ∧
    (Circle.circle (-1)).point 1 = (Circle.circle 1).point (-1) := by
  constructor <;> apply Gaussian.Basic.ext <;> decide +kernel

/-- Adopt the actual original upper-axis meeting and cache the joined turn and original raw sum once. -/
private def joined := Turning.Join.ofMeeting rightReduction leftReduction original_curve_meetings.1

/-- Compose the two original retained semicircle readings once, in their actual meeting order. -/
private def wholeTurn := joined.turn

/-- The two actual original semicircle comparisons give one retained positive geometric full turn. -/
theorem original_period_turn : wholeTurn = Lifted.fullTurn (by decide) := by
  dsimp only [wholeTurn]
  rewrite [joined.turn_of_closed original_curve_meetings.2]
  change Lifted.integerTurns _ (rightReduction.1.traversal.crossings + leftReduction.1.traversal.crossings) = _
  rewrite [original_crossings.1, original_crossings.2]
  rfl

/-- The actual closed original circle's cached raw sum agrees with its independently computed geometric full turn. -/
theorem original_joined_raw_agreement : joined.raw = 4 * wholeTurn.winding :=
  joined.closed_raw_eq_four_mul original_curve_meetings.2

/-- The cached original raw sum is four, with the authoritative normalization and no supplied candidate winding. -/
theorem original_computed_raw : joined.raw = 4 := by
  have actual := original_joined_raw_agreement
  rewrite [original_period_turn] at actual
  exact actual

/-- The full original geometric reading retains a nonzero signed integer despite identical original endpoint rays. -/
theorem original_period_not_zero : wholeTurn ≠ Lifted.zero (by decide) := by
  rewrite [original_period_turn]
  exact Lifted.fullTurn_ne_zero (by decide)

/-- Both retained original comparisons are traversed again, giving two original signed complete turns. -/
theorem original_two_periods : Lifted.compose wholeTurn wholeTurn = Lifted.integerTurns (by decide) 2 := by
  rewrite [original_period_turn]
  exact Lifted.integerTurns_compose (by decide) 1 1

/-- A reversed view adopts the same original right-circle path comparison and all its caches. -/
private def reversedRight := Path.Winding.Reversal.ofComparison rightComparison

/-- A reversed view adopts the same original opposite-circle path comparison and all its caches. -/
private def reversedLeft := Path.Winding.Reversal.ofComparison leftComparison

/-- Reversing the retained original arc order and both cached traversals gives the actual negative complete turn. -/
theorem original_reversed_period : Lifted.compose reversedLeft.turn reversedRight.turn =
    Lifted.integerTurns (by decide) (-1) := by
  calc
    _ = joined.turn.inverse := joined.reversed_turn
    _ = (Lifted.fullTurn (by decide)).inverse := congrArg Lifted.inverse original_period_turn
    _ = _ := by
      apply Lifted.ext
      · apply Direction.ext
        apply Pair.ext <;> decide
      · decide

/-- The two same original reversed edge programs negate the retained original raw reading. -/
theorem original_reversed_raw : left.edge.reverse.doubledWinding + right.edge.reverse.doubledWinding = -4 := by
  rewrite [joined.reversed_raw, original_computed_raw]
  rfl

/-- The actual original expression equals the right curve's retained quotient-rule turning differential everywhere. -/
theorem original_differential (time : Rational) (inside : interval.Contains time) :
    Circle.kernel.eval (Gaussian.Cast.Path.ofCoordinate time) =
      Gaussian.RationalEmbedding.PolynomialEmbedding.coordinate
        (Differential.eta (right.position 1 time) (right.tangent 1 time)) :=
  rightReduction.differential_eq time inside

/-- Both original whole-path comparisons exclude the zero pair at every original semicircle parameter. -/
theorem original_zero_exclusions (time : Rational) (inside : -1 ≤ time ∧ time ≤ 1) :
    (right.edge.realPart.eval time ≠ 0 ∨ right.edge.imagPart.eval time ≠ 0) ∧
      (left.edge.realPart.eval time ≠ 0 ∨ left.edge.imagPart.eval time ≠ 0) :=
  ⟨rightComparison.eval_ne_zero inside, leftComparison.eval_ne_zero inside⟩

/-- The original right semicircle retains its two original cut endpoint phases and factor-four normalization. -/
theorem original_raw_agreement : right.edge.doubledWinding =
    Path.Winding.quarterPhase right.edge right.edge.stop -
      Path.Winding.quarterPhase right.edge right.edge.start + 4 * rightComparison.traversal.crossings :=
  rightReduction.raw_eq

/-- Read whether a retained resolution splits at the original zero parameter. -/
private def isZeroSplit {edge : PolynomialEdge} {bounds : Interval.Bounds}
    (resolution : Path.Winding.Resolution edge bounds) : Bool :=
  match resolution with
  | .cell _ => false
  | .geometric _ _ => false
  | .split cut _ _ _ _ => cut == (0 : Rational)

/-- A successful finite option check certifies the same retained value. -/
private theorem checked_get {Value : Type} (check : Value → Bool) (attempt : Option Value)
    (accepted : attempt.isSome = true) (checked : (attempt.map check).getD false = true) :
    check (attempt.get accepted) = true := by
  cases attempt with
  | none => cases accepted
  | some value => exact checked

/-- The actual original retained right-circle resolution is a split with its original zero parameter cut. -/
theorem original_split_cut : isZeroSplit rightReduction.1.resolution = true := by
  have checked : (rightAttempt.map isZeroSplit).getD false = true := by
    dsimp only [rightAttempt]
    rewrite [right_edge]
    decide
  change isZeroSplit (rightAttempt.get original_right_accepted) = true
  exact checked_get isZeroSplit rightAttempt original_right_accepted checked

/-- Read a split reduction using its original two child resolutions.

The split equation certifies adoption of those children. The returned turn
and raw index come from their same cached join.
-/
private def readSubdivision {curve : RationalCurve} {start stop parameter : Rational}
    {prepared : Turning.Prepared curve start stop} {expression : RationalPolynomial}
    (parent : Turning.Reduction prepared expression parameter) : Option (Lifted parameter × Int) :=
  match original : parent.1.resolution with
  | .cell _ => none
  | .geometric _ _ => none
  | .split cut afterStart beforeStop first second =>
      let subdivision := Turning.Reduction.Subdivision.ofSplit parent cut afterStart beforeStop first second original
      some (subdivision.joined.turn, subdivision.joined.raw)

/-- A retained zero split reads the original parent's turn and raw index. -/
private theorem readSubdivision_of_zero_split {curve : RationalCurve} {start stop parameter : Rational}
    {prepared : Turning.Prepared curve start stop} {expression : RationalPolynomial}
    (parent : Turning.Reduction prepared expression parameter) (isSplit : isZeroSplit parent.1.resolution = true) :
    readSubdivision parent = some (parent.turn, prepared.edge.doubledWinding) := by
  dsimp only [readSubdivision]
  split
  · rename_i certificate original
    have actual := isSplit
    rewrite [original] at actual
    cases actual
  · rename_i original
    have actual := isSplit
    rewrite [original] at actual
    cases actual
  · rewrite [Turning.Reduction.Subdivision.turn_eq, Turning.Reduction.Subdivision.raw_eq]
    rfl

/-- Adopt the actual original child words and all original endpoint caches into one cached subdivision reading. -/
private def subdividedReading : Option (Lifted (1 : Rational) × Int) :=
  readSubdivision rightReduction

/-- The retained original scanner split gives the same positive half turn and raw reading two without rescanning. -/
theorem original_subdivided_reading :
    subdividedReading = some (Lifted.halfTurn (by decide : (0 : Rational) < 1), 2) :=
  (readSubdivision_of_zero_split rightReduction original_split_cut).trans
    (congrArg some (congrArg₂ Prod.mk original_half_turns.1 original_open_raw.1))

/-- The original right-circle path is affinely reparameterized with slope two and retained half-sized endpoints. -/
private def rescaledEdge := right.edge.affine 0 2 (-(1 / 2)) (1 / 2)

/-- The actual descending view of the same original right-circle path is reparameterized with slope minus two. -/
private def rescaledReverseEdge := right.edge.reverse.affine 0 (-2) (-(1 / 2)) (1 / 2)

/-- Retain the actual common forward interval of both original affine substitutions. -/
private def rescaledInterval : Interval.Bounds := ⟨-(1 / 2), 1 / 2, by decide⟩

/-- The actual original positive-slope substitution has these exact denominator-cleared coordinate tables. -/
private theorem rescaled_edge : rescaledEdge =
    (⟨⟨[-16, 0, 0, 0, 1]⟩, ⟨[16, 0, 4, 0]⟩, -(1 / 2), 1 / 2⟩ : PolynomialEdge) := by
  dsimp only [rescaledEdge]
  rewrite [right_edge]
  decide

/-- The actual original negative-slope substitution retains the same real table and the opposite imaginary table. -/
private theorem rescaled_reverse_edge : rescaledReverseEdge =
    (⟨⟨[-16, 0, 0, 0, 1]⟩, ⟨[-16, 0, -4, 0]⟩, -(1 / 2), 1 / 2⟩ : PolynomialEdge) := by
  dsimp only [rescaledReverseEdge]
  rewrite [right_edge]
  decide

/-- Retain the actual original finite scanner attempt for the positive-slope path. -/
private def rescaledAttempt := scan rescaledEdge 8 rescaledInterval (by decide)

/-- Retain the actual original finite scanner attempt for the negative-slope path. -/
private def rescaledReverseAttempt := scan rescaledReverseEdge 8 rescaledInterval (by decide)

/-- Both independently scanned affine paths retain successful original whole-cell resolutions. -/
theorem original_affine_accepted : rescaledAttempt.isSome = true ∧ rescaledReverseAttempt.isSome = true := by
  constructor
  · dsimp only [rescaledAttempt]
    rewrite [rescaled_edge]
    decide
  · dsimp only [rescaledReverseAttempt]
    rewrite [rescaled_reverse_edge]
    decide

/-- Adopt the same successful positive-slope attempt into its independently cached original comparison. -/
private def rescaledComparison : Path.Winding.Comparison rescaledEdge (1 : Rational) :=
  Path.Winding.Comparison.ofResolution (by decide) rfl rfl (rescaledAttempt.get original_affine_accepted.1)

/-- Adopt the same successful negative-slope attempt into its independently cached original comparison. -/
private def rescaledReverseComparison : Path.Winding.Comparison rescaledReverseEdge (1 : Rational) :=
  Path.Winding.Comparison.ofResolution (by decide) rfl rfl
    (rescaledReverseAttempt.get original_affine_accepted.2)

/-- The actual independently certified positive-slope path retains the original signed half turn. -/
theorem original_affine_turn : rescaledComparison.traversal.turn = rightReduction.turn :=
  rightComparison.affine_turn_eq rescaledComparison (by decide) (by decide) (by decide)

/-- The actual independently certified negative-slope path retains the same original reversed signed half turn. -/
theorem original_affine_reverse_turn : rescaledReverseComparison.traversal.turn = reversedRight.turn :=
  reversedRight.affine_turn_eq rescaledReverseComparison (by decide) (by decide) (by decide)

/-- Both independently computed affine whole-path crossing caches preserve the original counts and reversal sign. -/
theorem original_affine_crossings : rescaledComparison.traversal.crossings = 1 ∧
    rescaledReverseComparison.traversal.crossings = -1 := by
  constructor
  · exact (rightComparison.affine_crossings rescaledComparison (by decide) (by decide) (by decide)).trans
      original_crossings.1
  · have same := reversedRight.affine_crossings rescaledReverseComparison (by decide) (by decide) (by decide)
    change rescaledReverseComparison.traversal.crossings = -rightComparison.traversal.crossings at same
    have count : rightComparison.traversal.crossings = 1 := original_crossings.1
    rewrite [count] at same
    exact same

/-- The actual original substituted raw programs retain factor four, endpoint signs and readings two and minus two. -/
theorem original_affine_raw : rescaledEdge.doubledWinding = 2 ∧ rescaledReverseEdge.doubledWinding = -2 := by
  constructor
  · exact (rightComparison.affine_raw_eq rescaledComparison (by decide) (by decide) (by decide)).trans
      original_open_raw.1
  · have same := reversedRight.affine_raw_eq rescaledReverseComparison (by decide) (by decide) (by decide)
    rewrite [right.edge.doubledWinding_reverse, original_open_raw.1] at same
    exact same

/-- Reparameterizing the actual first original arc preserves the independently retained complete geometric period. -/
theorem original_affine_period : Lifted.compose rescaledComparison.traversal.turn leftReduction.turn = wholeTurn := by
  rewrite [original_affine_turn]
  exact joined.turn_eq.symm

/-- Prepare the actual original curve composed with the same two-entry positive affine polynomial. -/
private def affineCurve := Turning.Prepared.ofCurve ((Circle.circle 1).precompose
  (Gaussian.Dense.Evaluation.toDense (Gaussian.RationalEmbedding.Basic.ofRational (Rational.Basic.linear 0 2))))
  (-(1 / 2)) (1 / 2)

/-- Prepare the actual original curve composed with the original negative-slope polynomial, retaining forward target
endpoints. -/
private def affineReverseCurve := Turning.Prepared.ofCurve ((Circle.circle 1).precompose
  (Gaussian.Dense.Evaluation.toDense (Gaussian.RationalEmbedding.Basic.ofRational (Rational.Basic.linear 0 (-2)))))
  (-(1 / 2)) (1 / 2)

/-- The actual composed curve has precisely the independently scanned original positive affine path. -/
private theorem affine_curve_edge : affineCurve.edge = rescaledEdge := right.edge_precomposeAffine affineCurve

/-- The actual negative-slope composed curve has precisely the independently scanned original reversed affine path. -/
private theorem affine_reverse_curve_edge : affineReverseCurve.edge = rescaledReverseEdge :=
  right.edge_precomposeAffine affineReverseCurve

/-- Adopt the original successful positive affine scanner and all its retained samples into the actual composed
curve. -/
private def affineCurveComparison : Path.Winding.Comparison affineCurve.edge (1 : Rational) :=
  rescaledComparison.cast affine_curve_edge.symm

/-- Adopt the original negative affine scanner and all its original normalization samples into the actual composed
curve. -/
private def affineReverseCurveComparison : Path.Winding.Comparison affineReverseCurve.edge (1 : Rational) :=
  rescaledReverseComparison.cast affine_reverse_curve_edge.symm

/-- The actual forward affine parameter images remain in the same original source interval. -/
private theorem rescaled_contains (time : Rational) (inside : rescaledInterval.Contains time) :
    interval.Contains (2 * time) := by
  have lower := Rat.Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct inside.1 (by decide : 0 ≤ (2 : Rational))
  have upper := Rat.Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct inside.2 (by decide : 0 ≤ (2 : Rational))
  have first : (2 : Rational) * (-(1 / 2)) = -1 := by decide
  have last : (2 : Rational) * (1 / 2) = 1 := by decide
  change 2 * (-(1 / 2)) ≤ 2 * time at lower
  change 2 * time ≤ 2 * (1 / 2) at upper
  rewrite [first] at lower
  rewrite [last] at upper
  exact ⟨lower, upper⟩

/-- Cache the actual rational differential substitution by the same original positive affine table. -/
private def affineExpression := RationalPolynomial.pullback Circle.kernel
  (RationalPolynomial.ofPolynomial (Rational.Basic.linear 0 2))

/-- The actual retained target comparison maps inside the same original source comparison interval. -/
private theorem affineCurveComparison_contains (time : Rational)
    (inside : affineCurveComparison.interval.Contains time) :
    rightReduction.1.interval.Contains (Rational.Evaluation.scalarEval time (Rational.Basic.linear 0 2)) := by
  change rescaledInterval.Contains time at inside
  change interval.Contains _
  rewrite [Rational.Evaluation.scalarEval_linear, Rat.Fraction.Field.zero_add]
  exact rescaled_contains time inside

/-- Derive the actual affine curve differential pullback and adopt its original independent comparison unchanged. -/
private def affineReduction : Turning.Reduction affineCurve affineExpression (1 : Rational) :=
  Turning.Reduction.ofPolynomialSubstitution
  (polynomial := Rational.Basic.linear 0 2) (source := right) (target := affineCurve)
  rightReduction.2 affineExpression rfl affineCurveComparison affineCurveComparison_contains

/-- The production constructor retains the complete original scanner comparison with its resolution and sample
caches. -/
theorem original_affine_curve_caches : affineReduction.1 = affineCurveComparison ∧
    HEq affineCurveComparison rescaledComparison := by
  constructor
  · exact Turning.Reduction.ofPolynomialSubstitution_comparison
      (polynomial := Rational.Basic.linear 0 2) (source := right) (target := affineCurve)
      rightReduction.2 affineExpression rfl affineCurveComparison affineCurveComparison_contains
  · exact rescaledComparison.cast_original affine_curve_edge.symm

/-- The actual original affine curve reduction preserves the original signed half turn. -/
theorem original_affine_curve_turn : affineReduction.turn = rightReduction.turn :=
  Turning.Reduction.affine_turn_eq right affineCurve rightReduction affineReduction
    (by decide) (by decide) (by decide)

/-- The actual original composed curve retains its independently computed original raw reading. -/
theorem original_affine_curve_raw : affineCurve.edge.doubledWinding = 2 :=
  (Turning.Reduction.affine_raw_eq right affineCurve rightReduction affineReduction
    (by decide) (by decide) (by decide)).trans original_open_raw.1

/-- The actual polynomial-composed curve reads the original circle at the same original affine parameter image. -/
private theorem affine_curve_point (time : Rational) : ((Circle.circle 1).precompose
    (Gaussian.Dense.Evaluation.toDense (Gaussian.RationalEmbedding.Basic.ofRational (Rational.Basic.linear 0 2)))).point
      time = (Circle.circle 1).point (2 * time) := by
  apply RationalCurve.point_precompose
  have mapped := Gaussian.RationalEmbedding.Evaluation.toDense_eval_scalar (Rational.Basic.linear 0 2) time
  rewrite [Rational.Evaluation.scalarEval_linear, Rat.Fraction.Field.zero_add] at mapped
  exact mapped

/-- Adopt the actual original composed curve's meeting with the retained second semicircle into one cached join. -/
private def affineJoined := Turning.Join.ofMeeting affineReduction leftReduction (by
  change ((Circle.circle 1).precompose _).point (1 / 2) = (Circle.circle (-1)).point (-1)
  rewrite [affine_curve_point]
  have endpoint : (2 : Rational) * (1 / 2) = 1 := by decide
  rewrite [endpoint]
  exact original_curve_meetings.1)

/-- The actual original affine curve and retained second semicircle give the same independently computed full period. -/
theorem original_affine_curve_period : affineJoined.turn = wholeTurn := by
  rewrite [affineJoined.turn_eq, original_affine_curve_turn]
  exact joined.turn_eq.symm

/-- The actual affine-composed first arc closes with the original second arc at its original lower-axis point. -/
private theorem affine_curve_closed : (Circle.circle (-1)).point 1 = ((Circle.circle 1).precompose
    (Gaussian.Dense.Evaluation.toDense (Gaussian.RationalEmbedding.Basic.ofRational (Rational.Basic.linear 0 2)))).point
      (-(1 / 2)) := by
  rewrite [affine_curve_point]
  have endpoint : (2 : Rational) * (-(1 / 2)) = -1 := by decide
  rewrite [endpoint]
  exact original_curve_meetings.2

/-- The actual closed composed-curve join retains its own original raw reading and the full-period normalization
four. -/
theorem original_affine_curve_period_raw : affineJoined.raw = 4 := by
  have actual := affineJoined.closed_raw_eq_four_mul affine_curve_closed
  rewrite [original_affine_curve_period, original_period_turn] at actual
  exact actual

/-- The actual original reversed affine parameter images remain in the original source domain. -/
private theorem rescaled_reverse_contains (time : Rational) (inside : rescaledInterval.Contains time) :
    interval.Contains ((-2) * time) := by
  have original := rescaled_contains time inside
  have lower := Rat.Fraction.Order.Arithmetic.neg_le_neg_direct original.2
  have upper := Rat.Fraction.Order.Arithmetic.neg_le_neg_direct original.1
  have negative : -(2 * time) = (-2) * time := by ring1
  have first : -(1 : Rational) = -1 := rfl
  have last : -(-1 : Rational) = 1 := by decide
  change -(1 : Rational) ≤ -(2 * time) at lower
  change -(2 * time) ≤ -(-1 : Rational) at upper
  rewrite [first, negative] at lower
  rewrite [last, negative] at upper
  exact ⟨lower, upper⟩

/-- Cache the actual differential substitution by the same original negative affine parameter table. -/
private def affineReverseExpression := RationalPolynomial.pullback Circle.kernel
  (RationalPolynomial.ofPolynomial (Rational.Basic.linear 0 (-2)))

/-- Derive the original negative-slope differential identity and retain its exact independent target comparison. -/
private def affineReverseReduction : Turning.Reduction affineReverseCurve affineReverseExpression (1 : Rational) :=
  Turning.Reduction.ofPolynomialSubstitution
    (polynomial := Rational.Basic.linear 0 (-2)) (source := right) (target := affineReverseCurve)
    rightReduction.2 affineReverseExpression rfl affineReverseCurveComparison (by
      intro time inside
      change rescaledInterval.Contains time at inside
      rewrite [Rational.Evaluation.scalarEval_linear, Rat.Fraction.Field.zero_add]
      exact rescaled_reverse_contains time inside)

/-- The actual negative-slope original curve reduction has the inverse of the retained original signed half turn. -/
theorem original_affine_reversed_curve_turn : affineReverseReduction.turn = rightReduction.turn.inverse :=
  Turning.Reduction.affine_reversed_turn_eq right affineReverseCurve rightReduction affineReverseReduction
    (by decide) (by decide) (by decide)

/-- Both actual original composed curve reductions retain the independently computed crossing count with its sign. -/
theorem original_affine_curve_crossings : affineReduction.1.traversal.crossings = 1 ∧
    affineReverseReduction.1.traversal.crossings = -1 := by
  constructor
  · exact (Turning.Reduction.affine_crossings right affineCurve rightReduction affineReduction
      (by decide) (by decide) (by decide)).trans original_crossings.1
  · have actual := Turning.Reduction.affine_reversed_crossings right affineReverseCurve
      rightReduction affineReverseReduction (by decide) (by decide) (by decide)
    rewrite [original_crossings.1] at actual
    exact actual

/-- The actual negative-slope original curve program retains the original raw normalization and reversed value
minus two. -/
theorem original_affine_reversed_curve_raw : affineReverseCurve.edge.doubledWinding = -2 := by
  have actual := Turning.Reduction.affine_reversed_raw_eq right affineReverseCurve
    rightReduction affineReverseReduction (by decide) (by decide) (by decide)
  rewrite [original_open_raw.1] at actual
  exact actual

end TestPurelib.RationalFunctions.CircleTurning
