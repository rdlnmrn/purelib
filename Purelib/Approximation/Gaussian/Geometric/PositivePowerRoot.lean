module

public import Purelib.Approximation.Gaussian.Geometric
public import Purelib.Approximation.Gaussian.Name.Coherent.Power
public import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Approximation.Gaussian.Sequence.Arithmetic.Power
import Purelib.Approximation.Gaussian.Sequence.Equivalence
import Purelib.Approximation.Gaussian.Sequence.Name.Exact
import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Gaussian.Power.Bounds
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Power.Order
import Purelib.Data.Rat.Interval.Bisection.Bracket
import Purelib.Tactic.Ring

namespace Purelib.Approximation.Gaussian.Geometric

open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Power.Bounds
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Interval.Bisection (Bracket)
open Purelib.Data.Rat.Geometric.QuarterRadius
  (quarterRadius quarterRadius_eq_mul_pow quarterRadius_mul)
open _root_.Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Name.Coherent (CoherentNamed)

set_option genInjectivity false in
/-- A positive real geometric root of the exact rational at the supplied degree.

Every Gaussian sample lies on the real axis and is at least the retained
positive rational lower bound. The coherent named power agrees with the exact
embedding of the supplied rational. -/
public structure PositivePowerRoot (radicand : Rational) (degree : RootDegree) where
  /-- The geometric approximation of the root. -/
  geometric : GeometricApproximation
  /-- A strictly positive lower bound common to all displayed samples. -/
  lower : Rational
  /-- The retained lower bound is strictly positive. -/
  lower_pos : 0 < lower
  /-- Each displayed sample lies on the real axis. -/
  sample_real : ∀ stage, (geometric.sample stage).im = 0
  /-- The displayed real samples are at least the retained lower bound. -/
  sample_lower : ∀ stage, lower ≤ (geometric.sample stage).re
  /-- The coherent power at the supplied degree names the exact radicand. -/
  equation : NamedEquivalent
    (Name.Coherent.Power.namedPower (CoherentNamed.ofApproximation geometric.toApproximation) degree.value).name
    (CoherentNamed.Coherence.exact (RationalEmbedding.realPoint radicand)).name

namespace PositivePowerRoot

/-- A positive power of a rational at least one bounds that rational from above. -/
private theorem self_le_power {value : Rational} (oneLe : 1 ≤ value)
    {exponent : Nat} (positive : 0 < exponent) : value ≤ value ^ exponent := by
  obtain ⟨preceding, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  have zeroLeOne : (0 : Rational) ≤ 1 := by decide +kernel
  have precedingPower := Arithmetic.pow_le_pow_direct zeroLeOne oneLe preceding
  rewrite [one_pow] at precedingPower
  calc
    value = 1 * value := (Fraction.Field.one_mul _).symm
    _ ≤ value ^ preceding * value :=
      Arithmetic.mul_le_mul_of_nonneg_right_direct precedingPower (zeroLeOne.trans oneLe)
    _ = value ^ (preceding + 1) := (_root_.pow_succ _ _).symm

/-- The radicand and the unit give an initial bracket for the retained power map. -/
private def initialBracket (radicand : Rational) (positive : 0 < radicand)
    (degree : RootDegree) : Bracket (fun value => value ^ degree.value) radicand :=
  Bracket.ofInterval _ radicand
    ⟨min radicand 1, max radicand 1, (Basic.min_le_left _ _).trans (Basic.le_max_left _ _)⟩
    ((Fraction.Power.Order.pow_le_self_of_nonnegative_le_one
      (Basic.lt_min positive (show (0 : Rational) < 1 by decide +kernel)).le
      (Basic.min_le_right _ _) degree.positive).trans (Basic.min_le_left _ _))
    ((Basic.le_max_left _ _).trans (self_le_power (Basic.le_max_right _ _) degree.positive))

variable {map : Rational → Rational} {target : Rational}

/-- The actual bracket at a later stage refines the bracket at the earlier stage. -/
private theorem stage_refines (initial : Bracket map target) {earlier later : Nat}
    (ordered : earlier ≤ later) :
    (Bracket.latest (initial.refine later)).interval.Refines
      (Bracket.latest (initial.refine earlier)).interval := by
  have steps (count : Nat) :
      (Bracket.latest (initial.refine (earlier + count))).interval.Refines
        (Bracket.latest (initial.refine earlier)).interval := by
    induction count with
    | zero => exact ⟨le_rfl, le_rfl⟩
    | succ count previous =>
        rewrite [Nat.add_succ, Bracket.refine_latest_succ]
        have next := (Bracket.latest (initial.refine (earlier + count))).bisect_refines
        exact ⟨previous.1.trans next.1, next.2.trans previous.2⟩
  obtain ⟨count, equation⟩ := Nat.le.dest ordered
  rewrite [← equation]
  exact steps count

/-- Each actual bisection quarters the squared width at the preceding stage. -/
private theorem stage_width_sq (initial : Bracket map target) (stage : Nat) :
    (Bracket.latest (initial.refine stage)).interval.width ^ 2 =
      quarterRadius (initial.interval.width ^ 2) stage := by
  induction stage with
  | zero =>
      rw [Bracket.refine_latest_zero, quarterRadius_eq_mul_pow, pow_zero, Fraction.Field.mul_one_direct]
  | succ stage previous =>
      rewrite [Bracket.refine_latest_succ, Bracket.bisect_width_sq, previous]
      rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, (_root_.pow_succ (1 / 4 : Rational) stage)]
      ring1

/-- Embedding a nonnegative rational as a real point preserves its squared upper bound. -/
private theorem realPoint_normSq_le {value upper : Rational} (nonnegative : 0 ≤ value)
    (bounded : value ≤ upper) : Norm.Basic.normSq (RationalEmbedding.realPoint value) ≤ upper ^ 2 := by
  rewrite [RationalEmbedding.normSq_realPoint]
  exact Arithmetic.pow_le_pow_direct nonnegative bounded 2

/-- The actual lower endpoints form a geometric approximation with the original squared width scale.

Later endpoints stay in the earlier interval, and all samples are bounded in
squared norm by the square of the initial upper endpoint. -/
private def geometricOfBracket (initial : Bracket map target)
    (lowerNonnegative : 0 ≤ initial.interval.lower) : GeometricApproximation where
  sample stage := RationalEmbedding.realPoint (Bracket.latest (initial.refine stage)).interval.lower
  errorScale := initial.interval.width ^ 2
  errorScale_nonneg := Arithmetic.sq_nonneg_direct _
  later_close {earlier later} ordered := by
    let first := (Bracket.latest (initial.refine earlier)).interval
    let second := (Bracket.latest (initial.refine later)).interval
    have nested := stage_refines initial ordered
    have distance : (second.lower - first.lower) ^ 2 ≤ first.width ^ 2 :=
      Arithmetic.pow_le_pow_direct (Arithmetic.sub_nonneg_direct nested.1)
        (Arithmetic.sub_le_sub_right_direct (second.valid.trans nested.2) first.lower) 2
    rewrite [RationalEmbedding.realPoint_sub, RationalEmbedding.normSq_realPoint]
    exact distance.trans_eq (stage_width_sq initial earlier)
  centerBound := initial.interval.upper ^ 2
  centerBound_nonneg := Arithmetic.sq_nonneg_direct _
  sample_bounded stage := by
    let retained := (Bracket.latest (initial.refine stage)).interval
    have nested := initial.refine_latest_refines stage
    exact realPoint_normSq_le (lowerNonnegative.trans nested.1) (retained.valid.trans nested.2)

/-- The exact real embedding commutes with each finite positive or zero power. -/
private theorem realPoint_power (value : Rational) (exponent : Nat) :
    RationalEmbedding.realPoint value ^ exponent = RationalEmbedding.realPoint (value ^ exponent) := by
  induction exponent with
  | zero =>
      rewrite [pow_zero, pow_zero]
      rfl
  | succ exponent previous =>
      rewrite [_root_.pow_succ, _root_.pow_succ, previous]
      exact (RationalEmbedding.coordinate_mul _ _).symm

/-- The powered lower sample has squared distance from the target bounded by the powered bracket width.

The retained map evaluations enclose the target. Squared distance to the target
is therefore bounded by the endpoint-to-endpoint powered distance, which pays
the original Gaussian power slope. -/
private theorem power_residual (radicand : Rational) (degree : RootDegree)
    (initial : Bracket (fun value : Rational => value ^ degree.value) radicand)
    (lowerNonnegative : 0 ≤ initial.interval.lower) (stage : Nat) :
    Norm.Basic.normSq
      (RationalEmbedding.realPoint (Bracket.latest (initial.refine stage)).interval.lower ^ degree.value -
        RationalEmbedding.realPoint radicand) ≤
      ApproximationQuotientVariation.powerSlope (initial.interval.upper ^ 2) degree.value *
        (Bracket.latest (initial.refine stage)).interval.width ^ 2 := by
  let retained := Bracket.latest (initial.refine stage)
  have nested := initial.refine_latest_refines stage
  have lowerNonnegative' := lowerNonnegative.trans nested.1
  have lowerBound : Norm.Basic.normSq (RationalEmbedding.realPoint retained.interval.lower) ≤
      initial.interval.upper ^ 2 :=
    realPoint_normSq_le lowerNonnegative' (retained.interval.valid.trans nested.2)
  have upperBound : Norm.Basic.normSq (RationalEmbedding.realPoint retained.interval.upper) ≤
      initial.interval.upper ^ 2 :=
    realPoint_normSq_le (lowerNonnegative'.trans retained.interval.valid) nested.2
  have powered := ApproximationQuotientVariation.normSq_pow_sub_pow_le
    (Arithmetic.sq_nonneg_direct initial.interval.upper) degree.value upperBound lowerBound
  rewrite [realPoint_power, realPoint_power, RationalEmbedding.realPoint_sub,
    RationalEmbedding.normSq_realPoint, RationalEmbedding.realPoint_sub,
    RationalEmbedding.normSq_realPoint] at powered
  have lowerPower : retained.interval.lower ^ degree.value ≤ radicand :=
    retained.lower_eq.symm.trans_le retained.below
  have upperPower : radicand ≤ retained.interval.upper ^ degree.value :=
    retained.above.trans_eq retained.upper_eq
  have distance := Arithmetic.pow_le_pow_direct (Arithmetic.sub_nonneg_direct lowerPower)
    (Arithmetic.sub_le_sub_right_direct upperPower (retained.interval.lower ^ degree.value)) 2
  rewrite [Norm.Bounds.normSq_sub_symm, realPoint_power, RationalEmbedding.realPoint_sub,
    RationalEmbedding.normSq_realPoint]
  exact distance.trans powered

/-- Construct the positive real geometric root of a strictly positive rational.

At stage (k), the sample is the real embedding of the actual lower endpoint
after (k) bisections of the original power bracket. Its positive lower bound
is the original lower endpoint. The finite power residual certifies the named
equation at the supplied degree. -/
public def prepare (radicand : Rational) (positive : 0 < radicand) (degree : RootDegree) :
    PositivePowerRoot radicand degree := by
  let initial := initialBracket radicand positive degree
  have lowerPositive : 0 < initial.interval.lower :=
    Fraction.Order.Basic.lt_min positive (show (0 : Rational) < 1 by decide +kernel)
  let geometric := geometricOfBracket initial lowerPositive.le
  let approx := geometric.toApproximation
  let powered := Sequence.Arithmetic.Power.approximation approx degree.value
  let slope := ApproximationQuotientVariation.powerSlope (initial.interval.upper ^ 2) degree.value
  let widthSq := initial.interval.width ^ 2
  let scale := widthSq * slope
  let exactPoint := RationalEmbedding.realPoint radicand
  have scaleNonnegative : 0 ≤ scale := Arithmetic.mul_nonneg_direct geometric.errorScale_nonneg
    (ApproximationQuotientVariation.powerSlope_nonnegative geometric.centerBound_nonneg degree.value)
  let comparison := Sequence.Equivalence.equivalent_constant powered exactPoint scale scaleNonnegative (by
    intro stage
    calc
      Norm.Basic.normSq (powered.sample stage - exactPoint) ≤
          slope * (Bracket.latest (initial.refine stage)).interval.width ^ 2 :=
        power_residual radicand degree initial lowerPositive.le stage
      _ = slope * quarterRadius widthSq stage :=
        congrArg (fun squaredWidth => slope * squaredWidth) (stage_width_sq initial stage)
      _ = quarterRadius widthSq stage * slope := Fraction.Field.mul_comm _ _
      _ = quarterRadius scale stage := quarterRadius_mul widthSq slope stage)
  let exactComparison :=
    (Sequence.Name.Equivalence.approximationEquivalent_toNamed comparison).trans
      (Sequence.Name.Exact.exact_toConstantNamed exactPoint).symm
  let preceding := degree.value - 1
  have restored : preceding + 1 = degree.value := Nat.sub_add_cancel (Nat.succ_le_of_lt degree.positive)
  have namedToPowered :=
    (Name.Coherent.Power.positivePower_equivalent_namedPower
      (CoherentNamed.ofApproximation approx) preceding).symm.trans
      (Sequence.Arithmetic.Power.positivePower_toApproximation approx preceding)
  rewrite [restored] at namedToPowered
  exact ⟨geometric, initial.interval.lower, lowerPositive, (fun _ => rfl),
    (fun stage => (initial.refine_latest_refines stage).1), namedToPowered.trans exactComparison⟩

/-- The original positive root of a unit-interval input has all its real samples at most one.

Bisection only refines the original bracket. Its exact original upper
endpoint is one when the supplied radicand is at most one.
-/
public theorem prepare_sample_le_one (radicand : Rational) (positive : 0 < radicand)
    (atMostOne : radicand ≤ 1) (degree : RootDegree) (stage : Nat) :
    ((prepare radicand positive degree).geometric.sample stage).re ≤ 1 := by
  let initial := initialBracket radicand positive degree
  let retained := Bracket.latest (initial.refine stage)
  change retained.interval.lower ≤ 1
  have upper : initial.interval.upper = 1 := Fraction.Order.Basic.max_eq_right atMostOne
  exact (retained.interval.valid.trans (initial.refine_latest_refines stage).2).trans_eq upper

end PositivePowerRoot

end Purelib.Approximation.Gaussian.Geometric
