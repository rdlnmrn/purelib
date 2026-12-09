module

meta import Purelib.Elab.ConstructiveInjectivity
public import Purelib.Approximation.Gaussian.Equivalence
public import Purelib.Approximation.Gaussian.Geometric
public import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Approximation.Gaussian.Sequence.Equivalence
public import Purelib.Approximation.Rational.Budget.Quotient
public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Gaussian.Field
public import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Fraction.Arithmetic
public import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Algebra.Field.ExplicitField
import Purelib.Data.Gaussian.Norm.Quotient
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Tactic.Ring

/-!
# Equal-index geometric quotients under a uniform denominator floor

Constructs equal-index finite quotients of `GeometricApproximation` streams
using only a displayed positive squared-norm lower bound on each denominator
sample, and proves operational congruence with respect to both operands.
-/

public section

namespace Purelib.Approximation.Gaussian.Geometric.Quotient

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Rational
open Purelib.Data
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Norm
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_eq_mul_pow)

set_option genInjectivity false in
/-- A positive rational lower bound for every displayed sample of one geometric approximation.

It is weaker than whole-ball apartness and is exactly what equal-index finite division requires. -/
structure SampleLower (source : GeometricApproximation) where
  /-- The retained uniform squared-norm lower bound for the original denominator samples. -/
  lowerSq : Fraction.Rational
  /-- The retained denominator lower bound is strictly positive. -/
  positive : 0 < lowerSq
  /-- Every original denominator sample satisfies the retained uniform squared-norm lower bound. -/
  sample_lower : ∀ index, lowerSq ≤ Norm.Basic.normSq (source.sample index)

constructive_injectivity SampleLower

namespace SampleLower

/-- The positive uniform squared-norm lower bound makes every original denominator sample nonzero. -/
theorem sample_nonzero {source : GeometricApproximation}
    (lower : SampleLower source) (index : Nat) :
    source.sample index ≠ 0 := by
  intro zero
  have positive := lower.positive.trans_le (lower.sample_lower index)
  rw [zero, Norm.Basic.normSq_zero] at positive
  exact (lt_irrefl _ positive).elim

end SampleLower

/-- Geometric error scale for an equal-index quotient of arbitrary geometric sources. -/
@[expose] def quotientErrorScale (numerator denominator : GeometricApproximation)
    (lower : SampleLower denominator) : Fraction.Rational :=
  (2 * (numerator.errorScale * denominator.centerBound +
    numerator.centerBound * denominator.errorScale)) /
      (lower.lowerSq * lower.lowerSq)

/-- The retained quotient error scale is nonnegative. -/
theorem quotientErrorScale_nonnegative (numerator denominator : GeometricApproximation)
    (lower : SampleLower denominator) :
    0 ≤ quotientErrorScale numerator denominator lower := by
  unfold quotientErrorScale
  exact Fraction.Order.Field.div_nonneg_direct
    (Arithmetic.mul_nonneg_direct (by decide)
      (add_nonneg
        (Arithmetic.mul_nonneg_direct
          numerator.errorScale_nonneg denominator.centerBound_nonneg)
        (Arithmetic.mul_nonneg_direct
          numerator.centerBound_nonneg denominator.errorScale_nonneg)))
    (Arithmetic.mul_nonneg_direct lower.positive.le lower.positive.le)

/-- Equal-index finite quotients of geometric Gaussian-rational samples. -/
@[expose] def quotientApproximation (numerator denominator : GeometricApproximation)
    (lower : SampleLower denominator) : GeometricApproximation where
  sample index := numerator.sample index / denominator.sample index
  errorScale := quotientErrorScale numerator denominator lower
  errorScale_nonneg := quotientErrorScale_nonnegative numerator denominator lower
  later_close := by
    intro earlier later order
    have numeratorMovement := numerator.later_close order
    have denominatorMovementForward := denominator.later_close order
    have denominatorMovement :
        Norm.Basic.normSq (denominator.sample earlier - denominator.sample later) ≤
          quarterRadius denominator.errorScale earlier := by
      have identity : denominator.sample earlier - denominator.sample later =
          -(denominator.sample later - denominator.sample earlier) := by
        apply Gaussian.Basic.ext <;>
          simp only [Gaussian.Basic.sub_re, Gaussian.Basic.sub_im,
            Gaussian.Basic.neg_re, Gaussian.Basic.neg_im] <;> ring1
      rw [identity, Norm.Basic.normSq_neg]
      exact denominatorMovementForward
    have quotientBound :=
      Norm.Quotient.IntegrationQuotientVariation.normSq_div_sub_div_le
        lower.positive
        (leftNumerator := numerator.sample later)
        (rightNumerator := numerator.sample earlier)
        (leftDenominator := denominator.sample later)
        (rightDenominator := denominator.sample earlier)
        (numeratorSlope := (1 : Fraction.Rational))
        (numeratorBound := numerator.centerBound)
        (denominatorBound := denominator.centerBound)
        (pointMovement := quarterRadius numerator.errorScale earlier)
        (rootMovement := quarterRadius denominator.errorScale earlier)
        (by simpa only [Fraction.Field.one_mul] using numeratorMovement)
        (numerator.sample_bounded earlier)
        (denominator.sample_bounded earlier)
        denominatorMovement
        (lower.sample_lower later) (lower.sample_lower earlier)
    calc
      Norm.Basic.normSq (numerator.sample later / denominator.sample later -
          numerator.sample earlier / denominator.sample earlier) ≤
        Budget.Quotient.quotientBound
          1 numerator.centerBound denominator.centerBound lower.lowerSq
          (quarterRadius numerator.errorScale earlier)
          (quarterRadius denominator.errorScale earlier) :=
        quotientBound
      _ = quarterRadius (quotientErrorScale numerator denominator lower) earlier := by
        rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
        unfold Budget.Quotient.quotientBound quotientErrorScale
        let geometric : Fraction.Rational := (1 / 4 : Fraction.Rational) ^ earlier
        change
          (2 * (1 * (numerator.errorScale * geometric) * denominator.centerBound +
            numerator.centerBound * (denominator.errorScale * geometric))) /
              (lower.lowerSq * lower.lowerSq) =
            ((2 * (numerator.errorScale * denominator.centerBound +
                numerator.centerBound * denominator.errorScale)) /
              (lower.lowerSq * lower.lowerSq)) * geometric
        rw [ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv]
        ring1
  centerBound := numerator.centerBound / lower.lowerSq
  centerBound_nonneg := by
    exact Fraction.Order.Field.div_nonneg_direct numerator.centerBound_nonneg lower.positive.le
  sample_bounded := by
    intro index
    rw [Gaussian.Field.normSq_div _ _ (lower.sample_nonzero index)]
    calc
      Norm.Basic.normSq (numerator.sample index) / Norm.Basic.normSq (denominator.sample index) ≤
          Norm.Basic.normSq (numerator.sample index) / lower.lowerSq :=
        Fraction.Order.Field.div_le_div_of_nonneg_left_direct
          (Norm.Basic.normSq_nonneg _) lower.positive (lower.sample_lower index)
      _ ≤ numerator.centerBound / lower.lowerSq := by
        rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
        exact Arithmetic.mul_le_mul_of_nonneg_right_direct
          (numerator.sample_bounded index) (Fraction.Order.Field.inv_pos_direct lower.positive).le

/-- Each quotient sample uses the original numerator and denominator at the same index. -/
@[simp] theorem quotientApproximation_sample
    (numerator denominator : GeometricApproximation)
    (lower : SampleLower denominator) (index : Nat) :
    (quotientApproximation numerator denominator lower).sample index =
      numerator.sample index / denominator.sample index :=
  rfl

/-- One positive lower bound shared by two equal-index denominator streams. -/
@[expose] def commonLower {first second : GeometricApproximation}
    (firstLower : SampleLower first) (secondLower : SampleLower second) : Fraction.Rational :=
  min firstLower.lowerSq secondLower.lowerSq

/-- The minimum of the two retained positive denominator bounds is positive. -/
theorem commonLower_positive {first second : GeometricApproximation}
    (firstLower : SampleLower first) (secondLower : SampleLower second) :
    0 < commonLower firstLower secondLower :=
  Fraction.Order.Basic.lt_min firstLower.positive secondLower.positive

/-- Sensitivity coefficient for replacing both operands of a finite equal-index quotient. -/
@[expose] def quotientComparisonCoefficient
    (secondNumerator secondDenominator : GeometricApproximation)
    {firstDenominator : GeometricApproximation}
    (firstLower : SampleLower firstDenominator)
    (secondLower : SampleLower secondDenominator) : Fraction.Rational :=
  Budget.Quotient.comparisonCoefficient
    secondNumerator.centerBound secondDenominator.centerBound
    (commonLower firstLower secondLower)

/-- The quotient comparison coefficient is nonnegative. -/
theorem quotientComparisonCoefficient_nonnegative
    (secondNumerator secondDenominator : GeometricApproximation)
    {firstDenominator : GeometricApproximation}
    (firstLower : SampleLower firstDenominator)
    (secondLower : SampleLower secondDenominator) :
    0 ≤ quotientComparisonCoefficient secondNumerator secondDenominator firstLower secondLower :=
  Budget.Quotient.comparisonCoefficient_nonnegative
    secondNumerator.centerBound_nonneg secondDenominator.centerBound_nonneg
    (commonLower_positive firstLower secondLower).le

/-- Divide the positive target by one plus the quotient comparison coefficient. -/
@[expose] def quotientComparisonTarget
    (secondNumerator secondDenominator : GeometricApproximation)
    {firstDenominator : GeometricApproximation}
    (firstLower : SampleLower firstDenominator)
    (secondLower : SampleLower secondDenominator)
    (target : Fraction.Rational) : Fraction.Rational :=
  Budget.Quotient.comparisonTarget
    secondNumerator.centerBound secondDenominator.centerBound
    (commonLower firstLower secondLower) target

/-- The adjusted quotient comparison target is positive. -/
theorem quotientComparisonTarget_positive
    (secondNumerator secondDenominator : GeometricApproximation)
    {firstDenominator : GeometricApproximation}
    (firstLower : SampleLower firstDenominator)
    (secondLower : SampleLower secondDenominator)
    {target : Fraction.Rational} (positive : 0 < target) :
    0 < quotientComparisonTarget secondNumerator secondDenominator firstLower secondLower target :=
  Budget.Quotient.comparisonTarget_positive
    secondNumerator.centerBound_nonneg secondDenominator.centerBound_nonneg
    (commonLower_positive firstLower secondLower).le positive

/-- The adjusted target times the comparison coefficient is strictly below the original target. -/
theorem quotientComparisonTarget_budget_lt
    (secondNumerator secondDenominator : GeometricApproximation)
    {firstDenominator : GeometricApproximation}
    (firstLower : SampleLower firstDenominator)
    (secondLower : SampleLower secondDenominator)
    {target : Fraction.Rational} (positive : 0 < target) :
    quotientComparisonTarget secondNumerator secondDenominator firstLower secondLower target *
      quotientComparisonCoefficient secondNumerator secondDenominator firstLower secondLower <
        target :=
  Budget.Quotient.comparisonTarget_budget_lt
    secondNumerator.centerBound_nonneg secondDenominator.centerBound_nonneg
    (commonLower_positive firstLower secondLower).le positive

/-- Equal-index geometric quotients respect operational equality of both sources, using only a displayed positive sample
lower bound on each denominator. -/
@[expose] def quotientApproximation_respects
    (firstNumerator secondNumerator firstDenominator secondDenominator : GeometricApproximation)
    (firstLower : SampleLower firstDenominator)
    (secondLower : SampleLower secondDenominator)
    (numeratorEquivalent : Equivalence.Equivalent
      firstNumerator.toApproximation secondNumerator.toApproximation)
    (denominatorEquivalent : Equivalence.Equivalent
      firstDenominator.toApproximation secondDenominator.toApproximation) :
    Equivalence.Equivalent
      (quotientApproximation firstNumerator firstDenominator firstLower).toApproximation
      (quotientApproximation secondNumerator secondDenominator secondLower).toApproximation where
  compare := by
    intro firstStart secondStart target positive
    let inputTarget := quotientComparisonTarget secondNumerator secondDenominator
      firstLower secondLower target
    have inputPositive : 0 < inputTarget :=
      quotientComparisonTarget_positive secondNumerator secondDenominator
        firstLower secondLower positive
    let numeratorComparison := numeratorEquivalent.compare firstStart secondStart
      inputTarget inputPositive
    let denominatorComparison := denominatorEquivalent.compare firstStart secondStart
      inputTarget inputPositive
    let firstIndex := max numeratorComparison.leftIndex denominatorComparison.leftIndex
    let secondIndex := max numeratorComparison.rightIndex denominatorComparison.rightIndex
    exact
      { leftIndex := firstIndex
        rightIndex := secondIndex
        left_ge := numeratorComparison.left_ge.trans (Nat.Order.le_max_left _ _)
        right_ge := numeratorComparison.right_ge.trans (Nat.Order.le_max_left _ _)
        close := by
          intro firstLater secondLater firstOrder secondOrder
          have numeratorClose := numeratorComparison.close
            ((Nat.Order.le_max_left numeratorComparison.leftIndex
              denominatorComparison.leftIndex).trans firstOrder)
            ((Nat.Order.le_max_left numeratorComparison.rightIndex
              denominatorComparison.rightIndex).trans secondOrder)
          have numeratorClose' :
              Norm.Basic.normSq (firstNumerator.sample firstLater -
                secondNumerator.sample secondLater) < inputTarget := by
            simpa only [GeometricApproximation.toApproximation_sample] using numeratorClose
          have denominatorCloseForward := denominatorComparison.close
            ((Nat.Order.le_max_right numeratorComparison.leftIndex
              denominatorComparison.leftIndex).trans firstOrder)
            ((Nat.Order.le_max_right numeratorComparison.rightIndex
              denominatorComparison.rightIndex).trans secondOrder)
          have denominatorCloseForward' :
              Norm.Basic.normSq (firstDenominator.sample firstLater -
                secondDenominator.sample secondLater) < inputTarget := by
            simpa only [GeometricApproximation.toApproximation_sample] using denominatorCloseForward
          have denominatorClose :
              Norm.Basic.normSq (secondDenominator.sample secondLater -
                  firstDenominator.sample firstLater) ≤ inputTarget := by
            have identity :
                secondDenominator.sample secondLater - firstDenominator.sample firstLater =
                  -(firstDenominator.sample firstLater - secondDenominator.sample secondLater) := by
              apply Gaussian.Basic.ext <;>
                simp only [Gaussian.Basic.sub_re, Gaussian.Basic.sub_im,
                  Gaussian.Basic.neg_re, Gaussian.Basic.neg_im] <;> ring1
            rw [identity, Norm.Basic.normSq_neg]
            exact denominatorCloseForward'.le
          have commonFirst : commonLower firstLower secondLower ≤
              Norm.Basic.normSq (firstDenominator.sample firstLater) :=
            (Fraction.Order.Basic.min_le_left _ _).trans (firstLower.sample_lower firstLater)
          have commonSecond : commonLower firstLower secondLower ≤
              Norm.Basic.normSq (secondDenominator.sample secondLater) :=
            (Fraction.Order.Basic.min_le_right _ _).trans (secondLower.sample_lower secondLater)
          have quotientBound :=
            Norm.Quotient.IntegrationQuotientVariation.normSq_div_sub_div_le
              (commonLower_positive firstLower secondLower)
              (leftNumerator := firstNumerator.sample firstLater)
              (rightNumerator := secondNumerator.sample secondLater)
              (leftDenominator := firstDenominator.sample firstLater)
              (rightDenominator := secondDenominator.sample secondLater)
              (numeratorSlope := (1 : Fraction.Rational))
              (numeratorBound := secondNumerator.centerBound)
              (denominatorBound := secondDenominator.centerBound)
              (pointMovement := inputTarget)
              (rootMovement := inputTarget)
              (by simpa only [Fraction.Field.one_mul] using numeratorClose'.le)
              (secondNumerator.sample_bounded secondLater)
              (secondDenominator.sample_bounded secondLater)
              denominatorClose commonFirst commonSecond
          change Norm.Basic.normSq
              (firstNumerator.sample firstLater / firstDenominator.sample firstLater -
                secondNumerator.sample secondLater / secondDenominator.sample secondLater) < target
          calc
            Norm.Basic.normSq
                (firstNumerator.sample firstLater / firstDenominator.sample firstLater -
                  secondNumerator.sample secondLater / secondDenominator.sample secondLater) ≤
              Budget.Quotient.quotientBound
                1 secondNumerator.centerBound secondDenominator.centerBound
                (commonLower firstLower secondLower) inputTarget inputTarget :=
              quotientBound
            _ < target :=
              Budget.Quotient.comparison_budget_lt secondNumerator.centerBound_nonneg
                secondDenominator.centerBound_nonneg
                (commonLower_positive firstLower secondLower).le positive }

/-- Every sample of the geometric realization of an exact Gaussian value is that value. -/
@[simp] theorem geometricOfExact_sample (value : Gaussian.Basic.Canonical) (index : Nat) :
    (GeometricApproximation.ofNamed (Coherence.exact value).name).sample index = value :=
  rfl

/-- The exact-one sampler and the constant geometric one stream have the same displayed rational sample at every index.
-/
@[expose] def preparedOne_equivalent_rawOne :
    Equivalence.Equivalent
      (GeometricApproximation.ofNamed (Coherence.exact 1).name).toApproximation
      (GeometricApproximation.exact 1).toApproximation :=
  Sequence.Equivalence.approximationEquivalentOfSamplesEq _ _
    (fun index => geometricOfExact_sample 1 index)

end Purelib.Approximation.Gaussian.Geometric.Quotient
