module

import Purelib.Approximation.Gaussian.Geometric.Power

public import Purelib.Curves.Superelliptic.Charts.Branch.Progressive
import Purelib.Polynomial.Power.Gaussian.Jet
public import Purelib.Calculus.Jet.Progressive.Quadratic.Trace.Basic
import Purelib.Polynomial.Dense.Gaussian.Roots.Linear.Jet
import Purelib.Calculus.Jet.Progressive.Quadratic.Trace.Transport.Channel
import Purelib.Approximation.Gaussian.Sequence.Geometric.Channel.Arithmetic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Sequence.Equivalence
import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Equivalence.Sampling
import Purelib.Approximation.Gaussian.Name.Sampling
import Purelib.Approximation.Gaussian.Sequence
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Geometric
import Purelib.Data.Gaussian.Power.Bounds
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Polynomial.Dense.Gaussian.Roots.Linear
import Purelib.Polynomial.Dense.Gaussian.Roots.Linear.Coordinates
import Purelib.Data.Gaussian.Basic

open Purelib.Data.Rat.Fraction

/-!
# Comparison of retained affine terminals at equal sample inputs

Both original terminals retain their own power and affine-output values.
Scalar input, power and affine readbacks compare their actual image names,
without constructing another power, terminal or completed parameter. A scalar
curve equation identifies the retained output reading at an actual input sample.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.Progressive.Terminal

open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Roots.Linear (RootData)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (Comparison NamedEquivalent)

variable {polynomial : CoefficientPolynomial} {data : RootData polynomial} {center : Canonical} {exponent : Nat}

/-- The actual affine terminal sample reads the original input power through its retained linear inverse.

Both scalar readbacks use the same stored terminal. The input is supplied
as a value, so clients do not unfold its power or affine-output cache.
-/
theorem geometric_sample_input (input : GeometricApproximation)
    (samples : Terminal data center exponent input) (stage : Nat) :
    samples.geometric.sample stage = data.inverseAt center (input.sample stage ^ exponent) :=
  (samples.geometric_sample stage).trans (congrArg (data.inverseAt center) (samples.power_sample stage))

/-- A terminal reading recovers a displayed affine solution at its actual input sample.

The original cached power and affine inverse readbacks use the supplied
linear root data. Only the scalar curve equation is transported through
that same inverse; no terminal or geometric program is constructed.
-/
theorem geometric_sample_of_equation (input : GeometricApproximation)
    (samples : Terminal data center exponent input) (centerRoot : polynomial.eval center = 0)
    (x y : Canonical) (stage : Nat) (inputRead : input.sample stage = y)
    (equation : polynomial.eval x = y ^ exponent) : samples.geometric.sample stage = x := by
  have powerRead := (samples.power_sample stage).trans
    ((congrArg (fun value : Canonical => value ^ exponent) inputRead).trans equation.symm)
  exact (samples.geometric_sample stage).trans
    ((congrArg (data.inverseAt center) powerRead).trans (data.inverseAt_eval center centerRoot x))

/-- Equal original input readings identify both retained terminal affine readings at the same stage.

The original power readbacks preserve the common exponent. The affine
sample laws then use the same retained linear data and center; neither
output cache is replaced by the other.
-/
private theorem geometric_sample_eq (firstInput secondInput : GeometricApproximation)
    (first : Terminal data center exponent firstInput) (second : Terminal data center exponent secondInput)
    (same : ∀ stage, firstInput.sample stage = secondInput.sample stage) (stage : Nat) :
    first.geometric.sample stage = second.geometric.sample stage :=
  (first.geometric_sample stage).trans
    ((congrArg (data.inverseAt center)
      ((first.power_sample stage).trans
        ((congrArg (fun point : Canonical => point ^ exponent) (same stage)).trans
          (second.power_sample stage).symm))).trans (second.geometric_sample stage).symm)

/-- Equal actual input samples compare both channels of two retained original affine terminals.

The input programs and complete terminal values are supplied separately.
The original sample comparison retains independent request starts and
independent later observation indices. Its x channel consumes the saved
power and affine readbacks; its y channel consumes the supplied input law.
-/
def equivalent_of_samples (firstInput secondInput : GeometricApproximation)
    (first : Terminal data center exponent firstInput) (second : Terminal data center exponent secondInput)
    (same : ∀ stage, firstInput.sample stage = secondInput.sample stage) :
    NamedEquivalent first.image.1.name second.image.1.name ×
      NamedEquivalent first.image.2.name second.image.2.name :=
  let yComparison := Sequence.Name.Equivalence.approximationEquivalent_toNamed
    (Sequence.Equivalence.approximationEquivalentOfSamplesEq
      firstInput.toApproximation secondInput.toApproximation (fun stage => same stage))
  let xComparison := Sequence.Name.Equivalence.approximationEquivalent_toNamed
    (Sequence.Equivalence.approximationEquivalentOfSamplesEq
      first.geometric.toApproximation second.geometric.toApproximation
      (fun stage => geometric_sample_eq firstInput secondInput first second same stage))
  ⟨xComparison, yComparison⟩

section FiniteComparisons

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Nat
open Purelib.Data.Gaussian.Power.Bounds
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Approximation.Gaussian.Sequence (ApproximationData)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

/-- The fixed sampler margin denominator is positive through its original scalar cast. -/
private theorem samplerDenominator_positive : (0 : Rational) < 64 :=
  Fraction.Cast.Order.natCast_pos_direct (n := 64) (by decide)

/-- The fixed equation margin denominator is positive through its original scalar cast. -/
private theorem equationDenominator_positive : (0 : Rational) < 128 :=
  Fraction.Cast.Order.natCast_pos_direct (n := 128) (by decide)

/-- One original input sample ceiling bounds both tails of a comparison paid below one. -/
private def comparisonRadius (reference : GeometricApproximation) : Rational :=
  2 * (1 + reference.centerBound)

/-- The original input and retained leading inverse determine a positive power-displacement multiplier. -/
private def comparisonMultiplier (data : RootData polynomial) (exponent : Nat)
    (reference : GeometricApproximation) : Rational :=
  1 + 2 * (1 + Gaussian.Norm.Basic.normSq data.leading⁻¹) *
    ApproximationQuotientVariation.powerSlope (comparisonRadius reference) exponent

/-- The power-displacement multiplier is positive for every original input. -/
private theorem comparisonMultiplier_positive (data : RootData polynomial) (exponent : Nat)
    (reference : GeometricApproximation) : 0 < comparisonMultiplier data exponent reference := by
  have radiusNonnegative : 0 ≤ comparisonRadius reference :=
    Order.Arithmetic.mul_nonneg_direct (by decide)
      (Order.Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) reference.centerBound_nonneg).le
  exact Order.Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide)
    (Order.Arithmetic.mul_nonneg_direct
      (Order.Arithmetic.mul_nonneg_direct (by decide)
        (Order.Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide)
          (Gaussian.Norm.Basic.normSq_nonneg _)).le)
      (ApproximationQuotientVariation.powerSlope_nonnegative radiusNonnegative exponent))

/-- Pay a retained terminal's two named channels before selecting an input comparison.

The scalar uses only the original reference input's sample ceiling, the
same exponent and retained leading inverse. Its half-unit cap also pays
the tail radius used by the finite power-displacement bound.
-/
def inputTolerance (data : RootData polynomial) (exponent : Nat)
    (reference : GeometricApproximation) (target : Rational) : Rational :=
  min (1 / 2) (target / (64 * comparisonMultiplier data exponent reference))

/-- A positive named-channel tolerance gives a positive input payment. -/
theorem inputTolerance_positive (data : RootData polynomial) (exponent : Nat)
    (reference : GeometricApproximation) (target : Rational) (positive : 0 < target) :
    0 < inputTolerance data exponent reference target :=
  Fraction.Order.Basic.lt_min (by decide)
    (Fraction.Order.Field.div_pos_direct positive
      (Order.Arithmetic.mul_pos_direct samplerDenominator_positive
        (comparisonMultiplier_positive data exponent reference)))

/-- Pay one finite original curve-equation receipt through the same retained affine inverse. -/
def equationTolerance (data : RootData polynomial) (target : Rational) : Rational :=
  target / (128 * (1 + Gaussian.Norm.Basic.normSq data.leading⁻¹))

/-- A positive named-channel tolerance gives a positive original equation payment. -/
theorem equationTolerance_positive (data : RootData polynomial) (target : Rational) (positive : 0 < target) :
    0 < equationTolerance data target :=
  Fraction.Order.Field.div_pos_direct positive
    (Order.Arithmetic.mul_pos_direct equationDenominator_positive
      (Order.Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide)
        (Gaussian.Norm.Basic.normSq_nonneg _)))

/-- The two scalar payments leave a common positive margin for both named sampler bridges. -/
private theorem comparison_payments (data : RootData polynomial) (exponent : Nat)
    (reference : GeometricApproximation) (target : Rational) (positive : 0 < target) :
    let delta := inputTolerance data exponent reference target
    let eta := equationTolerance data target
    let slope := ApproximationQuotientVariation.powerSlope (comparisonRadius reference) exponent
    let coefficient := 1 + Gaussian.Norm.Basic.normSq data.leading⁻¹
    delta ≤ 1 ∧ delta ≤ target / 64 ∧
      2 * coefficient * (slope * delta + eta) ≤ 2 * (target / 64) := by
  let delta := inputTolerance data exponent reference target
  let eta := equationTolerance data target
  let slope := ApproximationQuotientVariation.powerSlope (comparisonRadius reference) exponent
  let coefficient := 1 + Gaussian.Norm.Basic.normSq data.leading⁻¹
  let multiplier := comparisonMultiplier data exponent reference
  have deltaPositive : 0 < delta := inputTolerance_positive data exponent reference target positive
  have coefficientPositive : 0 < coefficient :=
    Order.Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide)
      (Gaussian.Norm.Basic.normSq_nonneg _)
  have radiusNonnegative : 0 ≤ comparisonRadius reference :=
    Order.Arithmetic.mul_nonneg_direct (by decide)
      (Order.Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) reference.centerBound_nonneg).le
  have slopeNonnegative : 0 ≤ slope :=
    ApproximationQuotientVariation.powerSlope_nonnegative radiusNonnegative exponent
  have termNonnegative : 0 ≤ 2 * coefficient * slope :=
    Order.Arithmetic.mul_nonneg_direct
      (Order.Arithmetic.mul_nonneg_direct (by decide) coefficientPositive.le) slopeNonnegative
  have oneLe : 1 ≤ multiplier :=
    (show (1 : Rational) = 1 + 0 by ring1).trans_le
      (Order.Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl _) termNonnegative)
  have termLe : 2 * coefficient * slope ≤ multiplier :=
    (Fraction.Field.zero_add _).symm.trans_le
      (Order.Arithmetic.add_le_add_direct (by decide) (Fraction.Order.Basic.le_refl _))
  have deltaBound : delta ≤ target / (64 * multiplier) := Fraction.Order.Basic.min_le_right _ _
  have scaled := (Fraction.Order.Field.le_div_iff_pos
    (Order.Arithmetic.mul_pos_direct samplerDenominator_positive
      (comparisonMultiplier_positive data exponent reference))).mp deltaBound
  have multiplierPaid : multiplier * delta ≤ target / 64 :=
    (Fraction.Order.Field.le_div_iff_pos samplerDenominator_positive).mpr
      ((show (multiplier * delta) * 64 = delta * (64 * multiplier) by ring1).trans_le scaled)
  have deltaPaid : delta ≤ target / 64 :=
    ((Fraction.Field.mul_one_direct delta).symm.trans_le
      (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct oneLe deltaPositive.le)).trans
        ((Fraction.Field.mul_comm delta multiplier).trans_le multiplierPaid)
  have slopePaid : 2 * coefficient * slope * delta ≤ target / 64 :=
    (Order.Arithmetic.mul_le_mul_of_nonneg_right_direct termLe deltaPositive.le).trans multiplierPaid
  have etaScaled : eta * (128 * coefficient) ≤ target :=
    (Fraction.Order.Field.le_div_iff_pos
      (Order.Arithmetic.mul_pos_direct equationDenominator_positive coefficientPositive)).mp
        (Fraction.Order.Basic.le_refl eta)
  have etaPaid : 2 * coefficient * eta ≤ target / 64 :=
    (Fraction.Order.Field.le_div_iff_pos samplerDenominator_positive).mpr
      ((show (2 * coefficient * eta) * 64 = eta * (128 * coefficient) by ring1).trans_le etaScaled)
  refine ⟨(Fraction.Order.Basic.min_le_left _ _).trans (by decide : (1 / 2 : Rational) ≤ 1), deltaPaid, ?_⟩
  exact (show 2 * coefficient * (slope * delta + eta) =
    2 * coefficient * slope * delta + 2 * coefficient * eta by ring1).trans_le
      ((Order.Arithmetic.add_le_add_direct slopePaid etaPaid).trans_eq (by ring1))

/-- A paid input comparison below one bounds every retained source-tail reading by the original reference ceiling. -/
private theorem comparison_tail_bound (source reference : GeometricApproximation)
    {leftStart rightStart : Nat} {delta : Rational}
    (paid : Comparison source.toApproximation reference.toApproximation leftStart rightStart delta)
    (small : delta ≤ 1) {index : Nat} (later : paid.leftIndex ≤ index) :
    Gaussian.Norm.Basic.normSq (source.sample index) ≤ comparisonRadius reference := by
  have triangle := Gaussian.Norm.Bounds.normSq_sub_le_via
    (source.sample index) (reference.sample paid.rightIndex) 0
  rewrite [Gaussian.Basic.sub_zero, Gaussian.Basic.sub_zero] at triangle
  exact triangle.trans
    (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Order.Arithmetic.add_le_add_direct
        ((paid.close later (Nat.le_refl _)).le.trans small) (reference.sample_bounded _)) (by decide))

/-- The original reference readings belong to the same positive comparison disk. -/
private theorem reference_bound (reference : GeometricApproximation) (index : Nat) :
    Gaussian.Norm.Basic.normSq (reference.sample index) ≤ comparisonRadius reference := by
  have enlarged : reference.centerBound ≤ comparisonRadius reference := by
    apply Order.Arithmetic.le_of_sub_nonneg_direct
    have nonnegative : 0 ≤ 2 + reference.centerBound :=
      (Order.Arithmetic.add_pos_of_pos_of_nonneg_direct
        (by decide : (0 : Rational) < 2) reference.centerBound_nonneg).le
    exact nonnegative.trans_eq (by
      change 2 + reference.centerBound = 2 * (1 + reference.centerBound) - reference.centerBound
      ring1)
  exact (reference.sample_bounded index).trans enlarged

/-- Transport one paid input and original curve-equation receipt through the same retained terminal.

The supplied arithmetic programs read the original y powers and polynomial
at the original x samples. Their finite equation receipt must be obtained
from the original point equation by its request builder. Neither an exact
equation between unrelated samples nor an input-program equivalence is
assumed. The returned named comparisons retain both original point names,
the same terminal caches and four independently requested named starts.
-/
def compare_of_equation (source xInput yInput : GeometricApproximation)
    (samples : Terminal data center exponent source) (centerRoot : polynomial.eval center = 0)
    (x y : CoherentNamed)
    (xRead : ∀ index, xInput.sample index = (Name.Sampling.approximation x.name).sample index)
    (yRead : ∀ index, yInput.sample index = (Name.Sampling.approximation y.name).sample index)
    (yPower xPolynomial : ApproximationData)
    (powerRead : ∀ index, yPower.sample index = yInput.sample index ^ exponent)
    (polynomialRead : ∀ index, xPolynomial.sample index = polynomial.eval (xInput.sample index))
    {inputLeftStart inputRightStart equationLeftStart equationRightStart : Nat}
    (target : Rational) (positive : 0 < target)
    (inputs : Comparison source.toApproximation yInput.toApproximation inputLeftStart inputRightStart
      (inputTolerance data exponent yInput target))
    (equation : Comparison yPower xPolynomial equationLeftStart equationRightStart (equationTolerance data target))
    (xLeftStart xRightStart yLeftStart yRightStart : Nat) :
    Comparison (Name.Sampling.approximation samples.image.1.name) (Name.Sampling.approximation x.name)
        xLeftStart xRightStart target ×
      Comparison (Name.Sampling.approximation samples.image.2.name) (Name.Sampling.approximation y.name)
        yLeftStart yRightStart target := by
  let delta := inputTolerance data exponent yInput target
  let eta := equationTolerance data target
  let slope := ApproximationQuotientVariation.powerSlope (comparisonRadius yInput) exponent
  let coefficient := 1 + Gaussian.Norm.Basic.normSq data.leading⁻¹
  let xi := 2 * coefficient * (slope * delta + eta)
  let precision := target / 64
  have precisionPositive : 0 < precision := Fraction.Order.Field.div_pos_direct positive samplerDenominator_positive
  have payments := comparison_payments data exponent yInput target positive
  have coefficientPositive : 0 < coefficient :=
    Order.Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) (Gaussian.Norm.Basic.normSq_nonneg _)
  have radiusNonnegative : 0 ≤ comparisonRadius yInput :=
    Order.Arithmetic.mul_nonneg_direct (by decide)
      (Order.Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) yInput.centerBound_nonneg).le
  have slopeNonnegative : 0 ≤ slope :=
    ApproximationQuotientVariation.powerSlope_nonnegative radiusNonnegative exponent
  let rawX : Comparison samples.geometric.toApproximation xInput.toApproximation 0 xRightStart xi :=
    { leftIndex := inputs.leftIndex
      rightIndex := max equation.rightIndex xRightStart
      left_ge := Nat.zero_le _
      right_ge := Order.le_max_right _ _
      close := by
        intro leftLater rightLater leftOrder rightOrder
        let middle := max inputs.rightIndex equation.leftIndex
        have inputOrder : inputs.rightIndex ≤ middle := Order.le_max_left _ _
        have equationOrder : equation.leftIndex ≤ middle := Order.le_max_right _ _
        have outputOrder : equation.rightIndex ≤ rightLater := (Order.le_max_left _ _).trans rightOrder
        have powerBound := ApproximationQuotientVariation.normSq_pow_sub_pow_le radiusNonnegative exponent
          (comparison_tail_bound source yInput inputs payments.1 leftOrder) (reference_bound yInput middle)
        have powered := powerBound.trans
          (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
            (inputs.close leftOrder inputOrder).le slopeNonnegative)
        have residual : Gaussian.Norm.Basic.normSq
            (yInput.sample middle ^ exponent - polynomial.eval (xInput.sample rightLater)) < eta :=
          (congrArg₂ (fun left right : Canonical => Gaussian.Norm.Basic.normSq (left - right))
            (powerRead middle).symm (polynomialRead rightLater).symm).trans_lt
              (equation.close equationOrder outputOrder)
        have powerClose := (Gaussian.Norm.Bounds.normSq_sub_le_via
          (source.sample leftLater ^ exponent) (yInput.sample middle ^ exponent)
          (polynomial.eval (xInput.sample rightLater))).trans_lt
            (Order.Arithmetic.mul_lt_mul_of_pos_left_direct (by decide : (0 : Rational) < 2)
              ((Order.Arithmetic.add_le_add_direct powered
                (Fraction.Order.Basic.le_refl _)).trans_lt
                  (Order.Arithmetic.add_lt_add_left_direct residual _)))
        have difference : samples.geometric.sample leftLater - xInput.sample rightLater =
            (source.sample leftLater ^ exponent - polynomial.eval (xInput.sample rightLater)) * data.leading⁻¹ := by
          exact (congrArg₂ (fun left right : Canonical => left - right)
            (samples.geometric_sample_input source leftLater)
            (data.inverseAt_eval center centerRoot (xInput.sample rightLater)).symm).trans (by
              change (center + _ * data.leading⁻¹) - (center + _ * data.leading⁻¹) = _
              ring1)
        have leadingBound : Gaussian.Norm.Basic.normSq data.leading⁻¹ ≤ coefficient :=
          (Fraction.Field.zero_add _).symm.trans_le
            (Order.Arithmetic.add_le_add_direct (by decide) (Fraction.Order.Basic.le_refl _))
        have normRead := (congrArg Gaussian.Norm.Basic.normSq difference).trans (Gaussian.Norm.Basic.normSq_mul _ _)
        have scalar : (2 * (slope * delta + eta)) * coefficient = xi := by ring1
        exact normRead.trans_lt
          ((Order.Arithmetic.mul_le_mul_of_nonneg_left_direct leadingBound
            (Gaussian.Norm.Basic.normSq_nonneg _)).trans_lt
              ((Order.Arithmetic.mul_lt_mul_of_pos_right_direct powerClose coefficientPositive).trans_eq
                scalar)) }
  let rawY : Comparison source.toApproximation yInput.toApproximation 0 yRightStart delta :=
    { leftIndex := inputs.leftIndex
      rightIndex := max inputs.rightIndex yRightStart
      left_ge := Nat.zero_le _
      right_ge := Order.le_max_right _ _
      close := fun leftOrder rightOrder => inputs.close leftOrder ((Order.le_max_left _ _).trans rightOrder) }
  let xOriginal := rawX.withSamples samples.geometric.toApproximation (Name.Sampling.approximation x.name)
    (fun _ => rfl) (fun index => (xRead index).symm)
  let yOriginal := rawY.withSamples source.toApproximation (Name.Sampling.approximation y.name)
    (fun _ => rfl) (fun index => (yRead index).symm)
  let xBridge := (Equivalence.Equivalent.toNamed_sampling samples.geometric.toApproximation).compare
    xLeftStart 0 precision precisionPositive
  let yBridge := (Equivalence.Equivalent.toNamed_sampling source.toApproximation).compare
    yLeftStart 0 precision precisionPositive
  let xComparison := xBridge.trans xOriginal
  let yComparison := yBridge.trans yOriginal
  have namedBudget : 6 * precision < target := by
    have paid : precision * 64 = target :=
      Fraction.Field.div_mul_cancel_of_ne target 64 samplerDenominator_positive.ne'
    exact (Order.Arithmetic.mul_lt_mul_of_pos_right_direct
      (Fraction.Cast.Order.natCast_lt_direct (m := 6) (n := 64) (by decide)) precisionPositive).trans_eq
        ((Fraction.Field.mul_comm 64 precision).trans paid)
  have xBudget : 2 * (precision + xi) ≤ target :=
    ((Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Order.Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl precision) payments.2.2)
      (by decide : (0 : Rational) ≤ 2)).trans_eq (by ring1)).trans namedBudget.le
  have yBudget : 2 * (precision + delta) ≤ target :=
    ((Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Order.Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl precision) payments.2.1)
      (by decide : (0 : Rational) ≤ 2)).trans_eq (by ring1)).trans
        ((Order.Arithmetic.mul_le_mul_of_nonneg_right_direct
          (by decide : (4 : Rational) ≤ 6) precisionPositive.le).trans namedBudget.le)
  exact ⟨xComparison.weaken target xBudget, yComparison.weaken target yBudget⟩

/-- Compare both terminal channels with an original named point satisfying its curve equation.

The original x and y samplers are retained as values. Their synchronized
power and polynomial outputs are prepared once, and the supplied original
named equation pays the finite arithmetic comparison internally. The same
terminal and already paid input comparison then supply both named results.
-/
def compare_of_named_equation (source xInput yInput : GeometricApproximation)
    (samples : Terminal data center exponent source) (centerRoot : polynomial.eval center = 0)
    (x y : CoherentNamed)
    (xRead : ∀ index, xInput.sample index = (Name.Sampling.approximation x.name).sample index)
    (yRead : ∀ index, yInput.sample index = (Name.Sampling.approximation y.name).sample index)
    (equation : NamedEquivalent (Name.Coherent.Power.namedPower y exponent).name
      (Horner.polynomialEval polynomial x).name)
    {inputLeftStart inputRightStart : Nat}
    (target : Rational) (positive : 0 < target)
    (inputs : Comparison source.toApproximation yInput.toApproximation inputLeftStart inputRightStart
      (inputTolerance data exponent yInput target))
    (xLeftStart xRightStart yLeftStart yRightStart : Nat) :
    Comparison (Name.Sampling.approximation samples.image.1.name) (Name.Sampling.approximation x.name)
        xLeftStart xRightStart target ×
      Comparison (Name.Sampling.approximation samples.image.2.name) (Name.Sampling.approximation y.name)
        yLeftStart yRightStart target := by
  let prepared := Geometric.preparePowerEquation polynomial exponent x y xInput yInput xRead yRead equation
  let paid := prepared.2.2.compare 0 0 (equationTolerance data target)
    (equationTolerance_positive data target positive)
  have powerRead (index : Nat) : prepared.1.val.toApproximation.sample index = yInput.sample index ^ exponent :=
    (congrArg (fun value : GeometricApproximation => value.sample index) prepared.1.property).trans
      (yInput.power_sample exponent index)
  have polynomialRead (index : Nat) :
      prepared.2.1.val.toApproximation.sample index = polynomial.eval (xInput.sample index) :=
    (congrArg (fun value : GeometricApproximation => value.sample index) prepared.2.1.property).trans
      (Geometric.polynomialEval_sample polynomial xInput index)
  exact compare_of_equation source xInput yInput samples centerRoot x y xRead yRead
    prepared.1.val.toApproximation prepared.2.1.val.toApproximation powerRead polynomialRead
    target positive inputs paid xLeftStart xRightStart yLeftStart yRightStart

end FiniteComparisons

section InputTraces

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Calculus.Jet.Progressive.Quadratic
open Purelib.Approximation.Gaussian.Sequence.Geometric

/-- Coordinate, tangent and remainder readbacks on the same two actual terminal input streams.

The original increment profile is retained pointwise. The first-channel
slope reads the actual second input at that stage; the true-y channel has
slope one without any constant-sampler or polar-clock hypothesis.
-/
@[expose] def TraceReadings (firstInput secondInput : GeometricApproximation)
    (first : Terminal data center exponent firstInput) (second : Terminal data center exponent secondInput)
    (increment : Nat → Canonical) (factor : Canonical) (coefficient : Fraction.Rational)
    (traces : Trace increment × Trace increment) : Prop :=
  ∀ stage,
    (traces.1.certificate stage).output = first.geometric.sample stage ∧
    (traces.1.certificate stage).base = second.geometric.sample stage ∧
    (traces.2.certificate stage).output = firstInput.sample stage ∧
    (traces.2.certificate stage).base = secondInput.sample stage ∧
    (traces.1.certificate stage).slope =
      ((exponent : Canonical) * secondInput.sample stage ^ (exponent - 1)) * factor ∧
    (traces.2.certificate stage).slope = 1 ∧
    (traces.1.certificate stage).factor = coefficient * Canonical.normSq factor ∧
    1 ≤ Canonical.normSq (traces.1.certificate stage).slope +
      Canonical.normSq (traces.2.certificate stage).slope

/-- Construct true-y traces on actual varying terminal inputs and their retained increment profile.

The two input streams and both terminals remain numerical values. Each
Taylor certificate uses their actual stage readings in the supplied box.
The increment and tangent profiles are supplied as original geometric
values with their exact scalar readbacks. Their retained channel bounds
are consumed directly; no profile is prepared inside a callback. The
sample-difference law is pointwise, with no equality of whole functions.
-/
def prepareTrace (positive : 0 < exponent) (box : Box) (coefficient : Fraction.Rational)
    (coefficientRead : coefficient = Dense.Gaussian.Bounds.Box.Taylor.denseTaylorRemainderBound
      (Power.Gaussian.rootPolynomial 0 ⟨exponent, positive⟩) box)
    (factor : Canonical) (factorRead : factor = data.leading⁻¹)
    (increment slope : GeometricApproximation) (firstInput secondInput : GeometricApproximation)
    (first : Terminal data center exponent firstInput) (second : Terminal data center exponent secondInput)
    (slopeScalar : ∀ stage, slope.sample stage =
      ((exponent : Canonical) * secondInput.sample stage ^ (exponent - 1)) * factor)
    (firstInside : ∀ stage, box.Contains (firstInput.sample stage))
    (secondInside : ∀ stage, box.Contains (secondInput.sample stage))
    (difference : ∀ stage, firstInput.sample stage - secondInput.sample stage = increment.sample stage) :
    {traces : Trace increment.sample × Trace increment.sample //
      TraceReadings firstInput secondInput first second increment.sample factor coefficient traces} := by
  let firstOutput := first.geometric
  let secondOutput := second.geometric
  let original := fun stage => data.inverseJet center
    (Power.Gaussian.quadraticJet ⟨exponent, positive⟩ box coefficient coefficientRead
      (firstInput.sample stage) (secondInput.sample stage) (firstInside stage) (secondInside stage))
  have firstOutputRead (stage : Nat) : firstOutput.sample stage = (original stage).output :=
    (first.geometric_sample stage).trans
      (congrArg (data.inverseAt center) (first.power_sample stage))
  have secondOutputRead (stage : Nat) : secondOutput.sample stage = (original stage).base :=
    (second.geometric_sample stage).trans
      (congrArg (data.inverseAt center) (second.power_sample stage))
  have slopeRead (stage : Nat) : slope.sample stage = (original stage).slope :=
    (slopeScalar stage).trans
      ((congrArg (fun value : Canonical =>
        ((exponent : Canonical) * secondInput.sample stage ^ (exponent - 1)) * value) factorRead).trans
          (congrArg (fun value : Canonical => value * data.leading⁻¹)
            (Power.Gaussian.quadraticJet_slope ⟨exponent, positive⟩ box coefficient coefficientRead
              (firstInput.sample stage) (secondInput.sample stage)
              (firstInside stage) (secondInside stage)).symm))
  have boundRead (stage : Nat) : coefficient * Canonical.normSq factor = (original stage).factor :=
    congrArg (fun value : Canonical => coefficient * Canonical.normSq value) factorRead
  let xCertificates := fun stage =>
    ({ base := secondOutput.sample stage
       output := firstOutput.sample stage
       slope := slope.sample stage
       remainder := firstOutput.sample stage - secondOutput.sample stage - increment.sample stage * slope.sample stage
       expansion := rfl
       factor := coefficient * Canonical.normSq factor
       factor_nonneg := Eq.mpr (congrArg (fun value : Fraction.Rational => 0 ≤ value) (boundRead stage))
         (original stage).factor_nonneg
       remainder_le := by
         rewrite [firstOutputRead stage, secondOutputRead stage, slopeRead stage, boundRead stage,
           ← difference stage, (original stage).expansion]
         exact (original stage).remainder_le } : Calculus.Jet.Quadratic.Basic.Certificate (increment.sample stage))
  let yCertificates := fun stage =>
    ({ base := secondInput.sample stage
       output := firstInput.sample stage
       slope := 1
       remainder := 0
       expansion := by
         rewrite [← difference stage]
         ring1
       factor := 0
       factor_nonneg := Fraction.Order.Basic.le_refl 0
       remainder_le := by
         rewrite [Canonical.normSq_zero, Fraction.Field.zero_mul_direct]
         exact Fraction.Order.Basic.le_refl 0 } : Calculus.Jet.Quadratic.Basic.Certificate (increment.sample stage))
  let firstOutputField : Channel firstOutput.sample :=
    ⟨firstOutput.errorScale, firstOutput.errorScale_nonneg, firstOutput.later_close,
      firstOutput.centerBound, firstOutput.centerBound_nonneg, firstOutput.sample_bounded⟩
  let secondOutputField : Channel secondOutput.sample :=
    ⟨secondOutput.errorScale, secondOutput.errorScale_nonneg, secondOutput.later_close,
      secondOutput.centerBound, secondOutput.centerBound_nonneg, secondOutput.sample_bounded⟩
  let firstInputField : Channel firstInput.sample :=
    ⟨firstInput.errorScale, firstInput.errorScale_nonneg, firstInput.later_close,
      firstInput.centerBound, firstInput.centerBound_nonneg, firstInput.sample_bounded⟩
  let secondInputField : Channel secondInput.sample :=
    ⟨secondInput.errorScale, secondInput.errorScale_nonneg, secondInput.later_close,
      secondInput.centerBound, secondInput.centerBound_nonneg, secondInput.sample_bounded⟩
  let incrementField : Channel increment.sample :=
    ⟨increment.errorScale, increment.errorScale_nonneg, increment.later_close,
      increment.centerBound, increment.centerBound_nonneg, increment.sample_bounded⟩
  let slopeField : Channel slope.sample :=
    ⟨slope.errorScale, slope.errorScale_nonneg, slope.later_close,
      slope.centerBound, slope.centerBound_nonneg, slope.sample_bounded⟩
  let remainderField := (firstOutputField.sub secondOutputField).sub (incrementField.mul slopeField)
  let xTrace : Trace increment.sample :=
    Trace.ofTransport (certificates := xCertificates)
      (Trace.Transport.Channel.transportOfChannels incrementField secondOutputField firstOutputField
        slopeField remainderField)
  let yTrace : Trace increment.sample :=
    Trace.ofTransport (certificates := yCertificates)
      (Trace.Transport.Channel.transportOfChannels incrementField secondInputField firstInputField
        (Channel.exact 1) (Channel.exact 0))
  refine ⟨⟨xTrace, yTrace⟩, ?_⟩
  intro stage
  refine ⟨rfl, rfl, rfl, rfl, slopeScalar stage, rfl, rfl, ?_⟩
  change 1 ≤ Canonical.normSq (slope.sample stage) + Canonical.normSq (1 : Canonical)
  rewrite [Canonical.normSq_one]
  exact (Fraction.Field.zero_add 1).symm.trans_le
    (Order.Arithmetic.add_le_add_direct (Canonical.normSq_nonneg (slope.sample stage))
      (Fraction.Order.Basic.le_refl 1))

/-- The actual input difference and tangent programs with their original two terminal traces.

The two retained terminals remain indices. The displayed profile caches
are supplied to the original prepareTrace operation as numerical values;
no terminal, input sampler or polynomial root is prepared again.
-/
@[expose] def DifferenceTrace (firstInput secondInput : GeometricApproximation)
    (first : Terminal data center exponent firstInput) (second : Terminal data center exponent secondInput)
    (factor : Canonical) (coefficient : Fraction.Rational) : Type :=
  (increment : {value : GeometricApproximation //
    ∀ stage, firstInput.sample stage - secondInput.sample stage = value.sample stage}) ×
  (_slope : {value : GeometricApproximation // ∀ stage, value.sample stage =
    ((exponent : Canonical) * secondInput.sample stage ^ (exponent - 1)) * factor}) ×
    {traces : Trace increment.val.sample × Trace increment.val.sample //
      TraceReadings firstInput secondInput first second increment.val.sample factor coefficient traces}

/-- Prepare finite x/y traces from two actual varying inputs and their SAME retained terminals.

The actual difference and monomial tangent are materialized once before
the certificate callbacks. Both input-containment laws concern the same
supplied box; the original Taylor coefficient and leading inverse are read
from the supplied retained values without a new numerical fold.
-/
def prepareDifferenceTrace (positive : 0 < exponent) (box : Box) (coefficient : Fraction.Rational)
    (coefficientRead : coefficient = Dense.Gaussian.Bounds.Box.Taylor.denseTaylorRemainderBound
      (Power.Gaussian.rootPolynomial 0 ⟨exponent, positive⟩) box)
    (factor : Canonical) (factorRead : factor = data.leading⁻¹)
    (firstInput secondInput : GeometricApproximation)
    (first : Terminal data center exponent firstInput) (second : Terminal data center exponent secondInput)
    (firstInside : ∀ stage, box.Contains (firstInput.sample stage))
    (secondInside : ∀ stage, box.Contains (secondInput.sample stage)) :
    DifferenceTrace firstInput secondInput first second factor coefficient :=
  let increment := firstInput.sub secondInput
  let preceding := secondInput.power (exponent - 1)
  let derivative := (GeometricApproximation.exact (exponent : Canonical)).mul preceding
  let slope := derivative.mul (GeometricApproximation.exact factor)
  have difference (stage : Nat) : firstInput.sample stage - secondInput.sample stage = increment.sample stage :=
    (firstInput.sub_sample secondInput stage).symm
  have slopeScalar (stage : Nat) : slope.sample stage =
      ((exponent : Canonical) * secondInput.sample stage ^ (exponent - 1)) * factor := by
    change (derivative.mul (GeometricApproximation.exact factor)).sample stage = _
    rewrite [GeometricApproximation.mul_sample, GeometricApproximation.exact_sample,
      GeometricApproximation.mul_sample, GeometricApproximation.exact_sample,
      secondInput.power_sample]
    rfl
  let traces := prepareTrace positive box coefficient coefficientRead factor factorRead increment slope
    firstInput secondInput first second slopeScalar firstInside secondInside difference
  ⟨⟨increment, difference⟩, ⟨slope, slopeScalar⟩, traces⟩

end InputTraces

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.Progressive.Terminal
