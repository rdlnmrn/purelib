module
import Purelib.Data.Rat.Fraction
public import Purelib.Data.CCL.Encoding.Encoder.Blocks
import Purelib.Data.GaussianInt.Fraction.Basic
public import Purelib.Approximation.Rational.Budget.Dyadic
import Purelib.Data.CCL.Encoding.Cylinder.Projective
public import Purelib.Geometry.Projective.Chordal.Probe.Sensitivity
import Purelib.Geometry.Projective.Chordal.Probe.OmegaSensitivity
import Purelib.Geometry.Projective.Line.Basic
import Purelib.Measure.CCL.EncodedPrefix.Threshold
import Purelib.Measure.Distribution.Basic
public import Purelib.Measure.Distribution.Projective.Chordal.Probe.Affine
import Purelib.Measure.Distribution.Sampling.Deviation
public import Purelib.Measure.Distribution.Sampling.Request
import Purelib.Measure.Event.RationalOrder
import Purelib.Measure.Sampling.Statistic
import Purelib.Measure.Weighted.Integral
import Purelib.Measure.Distribution.Sampling.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.CCL.Encoding.Block.Basic
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Measure.Weighted.Basic
import Purelib.Data.GaussianInt.Basic

/-! # Sampling threshold probabilities of affine probes -/

public section

namespace Purelib.Measure.CCL.EncodedPrefix

open Purelib.Approximation.Rational
open Purelib.Data
open Purelib.Data.CCL.Encoding
open Purelib.Data.Rat
open Purelib.Geometry.Projective
open Purelib.Measure

/-- A squared-sensitive probe and a positive threshold margin certify the requested sample-frequency accuracy. -/
theorem
  encodedProbeThresholdFrequency_targetDeviationProbability_lt_requested
    {index : Type}
    (distribution : Measure.Distribution index)
    (fraction : index → GaussianInt.Fraction.Basic.SourceEncodingEncoderFracAlias)
    (numeratorNonzero : ∀ item, (fraction item).numerator ≠ 0)
    (probe : Line.GaussianLine → Fraction.Rational) (factor : Fraction.Rational)
    (factorPositive : 0 < factor) (sensitive : Chordal.Probe.SquaredProbeSensitive probe factor)
    (points : index → Line.GaussianLine)
    (pointsRealize : ∀ atom, atom ∈ distribution.atoms →
      Cylinder.Projective.ProjectiveRealizes
        (Encoder.Blocks.encodeBlocks (fraction atom.item)
          (numeratorNonzero atom.item)).blocks
        (points atom.item))
    (threshold margin : Fraction.Rational) (marginPositive : 0 < margin)
    (separated : ∀ atom, atom ∈ distribution.atoms →
      threshold + margin ≤ probe
          (Line.Proj.affine (fraction atom.item).value) ∨
        probe
            (Line.Proj.affine (fraction atom.item).value) + margin ≤ threshold)
    (enough : ∀ atom, atom ∈ distribution.atoms →
      Budget.requiredSquaredThresholdBlockCount margin factor ≤
        (Encoder.Blocks.encodeBlocks (fraction atom.item)
          (numeratorNonzero atom.item)).blocks.length)
    (tolerance : Fraction.Rational) (tolerancePositive : 0 < tolerance)
    (failure : Fraction.Rational) (failurePositive : 0 < failure) :
    (distribution.iidSamples
        (Distribution.requiredEventFrequencySampleCount
          tolerance failure)).probability
      (Distribution.Projective.Chordal.encodedProbeThresholdFrequencyTargetDeviation distribution
        fraction probe
        (Distribution.requiredEventFrequencySampleCount
          tolerance failure)
        points threshold tolerance) < failure := by
  let realizedEvent : index → Bool :=
    Measure.atLeastEvent threshold fun item =>
      probe (points item)
  let exactEvent : index → Bool :=
    Measure.atLeastEvent threshold fun item =>
      probe (Line.Proj.affine (fraction item).value)
  let count :=
    Distribution.requiredEventFrequencySampleCount
      tolerance failure
  have probabilityEqual : distribution.probability realizedEvent =
      distribution.probability exactEvent :=
    CCL.EncodedPrefix.encodedSquaredProbe_thresholdProbability_eq_values_of_margin
      distribution fraction numeratorNonzero probe factor factorPositive sensitive threshold margin marginPositive
      separated enough points pointsRealize
  calc
    (distribution.iidSamples count).probability
          (Distribution.Projective.Chordal.encodedProbeThresholdFrequencyTargetDeviation distribution
            fraction probe count points threshold tolerance) =
        (distribution.iidSamples count).probability
          (Distribution.eventFrequencyDeviation
            distribution count realizedEvent tolerance) := by
      apply (distribution.iidSamples count).probability_congr
      intro sample
      unfold Distribution.Projective.Chordal.encodedProbeThresholdFrequencyTargetDeviation
      unfold Distribution.eventFrequencyDeviation
      unfold Distribution.sampleMeanDeviation
      change decide (tolerance ^ 2 ≤
          (Distribution.sampleMean count
              (Distribution.indicator realizedEvent)
              sample - distribution.probability exactEvent) ^ 2) =
        decide (tolerance ^ 2 ≤
          (Distribution.sampleMean count
              (Distribution.indicator realizedEvent)
              sample - distribution.expectation
                (Distribution.indicator realizedEvent)) ^ 2)
      rw [distribution.expectation_indicator, probabilityEqual]
    _ < failure :=
      distribution.iidSamples_eventFrequency_deviationProbability_lt_requested
        realizedEvent tolerance tolerancePositive failure failurePositive

/-- The requested sample count controls omega-threshold frequency error relative to the exact affine event probability.

Every original atom realizes its encoding, whose block budget resolves the supplied positive threshold margin. Tolerance
and failure requests are positive. -/
theorem
  encodedChordalOmegaThresholdFrequency_targetDeviationProbability_lt_requested
    {index : Type}
    (distribution : Measure.Distribution index)
    (fraction : index → GaussianInt.Fraction.Basic.SourceEncodingEncoderFracAlias)
    (numeratorNonzero : ∀ item, (fraction item).numerator ≠ 0)
    (points : index → Line.GaussianLine)
    (pointsRealize : ∀ atom, atom ∈ distribution.atoms →
      Cylinder.Projective.ProjectiveRealizes
        (Encoder.Blocks.encodeBlocks (fraction atom.item)
          (numeratorNonzero atom.item)).blocks
        (points atom.item))
    (threshold margin : Fraction.Rational) (marginPositive : 0 < margin)
    (separated : ∀ atom, atom ∈ distribution.atoms →
      threshold + margin ≤ Chordal.Probe.chordalOmegaProbe
          (Line.Proj.affine (fraction atom.item).value) ∨
        Chordal.Probe.chordalOmegaProbe
            (Line.Proj.affine (fraction atom.item).value) + margin ≤ threshold)
    (enough : ∀ atom, atom ∈ distribution.atoms →
      Budget.requiredSquaredThresholdBlockCount margin 2 ≤
        (Encoder.Blocks.encodeBlocks (fraction atom.item)
          (numeratorNonzero atom.item)).blocks.length)
    (tolerance : Fraction.Rational) (tolerancePositive : 0 < tolerance)
    (failure : Fraction.Rational) (failurePositive : 0 < failure) :
    (distribution.iidSamples
        (Distribution.requiredEventFrequencySampleCount
          tolerance failure)).probability
      (Distribution.Projective.Chordal.encodedChordalOmegaThresholdFrequencyTargetDeviation distribution
        fraction
        (Distribution.requiredEventFrequencySampleCount
          tolerance failure)
        points threshold tolerance) < failure :=
  encodedProbeThresholdFrequency_targetDeviationProbability_lt_requested distribution fraction numeratorNonzero
    Chordal.Probe.chordalOmegaProbe 2 (by decide) Chordal.Probe.chordalOmegaProbe_squaredSensitive points pointsRealize
    threshold margin marginPositive separated enough tolerance tolerancePositive failure failurePositive

end Purelib.Measure.CCL.EncodedPrefix
