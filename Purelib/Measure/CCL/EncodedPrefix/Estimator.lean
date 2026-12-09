module
import Purelib.Data.Rat.Fraction
public import Purelib.Data.CCL.Encoding.Encoder.Blocks
import Purelib.Data.GaussianInt.Fraction.Basic
public import Purelib.Approximation.Rational.Budget.Dyadic
public import Purelib.Measure.Distribution.Sampling.ChebyshevCount
import Purelib.Data.CCL.Encoding.Cylinder.Projective
import Purelib.Data.Rat.Distance.Basic
import Purelib.Data.Rat.Distance.Power
import Purelib.Data.Rat.Fraction.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
public import Purelib.Geometry.Projective.Chordal.Probe.Sensitivity
import Purelib.Geometry.Projective.Chordal.Probe.OmegaSensitivity
import Purelib.Geometry.Projective.Line.Basic
import Purelib.Measure.CCL.EncodedPrefix.Stability.Squared
import Purelib.Measure.Distribution.Basic
import Purelib.Measure.Distribution.Projective.Chordal.Probe
public import Purelib.Measure.Distribution.Projective.Chordal.Probe.Affine
import Purelib.Measure.Sampling.Statistic
import Purelib.Measure.Weighted.Event

import Purelib.Measure.Distribution.Sampling.Request
public import Purelib.Measure.Distribution.Sampling.Basic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.CCL.Encoding.Block.Basic
import Purelib.Measure.Weighted.Basic
import Purelib.Data.GaussianInt.Basic
import Mathlib.Order.Basic

/-! # Finite estimation of affine probe expectations -/

public section

namespace Purelib.Measure.CCL.EncodedPrefix

open Purelib.Approximation.Rational
open Purelib.Data
open Purelib.Data.CCL.Encoding
open Purelib.Data.Rat
open Purelib.Geometry.Projective
open Purelib.Measure

/-- A squared-sensitive probe with a certified variance budget meets the requested finite sample-mean error. -/
theorem encodedProbeSampleMean_targetDeviationProbability_lt_requested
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
    (varianceBudget : Fraction.Rational)
    (varianceLe : distribution.variance (fun item => probe (points item)) ≤ varianceBudget)
    (epsilon : Fraction.Rational) (epsilonPositive : 0 < epsilon)
    (enough : ∀ atom, atom ∈ distribution.atoms →
      Budget.requiredSquaredProbeBlockCount (epsilon / 2) factor ≤
        (Encoder.Blocks.encodeBlocks (fraction atom.item)
          (numeratorNonzero atom.item)).blocks.length)
    (failure : Fraction.Rational) (failurePositive : 0 < failure) :
    (distribution.iidSamples
        (Distribution.requiredChebyshevSampleCount varianceBudget (epsilon / 2) failure)).probability
      (Distribution.Projective.Chordal.encodedProbeSampleMeanTargetDeviation distribution fraction probe
        (Distribution.requiredChebyshevSampleCount varianceBudget (epsilon / 2) failure)
        points epsilon) < failure := by
  let value : index → Fraction.Rational := fun item => probe (points item)
  let observedMean := distribution.expectation value
  let exactMean := Distribution.Projective.Chordal.affineProbeExpectation distribution fraction probe
  let half := epsilon / 2
  let count := Distribution.requiredChebyshevSampleCount varianceBudget half failure
  have halfPositive : 0 < half := Fraction.half_positive epsilonPositive
  have biasSmall :
      Distance.rationalSeparation observedMean exactMean < half := by
    exact encodedSquaredProbe_expectation_separation_lt_requested distribution fraction numeratorNonzero
      probe factor factorPositive sensitive half halfPositive enough points pointsRealize
  have samplingSmall :
      (distribution.iidSamples count).probability
          (distribution.sampleMeanDeviation count value half) < failure := by
    exact distribution.iidSamples_sampleMean_deviationProbability_lt_requested
      value varianceBudget ((distribution.variance_nonneg value).trans varianceLe) varianceLe
      half halfPositive failure failurePositive
  calc
    (distribution.iidSamples count).probability
          (Distribution.Projective.Chordal.encodedProbeSampleMeanTargetDeviation distribution fraction probe
            count points epsilon) ≤
        (distribution.iidSamples count).probability
          (distribution.sampleMeanDeviation count value half) := by
      unfold Distribution.probability
      apply Measure.eventWeight_mono
      intro atom member selected
      have targetFar : epsilon ≤
          Distance.rationalSeparation
            (Distribution.sampleMean count value atom.item)
            exactMean := of_decide_eq_true selected
      apply decide_eq_true
      rw [← Distance.NaturalLp.rationalSeparation_sq]
      have halfLe : half ≤ Distance.rationalSeparation
          (Distribution.sampleMean count value atom.item)
          observedMean := by
        apply Fraction.Order.Arithmetic.le_of_not_gt_direct
        intro sampleClose
        have totalSmall : Distance.rationalSeparation
            (Distribution.sampleMean count value atom.item)
            exactMean < epsilon := by
          calc
            Distance.rationalSeparation
                (Distribution.sampleMean count value
                  atom.item) exactMean ≤
                Distance.rationalSeparation
                    (Distribution.sampleMean count value
                      atom.item) observedMean +
                  Distance.rationalSeparation observedMean
                    exactMean :=
              Distance.rationalSeparation_triangle _ _ _
            _ < half + half :=
              Fraction.Order.Arithmetic.add_lt_add_direct sampleClose biasSmall
            _ = epsilon := Fraction.half_add_half epsilon
        exact (not_lt_of_ge targetFar) totalSmall
      exact Fraction.Order.Arithmetic.pow_le_pow_direct halfPositive.le halfLe 2
    _ < failure := samplingSmall

/-- The requested encoder and sampling budgets control sample-mean error relative to the exact affine omega-probe
expectation.

Every sampled point realizes its fraction's exact encoded blocks. Positive tolerance and failure requests allocate
separate bounds to encoding bias and sampling variance under the original finite law. -/
theorem encodedChordalOmegaSampleMean_targetDeviationProbability_lt_requested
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
    (epsilon : Fraction.Rational) (epsilonPositive : 0 < epsilon)
    (enough : ∀ atom, atom ∈ distribution.atoms →
      Budget.encodedChordalOmegaEstimatorBlockCount epsilon ≤
        (Encoder.Blocks.encodeBlocks (fraction atom.item)
          (numeratorNonzero atom.item)).blocks.length)
    (failure : Fraction.Rational) (failurePositive : 0 < failure) :
    (distribution.iidSamples
        (Budget.encodedChordalOmegaEstimatorSampleCount epsilon failure)).probability
      (Distribution.Projective.Chordal.encodedChordalOmegaSampleMeanTargetDeviation distribution fraction
        (Budget.encodedChordalOmegaEstimatorSampleCount epsilon failure)
        points epsilon) < failure :=
  encodedProbeSampleMean_targetDeviationProbability_lt_requested distribution fraction numeratorNonzero
    Chordal.Probe.chordalOmegaProbe 2 (by decide) Chordal.Probe.chordalOmegaProbe_squaredSensitive points pointsRealize
    1 (Distribution.Projective.Chordal.chordalOmegaProbe_variance_le_one distribution points
      (fun atom member => (pointsRealize atom member).valid)) epsilon epsilonPositive enough failure failurePositive

end Purelib.Measure.CCL.EncodedPrefix
