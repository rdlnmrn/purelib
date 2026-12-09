module
import Purelib.Data.Rat.Fraction
public import Purelib.Data.GaussianInt.Fraction.Basic
import Purelib.Data.Rat.Distance.Basic
import Purelib.Data.Rat.Distance.Power
public import Purelib.Geometry.Projective.Chordal.Probe.Omega
import Purelib.Measure.Coupling.Basic
public import Purelib.Measure.Coupling.Law.Basic
import Purelib.Measure.Distribution.Basic
public import Purelib.Measure.Event.RationalOrder
public import Purelib.Measure.Sampling.Statistic
import Purelib.Measure.Weighted.Integral

import Purelib.Geometry.Projective.Line.Basic
public import Purelib.Measure.Distribution.Lp.L2
import Purelib.Data.Rat.Fraction.Field
import Purelib.Measure.Distribution.Expectation
import Purelib.Measure.Distribution.Kernel.Basic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Gaussian.Basic

open Purelib.Data.GaussianInt.Fraction.Basic (SourceEncodingEncoderFracAlias)

/-! # Probe expectations, laws and threshold events for affine fraction values -/

public section

namespace Purelib.Measure.Distribution.Projective.Chordal

open Purelib.Data.Rat
open Purelib.Geometry.Projective
open Purelib.Measure

/-- The exact expectation of a rational probe on the original affine fractions. -/
@[expose] def affineProbeExpectation {index : Type}
    (distribution : Measure.Distribution index)
    (fraction : index → SourceEncodingEncoderFracAlias)
    (probe : Line.GaussianLine → Fraction.Rational) : Fraction.Rational :=
  distribution.expectation fun item =>
    probe (Line.Proj.affine (fraction item).value)

/-- The distance-to-infinity specialization of `affineProbeExpectation`. -/
@[expose] def encodedChordalOmegaExactExpectation {index : Type}
    (distribution : Measure.Distribution index)
    (fraction : index → SourceEncodingEncoderFracAlias) : Fraction.Rational :=
  affineProbeExpectation distribution fraction Chordal.Probe.chordalOmegaProbe

/-- Deviation of the observed sample mean from the probe expectation on the exact affine fractions. -/
@[expose] def encodedProbeSampleMeanTargetDeviation {index : Type}
    (distribution : Measure.Distribution index)
    (fraction : index → SourceEncodingEncoderFracAlias)
    (probe : Line.GaussianLine → Fraction.Rational)
    (count : Nat) (points : index → Line.GaussianLine)
    (epsilon : Fraction.Rational) : List index → Bool :=
  fun sample => decide (epsilon ≤
    Distance.rationalSeparation
      (Distribution.sampleMean count
        (fun item => probe (points item)) sample)
      (affineProbeExpectation distribution fraction probe))

/-- The distance-to-infinity specialization of `encodedProbeSampleMeanTargetDeviation`. -/
@[expose] def encodedChordalOmegaSampleMeanTargetDeviation {index : Type}
    (distribution : Measure.Distribution index)
    (fraction : index → SourceEncodingEncoderFracAlias)
    (count : Nat) (points : index → Line.GaussianLine)
    (epsilon : Fraction.Rational) : List index → Bool :=
  encodedProbeSampleMeanTargetDeviation distribution fraction Chordal.Probe.chordalOmegaProbe count points epsilon

/-- Squared frequency accuracy at every retained threshold for the original affine probe law. -/
@[expose] def EncodedProbeThresholdGridTargetAccurate {index : Type}
    (distribution : Measure.Distribution index)
    (fraction : index → SourceEncodingEncoderFracAlias)
    (probe : Line.GaussianLine → Fraction.Rational)
    (points : index → Line.GaussianLine)
    (thresholds : List Fraction.Rational) (count : Nat)
    (tolerance : Fraction.Rational) (sample : List index) : Prop :=
  ∀ threshold, threshold ∈ thresholds →
    (Distribution.eventFrequency count
        (Measure.atLeastEvent threshold fun item =>
          probe (points item)) sample -
      distribution.probability
        (Measure.atLeastEvent threshold fun item =>
          probe (Line.Proj.affine (fraction item).value))) ^ 2 < tolerance ^ 2

/-- The distance-to-infinity specialization of `EncodedProbeThresholdGridTargetAccurate`. -/
@[expose] def EncodedChordalOmegaThresholdGridTargetAccurate {index : Type}
    (distribution : Measure.Distribution index)
    (fraction : index → SourceEncodingEncoderFracAlias) (points : index →
      Line.GaussianLine)
    (thresholds : List Fraction.Rational) (count : Nat)
    (tolerance : Fraction.Rational) (sample : List index) : Prop :=
  EncodedProbeThresholdGridTargetAccurate distribution fraction Chordal.Probe.chordalOmegaProbe
    points thresholds count tolerance sample

/-- Strict frequency accuracy at every retained threshold for the original affine probe law. -/
@[expose] def EncodedProbeThresholdGridTargetWithin {index : Type}
    (distribution : Measure.Distribution index)
    (fraction : index → SourceEncodingEncoderFracAlias)
    (probe : Line.GaussianLine → Fraction.Rational)
    (points : index → Line.GaussianLine)
    (thresholds : List Fraction.Rational) (count : Nat)
    (tolerance : Fraction.Rational) (sample : List index) : Prop :=
  ∀ threshold, threshold ∈ thresholds →
    Distance.rationalSeparation
      (Distribution.eventFrequency count
        (Measure.atLeastEvent threshold fun item =>
          probe (points item)) sample)
      (distribution.probability
        (Measure.atLeastEvent threshold fun item =>
          probe (Line.Proj.affine (fraction item).value))) < tolerance

/-- The distance-to-infinity specialization of `EncodedProbeThresholdGridTargetWithin`. -/
@[expose] def EncodedChordalOmegaThresholdGridTargetWithin {index : Type}
    (distribution : Measure.Distribution index)
    (fraction : index → SourceEncodingEncoderFracAlias) (points : index →
      Line.GaussianLine)
    (thresholds : List Fraction.Rational) (count : Nat)
    (tolerance : Fraction.Rational) (sample : List index) : Prop :=
  EncodedProbeThresholdGridTargetWithin distribution fraction Chordal.Probe.chordalOmegaProbe
    points thresholds count tolerance sample

/-- Threshold frequency deviations from the exact affine probe probability. -/
@[expose] def encodedProbeThresholdFrequencyTargetDeviation {index : Type}
    (distribution : Measure.Distribution index)
    (fraction : index → SourceEncodingEncoderFracAlias)
    (probe : Line.GaussianLine → Fraction.Rational)
    (count : Nat) (points : index → Line.GaussianLine)
    (threshold tolerance : Fraction.Rational) : List index → Bool :=
  fun sample => decide (tolerance ^ 2 ≤
    (Distribution.sampleMean count
        (Distribution.indicator
          (Measure.atLeastEvent threshold fun item =>
            probe (points item))) sample -
      distribution.probability
        (Measure.atLeastEvent threshold fun item =>
          probe (Line.Proj.affine (fraction item).value))) ^ 2)

/-- The distance-to-infinity specialization of `encodedProbeThresholdFrequencyTargetDeviation`. -/
@[expose] def encodedChordalOmegaThresholdFrequencyTargetDeviation {index :
  Type}
    (distribution : Measure.Distribution index)
    (fraction : index → SourceEncodingEncoderFracAlias)
    (count : Nat) (points : index → Line.GaussianLine)
    (threshold tolerance : Fraction.Rational) : List index → Bool :=
  encodedProbeThresholdFrequencyTargetDeviation distribution fraction Chordal.Probe.chordalOmegaProbe
    count points threshold tolerance

/-- Push the finite law forward by a probe of its original affine fraction values. -/
@[expose] def affineProbeLaw {index : Type}
    (distribution : Measure.Distribution index)
    (fraction : index → SourceEncodingEncoderFracAlias)
    (probe : Line.GaussianLine → Fraction.Rational) :
    Measure.Distribution Fraction.Rational :=
  distribution.map fun item =>
    probe (Line.Proj.affine (fraction item).value)

/-- The distance-to-infinity specialization of `affineProbeLaw`. -/
@[expose] def affineChordalOmegaProbeLaw {index : Type}
    (distribution : Measure.Distribution index)
    (fraction : index → SourceEncodingEncoderFracAlias) :
    Measure.Distribution Fraction.Rational :=
  affineProbeLaw distribution fraction Chordal.Probe.chordalOmegaProbe

/-- Couple the observed-point and exact affine fraction-value probe laws using their same retained original distribution
indices.

The two pushforwards retain the original source weights, and the coupling pairs the two probe readings from each same
original item. -/
@[expose] def encodedProbeLawCoupling {index : Type}
    (distribution : Measure.Distribution index)
    (fraction : index → SourceEncodingEncoderFracAlias)
    (probe : Line.GaussianLine → Fraction.Rational) (points : index →
      Line.GaussianLine) :
    Measure.LawCoupling
      (distribution.map fun item => probe (points item))
      (distribution.map fun item =>
        probe (Line.Proj.affine (fraction item).value)) :=
  Coupling.Law.probeLawCoupling distribution probe points fun item =>
    Line.Proj.affine (fraction item).value

/-- Squared transport cost of the exact paired probe-law coupling equals the original squared-L2 distance between its
two probe readings. -/
theorem Probe.encodedProbeLawCoupling_squaredTransportCost {index
  : Type}
    (distribution : Measure.Distribution index)
    (fraction : index → SourceEncodingEncoderFracAlias)
    (probe : Line.GaussianLine → Fraction.Rational) (points : index →
      Line.GaussianLine) :
    (encodedProbeLawCoupling distribution fraction probe points).transportCost
        (fun left right =>
          Distance.rationalSeparation left right ^ 2) =
      distribution.poweredL2Distance
        (fun item => probe (points item))
        (fun item => probe (Line.Proj.affine (fraction item).value)) := by
  unfold encodedProbeLawCoupling Coupling.Law.probeLawCoupling
  unfold LawCoupling.transportCost
  unfold LawCoupling.ofMaps
  unfold Coupling.transportCost
  rw [distribution.map_expectation]
  change distribution.expectation (fun item =>
      Distance.rationalSeparation
        (probe (points item))
        (probe (Line.Proj.affine (fraction item).value)) ^ 2) =
    distribution.expectation (fun item =>
      (probe (points item) -
        probe (Line.Proj.affine (fraction item).value)) ^ 2)
  exact distribution.expectation_congr _ _ fun item =>
    Distance.NaturalLp.rationalSeparation_sq _ _

end Purelib.Measure.Distribution.Projective.Chordal
