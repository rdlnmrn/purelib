module
import Purelib.Approximation.Gaussian.Logarithm.Local.Primitive
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Approximation.Gaussian.Name.DyadicScaling
import Purelib.Data.Gaussian.Dyadic
public import Purelib.Approximation.Gaussian.Logarithm.Real.Progressive.Dyadic.Coherent
public import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Approximation.Gaussian.Logarithm.Real.Progressive.Positive.Name
import Purelib.Approximation.Gaussian.Name.Basic
import Purelib.Approximation.Gaussian.Name.PositiveReal.Basic
import Purelib.Approximation.Gaussian.Name.PositiveReal.Preparation
import Purelib.Approximation.Gaussian.Process.Coherence.Basic
import Purelib.Approximation.Matrix.Operational.Named

open Purelib.Approximation.Matrix.Operational.Named (geometricNamed)

open Purelib

open Purelib.Approximation

open Purelib.Approximation.Gaussian.Logarithm.Real.Progressive.Dyadic

open Purelib.Approximation.Gaussian.Logarithm.Real.Progressive.Positive

open Purelib.Approximation.Gaussian.Name

open Purelib.Approximation.Gaussian.Name.PositiveReal

section
@[expose] public section

/-!
# Finite coherence of progressive transcendental outputs

The local exponential and logarithm algorithms first build limit-free
`Approximation` sidechannels.  Their CCL processes are therefore coherent by
construction.  This module propagates that certificate through global dyadic
range reduction, repeated squaring, and the finite correction arithmetic.

These are statements about every finite rational process branch.  They do not
assert that a completed exponential or logarithm value has been selected.
-/

namespace Purelib.Approximation.Gaussian.Logarithm.Real.Progressive.Positive.Coherent

open Purelib.Approximation.Matrix.Operational

/-- The automatically charted global positive-real logarithm output is coherent. -/
def positiveLogNamedCoherent (input :
  Gaussian.Name.Basic.Named)
    (positive : Approximation.Gaussian.Name.PositiveReal input) :
    Gaussian.Process.Coherence.Basic.Coherent
      (Name.named input positive).process :=
  Coherent.logRangeNamedCoherent
    (Preparation.refinedInput positive)
    (Name.automaticChart positive)

/-- Package the automatically charted positive-real logarithm output with its finite coherence certificate. -/
def positiveLog (input :
  Gaussian.Name.Basic.Named)
    (positive : Approximation.Gaussian.Name.PositiveReal input) :
    Coherent.CoherentNamed :=
  { name := Name.named input positive
    coherent := positiveLogNamedCoherent input
      positive }
end Purelib.Approximation.Gaussian.Logarithm.Real.Progressive.Positive.Coherent

end

public section

namespace Purelib.Approximation.Gaussian.Logarithm.Real.Progressive.Positive.Coherent

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.RationalEmbedding.PolynomialEmbedding (coordinate)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Curves.Hyperelliptic.Periods

/-- Supplied original chart and scaled-input caches retain the positive controller's exact two operands. -/
private theorem output_original (input : Gaussian.Name.Basic.Named)
    (positive : Gaussian.Name.PositiveReal input)
    (chart : Dyadic.Domain.DyadicChart (Preparation.refinedInput positive))
    (chartOriginal : chart = Name.automaticChart positive)
    (scaled : Gaussian.Name.Basic.Named)
    (scaledOriginal : scaled = Gaussian.Name.DyadicScaling.scaledInput
      (Preparation.refinedInput positive) chart.direction chart.exponent)
    (localChart : Local.Domain.Chart scaled) :
    (positiveLog input positive).name = Gaussian.Name.Basic.Named.add (Local.Name.named scaled localChart)
      (Dyadic.Name.correction chart.direction chart.exponent) := by
  cases chartOriginal
  cases scaledOriginal
  rfl

/-- A genuine exact positive input retains its Cayley source and original automatic dyadic correction.

The supplied factor, reduced endpoint and correction name retain their
actual constructor provenance. Exact input candidates identify the scaled
local source internally. The operational comparison keeps the original
positive-log controller and its entire dyadic correction; it assumes no
integral, logarithm-output or vanishing-correction relation.
-/
def source_equivalent_ofExact (input : Gaussian.Name.Basic.Named)
    (positive : Gaussian.Name.PositiveReal input)
    (chart : Dyadic.Domain.DyadicChart (Preparation.refinedInput positive))
    (chartOriginal : chart = Name.automaticChart positive)
    (scaled : Gaussian.Name.Basic.Named)
    (scaledOriginal : scaled = Gaussian.Name.DyadicScaling.scaledInput
      (Preparation.refinedInput positive) chart.direction chart.exponent) (value : Rational)
    (inputOriginal : ∀ candidate, input.process.Possible input.state candidate → candidate = coordinate value)
    (factor : Rational)
    (factorOriginal : factor = Purelib.Data.Rat.Dyadic.Basic.factor
      chart.direction chart.exponent)
    (reduced : Canonical)
    (reducedOriginal : reduced = coordinate (Rat.Logarithm.Reduction.reducedArgument (factor * value)))
    (bound : Purelib.Data.Gaussian.Norm.Basic.normSq reduced ≤ 1 / 9)
    (source : GeometricApproximation) (sourceOriginal : source = Logarithm.Local.Primitive.source reduced bound)
    (correction : CoherentNamed)
    (correctionOriginal : correction.name = Dyadic.Name.correction
      chart.direction chart.exponent) :
    Gaussian.Equivalence.NamedEquivalent
      (CoherentNamed.add (geometricNamed source) correction).name (positiveLog input positive).name := by
  have localChart : Local.Domain.Chart scaled := by
    rewrite [scaledOriginal]
    exact chart.localChart
  have scaledExact (candidate : Canonical) (possible : scaled.process.Possible scaled.state candidate) :
      candidate = coordinate (factor * value) := by
    rewrite [scaledOriginal] at possible
    rcases possible with ⟨scaleValue, sourceValue, scalePossible, sourcePossible, rfl⟩
    change scaleValue = Purelib.Data.Gaussian.Dyadic.dyadicFactor chart.direction chart.exponent at scalePossible
    subst scaleValue
    have original := inputOriginal sourceValue (Preparation.refined_possible_at_start positive sourcePossible)
    rewrite [original]
    apply Purelib.Data.Gaussian.Basic.ext
    · rewrite [Purelib.Data.Gaussian.Dyadic.dyadicFactor_mul_re]
      exact congrArg (fun scalar : Rational => scalar * value) factorOriginal.symm
    · exact Purelib.Data.Gaussian.Dyadic.dyadicFactor_mul_im_of_real _ _ rfl
  let localOutput : CoherentNamed :=
    ⟨Local.Name.named scaled localChart, Local.Coherent.localLogCoherent scaled localChart⟩
  have actual := Local.Name.source_equivalent_ofExact scaled localChart (factor * value)
    scaledExact reduced reducedOriginal bound source sourceOriginal
  have joined := Gaussian.Name.Coherent.Arithmetic.Sum.Congruence.coherentAdd_respects
    (geometricNamed source) localOutput
    correction correction actual (Gaussian.Equivalence.NamedEquivalent.refl correction.name)
  have outputOriginal := output_original input positive chart chartOriginal scaled scaledOriginal localChart
  change (positiveLog input positive).name =
    Gaussian.Name.Basic.Named.add localOutput.name (Dyadic.Name.correction chart.direction chart.exponent)
    at outputOriginal
  rewrite [outputOriginal, ← correctionOriginal]
  exact joined

end Purelib.Approximation.Gaussian.Logarithm.Real.Progressive.Positive.Coherent

end
public section

namespace Purelib.Approximation.Gaussian.Logarithm.Real.Progressive.Positive.Coherent

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name (PositiveReal)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)

open Purelib.Data.Gaussian.RationalEmbedding.PolynomialEmbedding (coordinate)

/-- The native positive logarithm of an exact positive rational, including its automatic dyadic correction. -/
@[expose] def exact (q : Rational) (positive : 0 < q) : CoherentNamed :=
  positiveLog (Named.exact (coordinate q)) (PositiveReal.exact q positive)

/-- The same original positive-unit output is zero by its genuine automatic chart and finite Horner samples.

The actual automatic chart has exponent zero and factor one. Its reduced
source samples and signed dyadic correction are therefore zero. Literal
constructor provenance adopts the supplied output; no exponential
comparison or proposed logarithm value is an input.
-/
def one_ofOutput (positive : 0 < (1 : Rational)) (output : CoherentNamed)
    (outputOriginal : output = positiveLog (Named.exact 1) (PositiveReal.exact 1 positive)) :
    NamedEquivalent output.name (CoherentNamed.Coherence.exact 0).name := by
  let input := Named.exact (1 : Canonical)
  let certificate := PositiveReal.exact 1 positive
  let chart := Name.automaticChart certificate
  have exponent : chart.exponent = 0 :=
    (of_decide_eq_true rfl :
      (Name.automaticChart (PositiveReal.exact 1 (of_decide_eq_true rfl))).exponent = 0)
  have factor : (1 : Rational) = Dyadic.Basic.factor chart.direction chart.exponent := by
    rewrite [exponent]
    cases chart.direction <;> rfl
  let scaled := Gaussian.Name.DyadicScaling.scaledInput (PositiveReal.Preparation.refinedInput certificate)
    chart.direction chart.exponent
  let source := Logarithm.Local.Primitive.source (0 : Canonical) (of_decide_eq_true rfl)
  let correction : CoherentNamed :=
    ⟨Dyadic.Name.correction chart.direction chart.exponent,
      Dyadic.Coherent.logCorrectionCoherent chart.direction chart.exponent⟩
  have actual := source_equivalent_ofExact input certificate chart rfl scaled rfl 1
    (fun candidate possible => possible) 1 factor 0 (by decide) (of_decide_eq_true rfl) source rfl correction rfl
  have coefficient : Dyadic.Name.correctionCoefficient chart.direction chart.exponent = 0 := by
    rewrite [exponent]
    cases chart.direction <;> rfl
  have correctionZero : NamedEquivalent correction.name (CoherentNamed.Coherence.exact 0).name := by
    change NamedEquivalent (Named.mul (Named.exact
      (Dyadic.Name.correctionCoefficient chart.direction chart.exponent)) Dyadic.Name.logTwo) (Named.exact 0)
    rewrite [coefficient]
    exact Arithmetic.Mul.coherentMul_zero_left ⟨Dyadic.Name.logTwo, Dyadic.Coherent.logTwoCoherent⟩
  have zero := (Gaussian.Name.Coherent.Arithmetic.Sum.Congruence.coherentAdd_respects
    (geometricNamed source) (CoherentNamed.Coherence.exact 0)
    correction (CoherentNamed.Coherence.exact 0)
    (Logarithm.Local.Primitive.source_zero (of_decide_eq_true rfl) rfl) correctionZero).trans
      (Arithmetic.Add.coherentAdd_zero_left (CoherentNamed.Coherence.exact 0))
  have retained : NamedEquivalent output.name (positiveLog input certificate).name :=
    Eq.ndrec (motive := fun target : CoherentNamed => NamedEquivalent output.name target.name)
      (NamedEquivalent.refl output.name) outputOriginal
  exact retained.trans (actual.symm.trans zero)

end Purelib.Approximation.Gaussian.Logarithm.Real.Progressive.Positive.Coherent

end
