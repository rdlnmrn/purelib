module

public import Purelib.Riemann.Integration.ScalarTailLower
public import Purelib.Approximation.Gaussian.Geometric.Quotient
import Purelib.Approximation.Gaussian.Equivalence
public import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Equivalence.Sampling
import Purelib.Approximation.Gaussian.Name.Apart.Sampling
public import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Approximation.Gaussian.Name.Coherent.Division.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent.Division.Sample
import Purelib.Approximation.Gaussian.Name.Sampling
import Purelib.Approximation.Gaussian.Sequence.Equivalence
import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence
import Purelib.Data.Gaussian.Norm.Basic

/-! # Operational reciprocals of the original late fraction-free scalar -/

namespace Purelib.Riemann.Periods.PeriodMatrix

open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Name.Coherent.Division.Equivalence (coherentDiv_toSampled_ofCache)
open Purelib.Approximation.Gaussian.Name.Coherent.Division.Sample (sampledQuotientApproximation)
open Purelib.Approximation.Gaussian.Sequence.Equivalence (approximationEquivalentOfSamplesEq)
open Purelib.Approximation.Gaussian.Sequence.Name.Equivalence (approximationEquivalent_toNamed)
open Purelib.Approximation.Gaussian.Geometric.Quotient
  (SampleLower preparedOne_equivalent_rawOne quotientApproximation quotientApproximation_respects)
open Purelib.Riemann.Integration.ScalarTailLower (ScalarTailLowerCertificate)

/-- Canonical sampler of one prepared scalar name. -/
@[expose] public def preparedScalarSource {size : Nat} {matrix : NamedMatrix size}
    (inverse : ScaledInverseCertificate matrix) : GeometricApproximation :=
  GeometricApproximation.ofNamed inverse.scalar.name

/-- Whole-ball apartness of the prepared scalar supplies the weaker sample lower bound needed by its equal-index
quotient. -/
@[expose] public def preparedScalarLower {size : Nat} {matrix : NamedMatrix size}
    (inverse : ScaledInverseCertificate matrix) : SampleLower (preparedScalarSource inverse) where
  lowerSq := inverse.scalarApart.certificate.lowerSq
  positive := inverse.scalarApart.certificate.positive
  sample_lower := fun index => Apart.Sampling.sampled_lower inverse.scalar inverse.scalarApart index

/-- Equal-index reciprocal using the canonical sampler of the prepared stateful denominator. -/
@[expose] public def preparedScalarReciprocal {size : Nat} {matrix : NamedMatrix size}
    (inverse : ScaledInverseCertificate matrix) : GeometricApproximation :=
  quotientApproximation (GeometricApproximation.ofNamed (Coherence.exact 1).name)
    (preparedScalarSource inverse) (preparedScalarLower inverse)

/-- The retained positive scalar floor at the shifted canonical sample indices.

The original stream tail begins at the certified threshold and uses the
certificate's original quadrance floor at every sample.
-/
public def tailScalarSampleLower {size : Nat} {a : NamedMatrix size}
    (lower : ScalarTailLowerCertificate a) (raw : GeometricApproximation)
    (readback : raw = (canonicalScaledInverse a).scalar.drop lower.threshold) : SampleLower raw :=
  ⟨lower.lowerSq, lower.positive, by
    intro index
    rw [readback, GeometricApproximation.drop_sample]
    exact lower.sample_lower _ (Nat.le_add_right lower.threshold index)⟩

/-- The original prepared scalar sampler reads the same operational value as the canonical tail.

The comparison composes the retained apartification equivalence with the
finite-prefix comparison on the supplied canonical scalar.
-/
private def preparedScalar_equivalent_tail {size : Nat} {a : NamedMatrix size}
    (inverse : ScaledInverseCertificate a) (lower : ScalarTailLowerCertificate a)
    (scalar raw prepared : GeometricApproximation)
    (scalarRead : scalar = (canonicalScaledInverse a).scalar)
    (rawRead : raw = (canonicalScaledInverse a).scalar.drop lower.threshold)
    (preparedRead : prepared = preparedScalarSource inverse) :
    Equivalent prepared.toApproximation raw.toApproximation := by
  have scalarNameRead : (geometricNamed scalar).name = (canonicalInverseScalar a).name :=
    congrArg (fun source => (geometricNamed source).name) scalarRead
  have rawApproxRead : (scalar.drop lower.threshold).toApproximation = raw.toApproximation :=
    congrArg GeometricApproximation.toApproximation
      ((congrArg (fun source => source.drop lower.threshold) scalarRead).trans rawRead.symm)
  let cachedDrop := Eq.mp (congrArg (Equivalent scalar.toApproximation) rawApproxRead)
    (geometricDropEquivalent scalar lower.threshold)
  let canonicalToRaw := NamedEquivalent.transport scalarNameRead rfl
    (approximationEquivalent_toNamed cachedDrop)
  let preparedToWrappedRaw := NamedEquivalent.trans inverse.canonicalScalarEquivalent.symm canonicalToRaw
  have preparedToSampler : Equivalent prepared.toApproximation (Sampling.approximation inverse.scalar.name) :=
    approximationEquivalentOfSamplesEq _ _ (fun index =>
      congrArg (fun (source : GeometricApproximation) => source.sample index) preparedRead)
  have wrappedRawToRaw : Equivalent (Sampling.approximation (geometricNamed raw).name) raw.toApproximation :=
    Equivalent.toNamed_sampling raw.toApproximation
  exact Equivalent.trans preparedToSampler (Equivalent.trans preparedToWrappedRaw wrappedRawToRaw)

/-- Prepare the original named and late geometric reciprocals with their finite comparison.

The supplied scalar and tail retain the original fraction-free inverse source.
Both reciprocal programs come with exact readbacks and are available to the
caller alongside the operational comparison.
-/
public def prepareTailScalarReciprocal {size : Nat} {a : NamedMatrix size}
    (inverse : ScaledInverseCertificate a) (lower : ScalarTailLowerCertificate a)
    (scalar raw : GeometricApproximation)
    (scalarRead : scalar = (canonicalScaledInverse a).scalar)
    (rawRead : raw = (canonicalScaledInverse a).scalar.drop lower.threshold) :
    (named : {value : CoherentNamed // value = inverseScalar inverse}) ×
    (late : {value : GeometricApproximation // value = quotientApproximation (GeometricApproximation.exact 1) raw
      (tailScalarSampleLower lower raw rawRead)}) ×
    NamedEquivalent named.val.name (geometricNamed late.val).name := by
  let one := Coherence.exact 1
  let preparedName := inverse.scalar
  let apart := inverse.scalarApart
  let named := CoherentNamed.div one preparedName apart
  let sampled := sampledQuotientApproximation one preparedName apart
  let denominator := GeometricApproximation.ofNamed preparedName.name
  let prepared := quotientApproximation (GeometricApproximation.ofNamed one.name) denominator
    (preparedScalarLower inverse)
  have preparedRead : prepared = preparedScalarReciprocal inverse := rfl
  let paid := tailScalarSampleLower lower raw rawRead
  let reciprocal := quotientApproximation (GeometricApproximation.exact 1) raw paid
  have actualToSampled : NamedEquivalent named.name sampled.toNamed :=
    coherentDiv_toSampled_ofCache one preparedName apart sampled rfl
  have sampledToPrepared : NamedEquivalent sampled.toNamed (geometricNamed prepared).name :=
    approximationEquivalent_toNamed (approximationEquivalentOfSamplesEq _ _ (fun index =>
      (congrArg (fun (source : GeometricApproximation) => source.sample index) preparedRead).symm))
  have preparedToRaw : NamedEquivalent (geometricNamed prepared).name (geometricNamed reciprocal).name :=
    approximationEquivalent_toNamed
      (quotientApproximation_respects _ _ _ _ (preparedScalarLower inverse) paid preparedOne_equivalent_rawOne
        (preparedScalar_equivalent_tail inverse lower scalar raw denominator scalarRead rawRead rfl))
  exact ⟨⟨named, rfl⟩, ⟨reciprocal, rfl⟩,
    NamedEquivalent.trans actualToSampled (NamedEquivalent.trans sampledToPrepared preparedToRaw)⟩

/-- The original named inverse and the late geometric reciprocal are operationally equivalent.

The supplied scalar and its tail retain the original fraction-free inverse
source. The lower certificate pays the displayed late geometric denominator.
-/
public def inverseScalar_equivalent_tailReciprocal {size : Nat} {a : NamedMatrix size}
    (inverse : ScaledInverseCertificate a) (lower : ScalarTailLowerCertificate a)
    (scalar raw : GeometricApproximation)
    (scalarRead : scalar = (canonicalScaledInverse a).scalar)
    (rawRead : raw = (canonicalScaledInverse a).scalar.drop lower.threshold) :
    NamedEquivalent (inverseScalar inverse).name
      (geometricNamed (quotientApproximation (GeometricApproximation.exact 1) raw
        (tailScalarSampleLower lower raw rawRead))).name :=
  let saved := prepareTailScalarReciprocal inverse lower scalar raw scalarRead rawRead
  NamedEquivalent.transport (congrArg CoherentNamed.name saved.1.property)
    (congrArg (fun source => (geometricNamed source).name) saved.2.1.property) saved.2.2

end Purelib.Riemann.Periods.PeriodMatrix
