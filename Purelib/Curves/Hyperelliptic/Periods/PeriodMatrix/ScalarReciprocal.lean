module
public import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix

public import Purelib.Integration.Periods.ScalarTailLower
public import Purelib.Approximation.Gaussian.Geometric.Quotient
import Purelib.Approximation.Gaussian.Equivalence
public import Purelib.Approximation.Gaussian.Geometric
public import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Geometric.Reciprocal
import Purelib.Approximation.Gaussian.Geometric.Apart
import Purelib.Algebra.Field.ExplicitField
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Data.Gaussian.Field

/-! # Operational reciprocals of the original late fraction-free scalar -/

namespace Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric.Quotient (SampleLower quotientApproximation quotientApproximation_sample)
open Purelib.Curves.Hyperelliptic.Integration.ScalarTailLower (ScalarTailLowerCertificate)

/-- Compare a named normalized entry with the equal-index quotient using its already prepared reciprocal.

The reciprocal can come from any retained approximation whose samples read back the scalar inverse.
The numerator and denominator keep their supplied indices and the denominator keeps its own floor. -/
public def compareScalarQuotient (entry reciprocal : CoherentNamed)
    (numerator denominator reciprocalSource : GeometricApproximation) (floor : SampleLower denominator)
    (entryEq : NamedEquivalent entry.name (geometricNamed numerator).name)
    (reciprocalEq : NamedEquivalent reciprocal.name (geometricNamed reciprocalSource).name)
    (samples : ∀ index, reciprocalSource.sample index = 1 / denominator.sample index) :
    NamedEquivalent (CoherentNamed.mul entry reciprocal).name
      (geometricNamed (quotientApproximation numerator denominator floor)).name := by
  let product := GeometricApproximation.mul numerator reciprocalSource
  apply NamedEquivalent.trans
    (ScaledInverseCertificate.coherentMul_equivalent_geometricMul entry reciprocal numerator reciprocalSource
      entryEq reciprocalEq)
  apply ScaledInverseCertificate.geometricNamed_equivalent_of_samples product
  intro index
  dsimp only [product]
  rw [GeometricApproximation.mul_sample, samples, quotientApproximation_sample,
    ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv,
    _root_.one_mul]

/-- A certified affine entry uses the original numerator name at the scalar tail's offset.

The denominator and its reciprocal are already prepared on that tail and can be shared by every matrix entry. -/
public def compareTailScalarQuotient (entry reciprocal : CoherentNamed)
    (numerator : GeometricApproximation) (offset : Nat)
    (denominator reciprocalSource : GeometricApproximation) (floor : SampleLower denominator)
    (entryEq : NamedEquivalent entry.name (geometricNamed numerator).name)
    (reciprocalEq : NamedEquivalent reciprocal.name (geometricNamed reciprocalSource).name)
    (samples : ∀ index, reciprocalSource.sample index = 1 / denominator.sample index) :
    NamedEquivalent (CoherentNamed.mul entry reciprocal).name
      (geometricNamed (quotientApproximation (numerator.drop offset) denominator floor)).name :=
  compareScalarQuotient entry reciprocal (numerator.drop offset) denominator reciprocalSource floor
    (entryEq.trans (geometricNamed_drop_equivalent numerator offset)) reciprocalEq samples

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

/-- The named inverse agrees with the single geometric reciprocal of any equivalent, sample-separated scalar.

The original named denominator supplies cancellation. The geometric reciprocal uses the given scalar's
own samples and floor. This applies unchanged to an unshifted source or to a certified tail. -/
public def inverseScalar_equivalent_reciprocal {size : Nat} {a : NamedMatrix size}
    (inverse : ScaledInverseCertificate a) (source : GeometricApproximation) (floor : SampleLower source)
    (same : NamedEquivalent (geometricNamed source).name inverse.scalar.name) :
    NamedEquivalent (inverseScalar inverse).name
      (geometricNamed (quotientApproximation (GeometricApproximation.exact 1) source floor)).name :=
  let reciprocal := quotientApproximation (GeometricApproximation.exact 1) source floor
  let apart := source.possibleApart floor.lowerSq floor.positive floor.sample_lower
  (source.reciprocal_equivalent_of_value apart inverse.scalar inverse.scalarApart same reciprocal
    (fun _ => rfl)).symm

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
  let paid := tailScalarSampleLower lower raw rawRead
  let reciprocal := quotientApproximation (GeometricApproximation.exact 1) raw paid
  have rawEq : scalar.drop lower.threshold = raw :=
    (congrArg (fun source : GeometricApproximation => source.drop lower.threshold) scalarRead).trans rawRead.symm
  let canonicalToRaw := NamedEquivalent.transport
    (congrArg (fun source => (geometricNamed source).name) scalarRead)
    (congrArg (fun source => (geometricNamed source).name) rawEq)
    (geometricNamed_drop_equivalent scalar lower.threshold)
  let comparison := inverseScalar_equivalent_reciprocal inverse raw paid
    (canonicalToRaw.symm.trans inverse.canonicalScalarEquivalent)
  exact ⟨⟨inverseScalar inverse, rfl⟩, ⟨reciprocal, rfl⟩, comparison⟩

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

end Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
