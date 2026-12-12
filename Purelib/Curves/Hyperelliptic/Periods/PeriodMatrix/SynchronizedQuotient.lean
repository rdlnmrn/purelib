module

public import Purelib.Approximation.Matrix
public import Purelib.Integration.Rectangular.RawEnergyTail
public import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix.ScalarReciprocal
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Geometric.Quotient
public import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.LinearAlgebra.Gaussian.QuadraticForm
import Purelib.LinearAlgebra.Matrix.Basic
import Purelib.LinearAlgebra.Matrix.Inverse.PivotedScaledInverse
import Purelib.LinearAlgebra.Matrix.Multiplication
import Purelib.Integration.Periods.NamedMatrixActionBound
import Purelib.LinearAlgebra.Gaussian.CoefficientNorm

/-! # A synchronized finite quotient of the original named A and B matrices -/

namespace Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix

open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Matrix (GeometricMatrix ScaledInverseApproximation sampleMatrix sampleMatrix_apply)
open Purelib.Approximation.Gaussian.Geometric.Quotient
  (quotientApproximation quotientApproximation_sample)
open Purelib.LinearAlgebra.Gaussian.Energy
  (divideGaussianMatrix divideGaussianMatrix_apply gaussianVectorOfRational)
open Purelib.LinearAlgebra.Gaussian.QuadraticForm (RationalVector imaginaryQuadraticForm)
open Purelib.LinearAlgebra.Matrix (matrixOfFn matrixOfFn_apply matrix_ext)
open Purelib.LinearAlgebra.Matrix.Inverse.PivotedScaledInverse (completeScaledInverse)
open Purelib.LinearAlgebra.Matrix.Multiplication (mul)
open Purelib.Curves.Hyperelliptic.Integration (RawEnergyTail)
open Purelib.Curves.Hyperelliptic.Integration.ScalarTailLower (ScalarTailLowerCertificate)
open Purelib.Curves.Hyperelliptic.Readings.NamedMatrixActionBound (UniformActionBound)
open Purelib.Curves.Hyperelliptic.Readings.PreparedObservationCoercivity (coefficientNormSq)
open ScaledInverseCertificate (geometricProductMatrix sample_geometricProductMatrix)

/-- Factor and entry readback equalities for `TailSynchronizedPreparation`. -/
public structure TailSynchronizedPreparationLaws {size : Nat} (a b : NamedMatrix size)
    (floor : ScalarTailLowerCertificate a) (inverse : ScaledInverseApproximation size)
    (right numerator : GeometricMatrix size) (denominator : GeometricApproximation)
    (values : GeometricMatrix size) : Prop where
  /-- The inverse is the canonical preparation of the original A-matrix. -/
  inverse_eq : inverse = canonicalScaledInverse a
  /-- The right input reads the original named B-matrix. -/
  right_eq : right = geometricMatrixOfNamed b
  /-- The numerator is the product of the retained inverse matrix and right input. -/
  numerator_eq : numerator = geometricProductMatrix inverse.inverse right
  /-- The denominator uses the retained inverse scalar and the certified shift. -/
  denominator_eq : denominator = inverse.scalar.drop floor.threshold
  /-- Each displayed entry uses the same original numerator and shared denominator. -/
  values_apply : ∀ row column, values row column =
    quotientApproximation ((numerator row column).drop floor.threshold) denominator
      (tailScalarSampleLower floor denominator
        (denominator_eq.trans (congrArg (fun owner => owner.scalar.drop floor.threshold) inverse_eq)))

/-- The original finite homogeneous period normalization programs, available before scalar separation. -/
public structure SynchronizedFactors {size : Nat} (a b : NamedMatrix size) where
  /-- The retained canonical scaled inverse of the original A-matrix. -/
  inverse : ScaledInverseApproximation size
  /-- The inverse is the canonical preparation of the original A-matrix. -/
  inverse_eq : inverse = canonicalScaledInverse a
  /-- The retained synchronized presentation of the original B-matrix. -/
  right : GeometricMatrix size
  /-- The right input reads the original named B-matrix. -/
  right_eq : right = geometricMatrixOfNamed b
  /-- The retained synchronized numerator matrix with the original adjugate factors. -/
  numerator : GeometricMatrix size
  /-- The numerator is the product of the retained inverse matrix and right input. -/
  numerator_eq : numerator = geometricProductMatrix inverse.inverse right

namespace SynchronizedFactors

/-- Prepare one canonical inverse and multiply its retained inverse matrix by the original right source. -/
public def prepare {size : Nat} (a b : NamedMatrix size) : SynchronizedFactors a b :=
  let inverse := canonicalScaledInverse a
  let right := geometricMatrixOfNamed b
  ⟨inverse, rfl, right, rfl, geometricProductMatrix inverse.inverse right, rfl⟩

/-- Both homogeneous coordinates read the same complete scaled inverse and unshifted B sample. -/
public theorem sample {size : Nat} {a b : NamedMatrix size} (saved : SynchronizedFactors a b) (stage : Nat) :
    let inverse := completeScaledInverse (sampledMatrix a stage)
    saved.inverse.scalar.sample stage = inverse.scalar ∧
      sampleMatrix saved.numerator stage = mul inverse.inverse (sampledMatrix b stage) := by
  have readings := canonicalScaledInverse_sample a stage
  rw [saved.numerator_eq, sample_geometricProductMatrix, saved.right_eq,
    sample_geometricMatrixOfNamed, saved.inverse_eq]
  exact ⟨readings.1, congrArg (fun matrix => mul matrix (sampledMatrix b stage)) readings.2⟩

end SynchronizedFactors

/-- The homogeneous period factors with the affine quotient on the certified scalar tail. -/
public structure TailSynchronizedPreparation {size : Nat} (a b : NamedMatrix size)
    (floor : ScalarTailLowerCertificate a) extends SynchronizedFactors a b where
  /-- The one time-shifted canonical inverse scalar used for every entry. -/
  denominator : GeometricApproximation
  /-- The denominator uses the retained inverse scalar and the certified shift. -/
  denominator_eq : denominator = inverse.scalar.drop floor.threshold
  /-- The retained matrix of synchronized quotients. -/
  values : GeometricMatrix size
  /-- Each displayed entry uses the same original numerator and shared denominator. -/
  values_apply : ∀ row column, values row column =
    quotientApproximation ((numerator row column).drop floor.threshold) denominator
      (tailScalarSampleLower floor denominator
        (denominator_eq.trans (congrArg (fun owner => owner.scalar.drop floor.threshold) inverse_eq)))

/-- Prepare the synchronized normalization from the original A/B matrices and scalar floor.

The canonical inverse and geometric B-matrix are prepared once. Their
retained product supplies all numerators, and the paid time-shifted
canonical scalar supplies every denominator.
-/
public def prepareTailSynchronizedQuotient {size : Nat} (a b : NamedMatrix size)
    (floor : ScalarTailLowerCertificate a) : TailSynchronizedPreparation a b floor :=
  let factors := SynchronizedFactors.prepare a b
  let denominator := factors.inverse.scalar.drop floor.threshold
  let paid := tailScalarSampleLower floor denominator
    (congrArg (fun owner => owner.scalar.drop floor.threshold) factors.inverse_eq)
  let values := matrixOfFn fun row column =>
    quotientApproximation ((factors.numerator row column).drop floor.threshold) denominator paid
  ⟨factors, denominator, rfl, values, matrixOfFn_apply _⟩

namespace TailSynchronizedPreparation

/-- Read all factor and quotient equations from the saved homogeneous factors and their affine preparation. -/
public theorem laws {size : Nat} {a b : NamedMatrix size} {floor : ScalarTailLowerCertificate a}
    (saved : TailSynchronizedPreparation a b floor) :
    TailSynchronizedPreparationLaws a b floor saved.inverse saved.right saved.numerator
      saved.denominator saved.values :=
  ⟨saved.inverse_eq, saved.right_eq, saved.numerator_eq, saved.denominator_eq, saved.values_apply⟩

/-- A late quotient sample is the actual finite normalized matrix on the same original index.

Both numerator and denominator use the complete scaled inverse of the
same synchronized A sample. The B sample uses the same shifted index.
-/
public theorem sample_eq {size : Nat} {a b : NamedMatrix size}
    {floor : ScalarTailLowerCertificate a} (saved : TailSynchronizedPreparation a b floor) (index : Nat) :
    let stage := floor.threshold + index
    let inverse := completeScaledInverse (sampledMatrix a stage)
    sampleMatrix saved.values index =
      divideGaussianMatrix (mul inverse.inverse (sampledMatrix b stage)) inverse.scalar := by
  let stage := floor.threshold + index
  let inverse := completeScaledInverse (sampledMatrix a stage)
  have readings := saved.toSynchronizedFactors.sample stage
  apply matrix_ext
  intro row column
  rw [sampleMatrix_apply, saved.values_apply, quotientApproximation_sample, GeometricApproximation.drop_sample]
  have denominatorRead : saved.denominator.sample index = saved.inverse.scalar.sample stage :=
    (congrArg (fun source => source.sample index) saved.denominator_eq).trans
      (GeometricApproximation.drop_sample _ _ _)
  rw [denominatorRead, readings.1, divideGaussianMatrix_apply, ← readings.2, sampleMatrix_apply]

/-- The retained raw energy floor bounds every synchronized quotient sample paid by the original stage floor.

The matrix is the original late quotient. The scalar floor certifies that
its denominator is nonzero and the A-action bound transports the signed
energy of the same raw A/B data.
-/
public theorem energy_lower {size : Nat} {a b : NamedMatrix size}
    {floor : ScalarTailLowerCertificate a} (saved : TailSynchronizedPreparation a b floor)
    (raw : RawEnergyTail a b) (aBound : UniformActionBound a) (vector : RationalVector size) (index : Nat)
    (paid : raw.threshold ≤ floor.threshold + index) :
    raw.lower * coefficientNormSq (gaussianVectorOfRational vector) / aBound.scale ≤
      imaginaryQuadraticForm vector (sampleMatrix saved.values index) := by
  let stage := floor.threshold + index
  have separated := floor.sample_nonzero stage (Nat.le_add_right floor.threshold index)
  rw [saved.sample_eq]
  exact raw.normalized_sample_lower_of_scalar aBound vector stage paid separated

end TailSynchronizedPreparation

end Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
