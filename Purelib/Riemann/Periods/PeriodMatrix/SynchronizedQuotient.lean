module

public import Purelib.Approximation.Matrix
public import Purelib.Riemann.Integration.RawEnergyTail
public import Purelib.Riemann.Periods.PeriodMatrix.ScalarReciprocal
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Geometric.Quotient
import Purelib.Approximation.Matrix.PivotedScaledInverse
import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.LinearAlgebra.Gaussian.QuadraticForm
import Purelib.LinearAlgebra.Matrix.Basic
import Purelib.LinearAlgebra.Matrix.Inverse.PivotedScaledInverse
import Purelib.LinearAlgebra.Matrix.Multiplication
import Purelib.Riemann.Periods.PeriodMatrix
import Purelib.Riemann.Readings.NamedMatrixActionBound
import Purelib.Riemann.Readings.PreparedObservationCoercivity

/-! # A synchronized finite quotient of the original named A and B matrices -/

namespace Purelib.Riemann.Periods.PeriodMatrix

open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Matrix (GeometricMatrix ScaledInverseApproximation sampleMatrix sampleMatrix_apply)
open Purelib.Approximation.Gaussian.Geometric.Quotient
  (quotientApproximation quotientApproximation_sample)
open Purelib.LinearAlgebra.Gaussian.Energy
  (divideGaussianMatrix divideGaussianMatrix_apply gaussianVectorOfRational)
open Purelib.LinearAlgebra.Gaussian.QuadraticForm (RationalVector imaginaryQuadraticForm)
open Purelib.LinearAlgebra.Matrix (matrixOfFn matrixOfFn_apply matrix_ext)
open Purelib.Approximation.Matrix.PivotedScaledInverse (completeApproximation_sample)
open Purelib.LinearAlgebra.Matrix.Inverse.PivotedScaledInverse (completeScaledInverse)
open Purelib.LinearAlgebra.Matrix.Multiplication (mul)
open Purelib.Riemann.Integration (RawEnergyTail)
open Purelib.Riemann.Integration.ScalarTailLower (ScalarTailLowerCertificate)
open Purelib.Riemann.Readings.NamedMatrixActionBound (UniformActionBound)
open Purelib.Riemann.Readings.PreparedObservationCoercivity (coefficientNormSq)
open ScaledInverseCertificate (geometricProductEntry_sample geometricProductMatrix geometricProductMatrix_apply)

set_option genInjectivity false in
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

set_option genInjectivity false in
/-- The cached factors and entries of one late normalized quotient.

Each factor retains its relation to the original named A and B matrices.
The denominator and its threshold are shared by every quotient entry.
-/
public structure TailSynchronizedPreparation {size : Nat} (a b : NamedMatrix size)
    (floor : ScalarTailLowerCertificate a) where
  /-- The retained canonical scaled inverse of the original A-matrix. -/
  inverse : ScaledInverseApproximation size
  /-- The retained synchronized presentation of the original B-matrix. -/
  right : GeometricMatrix size
  /-- The retained synchronized numerator matrix with the original adjugate factors. -/
  numerator : GeometricMatrix size
  /-- The one time-shifted canonical inverse scalar used for every entry. -/
  denominator : GeometricApproximation
  /-- The retained matrix of synchronized quotients. -/
  values : GeometricMatrix size
  /-- The factor and entry readback equalities tying all caches to the original A/B matrices. -/
  laws : TailSynchronizedPreparationLaws a b floor inverse right numerator denominator values

/-- Prepare the synchronized normalization from the original A/B matrices and scalar floor.

The canonical inverse and geometric B-matrix are prepared once. Their
retained product supplies all numerators, and the paid time-shifted
canonical scalar supplies every denominator.
-/
public def prepareTailSynchronizedQuotient {size : Nat} (a b : NamedMatrix size)
    (floor : ScalarTailLowerCertificate a) : TailSynchronizedPreparation a b floor :=
  let inverse := canonicalScaledInverse a
  let right := geometricMatrixOfNamed b
  let numerator := geometricProductMatrix inverse.inverse right
  let denominator := inverse.scalar.drop floor.threshold
  let paid := tailScalarSampleLower floor denominator rfl
  let values := matrixOfFn fun row column =>
    quotientApproximation ((numerator row column).drop floor.threshold) denominator paid
  ⟨inverse, right, numerator, denominator, values, ⟨rfl, rfl, rfl, rfl, matrixOfFn_apply _⟩⟩

namespace TailSynchronizedPreparation

/-- The inverse is the canonical preparation of the original A-matrix. -/
public theorem inverse_eq {size : Nat} {a b : NamedMatrix size}
    {floor : ScalarTailLowerCertificate a} (saved : TailSynchronizedPreparation a b floor) :
    saved.inverse = canonicalScaledInverse a :=
  saved.laws.inverse_eq

/-- The right input reads the original named B-matrix. -/
public theorem right_eq {size : Nat} {a b : NamedMatrix size}
    {floor : ScalarTailLowerCertificate a} (saved : TailSynchronizedPreparation a b floor) :
    saved.right = geometricMatrixOfNamed b :=
  saved.laws.right_eq

/-- The numerator is the product of the retained inverse matrix and right input. -/
public theorem numerator_eq {size : Nat} {a b : NamedMatrix size}
    {floor : ScalarTailLowerCertificate a} (saved : TailSynchronizedPreparation a b floor) :
    saved.numerator = geometricProductMatrix saved.inverse.inverse saved.right :=
  saved.laws.numerator_eq

/-- The denominator uses the retained inverse scalar and the certified shift. -/
public theorem denominator_eq {size : Nat} {a b : NamedMatrix size}
    {floor : ScalarTailLowerCertificate a} (saved : TailSynchronizedPreparation a b floor) :
    saved.denominator = saved.inverse.scalar.drop floor.threshold :=
  saved.laws.denominator_eq

/-- Each displayed entry uses the same original numerator and shared denominator. -/
public theorem values_apply {size : Nat} {a b : NamedMatrix size}
    {floor : ScalarTailLowerCertificate a} (saved : TailSynchronizedPreparation a b floor) :
    ∀ row column, saved.values row column =
      quotientApproximation ((saved.numerator row column).drop floor.threshold) saved.denominator
        (tailScalarSampleLower floor saved.denominator
          (saved.denominator_eq.trans
            (congrArg (fun owner => owner.scalar.drop floor.threshold) saved.inverse_eq))) :=
  saved.laws.values_apply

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
  have inverseSamples := completeApproximation_sample (geometricMatrixOfNamed a) stage
  rw [sample_geometricMatrixOfNamed] at inverseSamples
  have scalarRead : saved.inverse.scalar.sample stage = inverse.scalar :=
    (congrArg (fun owner => owner.scalar.sample stage) saved.inverse_eq).trans inverseSamples.1
  have inverseRead : sampleMatrix saved.inverse.inverse stage = inverse.inverse :=
    (congrArg (fun owner => sampleMatrix owner.inverse stage) saved.inverse_eq).trans inverseSamples.2
  apply matrix_ext
  intro row column
  rw [sampleMatrix_apply, saved.values_apply, quotientApproximation_sample, GeometricApproximation.drop_sample]
  have denominatorRead : saved.denominator.sample index = saved.inverse.scalar.sample stage :=
    (congrArg (fun source => source.sample index) saved.denominator_eq).trans
      (GeometricApproximation.drop_sample _ _ _)
  rw [denominatorRead, saved.numerator_eq, geometricProductMatrix_apply, geometricProductEntry_sample,
    saved.right_eq, sample_geometricMatrixOfNamed, divideGaussianMatrix_apply]
  rw [scalarRead, inverseRead]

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
  have separated : (canonicalScaledInverse a).scalar.sample stage ≠ 0 := by
    intro zero
    have positive := floor.positive.trans_le (floor.sample_lower stage (Nat.le_add_right floor.threshold index))
    rw [zero, Purelib.Data.Gaussian.Norm.Basic.normSq_zero] at positive
    exact (lt_irrefl _ positive).elim
  rw [saved.sample_eq]
  exact raw.normalized_sample_lower_of_scalar aBound vector stage paid separated

end TailSynchronizedPreparation

end Purelib.Riemann.Periods.PeriodMatrix
