module

public import Purelib.Curves.Hyperelliptic.Basic
public import Purelib.LinearAlgebra.Gaussian.Energy
public import Purelib.LinearAlgebra.Gaussian.QuadraticForm
public import Purelib.LinearAlgebra.Matrix.Inverse.PivotedScaledInverse
public import Purelib.LinearAlgebra.Matrix.Multiplication
public import Purelib.Riemann.Periods.PeriodMatrix
import Purelib.Approximation.Matrix.PivotedScaledInverse
import Purelib.Approximation.Matrix
import Purelib.Data.Gaussian.Basic

public section

/-!
# Adjugate-scaled normalized differential coefficients for period matrices

Multiplies a displayed real normalized coefficient vector by the complete
fraction-free adjugate of a sampled hyperelliptic A-period matrix and transfers
nonvanishing certificates from the sampled or lower-bounded scalar determinant.
-/

namespace Purelib.LinearAlgebra.Gaussian.Energy

open Purelib.Riemann.Periods
open Purelib.LinearAlgebra renaming Matrix -> SquareMatrix

/-- At one synchronized period-matrix sample, multiply a displayed real
normalized coefficient vector by the complete fraction-free adjugate. -/
@[expose] def scaledNormalizedCoefficients {genus : Nat}
    {curve : Curves.Hyperelliptic.Basic.HyperellipticCurve genus}
    (data : PeriodMatrix.PeriodData curve) (index : Nat) (vector :
      QuadraticForm.RationalVector genus) :
    GaussianVector genus :=
  let sampled := PeriodMatrix.sampledMatrix data.aMatrix index
  let inverse :=
    SquareMatrix.Inverse.PivotedScaledInverse.completeScaledInverse sampled
  SquareMatrix.Multiplication.vectorMatrix
    (gaussianVectorOfRational vector) inverse.inverse

/-- A selected finite scaled-inverse scalar is enough to prove that the
adjugate-scaled raw coefficient vector is nonzero.  Unlike the uniform
wrapper below, this theorem imposes no condition on other sample indices. -/
@[expose] def scaledNormalizedCoefficients_nonzero_of_scalar {genus : Nat}
    {curve : Curves.Hyperelliptic.Basic.HyperellipticCurve genus}
    (data : PeriodMatrix.PeriodData curve) (index : Nat) (vector :
      QuadraticForm.RationalVector genus)
    (nonzero : QuadraticForm.NonzeroVector vector)
    (scalarNonzero :
      (SquareMatrix.Inverse.PivotedScaledInverse.completeScaledInverse
        (PeriodMatrix.sampledMatrix data.aMatrix index)).scalar ≠ 0) :
    NonzeroGaussianVector
      (scaledNormalizedCoefficients data index vector) := by
  exact scaledCoefficientsNonzero vector nonzero
    (PeriodMatrix.sampledMatrix data.aMatrix index)
    (SquareMatrix.Inverse.PivotedScaledInverse.completeScaledInverse
      (PeriodMatrix.sampledMatrix data.aMatrix index)) scalarNonzero

/-- The finite scalar lower certificate turns every sampled scaled normalized
vector into an explicit nonzero raw differential combination. -/
@[expose] def scaledNormalizedCoefficients_nonzero {genus : Nat}
    {curve : Curves.Hyperelliptic.Basic.HyperellipticCurve genus}
    (data : PeriodMatrix.PeriodData curve)
    (inverseLower : PeriodMatrix.ScalarCandidateLowerCertificate data.aMatrix)
    (index : Nat) (vector : QuadraticForm.RationalVector genus)
    (nonzero : QuadraticForm.NonzeroVector vector) :
    NonzeroGaussianVector
      (scaledNormalizedCoefficients data index vector) := by
  let sampled := PeriodMatrix.sampledMatrix data.aMatrix index
  let inverse :=
    SquareMatrix.Inverse.PivotedScaledInverse.completeScaledInverse sampled
  have scalarSample :
      (PeriodMatrix.canonicalScaledInverse data.aMatrix).scalar.sample index =
        inverse.scalar := by
    unfold PeriodMatrix.canonicalScaledInverse inverse sampled
    have samples :=
      Purelib.Approximation.Matrix.PivotedScaledInverse.completeApproximation_sample
        (PeriodMatrix.geometricMatrixOfNamed data.aMatrix) index
    rw [PeriodMatrix.sample_geometricMatrixOfNamed] at samples
    exact samples.1
  have scalarNonzero : inverse.scalar ≠ 0 := by
    intro inverseZero
    apply inverseLower.sample_scalar_nonzero index
    rw [scalarSample, inverseZero]
  exact scaledCoefficientsNonzero vector nonzero sampled inverse scalarNonzero

end Purelib.LinearAlgebra.Gaussian.Energy
