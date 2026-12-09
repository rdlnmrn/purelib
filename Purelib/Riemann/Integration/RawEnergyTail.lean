module

public import Purelib.Riemann.Integration.ScalarTailLower.Action
import Purelib.Approximation.Matrix.PivotedScaledInverse
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.LinearAlgebra.Gaussian.QuadraticForm
import Purelib.LinearAlgebra.Matrix.Inverse.PivotedScaledInverse
import Purelib.LinearAlgebra.Matrix.Inverse.Scaled.Basic
import Purelib.LinearAlgebra.Matrix.Multiplication
import Purelib.Riemann.Periods.PeriodMatrix
import Purelib.Riemann.Readings.NormalizedEnergyLower
import Purelib.Riemann.Readings.PreparedObservationCoercivity

/-! # A common coercive tail of the original named A/B period matrices -/

namespace Purelib.Riemann.Integration

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic (mul_pos_direct)
open Purelib.Data.Rat.Fraction.Order.Field (div_pos_direct)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector divideGaussianMatrix gaussianVectorOfRational
  unnormalizedEnergyForm)
open Purelib.LinearAlgebra.Gaussian.QuadraticForm (NonzeroVector RationalVector imaginaryQuadraticForm)
open Purelib.Approximation.Matrix.PivotedScaledInverse (completeApproximation_sample)
open Purelib.LinearAlgebra.Matrix.Inverse.PivotedScaledInverse (completeScaledInverse)
open Purelib.LinearAlgebra.Matrix.Multiplication (mul)
open Purelib.Riemann.Integration.ScalarTailLower (ScalarTailLowerCertificate)
open Purelib.Riemann.Periods.PeriodMatrix
open Purelib.Riemann.Readings.NamedMatrixActionBound (UniformActionBound embedded_norm_positive
  imaginaryQuadraticForm_divide_lower)
open Purelib.Riemann.Readings.PreparedObservationCoercivity (coefficientNormSq)

set_option genInjectivity false in
/-- A strictly positive homogeneous energy coefficient for all late synchronized readings.

The energy is the signed unnormalized A/B pairing of each original
Gaussian-rational basis combination. One threshold and one coefficient
pay every vector and every later finite sample of these exact matrices.
-/
public structure RawEnergyTail {size : Nat} (a b : NamedMatrix size) where
  /-- The first stage at which the energy floor is available. -/
  threshold : Nat
  /-- The common signed energy floor per unit coefficient quadrance. -/
  lower : Rational
  /-- The common floor is strictly positive. -/
  positive : 0 < lower
  /-- The synchronized original A/B matrices pay the floor at every later stage. -/
  sample_lower : ∀ stage, threshold ≤ stage → ∀ coefficients : GaussianVector size,
    lower * coefficientNormSq coefficients ≤
      unnormalizedEnergyForm coefficients (sampledMatrix a stage) (sampledMatrix b stage)

namespace RawEnergyTail

variable {size : Nat} {a b : NamedMatrix size}

/-- Obtain the scalar clearance of the same named A-matrix from the same raw tail.

The B-action scale is read from the supplied cache for the original B
matrix, with the raw threshold and coercivity floor carried verbatim.
-/
public def inverseLower (raw : RawEnergyTail a b) (bBound : UniformActionBound b) :
    ScalarTailLowerCertificate a :=
  ScalarTailLowerCertificate.ofRawEnergy a b bBound raw.threshold raw.lower raw.positive raw.sample_lower

/-- The raw floor bounds the normalized form when its canonical scalar sample is nonzero.

The quotient uses the complete finite scaled inverse of the same
synchronized A sample and the B sample at the same stage. The A-action
cache pays the normalized coefficient.
-/
public theorem normalized_sample_lower_of_scalar (raw : RawEnergyTail a b) (aBound : UniformActionBound a)
    (vector : RationalVector size) (stage : Nat) (later : raw.threshold ≤ stage)
    (separated : (canonicalScaledInverse a).scalar.sample stage ≠ 0) :
    let inverse := completeScaledInverse (sampledMatrix a stage)
    raw.lower * coefficientNormSq (gaussianVectorOfRational vector) / aBound.scale ≤
      imaginaryQuadraticForm vector
        (divideGaussianMatrix (mul inverse.inverse (sampledMatrix b stage)) inverse.scalar) := by
  let inverse := completeScaledInverse (sampledMatrix a stage)
  have read := completeApproximation_sample (geometricMatrixOfNamed a) stage
  rw [sample_geometricMatrixOfNamed] at read
  have nonzero : inverse.scalar ≠ 0 := read.1 ▸ separated
  exact imaginaryQuadraticForm_divide_lower aBound (sampledMatrix b stage) inverse vector
    nonzero raw.lower raw.positive.le (raw.sample_lower stage later)

/-- The inverse anchor supplies the nonzero scalar condition for the normalized sample. -/
public theorem normalized_sample_lower (raw : RawEnergyTail a b) (aBound : UniformActionBound a)
    (tail : ScalarTailSeparationCertificate a) (vector : RationalVector size)
    (stage : Nat) (later : raw.threshold ≤ stage) (separated : tail.anchor ≤ stage) :
    let inverse := completeScaledInverse (sampledMatrix a stage)
    raw.lower * coefficientNormSq (gaussianVectorOfRational vector) / aBound.scale ≤
      imaginaryQuadraticForm vector
        (divideGaussianMatrix (mul inverse.inverse (sampledMatrix b stage)) inverse.scalar) :=
  raw.normalized_sample_lower_of_scalar aBound vector stage later
    (tail.sample_nonzero_of_anchor_le stage separated)

/-- The retained floor of the normalized quotient is positive for every original nonzero rational vector. -/
public theorem normalized_floor_positive (raw : RawEnergyTail a b) (aBound : UniformActionBound a)
    (vector : RationalVector size) (nonzero : NonzeroVector vector) :
    0 < raw.lower * coefficientNormSq (gaussianVectorOfRational vector) / aBound.scale :=
  div_pos_direct (mul_pos_direct raw.positive (embedded_norm_positive vector nonzero)) aBound.scale_positive

end RawEnergyTail

end Purelib.Riemann.Integration
