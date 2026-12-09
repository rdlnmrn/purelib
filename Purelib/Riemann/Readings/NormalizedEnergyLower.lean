module

public import Purelib.Riemann.Readings.NamedMatrixActionBound
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Vector.Basic
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.LinearAlgebra.Gaussian.QuadraticForm
import Purelib.LinearAlgebra.Matrix.Inverse.Scaled.Basic
import Purelib.LinearAlgebra.Matrix.Multiplication
import Purelib.Riemann.Periods.PeriodMatrix
import Purelib.Riemann.Readings.PreparedObservationCoercivity
import Purelib.Tactic.Ring

/-! # Normalized energy from the uniform action of the original A-period matrix -/

namespace Purelib.Riemann.Readings.NamedMatrixActionBound

open Purelib.Algebra.FiniteSum.Fin (sumFin_congr sumFin_mul_right)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_eq_canonical normSq_mul normSq_pos)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector.Basic (vectorOfFn_apply)
open Purelib.LinearAlgebra.Gaussian.Energy
open Purelib.LinearAlgebra.Gaussian.QuadraticForm (NonzeroVector RationalVector imaginaryQuadraticForm)
open Purelib.LinearAlgebra.Matrix.Inverse.Scaled.Basic (ScaledInverse)
open Purelib.LinearAlgebra.Matrix.Multiplication (mul vectorMatrix)
open Purelib.Riemann.Periods.PeriodMatrix (NamedMatrix sampledMatrix)
open Purelib.Riemann.Readings.PreparedObservationCoercivity (coefficientNormSq coefficientNormSq_positive)

variable {size : Nat} {a : NamedMatrix size} {index : Nat}

/-- A retained nonzero rational coefficient gives positive quadrance after Gaussian embedding. -/
public theorem embedded_norm_positive (vector : RationalVector size) (nonzero : NonzeroVector vector) :
    0 < coefficientNormSq (gaussianVectorOfRational vector) := by
  apply coefficientNormSq_positive
  refine ⟨nonzero.index, ?_⟩
  rw [gaussianVectorOfRational_apply]
  exact gaussianOfRational_ne_zero nonzero.coefficient_nonzero

/-- The scaled A-action has quadrance equal to the inverse scalar quadrance times the embedded coefficient quadrance.

The transformed vector acts on the same sampled A-matrix whose scaled
inverse supplied that transformation.
-/
public theorem scaled_action_norm (inverse : ScaledInverse (sampledMatrix a index))
    (vector : RationalVector size) :
    coefficientNormSq
        (periodCombination (vectorMatrix (gaussianVectorOfRational vector) inverse.inverse) (sampledMatrix a index)) =
      normSq inverse.scalar * coefficientNormSq (gaussianVectorOfRational vector) := by
  rw [periodCombination_scaled_a]
  unfold coefficientNormSq
  rw [sumFin_congr (fun row => by rw [vectorOfFn_apply, ← normSq_eq_canonical, normSq_mul, normSq_eq_canonical])]
  rw [sumFin_mul_right]
  exact _root_.mul_comm _ _

/-- The uniform A-action bound transports the raw energy floor to normalized coordinates.

The transformed coefficient vector is formed with the retained scaled
inverse of the actual sampled A-matrix. Dividing by its positive scalar
quadrance leaves the original vector's quadrance divided by the saved
action scale.
-/
public theorem normalized_lower (bound : UniformActionBound a) (inverse : ScaledInverse (sampledMatrix a index))
    (vector : RationalVector size) (scalarPositive : 0 < normSq inverse.scalar)
    (lower : Rational) (lowerNonnegative : 0 ≤ lower) (energy : Rational)
    (energyLower : lower * coefficientNormSq (vectorMatrix (gaussianVectorOfRational vector) inverse.inverse) ≤
      energy) :
    lower * coefficientNormSq (gaussianVectorOfRational vector) / bound.scale ≤ energy / normSq inverse.scalar := by
  let coefficients := vectorMatrix (gaussianVectorOfRational vector) inverse.inverse
  have action := bound.action_bound index coefficients
  change coefficientNormSq (periodCombination
    (vectorMatrix (gaussianVectorOfRational vector) inverse.inverse) (sampledMatrix a index)) ≤ _ at action
  rw [scaled_action_norm inverse vector] at action
  have multiplied := Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct action lowerNonnegative
  have energyBound := Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct energyLower bound.scale_positive.le
  apply (Fraction.Order.Field.le_div_iff_pos scalarPositive).mpr
  calc
    _ = (lower * (normSq inverse.scalar * coefficientNormSq (gaussianVectorOfRational vector))) / bound.scale := by
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1
    _ ≤ energy := (Fraction.Order.Field.div_le_iff_pos bound.scale_positive).mpr (by
      calc
        _ ≤ lower * (bound.scale * coefficientNormSq coefficients) := multiplied
        _ = bound.scale * (lower * coefficientNormSq coefficients) := by ring1
        _ ≤ bound.scale * energy := energyBound
        _ = energy * bound.scale := _root_.mul_comm _ _)

/-- A homogeneous raw A/B energy floor yields a lower bound for the imaginary finite normalized quotient.

The normalized quotient uses the same sampled A-matrix, B-matrix and the
scalar of the given scaled inverse. The bound preserves the original
vector quadrance and the cached A-action scale.
-/
public theorem imaginaryQuadraticForm_divide_lower (bound : UniformActionBound a)
    (b : GaussianMatrix size) (inverse : ScaledInverse (sampledMatrix a index))
    (vector : RationalVector size) (scalarNonzero : inverse.scalar ≠ 0)
    (lower : Rational) (lowerNonnegative : 0 ≤ lower)
    (energyLower : ∀ values : GaussianVector size, lower * coefficientNormSq values ≤
      unnormalizedEnergyForm values (sampledMatrix a index) b) :
    lower * coefficientNormSq (gaussianVectorOfRational vector) / bound.scale ≤
      imaginaryQuadraticForm vector (divideGaussianMatrix (mul inverse.inverse b) inverse.scalar) := by
  let transformed := vectorMatrix (gaussianVectorOfRational vector) inverse.inverse
  let energy := unnormalizedEnergyForm transformed (sampledMatrix a index) b
  let quotient := divideGaussianMatrix (mul inverse.inverse b) inverse.scalar
  have lowerBound :=
    normalized_lower bound inverse vector (normSq_pos scalarNonzero) lower lowerNonnegative energy
      (energyLower transformed)
  have energyRead : energy = normSq inverse.scalar * imaginaryQuadraticForm vector quotient :=
    unnormalizedEnergyForm_scaledCoefficients_eq_normSq_mul vector (sampledMatrix a index) b inverse scalarNonzero
  have divided : energy / normSq inverse.scalar = imaginaryQuadraticForm vector quotient := by
    rw [energyRead, _root_.mul_comm (normSq inverse.scalar), Fraction.Field.div_eq_mul_inv_direct,
      _root_.mul_assoc, Fraction.Field.mul_inv_cancel _ (normSq_pos scalarNonzero).ne',
      Fraction.Field.mul_one_direct]
  exact lowerBound.trans_eq divided

end Purelib.Riemann.Readings.NamedMatrixActionBound
