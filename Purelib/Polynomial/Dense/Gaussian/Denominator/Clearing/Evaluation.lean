module

public import Purelib.Polynomial.Dense.Evaluation
public import Purelib.Data.Gaussian.Basic
import Purelib.Algebra.NatCast
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Gaussian.Field
import Purelib.Data.GaussianInt.Embedding
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Polynomial.Dense.Gaussian.Denominator.Clearing.LCM
import Purelib.Polynomial.Dense.Gaussian.Denominator.Clearing.Reduction
import Purelib.Polynomial.Dense.GaussianInt.Evaluation.Homogeneous.NaturalDenominator.Balanced
import Purelib.Tactic.Ring

/-! # Exact dense Gaussian evaluation with shared cleared denominators -/

namespace Purelib.Polynomial.Dense.Gaussian.Denominator.Clearing

open Purelib.Data
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Polynomial
open _root_.Purelib.Polynomial.Dense.Basic (DensePolynomial)
open _root_.Purelib.Polynomial.Dense.GaussianInt.Evaluation (evalIntegers)
open _root_.Purelib.Polynomial.Dense.GaussianInt.Evaluation.Homogeneous.NaturalDenominator
  (homogeneousEvalBalanced homogeneousEvalBalanced_eq homogeneousEvalBalanced_scaled)
open Basic.Canonical.Fraction (NaturalDenominator)

/-- Embedding the integral real axis agrees with the original Gaussian natural cast. -/
private theorem embedNat (value : Nat) : GaussianInt.toGaussian (GaussianInt.ofNat value) = (value : Canonical) := by
  rw [GaussianInt.toGaussian_ofNat]
  apply Basic.ext
  · exact (Cast.natCast_re value).symm
  · exact (Cast.natCast_im value).symm

/-- A positive integral scale has nonzero Gaussian embedding. -/
private theorem embedNat_ne_zero {value : Nat} (positive : 0 < value) :
    GaussianInt.toGaussian (GaussianInt.ofNat value) ≠ 0 := by
  rw [GaussianInt.toGaussian_ofNat]
  intro zero
  exact (Nat.ne_of_gt positive)
    (Fraction.Cast.Compatibility.natCast_injective_direct (congrArg Canonical.re zero))

/-- The computed whole-length denominator power is positive. -/
private theorem retained_positive (point : NaturalDenominator) (coefficients : List GaussianInt) :
    0 < (homogeneousEvalBalanced point coefficients).2 := by
  rw [homogeneousEvalBalanced_eq]
  exact Nat.pow_pos point.denominatorPositive

/-- Evaluate the same Gaussian polynomial by clearing its coefficients and its displayed argument.

The balanced homogeneous integer calculation uses the original ordered
coefficients. One final Gaussian fraction restores the shared coefficient
denominator and the exact displayed argument's denominator power. -/
public def evalCleared (polynomial : DensePolynomial Canonical) (point : Canonical) : Canonical :=
  let cleared := LCM.lcmClear polynomial.coeffs
  let argument := NaturalDenominator.ofGaussian point
  restoreHomogeneous argument cleared.coefficients cleared.scale cleared.scalePositive

/-- The shared cleared calculation returns the exact original dense evaluation. -/
public theorem evalCleared_eq (polynomial : DensePolynomial Canonical) (point : Canonical) :
    evalCleared polynomial point = polynomial.eval point := by
  let cleared := LCM.lcmClear polynomial.coeffs
  let argument := NaturalDenominator.ofGaussian point
  let retained := homogeneousEvalBalanced argument cleared.coefficients
  let digits := cleared.coefficients.length
  let result : NaturalDenominator :=
    ⟨retained.1 * GaussianInt.ofNat argument.denominator, cleared.scale * retained.2,
      Nat.mul_pos cleared.scalePositive (retained_positive argument cleared.coefficients)⟩
  change restoreHomogeneous argument cleared.coefficients cleared.scale cleared.scalePositive = polynomial.eval point
  rw [restoreHomogeneous_eq argument cleared.coefficients cleared.scale cleared.scalePositive
    (retained_positive argument cleared.coefficients)]
  change result.value = polynomial.eval point
  apply Basic.Canonical.mul_right_cancel_of_nonzero (embedNat_ne_zero result.denominatorPositive)
  rw [NaturalDenominator.value_mul_denominator result]
  change GaussianInt.toGaussian (retained.1 * GaussianInt.ofNat argument.denominator) =
    polynomial.eval point * GaussianInt.toGaussian (GaussianInt.ofNat (cleared.scale * retained.2))
  have evaluation := LCM.eval_lcmClear point polynomial.coeffs
  rw [← GaussianInt.toGaussian_ofNat] at evaluation
  have retainedPower : retained.2 = argument.denominator ^ digits :=
    congrArg Prod.snd (homogeneousEvalBalanced_eq argument cleared.coefficients)
  have multiplication : GaussianInt.toGaussian (GaussianInt.ofNat (cleared.scale * retained.2)) =
      GaussianInt.toGaussian (GaussianInt.ofNat cleared.scale) *
        (GaussianInt.toGaussian (GaussianInt.ofNat argument.denominator)) ^ digits := by
    rw [retainedPower, embedNat, Purelib.Algebra.NatCast.mul, Purelib.Algebra.NatCast.pow,
      embedNat cleared.scale, embedNat argument.denominator]
  rw [homogeneousEvalBalanced_scaled, multiplication, NaturalDenominator.ofGaussian_value point, evaluation]
  change (GaussianInt.toGaussian (GaussianInt.ofNat argument.denominator)) ^ digits *
      (GaussianInt.toGaussian (GaussianInt.ofNat cleared.scale) * polynomial.eval point) =
    polynomial.eval point * (GaussianInt.toGaussian (GaussianInt.ofNat cleared.scale) *
      (GaussianInt.toGaussian (GaussianInt.ofNat argument.denominator)) ^ digits)
  ring1

end Purelib.Polynomial.Dense.Gaussian.Denominator.Clearing
