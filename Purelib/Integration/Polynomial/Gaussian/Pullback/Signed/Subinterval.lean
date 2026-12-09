module

public import Purelib.Integration.Polynomial.Gaussian.Pullback.Signed.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Quadratic, quartic and observation terms for a signed primitive subinterval -/

namespace Purelib.Integration.Polynomial.Gaussian.Cell.Primitive

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (denseEvalNormBound normSq_eval_le_denseEvalNormBound)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)

variable {sourceCoefficient targetCoefficient : CoefficientPolynomial} {sourceBox targetBox : Box}
  {sourceStart sourceStop targetStart targetStop tangent reading : Canonical}
  {widthError coefficientBound sourceScale targetScale chordQuartic chordResidual step : Rational}

set_option cleanup.letToHave false in
/-- Group a paid signed pullback error by the original signed step.

The two primitive remainders and the chord's spatial part have fourth
order. Both density errors multiply the source quadrance. The absolute
chord observation term stays independent of the spatial step.
-/
public theorem signedPullbackError_le_of_step_bounds
    (source : DensePrimitive sourceCoefficient sourceBox)
    (target : DensePrimitive targetCoefficient targetBox)
    (targetInside : targetBox.Contains targetStop) (widthNonnegative : 0 ≤ widthError)
    (coefficient : normSq (reading - targetCoefficient.eval targetStop * tangent) ≤ coefficientBound)
    (chord : normSq (targetStart - targetStop - tangent * (sourceStop - sourceStart)) ≤
      chordQuartic * (step ^ 2) ^ 2 + chordResidual)
    (sourceMovement : normSq (sourceStop - sourceStart) ≤ sourceScale * step ^ 2)
    (targetMovement : normSq (targetStart - targetStop) ≤ targetScale * step ^ 2) :
    let targetBound := denseEvalNormBound targetCoefficient targetBox
    signedPullbackError source target sourceStart sourceStop targetStart targetStop tangent reading widthError ≤
      (4 * (widthError + coefficientBound) * sourceScale) * step ^ 2 +
        (4 * source.remainderBound * sourceScale ^ 2 + 8 * target.remainderBound * targetScale ^ 2 +
          8 * targetBound * chordQuartic) * (step ^ 2) ^ 2 + 8 * targetBound * chordResidual := by
  intro targetBound
  let displacement := normSq (sourceStop - sourceStart)
  let targetDisplacement := normSq (targetStart - targetStop)
  have measure := signedPullbackError_le_of_defects source target targetInside widthError coefficient chord
  have coefficientNonnegative : 0 ≤ coefficientBound := (normSq_nonneg _).trans coefficient
  have sourceSquare : displacement ^ 2 ≤ (sourceScale * step ^ 2) ^ 2 :=
    pow_le_pow_direct (normSq_nonneg (sourceStop - sourceStart)) sourceMovement 2
  have targetSquare : targetDisplacement ^ 2 ≤ (targetScale * step ^ 2) ^ 2 :=
    pow_le_pow_direct (normSq_nonneg (targetStart - targetStop)) targetMovement 2
  have sourcePaid := mul_le_mul_of_nonneg_left_direct sourceSquare source.remainderBound_nonnegative
  have targetPaid := mul_le_mul_of_nonneg_left_direct targetSquare target.remainderBound_nonnegative
  have widthPaid := mul_le_mul_of_nonneg_left_direct sourceMovement widthNonnegative
  have coefficientPaid := mul_le_mul_of_nonneg_left_direct sourceMovement coefficientNonnegative
  have chordPaid : targetBound * (chordQuartic * (step ^ 2) ^ 2 + chordResidual) ≤
      targetBound * (chordQuartic * (step ^ 2) ^ 2 + chordResidual) := le_rfl
  exact measure.trans
    ((add_le_add_direct
      (mul_le_mul_of_nonneg_left_direct (add_le_add_direct sourcePaid widthPaid) (by decide))
      (mul_le_mul_of_nonneg_left_direct
        (add_le_add_direct coefficientPaid
          (mul_le_mul_of_nonneg_left_direct (add_le_add_direct targetPaid chordPaid) (by decide)))
        (by decide))).trans_eq (by ring1))

set_option cleanup.letToHave false in
/-- Pay opposite retained primitive increments at the square and fourth power of their signed step.

The original starting density pays the source primitive. The target
density is read at its native stop. The target stop is paired with the
source start by the measured chord and coefficient bounds.
-/
public theorem signed_pullback_increment_le_of_step_bounds
    (source : DensePrimitive sourceCoefficient sourceBox)
    (target : DensePrimitive targetCoefficient targetBox)
    (sourceStartInside : sourceBox.Contains sourceStart) (sourceStopInside : sourceBox.Contains sourceStop)
    (targetStartInside : targetBox.Contains targetStart) (targetStopInside : targetBox.Contains targetStop)
    (width : normSq (reading - sourceCoefficient.eval sourceStart) ≤ widthError)
    (coefficient : normSq (reading - targetCoefficient.eval targetStop * tangent) ≤ coefficientBound)
    (chord : normSq (targetStart - targetStop - tangent * (sourceStop - sourceStart)) ≤
      chordQuartic * (step ^ 2) ^ 2 + chordResidual)
    (sourceMovement : normSq (sourceStop - sourceStart) ≤ sourceScale * step ^ 2)
    (targetMovement : normSq (targetStart - targetStop) ≤ targetScale * step ^ 2) :
    let targetBound := denseEvalNormBound targetCoefficient targetBox
    normSq ((source.value.eval sourceStop - source.value.eval sourceStart) +
      (target.value.eval targetStop - target.value.eval targetStart)) ≤
      (4 * (widthError + coefficientBound) * sourceScale) * step ^ 2 +
        (4 * source.remainderBound * sourceScale ^ 2 + 8 * target.remainderBound * targetScale ^ 2 +
          8 * targetBound * chordQuartic) * (step ^ 2) ^ 2 + 8 * targetBound * chordResidual := by
  intro targetBound
  have increment := signed_pullback_pair_error_le source target sourceStartInside sourceStopInside
    targetStartInside targetStopInside tangent reading widthError width
  have measured := signedPullbackError_le_of_step_bounds source target targetStopInside
    ((normSq_nonneg _).trans width) coefficient chord sourceMovement targetMovement
  exact increment.trans measured

end Purelib.Integration.Polynomial.Gaussian.Cell.Primitive
