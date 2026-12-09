module

public import Purelib.Integration.Polynomial.Gaussian.Pullback.Signed.Bounds
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Signed pullback step with a finite source observation allowance -/

namespace Purelib.Integration.Polynomial.Gaussian.Cell.Primitive

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Rat.Bounds.Square (add_sq_le_two)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (denseEvalNormBound normSq_eval_le_denseEvalNormBound)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)

variable {sourceCoefficient targetCoefficient : CoefficientPolynomial} {sourceBox targetBox : Box}
  {sourceStart sourceStop targetStart targetStop tangent reading : Canonical}

/-- The fourth-order signed charge from the two retained primitives and their native chord. -/
@[expose] public def signedStepQuartic
    (source : DensePrimitive sourceCoefficient sourceBox) (target : DensePrimitive targetCoefficient targetBox)
    (sourceScale targetScale chordFactor : Rational) : Rational :=
  8 * (source.remainderBound + 2 * denseEvalNormBound targetCoefficient targetBox * chordFactor) * sourceScale ^ 2 +
    8 * target.remainderBound * targetScale ^ 2

/-- The additive signed charge from the paid source and chord observations. -/
@[expose] public def signedStepResidual
    (source : DensePrimitive sourceCoefficient sourceBox) (_target : DensePrimitive targetCoefficient targetBox)
    (widthError coefficientBound chordFactor sourceResidual chordResidual : Rational) : Rational :=
  let targetBound := denseEvalNormBound targetCoefficient targetBox
  8 * (source.remainderBound + 2 * targetBound * chordFactor) * sourceResidual ^ 2 +
    4 * (widthError + coefficientBound) * sourceResidual + 8 * targetBound * chordResidual

set_option cleanup.letToHave false in
/-- Pay a signed primitive step at its original width with an additive source observation error.

The source displacement carries the saved observation residual in both
its linear and squared terms. The target displacement has its own
spatial bound. The chord error uses the actual source displacement
and an independent absolute observation allowance.
-/
public theorem signed_pullback_increment_le_of_observed_step
    (source : DensePrimitive sourceCoefficient sourceBox)
    (target : DensePrimitive targetCoefficient targetBox)
    (sourceStartInside : sourceBox.Contains sourceStart) (sourceStopInside : sourceBox.Contains sourceStop)
    (targetStartInside : targetBox.Contains targetStart) (targetStopInside : targetBox.Contains targetStop)
    {widthError coefficientBound sourceScale targetScale chordFactor sourceResidual chordResidual step : Rational}
    (width : normSq (reading - sourceCoefficient.eval sourceStart) ≤ widthError)
    (coefficient : normSq (reading - targetCoefficient.eval targetStop * tangent) ≤ coefficientBound)
    (chordNonnegative : 0 ≤ chordFactor)
    (chord : normSq (targetStart - targetStop - tangent * (sourceStop - sourceStart)) ≤
      chordFactor * normSq (sourceStop - sourceStart) ^ 2 + chordResidual)
    (sourceMovement : normSq (sourceStop - sourceStart) ≤ sourceScale * step ^ 2 + sourceResidual)
    (targetMovement : normSq (targetStart - targetStop) ≤ targetScale * step ^ 2) :
    normSq ((source.value.eval sourceStop - source.value.eval sourceStart) +
      (target.value.eval targetStop - target.value.eval targetStart)) ≤
      (4 * (widthError + coefficientBound) * sourceScale) * step ^ 2 +
        signedStepQuartic source target sourceScale targetScale chordFactor * (step ^ 2) ^ 2 +
        signedStepResidual source target widthError coefficientBound chordFactor sourceResidual chordResidual := by
  let targetBound := denseEvalNormBound targetCoefficient targetBox
  let displacement := normSq (sourceStop - sourceStart)
  let targetDisplacement := normSq (targetStart - targetStop)
  let stepSquare := step ^ 2
  let spatial := sourceScale * stepSquare
  have targetNonnegative : 0 ≤ targetBound :=
    (normSq_nonneg _).trans (normSq_eval_le_denseEvalNormBound targetCoefficient targetStopInside)
  have widthNonnegative : 0 ≤ widthError := (normSq_nonneg _).trans width
  have coefficientNonnegative : 0 ≤ coefficientBound := (normSq_nonneg _).trans coefficient
  have sourceSquare : displacement ^ 2 ≤ 2 * (spatial ^ 2 + sourceResidual ^ 2) :=
    (pow_le_pow_direct (normSq_nonneg (sourceStop - sourceStart)) sourceMovement 2).trans (add_sq_le_two _ _)
  have targetSquare : targetDisplacement ^ 2 ≤ (targetScale * stepSquare) ^ 2 :=
    pow_le_pow_direct (normSq_nonneg (targetStart - targetStop)) targetMovement 2
  have sourcePaid := mul_le_mul_of_nonneg_left_direct sourceSquare source.remainderBound_nonnegative
  have targetPaid := mul_le_mul_of_nonneg_left_direct targetSquare target.remainderBound_nonnegative
  have widthPaid := mul_le_mul_of_nonneg_left_direct sourceMovement widthNonnegative
  have coefficientPaid := mul_le_mul_of_nonneg_left_direct sourceMovement coefficientNonnegative
  have chordPaid := mul_le_mul_of_nonneg_left_direct
    (add_le_add_right_direct (mul_le_mul_of_nonneg_left_direct sourceSquare chordNonnegative) chordResidual)
    targetNonnegative
  have increment := signed_pullback_pair_error_le source target sourceStartInside sourceStopInside
    targetStartInside targetStopInside tangent reading widthError width
  have measured := signedPullbackError_le_of_defects source target targetStopInside widthError coefficient chord
  have paid := add_le_add_direct
    (mul_le_mul_of_nonneg_left_direct (add_le_add_direct sourcePaid widthPaid) (by decide : (0 : Rational) ≤ 4))
    (mul_le_mul_of_nonneg_left_direct
      (add_le_add_direct coefficientPaid
        (mul_le_mul_of_nonneg_left_direct (add_le_add_direct targetPaid chordPaid) (by decide : (0 : Rational) ≤ 2)))
      (by decide : (0 : Rational) ≤ 4))
  exact (increment.trans measured).trans (paid.trans_eq (by
    dsimp only [spatial, stepSquare, targetBound, signedStepQuartic, signedStepResidual]
    ring1))

end Purelib.Integration.Polynomial.Gaussian.Cell.Primitive
