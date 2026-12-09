module

public import Purelib.Integration.Polynomial.Gaussian.Pullback.Signed
public import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

-- The bound unfolds the original unexposed error formula only in its proof.
import Purelib.Integration.Polynomial.Gaussian.Pullback.Signed

/-! # Box bounds for the measured coefficient and chord terms of signed pullback -/

namespace Purelib.Integration.Polynomial.Gaussian.Cell.Primitive

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_mul normSq_nonneg)
open Purelib.Data.Gaussian.Norm.Bounds (normSq_add_le_two normSq_sub_le_two normSq_sub_symm)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box
  (denseEvalNormBound normSq_eval_le_denseEvalNormBound)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)

variable {sourceCoefficient targetCoefficient : CoefficientPolynomial} {sourceBox targetBox : Box}

/-- The original two polynomial boxes bound the measured coefficient defect of a signed pullback.

The tangent keeps its own actual finite value. This bound uses the two
retained Horner value bounds at the two original coefficient readings.
-/
public theorem pullback_coefficient_defect_le
    {sourcePoint targetPoint tangent : Canonical}
    (sourceInside : sourceBox.Contains sourcePoint) (targetInside : targetBox.Contains targetPoint) :
    normSq (sourceCoefficient.eval sourcePoint - targetCoefficient.eval targetPoint * tangent) ≤
      2 * (denseEvalNormBound sourceCoefficient sourceBox +
        denseEvalNormBound targetCoefficient targetBox * normSq tangent) := by
  have first := normSq_eval_le_denseEvalNormBound sourceCoefficient sourceInside
  have last := normSq_eval_le_denseEvalNormBound targetCoefficient targetInside
  have product := (normSq_mul (targetCoefficient.eval targetPoint) tangent).trans_le
    (mul_le_mul_of_nonneg_right_direct last (normSq_nonneg tangent))
  exact (normSq_sub_le_two _ _).trans
    (mul_le_mul_of_nonneg_left_direct (add_le_add_direct first product) (by decide))

/-- Transport a source chord bound to the oppositely directed target.

The source start reading is paid against the target stop, and the source
stop reading against the target start. Both endpoint errors remain in
the original signed target chord bound.
-/
public theorem reverse_target_chord_le_of_near_endpoints
    {sourceStartReading sourceStopReading targetStart targetStop tangent displacement : Canonical}
    {chord startError stopError : Rational}
    (sourceChord : normSq (sourceStopReading - sourceStartReading - tangent * displacement) ≤ chord)
    (startPaid : normSq (sourceStartReading - targetStop) ≤ startError)
    (stopPaid : normSq (sourceStopReading - targetStart) ≤ stopError) :
    normSq (targetStart - targetStop - tangent * displacement) ≤ 2 * chord + 4 * (startError + stopError) := by
  have difference : targetStart - targetStop - tangent * displacement =
      (sourceStopReading - sourceStartReading - tangent * displacement) +
        ((targetStart - sourceStopReading) - (targetStop - sourceStartReading)) := by
    ring1
  have startReversed : normSq (targetStop - sourceStartReading) ≤ startError :=
    (normSq_sub_symm _ _).trans_le startPaid
  have stopReversed : normSq (targetStart - sourceStopReading) ≤ stopError :=
    (normSq_sub_symm _ _).trans_le stopPaid
  have endpoints : normSq ((targetStart - sourceStopReading) - (targetStop - sourceStartReading)) ≤
      2 * (startError + stopError) :=
    (normSq_sub_le_two _ _).trans
      ((mul_le_mul_of_nonneg_left_direct (add_le_add_direct stopReversed startReversed) (by decide)).trans_eq
        (by ring1))
  rw [difference]
  exact (normSq_add_le_two _ _).trans
    ((mul_le_mul_of_nonneg_left_direct (add_le_add_direct sourceChord endpoints) (by decide)).trans_eq (by ring1))

set_option cleanup.letToHave false in
/-- Pay the measured coefficient and chord defects of a signed pullback.

The supplied density error remains multiplied by the actual source
displacement. The two primitive remainders retain their original
displacements and the target coefficient bound uses its native stop.
-/
public theorem signedPullbackError_le_of_defects
    (source : DensePrimitive sourceCoefficient sourceBox)
    (target : DensePrimitive targetCoefficient targetBox)
    {sourceStart sourceStop targetStart targetStop tangent reading : Canonical}
    (targetInside : targetBox.Contains targetStop)
    (widthError : Rational) {coefficientBound chordBound : Rational}
    (coefficient : normSq (reading - targetCoefficient.eval targetStop * tangent) ≤ coefficientBound)
    (chord : normSq (targetStart - targetStop - tangent * (sourceStop - sourceStart)) ≤ chordBound) :
    let displacement := normSq (sourceStop - sourceStart)
    let targetDisplacement := normSq (targetStart - targetStop)
    let targetBound := denseEvalNormBound targetCoefficient targetBox
    signedPullbackError source target sourceStart sourceStop targetStart targetStop tangent reading widthError ≤
      4 * (source.remainderBound * displacement ^ 2 + widthError * displacement) +
        4 * (coefficientBound * displacement +
          2 * (target.remainderBound * targetDisplacement ^ 2 + targetBound * chordBound)) := by
  intro displacement targetDisplacement targetBound
  have bound := normSq_eval_le_denseEvalNormBound targetCoefficient targetInside
  have targetNonnegative : 0 ≤ targetBound := (normSq_nonneg _).trans bound
  have chordPaid := mul_le_mul_direct bound chord (normSq_nonneg _) targetNonnegative
  have remainder := add_le_add_direct
    (show target.remainderBound * targetDisplacement ^ 2 ≤ _ from le_refl _) chordPaid
  have linear := mul_le_mul_of_nonneg_right_direct coefficient (normSq_nonneg (sourceStop - sourceStart))
  unfold signedPullbackError
  exact add_le_add_direct (le_refl _)
    (mul_le_mul_of_nonneg_left_direct
      (add_le_add_direct linear (mul_le_mul_of_nonneg_left_direct remainder (by decide))) (by decide))

set_option cleanup.letToHave false in
/-- A chord payment and the original coefficient boxes bound the full signed pullback error.

The source coefficient is evaluated at its original starting sample, so
its density error is zero. Both true endpoint displacements and the same
retained primitive remainders remain in the bound.
-/
public theorem signedPullbackError_le_of_chord
    (source : DensePrimitive sourceCoefficient sourceBox)
    (target : DensePrimitive targetCoefficient targetBox)
    {sourceStart sourceStop targetStart targetStop tangent : Canonical}
    (sourceInside : sourceBox.Contains sourceStart) (targetInside : targetBox.Contains targetStop)
    (chordBound : Rational)
    (chord : normSq (targetStart - targetStop - tangent * (sourceStop - sourceStart)) ≤ chordBound) :
    let displacement := normSq (sourceStop - sourceStart)
    let targetDisplacement := normSq (targetStart - targetStop)
    let sourceBound := denseEvalNormBound sourceCoefficient sourceBox
    let targetBound := denseEvalNormBound targetCoefficient targetBox
    signedPullbackError source target sourceStart sourceStop targetStart targetStop tangent
      (sourceCoefficient.eval sourceStart) 0 ≤
      4 * (source.remainderBound * displacement ^ 2 + 0 * displacement) +
        4 * (2 * (sourceBound + targetBound * normSq tangent) * displacement +
          2 * (target.remainderBound * targetDisplacement ^ 2 + targetBound * chordBound)) := by
  exact signedPullbackError_le_of_defects source target targetInside 0
    (pullback_coefficient_defect_le sourceInside targetInside) chord

end Purelib.Integration.Polynomial.Gaussian.Cell.Primitive
