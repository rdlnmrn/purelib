module

public import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# Signed dot-product stability

Independent perturbations of two nonopposing reference vectors retain an
explicit lower dot-product bound. Finite squared-radius payments convert
that bound into a comparison with the original coordinate absolute sums.
-/

namespace Purelib.Data.Gaussian.Norm.Stability

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order

/-- Two squared-radius bounds give a signed lower bound on the original dot product. -/
private theorem dot_lower_of_normSq_bounds (first second : Canonical)
    {firstRadius secondRadius : Fraction.Rational}
    (firstNonnegative : 0 ≤ firstRadius) (secondNonnegative : 0 ≤ secondRadius)
    (firstBound : Basic.normSq first ≤ firstRadius ^ 2)
    (secondBound : Basic.normSq second ≤ secondRadius ^ 2) :
    -(firstRadius * secondRadius) ≤ first.re * second.re + first.im * second.im := by
  have squares := (Bounds.projection_sq_le_normSq_mul first second).trans
    (Arithmetic.mul_le_mul_direct firstBound secondBound (Basic.normSq_nonneg second)
      (Arithmetic.pow_nonneg_direct firstNonnegative 2))
  exact Arithmetic.neg_le_of_sq_le_sq_direct
    (Arithmetic.mul_nonneg_direct firstNonnegative secondNonnegative)
    (squares.trans_eq (by ring1))

public section

/-- Independent errors of radius E around nonopposing references of radius R lose at most 2ER plus E squared.

The four original vectors remain explicit. The two mixed dot products
and the error dot product are bounded separately by their squared-norm
certificates, without an angle, a square root or a selected reference.
-/
theorem dot_lower_of_nonopposing (first second firstReference secondReference : Canonical)
    {referenceRadius errorRadius : Fraction.Rational}
    (referenceNonnegative : 0 ≤ referenceRadius) (errorNonnegative : 0 ≤ errorRadius)
    (firstReferenceBound : Basic.normSq firstReference ≤ referenceRadius ^ 2)
    (secondReferenceBound : Basic.normSq secondReference ≤ referenceRadius ^ 2)
    (firstClose : Basic.normSq (first - firstReference) ≤ errorRadius ^ 2)
    (secondClose : Basic.normSq (second - secondReference) ≤ errorRadius ^ 2)
    (nonopposing : 0 ≤ firstReference.re * secondReference.re + firstReference.im * secondReference.im) :
    -(2 * errorRadius * referenceRadius + errorRadius ^ 2) ≤
      first.re * second.re + first.im * second.im := by
  have firstMixed := dot_lower_of_normSq_bounds (first - firstReference) secondReference
    errorNonnegative referenceNonnegative firstClose secondReferenceBound
  have secondMixed := dot_lower_of_normSq_bounds firstReference (second - secondReference)
    referenceNonnegative errorNonnegative firstReferenceBound secondClose
  have errorProduct := dot_lower_of_normSq_bounds (first - firstReference) (second - secondReference)
    errorNonnegative errorNonnegative firstClose secondClose
  have total := Arithmetic.add_le_add_direct
    (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct nonopposing firstMixed) secondMixed) errorProduct
  exact (show -(2 * errorRadius * referenceRadius + errorRadius ^ 2) =
      0 + -(errorRadius * referenceRadius) + -(referenceRadius * errorRadius) + -(errorRadius * errorRadius) by
        ring1).trans_le (total.trans_eq (by
          simp only [-eq_self, -iff_self, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im]
          ring1))

/-- A paid linear step preserves nonopposition relative to both original coordinate absolute sums.

Reference vectors have squared size R squared times the step squared,
while both squared errors are K squared times the fourth power of the
step. Their actual coordinate absolute sums have the displayed common
linear lower bound. The explicit scalar payment leaves the dot product
above negative one quarter of the product of those same two sums.
-/
theorem dot_nonopposing_of_scaled_close (first second firstReference secondReference : Canonical)
    {referenceScale errorScale lengthScale step : Fraction.Rational}
    (referenceNonnegative : 0 ≤ referenceScale) (errorNonnegative : 0 ≤ errorScale)
    (lengthNonnegative : 0 ≤ lengthScale) (stepNonnegative : 0 ≤ step) (stepSmall : step ≤ 1)
    (firstReferenceBound : Basic.normSq firstReference ≤ referenceScale ^ 2 * step ^ 2)
    (secondReferenceBound : Basic.normSq secondReference ≤ referenceScale ^ 2 * step ^ 2)
    (firstClose : Basic.normSq (first - firstReference) ≤ errorScale ^ 2 * step ^ 4)
    (secondClose : Basic.normSq (second - secondReference) ≤ errorScale ^ 2 * step ^ 4)
    (nonopposing : 0 ≤ firstReference.re * secondReference.re + firstReference.im * secondReference.im)
    (firstLength : lengthScale * step ≤ Fraction.abs first.re + Fraction.abs first.im)
    (secondLength : lengthScale * step ≤ Fraction.abs second.re + Fraction.abs second.im)
    (paid : 4 * (2 * errorScale * referenceScale + errorScale ^ 2) * step ≤ lengthScale ^ 2) :
    -((Fraction.abs first.re + Fraction.abs first.im) *
        (Fraction.abs second.re + Fraction.abs second.im)) / 4 ≤
      first.re * second.re + first.im * second.im := by
  have referenceRadiusNonnegative := Arithmetic.mul_nonneg_direct referenceNonnegative stepNonnegative
  have errorRadiusNonnegative := Arithmetic.mul_nonneg_direct errorNonnegative
    (Arithmetic.pow_nonneg_direct stepNonnegative 2)
  have firstReferenceRadius : Basic.normSq firstReference ≤ (referenceScale * step) ^ 2 :=
    firstReferenceBound.trans_eq (by ring1)
  have secondReferenceRadius : Basic.normSq secondReference ≤ (referenceScale * step) ^ 2 :=
    secondReferenceBound.trans_eq (by ring1)
  have firstErrorRadius : Basic.normSq (first - firstReference) ≤ (errorScale * step ^ 2) ^ 2 :=
    firstClose.trans_eq (by ring1)
  have secondErrorRadius : Basic.normSq (second - secondReference) ≤ (errorScale * step ^ 2) ^ 2 :=
    secondClose.trans_eq (by ring1)
  have lower := dot_lower_of_nonopposing first second firstReference secondReference
    referenceRadiusNonnegative errorRadiusNonnegative firstReferenceRadius secondReferenceRadius
    firstErrorRadius secondErrorRadius nonopposing
  let loss := 2 * (errorScale * step ^ 2) * (referenceScale * step) + (errorScale * step ^ 2) ^ 2
  have fourthSmall : step ^ 4 ≤ step ^ 3 :=
    (show step ^ 4 = step * step ^ 3 by ring1).trans_le
      ((Arithmetic.mul_le_mul_of_nonneg_right_direct stepSmall
        (Arithmetic.pow_nonneg_direct stepNonnegative 3)).trans_eq (by ring1))
  have lossBound : loss ≤ (2 * errorScale * referenceScale + errorScale ^ 2) * step ^ 3 := by
    calc
      _ = 2 * errorScale * referenceScale * step ^ 3 + errorScale ^ 2 * step ^ 4 := by
        dsimp only [loss]
        ring1
      _ ≤ 2 * errorScale * referenceScale * step ^ 3 + errorScale ^ 2 * step ^ 3 :=
        Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl _)
          (Arithmetic.mul_le_mul_of_nonneg_left_direct fourthSmall (Arithmetic.sq_nonneg_direct errorScale))
      _ = _ := by ring1
  have firstLengthNonnegative : 0 ≤ Fraction.abs first.re + Fraction.abs first.im :=
    (show (0 : Fraction.Rational) = 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Arithmetic.abs_nonneg_direct first.re) (Arithmetic.abs_nonneg_direct first.im))
  have lengthProduct := Arithmetic.mul_le_mul_direct firstLength secondLength
    (Arithmetic.mul_nonneg_direct lengthNonnegative stepNonnegative) firstLengthNonnegative
  have scaledPayment := Arithmetic.mul_le_mul_of_nonneg_right_direct paid
    (Arithmetic.pow_nonneg_direct stepNonnegative 2)
  have paidLoss : loss * 4 ≤ (Fraction.abs first.re + Fraction.abs first.im) *
      (Fraction.abs second.re + Fraction.abs second.im) := by
    calc
      _ ≤ ((2 * errorScale * referenceScale + errorScale ^ 2) * step ^ 3) * 4 :=
        Arithmetic.mul_le_mul_of_nonneg_right_direct lossBound (by decide : (0 : Fraction.Rational) ≤ 4)
      _ = (4 * (2 * errorScale * referenceScale + errorScale ^ 2) * step) * step ^ 2 := by ring1
      _ ≤ lengthScale ^ 2 * step ^ 2 := scaledPayment
      _ = (lengthScale * step) * (lengthScale * step) := by ring1
      _ ≤ _ := lengthProduct
  have lossUpper := (Field.le_div_iff_pos (show (0 : Fraction.Rational) < 4 by decide)).mpr paidLoss
  have sign : -((Fraction.abs first.re + Fraction.abs first.im) *
      (Fraction.abs second.re + Fraction.abs second.im)) / 4 =
      -(((Fraction.abs first.re + Fraction.abs first.im) *
        (Fraction.abs second.re + Fraction.abs second.im)) / 4) := by
    rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
    ring1
  exact sign.trans_le ((Arithmetic.neg_le_neg_direct lossUpper).trans lower)

end

end Purelib.Data.Gaussian.Norm.Stability
