module

public import Purelib.Geometry.Rational.Plane.Turn.Differential
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-!
# Turning with a varying quadratic parameter

The varying parameter contributes a logarithmic vertical-coordinate rate.
The exterior derivative retains its exact defect for an arbitrary scalar
weight and vanishes when that weight obeys the metric density derivative law.
-/

public section

namespace Purelib.Geometry.Rational.Plane.Turn.Differential.VariableParameter

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Rat.Fraction
open Purelib.Data.Rat
open Purelib.Data.Rat.Bounds

variable {parameter : Rational}

/-- The turning coefficient with the actual derivative of the quadratic parameter.

The last term in the alternating numerator is the contribution of the
logarithmic rate of the vertical scale. The denominator is the same
quadratic norm used for the fixed-parameter form.
-/
@[expose] def eta (position tangent : Pair Rational parameter) (parameterTangent : Rational) : Rational :=
  (position.re * tangent.im - position.im * tangent.re +
    position.re * position.im * (parameterTangent / (2 * parameter))) / position.norm

/-- A stationary parameter recovers the original fixed-parameter turning coefficient. -/
theorem eta_fixed (position tangent : Pair Rational parameter) :
    eta position tangent 0 = Differential.eta position tangent := by
  dsimp only [eta, Differential.eta]
  rewrite [Field.zero_div_direct]
  congr 1
  ring1

/-- The alternating numerator with a specified logarithmic parameter rate. -/
private def numerator (position tangent : Pair Rational parameter) (rate : Rational) : Rational :=
  position.re * tangent.im - position.im * tangent.re + position.re * position.im * rate

/-- The derivative of the norm in one direction, including the change of the parameter. -/
private def normVariation (position tangent : Pair Rational parameter) (rate : Rational) : Rational :=
  2 * position.re * tangent.re + 2 * parameter * position.im * (tangent.im + rate * position.im)

/-- The antisymmetrized derivative of the two numerators in their original directions. -/
private def numeratorExterior (position first second : Pair Rational parameter)
    (firstRate secondRate : Rational) : Rational :=
  2 * (first.re * second.im - first.im * second.re) +
    (first.re * position.im + position.re * first.im) * secondRate -
    (second.re * position.im + position.re * second.im) * firstRate

/-- The quotient-rule exterior derivative of the variable-parameter turning form.

The two scalar parameter tangents are the derivatives in the respective
ordered directions. The mixed second derivatives cancel from the numerator.
-/
def etaExterior (position first second : Pair Rational parameter)
    (firstParameter secondParameter : Rational) : Rational :=
  let firstRate := firstParameter / (2 * parameter)
  let secondRate := secondParameter / (2 * parameter)
  (numeratorExterior position first second firstRate secondRate * position.norm -
    numerator position second secondRate * normVariation position first firstRate +
    numerator position first firstRate * normVariation position second secondRate) /
      (position.norm * position.norm)

/-- The exterior numerator factors by the original norm. -/
private theorem exteriorNumerator_eq (position first second : Pair Rational parameter)
    (firstRate secondRate : Rational) :
    numeratorExterior position first second firstRate secondRate * position.norm -
      numerator position second secondRate * normVariation position first firstRate +
      numerator position first firstRate * normVariation position second secondRate =
    (secondRate * numerator position first firstRate - firstRate * numerator position second secondRate) *
      position.norm := by
  dsimp only [numeratorExterior, numerator, normVariation, Pair.norm]
  ring1

/-- The unweighted turning form's exterior derivative is its parameter-rate defect.

Both output coefficients use the original positive parameter and the same
nonzero direction. The signs follow the ordered first and second tangents.
-/
theorem etaExterior_eq (positive : 0 < parameter) (position first second : Pair Rational parameter)
    (positionNonzero : position ≠ 0) (firstParameter secondParameter : Rational) :
    etaExterior position first second firstParameter secondParameter =
      (secondParameter / (2 * parameter)) * eta position first firstParameter -
        (firstParameter / (2 * parameter)) * eta position second secondParameter := by
  have normNonzero := Differential.denominator_nonzero positive position positionNonzero
  have squareNonzero := Field.mul_ne_zero_direct normNonzero normNonzero
  dsimp only [etaExterior, eta]
  rewrite [exteriorNumerator_eq]
  dsimp only [numerator]
  let firstRate := firstParameter / (2 * parameter)
  let secondRate := secondParameter / (2 * parameter)
  let firstNumerator := position.re * first.im - position.im * first.re +
    position.re * position.im * firstRate
  let secondNumerator := position.re * second.im - position.im * second.re +
    position.re * position.im * secondRate
  change ((secondRate * firstNumerator - firstRate * secondNumerator) * position.norm) /
    (position.norm * position.norm) =
    secondRate * (firstNumerator / position.norm) - firstRate * (secondNumerator / position.norm)
  calc
    _ = (secondRate * firstNumerator - firstRate * secondNumerator) / position.norm :=
      Field.div_eq_div_of_cross_mul squareNonzero normNonzero (by ring1)
    _ = secondRate * (firstNumerator / position.norm) -
        firstRate * (secondNumerator / position.norm) := by
      apply Field.mul_right_cancel_of_ne normNonzero
      rw [Field.div_mul_cancel_of_ne _ _ normNonzero]
      rw [show (secondRate * (firstNumerator / position.norm) -
          firstRate * (secondNumerator / position.norm)) * position.norm =
          secondRate * ((firstNumerator / position.norm) * position.norm) -
            firstRate * ((secondNumerator / position.norm) * position.norm) by ring1,
        Field.div_mul_cancel_of_ne _ _ normNonzero, Field.div_mul_cancel_of_ne _ _ normNonzero]

/-- The weighted angular exterior derivative retains exactly the scalar weight defect.

The multiplier and its parameter derivative may be rational observations.
Closure follows when the derivative equals the multiplier divided by twice
the original parameter. The same identity applies pointwise before
integrating an auxiliary period coordinate.
-/
theorem weightedExterior_eq (positive : 0 < parameter) (position first second : Pair Rational parameter)
    (positionNonzero : position ≠ 0) (firstParameter secondParameter weight weightDerivative : Rational) :
    weightDerivative *
        (firstParameter * eta position second secondParameter - secondParameter * eta position first firstParameter) +
      weight * etaExterior position first second firstParameter secondParameter =
    (weightDerivative - weight / (2 * parameter)) *
      (firstParameter * eta position second secondParameter - secondParameter * eta position first firstParameter) := by
  rewrite [etaExterior_eq positive position first second positionNonzero firstParameter secondParameter]
  simp only [Field.div_eq_mul_inv_direct]
  ring1

/-- The ordinary angular form of a rational vertical scaling has two exact defects.

The scaled tangent differentiates the actual vertical product. Its
difference from the weighted variable-parameter coefficient separates the
scale's derivative defect from its squared-norm defect. Both terms use the
same original directions and the same scaled norm.
-/
theorem verticalScale_defect (positive : 0 < parameter) (position tangent : Pair Rational parameter)
    (positionNonzero : position ≠ 0) (parameterTangent scale scaleTangent : Rational)
    (scaleNonzero : scale ≠ 0) :
    let image : Pair Rational 1 := ⟨position.re, scale * position.im⟩
    let imageTangent : Pair Rational 1 := ⟨tangent.re, scale * tangent.im + scaleTangent * position.im⟩
    Differential.eta image imageTangent - scale * eta position tangent parameterTangent =
      (position.re * position.im * (scaleTangent - scale * (parameterTangent / (2 * parameter))) -
        scale * eta position tangent parameterTangent * ((scale * scale - parameter) *
          (position.im * position.im))) / image.norm := by
  let image : Pair Rational 1 := ⟨position.re, scale * position.im⟩
  let imageTangent : Pair Rational 1 := ⟨tangent.re, scale * tangent.im + scaleTangent * position.im⟩
  let original := eta position tangent parameterTangent
  let rate := parameterTangent / (2 * parameter)
  let defect := position.re * position.im * (scaleTangent - scale * rate) -
    scale * original * ((scale * scale - parameter) * (position.im * position.im))
  change Differential.eta image imageTangent - scale * original = defect / image.norm
  have imageNonzero : image ≠ 0 := by
    intro zero
    have horizontal : position.re = 0 := congrArg Pair.re zero
    have vertical : scale * position.im = 0 := congrArg Pair.im zero
    have verticalZero := mul_left_cancel_of_nonzero scaleNonzero (vertical.trans (mul_zero scale).symm)
    exact positionNonzero (Pair.ext horizontal verticalZero)
  have imageNormNonzero := Differential.denominator_nonzero (by decide +kernel) image imageNonzero
  have originalNormNonzero := Differential.denominator_nonzero positive position positionNonzero
  have originalNumerator : original * position.norm = position.re * tangent.im - position.im * tangent.re +
      position.re * position.im * rate :=
    Field.div_mul_cancel_of_ne _ _ originalNormNonzero
  have normDifference : image.norm = position.norm +
      (scale * scale - parameter) * (position.im * position.im) := by
    dsimp only [image, Pair.norm]
    ring1
  apply Field.mul_right_cancel_of_ne imageNormNonzero
  rw [Field.div_mul_cancel_of_ne _ _ imageNormNonzero]
  calc
    _ = (Differential.eta image imageTangent) * image.norm - scale * (original * image.norm) := by ring1
    _ = (image.re * imageTangent.im - image.im * imageTangent.re) -
        scale * (original * (position.norm +
          (scale * scale - parameter) * (position.im * position.im))) := by
      rw [show Differential.eta image imageTangent * image.norm = _ from
        Field.div_mul_cancel_of_ne _ _ imageNormNonzero, normDifference]
    _ = (image.re * imageTangent.im - image.im * imageTangent.re) -
        scale * ((original * position.norm) + original *
          ((scale * scale - parameter) * (position.im * position.im))) := by ring1
    _ = defect := by
      rw [originalNumerator]
      dsimp only [image, imageTangent, defect]
      ring1

/-- Bound the difference of two actual weighted residuals by their independent allowances. -/
private theorem weightedResidual_bound (first second rate square derivativeError squareError : Rational)
    (derivativePaid : Fraction.abs rate ≤ derivativeError) (squarePaid : Fraction.abs square ≤ squareError) :
    Fraction.abs (first * rate - second * square) ≤
      Fraction.abs first * derivativeError + Fraction.abs second * squareError := by
  have triangle := Abs.abs_add_le_direct (first * rate) (-(second * square))
  rw [← Arithmetic.sub_eq_add_neg_direct, Abs.abs_neg_direct,
    Abs.abs_mul_direct, Abs.abs_mul_direct] at triangle
  have firstBound : Fraction.abs first * Fraction.abs rate ≤ Fraction.abs first * derivativeError :=
    Order.Arithmetic.mul_le_mul_of_nonneg_left_direct derivativePaid (Order.Arithmetic.abs_nonneg_direct first)
  have secondBound : Fraction.abs second * Fraction.abs square ≤ Fraction.abs second * squareError :=
    Order.Arithmetic.mul_le_mul_of_nonneg_left_direct squarePaid (Order.Arithmetic.abs_nonneg_direct second)
  exact triangle.trans (Order.Arithmetic.add_le_add_direct firstBound secondBound)

/-- Payments for the actual density and its derivative bound the scaled turning coefficient.

The supplied positive norm floor concerns the same image direction.
Each residual is weighted by its original turning coefficient or
coordinate product, preserving the separate metric and derivative errors.
-/
theorem verticalScale_error_le (positive : 0 < parameter) (position tangent : Pair Rational parameter)
    (positionNonzero : position ≠ 0) (parameterTangent scale scaleTangent : Rational)
    (scaleNonzero : scale ≠ 0) (normLower derivativeError squareError : Rational)
    (lowerPositive : 0 < normLower)
    (floor : normLower ≤ (⟨position.re, scale * position.im⟩ : Pair Rational 1).norm)
    (derivativePaid : Fraction.abs (scaleTangent - scale * (parameterTangent / (2 * parameter))) ≤ derivativeError)
    (squarePaid : Fraction.abs (scale * scale - parameter) ≤ squareError) :
    let image : Pair Rational 1 := ⟨position.re, scale * position.im⟩
    let imageTangent : Pair Rational 1 := ⟨tangent.re, scale * tangent.im + scaleTangent * position.im⟩
    Fraction.abs (Differential.eta image imageTangent - scale * eta position tangent parameterTangent) ≤
      (Fraction.abs (position.re * position.im) * derivativeError +
        Fraction.abs (scale * eta position tangent parameterTangent * (position.im * position.im)) * squareError) /
          normLower := by
  let image : Pair Rational 1 := ⟨position.re, scale * position.im⟩
  let imageTangent : Pair Rational 1 := ⟨tangent.re, scale * tangent.im + scaleTangent * position.im⟩
  let original := eta position tangent parameterTangent
  let first := position.re * position.im
  let second := scale * original * (position.im * position.im)
  let rate := scaleTangent - scale * (parameterTangent / (2 * parameter))
  let square := scale * scale - parameter
  change Fraction.abs (Differential.eta image imageTangent - scale * original) ≤
    (Fraction.abs first * derivativeError + Fraction.abs second * squareError) / normLower
  have linear := verticalScale_defect positive position tangent positionNonzero parameterTangent scale scaleTangent
    scaleNonzero
  change Differential.eta image imageTangent - scale * original =
    (first * rate - scale * original * (square * (position.im * position.im))) / image.norm at linear
  rw [linear, show first * rate - scale * original * (square * (position.im * position.im)) =
    first * rate - second * square by dsimp only [second]; ring1]
  have numerator := weightedResidual_bound first second rate square derivativeError squareError
    derivativePaid squarePaid
  have inversePositive := Order.Field.inv_pos_direct (lowerPositive.trans_le floor)
  have inverseBound := Order.Field.inv_le_inv_of_pos_direct lowerPositive floor
  have absInverse : Fraction.abs image.norm⁻¹ = image.norm⁻¹ := Abs.abs_of_nonnegative inversePositive.le
  rw [Field.div_eq_mul_inv_direct _ image.norm, Abs.abs_mul_direct, absInverse,
    Field.div_eq_mul_inv_direct _ normLower]
  exact Order.Arithmetic.mul_le_mul_direct numerator inverseBound inversePositive.le
    ((Order.Arithmetic.abs_nonneg_direct _).trans numerator)

/-- A coordinate product is bounded by the sum of its original coordinate squares. -/
private theorem abs_mul_le_square_sum (first last : Rational) :
    Fraction.abs (first * last) ≤ first ^ 2 + last ^ 2 := by
  apply Order.Arithmetic.le_of_sub_nonneg_direct
  rw [Abs.abs_mul_direct]
  have correction := Order.Arithmetic.add_le_add_direct
    (Order.Arithmetic.sq_nonneg_direct (Fraction.abs first - Fraction.abs last))
    (Order.Arithmetic.mul_nonneg_direct (Order.Arithmetic.abs_nonneg_direct first)
      (Order.Arithmetic.abs_nonneg_direct last))
  rw [Fraction.Field.zero_add] at correction
  have identity : (Fraction.abs first - Fraction.abs last) ^ 2 + Fraction.abs first * Fraction.abs last =
      Fraction.abs first ^ 2 + Fraction.abs last ^ 2 - Fraction.abs first * Fraction.abs last := by ring1
  exact correction.trans_eq (by rw [identity, Abs.abs_sq_direct, Abs.abs_sq_direct])

/-- The angular difference depends on the positive scale and the two actual scale defects.

Both coordinate factors are paid by the same scaled quadratic norm. The
bound is independent of any external norm floor on the frame direction.
-/
theorem verticalScale_relativeError_le (positive : 0 < parameter) (position tangent : Pair Rational parameter)
    (positionNonzero : position ≠ 0) (parameterTangent scale scaleTangent : Rational)
    (scalePositive : 0 < scale) (derivativeError squareError : Rational)
    (derivativePaid : Fraction.abs (scaleTangent - scale * (parameterTangent / (2 * parameter))) ≤ derivativeError)
    (squarePaid : Fraction.abs (scale * scale - parameter) ≤ squareError) :
    let image : Pair Rational 1 := ⟨position.re, scale * position.im⟩
    let imageTangent : Pair Rational 1 := ⟨tangent.re, scale * tangent.im + scaleTangent * position.im⟩
    Fraction.abs (Differential.eta image imageTangent - scale * eta position tangent parameterTangent) ≤
      (derivativeError + Fraction.abs (eta position tangent parameterTangent) * squareError) / scale := by
  let image : Pair Rational 1 := ⟨position.re, scale * position.im⟩
  let original := eta position tangent parameterTangent
  let first := position.re * position.im
  let second := scale * original * (position.im * position.im)
  have imageNonzero : image ≠ 0 := by
    intro zero
    have horizontal : position.re = 0 := congrArg Pair.re zero
    have vertical : scale * position.im = 0 := congrArg Pair.im zero
    exact positionNonzero (Pair.ext horizontal
      (mul_left_cancel_of_nonzero scalePositive.ne' (vertical.trans (mul_zero scale).symm)))
  have normPositive := Pair.norm_pos (by decide +kernel) image imageNonzero
  have normRead : image.norm = position.re ^ 2 + (scale * position.im) ^ 2 := by
    dsimp only [image, Pair.norm]
    ring1
  have firstBound : Fraction.abs first * scale ≤ image.norm := by
    have actual := abs_mul_le_square_sum position.re (scale * position.im)
    rw [show position.re * (scale * position.im) = first * scale by dsimp only [first]; ring1,
      Abs.abs_mul_direct, Abs.abs_of_nonnegative scalePositive.le, ← normRead] at actual
    exact actual
  have secondBound : Fraction.abs second * scale ≤ Fraction.abs original * image.norm := by
    have bound : (scale * position.im) ^ 2 ≤ image.norm := by
      rw [normRead]
      exact (show (scale * position.im) ^ 2 = 0 + (scale * position.im) ^ 2 by ring1).trans_le
        (Order.Arithmetic.add_le_add_direct (Order.Arithmetic.sq_nonneg_direct position.re) (Order.Basic.le_refl _))
    have identity : Fraction.abs second * scale = Fraction.abs original * (scale * position.im) ^ 2 := by
      dsimp only [second]
      have squareNonnegative : 0 ≤ position.im * position.im :=
        (Order.Arithmetic.sq_nonneg_direct position.im).trans_eq (by ring1)
      rw [Abs.abs_mul_direct, Abs.abs_mul_direct, Abs.abs_of_nonnegative scalePositive.le,
        Abs.abs_of_nonnegative squareNonnegative]
      ring1
    rw [identity]
    exact Order.Arithmetic.mul_le_mul_of_nonneg_left_direct bound (Order.Arithmetic.abs_nonneg_direct _)
  have derivativeNonnegative := (Order.Arithmetic.abs_nonneg_direct _).trans derivativePaid
  have squareNonnegative := (Order.Arithmetic.abs_nonneg_direct _).trans squarePaid
  have numeratorBound :
      (Fraction.abs first * derivativeError + Fraction.abs second * squareError) * scale ≤
        (derivativeError + Fraction.abs original * squareError) * image.norm := by
    have bounds := Order.Arithmetic.add_le_add_direct
      (Order.Arithmetic.mul_le_mul_of_nonneg_right_direct firstBound derivativeNonnegative)
      (Order.Arithmetic.mul_le_mul_of_nonneg_right_direct secondBound squareNonnegative)
    exact (show _ = _ from by ring1).trans_le (bounds.trans_eq (by ring1))
  have paid := verticalScale_error_le positive position tangent positionNonzero parameterTangent scale scaleTangent
    scalePositive.ne' image.norm derivativeError squareError normPositive (Order.Basic.le_refl _)
    derivativePaid squarePaid
  apply paid.trans
  apply (Order.Field.div_le_iff_pos normPositive).mpr
  apply Order.Arithmetic.le_of_mul_le_mul_right_direct (c := scale) _ scalePositive
  change (Fraction.abs first * derivativeError + Fraction.abs second * squareError) * scale ≤
    ((derivativeError + Fraction.abs original * squareError) / scale * image.norm) * scale
  have cancel : ((derivativeError + Fraction.abs original * squareError) / scale * image.norm) * scale =
      (derivativeError + Fraction.abs original * squareError) * image.norm := by
    rw [show ((derivativeError + Fraction.abs original * squareError) / scale * image.norm) * scale =
      (((derivativeError + Fraction.abs original * squareError) / scale) * scale) * image.norm by ring1,
      Field.div_mul_cancel_of_ne _ _ scalePositive.ne']
  rw [cancel]
  exact numeratorBound

end Purelib.Geometry.Rational.Plane.Turn.Differential.VariableParameter
