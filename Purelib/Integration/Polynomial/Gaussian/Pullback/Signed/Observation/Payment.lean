module

public import Purelib.Integration.Polynomial.Gaussian.Pullback.Signed.Observation
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Positive observation error for one signed primitive residual -/

namespace Purelib.Integration.Polynomial.Gaussian.Cell.Primitive

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (denseEvalNormBound)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)

variable {sourceCoefficient targetCoefficient : CoefficientPolynomial} {sourceBox targetBox : Box}

/-- Bound a scalar error term by its nonnegative coefficient and the common error. -/
private theorem weighted_error_le (coefficient error bound : Rational)
    (nonnegative : 0 ≤ error) (small : error ≤ bound) :
    coefficient * error ≤ max 0 coefficient * bound :=
  (mul_le_mul_of_nonneg_right_direct (Basic.le_max_right 0 coefficient) nonnegative).trans
    (mul_le_mul_of_nonneg_left_direct small (Basic.le_max_left 0 coefficient))

set_option cleanup.letToHave false in
/-- Choose a positive reading error for the actual two primitive models and residual allowance.

The reciprocal movement uses the squared error and the affine chord
uses one eighth of that same error as its base tolerance. The three
coefficients are read directly from the signed residual formula.
-/
public def prepareSignedStepObservationError
    (source : DensePrimitive sourceCoefficient sourceBox) (target : DensePrimitive targetCoefficient targetBox)
    (coefficientBound chordFactor allowance : Rational) (positive : 0 < allowance) :
    {error : Rational // 0 < error ∧ 0 < error / 8 ∧
      signedStepResidual source target 0 coefficientBound chordFactor (8 * error ^ 2)
        (8 * (error / 8)) ≤ allowance} := by
  let targetBound := denseEvalNormBound targetCoefficient targetBox
  let squared := 8 * (source.remainderBound + 2 * targetBound * chordFactor)
  let linear := 4 * (0 + coefficientBound)
  let chord := 8 * targetBound
  let weight := max 0 squared + max 0 linear + max 0 chord
  let scale := 1 + weight
  have weightNonnegative : 0 ≤ weight :=
    (show (0 : Rational) = (0 + 0) + 0 by decide).trans_le
      (add_le_add_direct (add_le_add_direct (Basic.le_max_left 0 squared) (Basic.le_max_left 0 linear))
        (Basic.le_max_left 0 chord))
  have scalePositive : 0 < scale :=
    (show (0 : Rational) < 1 by decide).trans_le
      ((show (1 : Rational) = 1 + 0 by ring1).trans_le (add_le_add_direct (Basic.le_refl 1) weightNonnegative))
  let error := min (1 / 8) (allowance / scale)
  have errorPositive : 0 < error := Basic.lt_min (by decide) (Field.div_pos_direct positive scalePositive)
  have eighth : error ≤ 1 / 8 := Basic.min_le_left _ _
  have eightError : 8 * error ≤ 1 :=
    (mul_le_mul_of_nonneg_left_direct eighth (by decide : (0 : Rational) ≤ 8)).trans_eq (by decide)
  let sourceError := 8 * error ^ 2
  have sourceNonnegative : 0 ≤ sourceError := mul_nonneg_direct (by decide) (sq_nonneg_direct error)
  have sourceSmall : sourceError ≤ error := by
    calc
      _ = (8 * error) * error := by unfold sourceError; ring1
      _ ≤ 1 * error := mul_le_mul_of_nonneg_right_direct eightError errorPositive.le
      _ = error := by ring1
  have sourceSquareSmall : sourceError ^ 2 ≤ error := by
    have unit : sourceError ≤ 1 := sourceSmall.trans (eighth.trans (by decide))
    calc
      _ = sourceError * sourceError := by ring1
      _ ≤ 1 * sourceError := mul_le_mul_of_nonneg_right_direct unit sourceNonnegative
      _ = sourceError := by ring1
      _ ≤ error := sourceSmall
  let baseError := error / 8
  have basePositive : 0 < baseError := Field.div_pos_direct errorPositive (by decide)
  have chordRead : 8 * baseError = error :=
    (Purelib.Data.Rat.Fraction.Field.mul_comm _ _).trans
      (Purelib.Data.Rat.Fraction.Field.div_mul_cancel_of_ne error 8 (by decide))
  have chordNonnegative : 0 ≤ 8 * baseError := (errorPositive.le).trans_eq chordRead.symm
  have observation : signedStepResidual source target 0 coefficientBound chordFactor sourceError (8 * baseError) ≤
      (max 0 squared * error + max 0 linear * error) + max 0 chord * error :=
    add_le_add_direct
      (add_le_add_direct
        (weighted_error_le squared _ error (sq_nonneg_direct _) sourceSquareSmall)
        (weighted_error_le linear _ error sourceNonnegative sourceSmall))
      (weighted_error_le chord _ error chordNonnegative (chordRead.trans_le (Basic.le_refl _)))
  have weight_le_scale : weight ≤ scale :=
    (show weight = 0 + weight by ring1).trans_le (add_le_add_right_direct (by decide) weight)
  have allowanceRead : error * scale ≤ allowance :=
    (Field.le_div_iff_pos scalePositive).mp (Basic.min_le_right _ _)
  have paid : weight * error ≤ allowance :=
    (mul_le_mul_of_nonneg_right_direct weight_le_scale errorPositive.le).trans
      ((Purelib.Data.Rat.Fraction.Field.mul_comm scale error).trans_le allowanceRead)
  exact ⟨error, errorPositive, basePositive, observation.trans
    ((show (max 0 squared * error + max 0 linear * error) + max 0 chord * error = weight * error by
      unfold weight
      ring1).trans_le paid)⟩

end Purelib.Integration.Polynomial.Gaussian.Cell.Primitive
