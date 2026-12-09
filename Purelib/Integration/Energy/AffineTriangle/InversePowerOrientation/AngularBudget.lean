module

public import Purelib.Integration.Energy.AffineTriangle.InversePowerOrientation.Join
import Purelib.Integration.Energy.AffineTriangle.InversePowerOrientation.RelativeChord
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Uniform second-order angular reserve for a dyadic source child -/

namespace Purelib.Integration.Energy.AffineTriangle

open Purelib.Data
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq normSq_nonneg)
open Gaussian.Power.Bounds (inverseSlope inverseSlope_nonnegative)
open Rat.Fraction (Rational)
open Rat.Fraction.Field (div_eq_mul_inv_direct)
open Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Affine.Segment.ForwardDirection (coordinateLength)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (inversePowerRemainderBound)

/-- The fixed numerical reserve includes the two endpoint products and the fourth-power chord rate. -/
@[expose] public def angularBudgetCoefficient (capacity rate : Rational) : Rational :=
  max (capacity ^ 2) (capacity * rate ^ 4)

/-- The common angular reserve is nonnegative. -/
public theorem angularBudgetCoefficient_nonnegative (capacity rate : Rational) :
    0 ≤ angularBudgetCoefficient capacity rate :=
  (Arithmetic.sq_nonneg_direct _).trans (Basic.le_max_left _ _)

/-- A fourth of a nonnegative numerator does not exceed that numerator. -/
private theorem quarter_le_self {value : Rational} (nonnegative : 0 ≤ value) : value / 4 ≤ value := by
  rw [div_eq_mul_inv_direct]
  exact (Arithmetic.mul_le_mul_of_nonneg_left_direct (by decide : (4 : Rational)⁻¹ ≤ 1)
    nonnegative).trans_eq (Rat.Fraction.Field.mul_one_direct _)

/-- Taking a fourth preserves rational order. -/
private theorem quarter_mono {left right : Rational} (ordered : left ≤ right) : left / 4 ≤ right / 4 := by
  rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
  exact Arithmetic.mul_le_mul_of_nonneg_right_direct ordered (by decide)

variable (degree : Nat.Positive.RootDegree) (box : Box)
  {first successor baseStart baseFinish : Canonical}
  {lower allowance firstError finishError margin angular width capacity rate : Rational}

/-- Pay the complete joined orientation test on a dyadic child from one uniform width reserve.

At the original edge, the chord moves linearly with its width, the paid
join moves quadratically, and the squared endpoint errors are fourth
order. The original signed angular margin is bounded below linearly.
-/
public theorem joinedInversePowerPaid_of_dyadicBudget
    (lowerPositive : 0 < lower) (angularPositive : 0 < angular)
    (widthPositive : 0 < width) (widthLe : width ≤ 1) (capacityOne : 1 ≤ capacity)
    (rateNonnegative : 0 ≤ rate)
    (marginPaid : angular * width ≤ margin)
    (baseStartBound : normSq baseStart ≤ capacity) (baseFinishBound : normSq baseFinish ≤ capacity)
    (joinCapacity : 2 * (inverseSlope box.normSqBound lower degree.value + 1) ≤ capacity)
    (taylorCapacity : normSq ((first ^ degree.value)⁻¹) * inversePowerRemainderBound degree box lower ≤ capacity)
    (allowanceNonnegative : 0 ≤ allowance) (joinWidth : allowance ≤ width ^ 2)
    (startNonnegative : 0 ≤ firstError)
    (startError : firstError ≤ width ^ 4) (finishErrorPaid : finishError ≤ width ^ 4)
    (chord : coordinateLength (first - successor) ≤ rate * width)
    (cutoff : angularBudgetCoefficient capacity rate * width ^ 2 < (angular / 4) ^ 2) :
    JoinedInversePowerPaid degree box first successor baseStart baseFinish lower allowance firstError finishError
      margin := by
  let slope := inverseSlope box.normSqBound lower degree.value
  let remainder := inversePowerRemainderBound degree box lower
  let joinedError : Rational := 2 * (slope * allowance ^ 2 + finishError)
  let firstInverse : Canonical := (first ^ degree.value)⁻¹
  have oneNonnegative : (0 : Rational) ≤ 1 := by decide
  have capNonnegative := oneNonnegative.trans capacityOne
  have widthSquare := Arithmetic.sq_nonneg_direct width
  have widthFourth := Arithmetic.pow_nonneg_direct widthPositive.le 4
  have firstSmall := startError.trans
    ((Arithmetic.pow_le_pow_direct widthPositive.le widthLe 4).trans_eq (one_pow 4))
  have allowanceSquare : allowance ^ 2 ≤ width ^ 4 :=
    (Arithmetic.pow_le_pow_direct allowanceNonnegative joinWidth 2).trans_eq (by ring1)
  have slopeNonnegative : 0 ≤ slope := inverseSlope_nonnegative box.normSqBound_nonneg lowerPositive degree.value
  have joinedBound : joinedError ≤ capacity * width ^ 4 :=
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct allowanceSquare slopeNonnegative) finishErrorPaid)
      (by decide)).trans_eq (by
        change 2 * (slope * width ^ 4 + width ^ 4) = 2 * (slope + 1) * width ^ 4
        ring1) |>.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct joinCapacity widthFourth)
  have capSquared : capacity ≤ capacity ^ 2 :=
    (show capacity = 1 * capacity by rw [Rat.Fraction.Field.one_mul]).trans_le
      ((Arithmetic.mul_le_mul_of_nonneg_right_direct capacityOne capNonnegative).trans_eq (by ring1))
  have firstProduct : firstError * normSq baseFinish ≤ capacity ^ 2 * width ^ 4 := by
    calc
      _ ≤ width ^ 4 * capacity :=
        Arithmetic.mul_le_mul_direct startError baseFinishBound (normSq_nonneg _) widthFourth
      _ = capacity * width ^ 4 := by ring1
      _ ≤ capacity ^ 2 * width ^ 4 := Arithmetic.mul_le_mul_of_nonneg_right_direct capSquared widthFourth
  have lastProduct : normSq baseStart * joinedError ≤ capacity ^ 2 * width ^ 4 :=
    (Arithmetic.mul_le_mul_of_nonneg_left_direct joinedBound (normSq_nonneg _)).trans
      ((Arithmetic.mul_le_mul_of_nonneg_right_direct baseStartBound
        (Arithmetic.mul_nonneg_direct capNonnegative widthFourth)).trans_eq (by ring1))
  have mixedProduct : firstError * joinedError ≤ capacity ^ 2 * width ^ 4 := by
    calc
      _ ≤ firstError * (capacity * width ^ 4) :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct joinedBound startNonnegative
      _ ≤ 1 * (capacity * width ^ 4) := Arithmetic.mul_le_mul_of_nonneg_right_direct firstSmall
        (Arithmetic.mul_nonneg_direct capNonnegative widthFourth)
      _ = capacity * width ^ 4 := by ring1
      _ ≤ capacity ^ 2 * width ^ 4 := Arithmetic.mul_le_mul_of_nonneg_right_direct capSquared widthFourth
  have actualNonnegative : 0 ≤ angular * width := Arithmetic.mul_nonneg_direct angularPositive.le widthPositive.le
  have quarterMargin : (angular / 4) ^ 2 * width ^ 2 ≤ (margin / 4) ^ 2 := by
    have divided := quarter_mono marginPaid
    exact (show (angular / 4) ^ 2 * width ^ 2 = (angular * width / 4) ^ 2 by
      simp only [div_eq_mul_inv_direct]
      ring1).trans_le (Arithmetic.pow_le_pow_direct (Field.div_nonneg_direct actualNonnegative (by decide))
        divided 2)
  have leading : capacity ^ 2 * width ^ 4 ≤ (margin / 4) ^ 2 := by
    have known := (Arithmetic.mul_le_mul_of_nonneg_right_direct (Basic.le_max_left (capacity ^ 2)
      (capacity * rate ^ 4)) widthSquare).trans_lt cutoff
    exact (show capacity ^ 2 * width ^ 4 = (capacity ^ 2 * width ^ 2) * width ^ 2 by ring1).trans_le
      ((Arithmetic.mul_le_mul_of_nonneg_right_direct known.le widthSquare).trans quarterMargin)
  have paid {error : Rational} (bound : error ≤ capacity ^ 2 * width ^ 4) : error / 4 ≤ (margin / 4) ^ 2 :=
    (quarter_mono bound).trans
      ((quarter_le_self (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct _) widthFourth)).trans leading)
  have tangentCut : capacity * rate ^ 4 * width ^ 2 / 4 < angular ^ 2 := by
    have known := (Arithmetic.mul_le_mul_of_nonneg_right_direct (Basic.le_max_right (capacity ^ 2)
      (capacity * rate ^ 4)) widthSquare).trans_lt cutoff
    have control : (angular / 4) ^ 2 ≤ angular ^ 2 :=
      Arithmetic.pow_le_pow_direct (Field.div_nonneg_direct angularPositive.le (by decide))
        (quarter_le_self angularPositive.le) 2
    have ratePower := Arithmetic.pow_nonneg_direct rateNonnegative 4
    have nonnegative := Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct capNonnegative ratePower) widthSquare
    exact (quarter_le_self nonnegative).trans_lt (known.trans_le control)
  have tangent := strictRemainder_paid_of_relativeChord widthPositive capNonnegative chord tangentCut
  rw [Gaussian.Norm.Bounds.normSq_sub_symm first successor] at tangent
  have tangentBound : normSq firstInverse * (remainder * normSq (successor - first) ^ 2) / 4 < margin ^ 2 := by
    have factor : normSq firstInverse * (remainder * normSq (successor - first) ^ 2) =
        (normSq firstInverse * remainder) * normSq (successor - first) ^ 2 := by ring1
    rw [factor]
    exact (quarter_mono
      (Arithmetic.mul_le_mul_of_nonneg_right_direct taylorCapacity (Arithmetic.sq_nonneg_direct _))).trans_lt
      (tangent.trans_le (Arithmetic.pow_le_pow_direct actualNonnegative marginPaid 2))
  exact ⟨paid firstProduct, paid lastProduct, paid mixedProduct, tangentBound⟩

end Purelib.Integration.Energy.AffineTriangle
