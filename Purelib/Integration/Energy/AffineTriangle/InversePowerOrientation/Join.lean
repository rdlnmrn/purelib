module

public import Purelib.Integration.Energy.AffineTriangle.InversePowerOrientation
public import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.InversePower
public import Purelib.Data.Gaussian.Power.Bounds
public import Purelib.Geometry.Rational.Box.Bounds
public import Purelib.Geometry.Rational.Affine.Segment.Directions
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # A joined pair of actual inverse-power readings with a paid signed margin -/

namespace Purelib.Integration.Energy.AffineTriangle

open Purelib.Data
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq normSq_nonneg normSq_eq_zero)
open Gaussian.Norm.Bounds (normSq_sub_le_via normSq_sub_symm)
open Gaussian.Power.Bounds (inverseSlope inverseSlope_nonnegative normSq_inv_sub_inv_le)
open Rat.Fraction (Rational)
open Rat.Fraction.Field (div_eq_mul_inv_direct mul_one_direct)
open Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Affine.Segment.ForwardDirection (coordinateLength coordinateLength_nonnegative
  normSq_le_coordinateLength_sq)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (inversePowerRemainderBound normSq_inversePower_remainder_le)

/-- A paid terminal-to-successor join transfers the original finish's inverse-power observation error.

The error uses both actual finite parameter samples in the same positive
quadrance range. The successor is compared with the same exact base
finish, retaining the original endpoint's error and the separate join.
-/
public theorem inversePower_joined_error_le (degree : Nat.Positive.RootDegree) (box : Box)
    {terminal successor baseFinish : Canonical} {lower allowance finishError : Rational}
    (positive : 0 < lower) (terminalInside : box.Contains terminal) (successorInside : box.Contains successor)
    (terminalLower : lower ≤ normSq terminal) (successorLower : lower ≤ normSq successor)
    (joined : coordinateLength (terminal - successor) ≤ allowance)
    (finishRead : normSq ((terminal ^ degree.value)⁻¹ - baseFinish) ≤ finishError) :
    normSq ((successor ^ degree.value)⁻¹ - baseFinish) ≤
      2 * (inverseSlope box.normSqBound lower degree.value * allowance ^ 2 + finishError) := by
  have lengthNonnegative := coordinateLength_nonnegative (terminal - successor)
  have move : normSq (successor - terminal) ≤ allowance ^ 2 :=
    (normSq_sub_symm _ _).trans_le ((normSq_le_coordinateLength_sq _).trans
      (Arithmetic.pow_le_pow_direct lengthNonnegative joined 2))
  have slope := inverseSlope_nonnegative box.normSqBound_nonneg positive degree.value
  have jump := normSq_inv_sub_inv_le box.normSqBound_nonneg positive degree.value
    (Box.normSq_le_normSqBound successorInside) (Box.normSq_le_normSqBound terminalInside)
    successorLower terminalLower
  exact (normSq_sub_le_via ((successor ^ degree.value)⁻¹) ((terminal ^ degree.value)⁻¹) baseFinish).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Arithmetic.add_le_add_direct (jump.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct move slope))
        finishRead) (by decide))

/-- The angular error payment for an observed start and joined successor.

The first three comparisons reserve the signed base margin for endpoint
errors. The final comparison bounds the inverse-power Taylor remainder
on their actual chord in the retained support.
-/
@[expose] public def JoinedInversePowerPaid (degree : Nat.Positive.RootDegree) (box : Box)
    (first successor baseStart baseFinish : Canonical) (lower allowance firstError finishError margin : Rational) :
    Prop :=
    let budget := margin / 4
    let joinedError := 2 * (inverseSlope box.normSqBound lower degree.value * allowance ^ 2 + finishError)
    let firstInverse := (first ^ degree.value)⁻¹
    firstError * normSq baseFinish / 4 ≤ budget ^ 2 ∧
    normSq baseStart * joinedError / 4 ≤ budget ^ 2 ∧
    firstError * joinedError / 4 ≤ budget ^ 2 ∧
    normSq firstInverse * (inversePowerRemainderBound degree box lower * normSq (successor - first) ^ 2) / 4 <
      margin ^ 2

/-- The actual start and joined successor have positive reverse orientation under the displayed angular payment.

The original source's sign is paid by the two inverse-power observations
and their mixed error. The inverse-power Taylor bound uses the actual
start-to-successor chord in its unchanged chart support.
-/
public theorem reverse_crossEnergy_pos_of_joined_inversePower_payment (degree : Nat.Positive.RootDegree)
    (box : Box) {first terminal successor baseStart baseFinish : Canonical}
    {lower allowance firstError finishError margin : Rational}
    (positive : 0 < lower) (marginPositive : 0 < margin)
    (firstInside : box.Contains first) (terminalInside : box.Contains terminal)
    (successorInside : box.Contains successor)
    (firstLower : lower ≤ normSq first) (terminalLower : lower ≤ normSq terminal)
    (successorLower : lower ≤ normSq successor)
    (joined : coordinateLength (terminal - successor) ≤ allowance)
    (sourceLeading : 2 * margin ≤ crossEnergy baseStart baseFinish)
    (startRead : normSq ((first ^ degree.value)⁻¹ - baseStart) ≤ firstError)
    (finishRead : normSq ((terminal ^ degree.value)⁻¹ - baseFinish) ≤ finishError)
    (paid : JoinedInversePowerPaid degree box first successor baseStart baseFinish
      lower allowance firstError finishError margin) :
    0 < crossEnergy successor first := by
  let budget : Rational := margin / 4
  let joinedError : Rational := 2 * (inverseSlope box.normSqBound lower degree.value * allowance ^ 2 + finishError)
  let firstInverse : Canonical := (first ^ degree.value)⁻¹
  obtain ⟨firstPaid, lastPaid, mixedPaid, tangentPaid⟩ := paid
  let lastInverse := (successor ^ degree.value)⁻¹
  let firstOffset := firstInverse - baseStart
  let lastOffset := lastInverse - baseFinish
  have joinedRead : normSq lastOffset ≤ joinedError := inversePower_joined_error_le degree box positive
    terminalInside successorInside terminalLower successorLower joined finishRead
  have budgetNonnegative : 0 ≤ budget := Field.div_nonneg_direct marginPositive.le (by decide)
  have fourth : (0 : Rational) ≤ (4 : Rational)⁻¹ := by decide
  have firstProduct : normSq firstOffset * normSq baseFinish / 4 ≤ budget ^ 2 := by
    rw [div_eq_mul_inv_direct] at firstPaid ⊢
    exact (Arithmetic.mul_le_mul_of_nonneg_right_direct
      (Arithmetic.mul_le_mul_of_nonneg_right_direct startRead (normSq_nonneg _)) fourth).trans firstPaid
  have lastProduct : normSq baseStart * normSq lastOffset / 4 ≤ budget ^ 2 := by
    rw [div_eq_mul_inv_direct] at lastPaid ⊢
    exact (Arithmetic.mul_le_mul_of_nonneg_right_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct joinedRead (normSq_nonneg _)) fourth).trans lastPaid
  have mixedProduct : normSq firstOffset * normSq lastOffset / 4 ≤ budget ^ 2 := by
    rw [div_eq_mul_inv_direct] at mixedPaid ⊢
    exact (Arithmetic.mul_le_mul_of_nonneg_right_direct
      (Arithmetic.mul_le_mul_direct startRead joinedRead (normSq_nonneg _) ((normSq_nonneg _).trans startRead))
       fourth).trans mixedPaid
  have expanded := crossEnergy_sub_budget_le_add_add baseStart baseFinish firstOffset lastOffset
    budget budget budget budgetNonnegative budgetNonnegative budgetNonnegative firstProduct lastProduct mixedProduct
  have startSame : baseStart + firstOffset = firstInverse := by dsimp only [firstOffset]; ring1
  have finishSame : baseFinish + lastOffset = lastInverse := by dsimp only [lastOffset]; ring1
  rw [startSame, finishSame] at expanded
  have budgets : budget + budget + budget ≤ margin := by
    have quarter : (4 : Rational) * (4 : Rational)⁻¹ = 1 := by decide
    have known := (Arithmetic.add_le_add_direct marginPositive.le (Rat.Fraction.Order.Basic.le_refl (3 * margin)))
    have byFour : (3 : Rational) * margin ≤ 4 * margin := by
      calc
        3 * margin = 0 + 3 * margin := by ring1
        _ ≤ margin + 3 * margin := known
        _ = 4 * margin := by ring1
    calc
      _ = (3 * margin) * (4 : Rational)⁻¹ := by
        dsimp only [budget]
        rw [div_eq_mul_inv_direct]
        ring1
      _ ≤ (4 * margin) * (4 : Rational)⁻¹ := Arithmetic.mul_le_mul_of_nonneg_right_direct byFour fourth
      _ = margin * (4 * (4 : Rational)⁻¹) := by ring1
      _ = margin := by rw [quarter, mul_one_direct]
  have leading : margin ≤ crossEnergy firstInverse lastInverse := by
    have paid := Arithmetic.sub_le_sub_direct sourceLeading budgets
    exact (show margin = 2 * margin - margin by ring1).trans_le (paid.trans expanded)
  have nonzero : first ≠ 0 := fun zero => (positive.trans_le firstLower).ne' (normSq_eq_zero.mpr zero)
  have remainder := normSq_inversePower_remainder_le degree box positive successorInside firstInside
    successorLower firstLower
  have paid := (Arithmetic.mul_le_mul_of_nonneg_left_direct remainder (normSq_nonneg firstInverse))
  have residual := (Arithmetic.mul_le_mul_of_nonneg_right_direct paid fourth).trans_lt
    ((div_eq_mul_inv_direct _ _).symm.trans_lt tangentPaid)
  exact crossEnergy_pos_of_inversePower_payment degree.value first successor nonzero marginPositive leading
    ((div_eq_mul_inv_direct _ _).trans_lt residual)

end Purelib.Integration.Energy.AffineTriangle
