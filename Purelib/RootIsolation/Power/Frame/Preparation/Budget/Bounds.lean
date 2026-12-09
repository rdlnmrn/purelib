module

public import Purelib.RootIsolation.Power.Frame.Preparation.Budget
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Taylor
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Fraction

public section

namespace Purelib.RootIsolation.Power.Frame.Preparation.Budget

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_zero)

variable {lowerBound ceiling : Fraction.Rational} {degree : Nat.Positive.RootDegree}

/-- The original common boundary margin is bounded by its same retained squared preparation radius.

The positive dominance gap is at most the squared radius because the
clipped margin is at most one. The retained derivative-majorant floor
makes the original denominator at least that same squared radius.
-/
theorem bound_le_radius_sq (budget : Budget lowerBound ceiling degree) : budget.bound ≤ budget.radius ^ 2 := by
  let square := budget.radius ^ 2
  let gap := margin budget.lower * square - 36 * budget.taylor * square ^ 2
  let denominator := 4 * (2 * budget.derivative * square)
  have squarePositive : 0 < square := Order.Arithmetic.pow_pos_direct budget.radius_positive 2
  have twoPositive : (0 : Fraction.Rational) < 2 :=
    Fraction.Cast.Order.natCast_pos_direct (n := 2) (by decide)
  have fourPositive : (0 : Fraction.Rational) < 4 :=
    Fraction.Cast.Order.natCast_pos_direct (n := 4) (by decide)
  have denominatorPositive : 0 < denominator := Order.Arithmetic.mul_pos_direct fourPositive
    (Order.Arithmetic.mul_pos_direct
      (Order.Arithmetic.mul_pos_direct twoPositive budget.derivative_positive) squarePositive)
  have marginCap : margin budget.lower ≤ 1 := (Fraction.Order.Basic.min_le_left _ _).trans (by decide)
  have derivativeFloor : (1 : Fraction.Rational) ≤ budget.derivative := by
    rewrite [budget.derivative_eq]
    exact Fraction.Order.Basic.le_max_left _ _
  have gapUpper : gap ≤ margin budget.lower * square :=
    (Order.Arithmetic.sub_le_sub_direct (Fraction.Order.Basic.le_refl _)
      (Order.Arithmetic.mul_nonneg_direct
        (Order.Arithmetic.mul_nonneg_direct
          (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le 36)) budget.taylor_positive.1)
        (Order.Arithmetic.sq_nonneg_direct square))).trans_eq (by ring1)
  have gapLeSquare : gap ≤ square := Fraction.Order.Basic.le_trans _ _ _ gapUpper
    ((Order.Arithmetic.mul_le_mul_of_nonneg_right_direct marginCap squarePositive.1).trans_eq
      (Fraction.Field.one_mul square))
  have coefficientFloor : (1 : Fraction.Rational) ≤ 4 * (2 * budget.derivative) := by
    calc
      (1 : Fraction.Rational) ≤ 8 := Fraction.Cast.Order.natCast_le_direct (m := 1) (n := 8) (by decide)
      _ = 4 * (2 * 1) := by ring1
      _ ≤ 4 * (2 * budget.derivative) :=
        Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
          (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct derivativeFloor twoPositive.1) fourPositive.1
  have denominatorFloor : square ≤ denominator :=
    ((Fraction.Field.one_mul square).symm.trans_le
      (Order.Arithmetic.mul_le_mul_of_nonneg_right_direct coefficientFloor squarePositive.1)).trans_eq
        (show (4 * (2 * budget.derivative)) * square = denominator by ring1)
  have numeratorBound : gap ^ 2 ≤ square * denominator := Fraction.Order.Basic.le_trans _ _ _
    (Order.Arithmetic.pow_le_pow_direct budget.dominance_positive.1 gapLeSquare 2)
    ((show square ^ 2 = square * square by ring1).trans_le
      (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct denominatorFloor squarePositive.1))
  exact budget.bound_eq.trans_le ((Fraction.Order.Field.div_le_iff_pos denominatorPositive).mpr numeratorBound)

/-- The same retained positive floor proves that an admitted actual parameter is nonzero. -/
theorem parameter_ne_zero (budget : Budget lowerBound ceiling degree) (parameter : Canonical)
    (lower : lowerBound ≤ normSq parameter) : parameter ≠ 0 := by
  have positive := budget.lower_positive.trans_le (budget.lower_eq.trans_le lower)
  intro zero
  have reading : normSq parameter = 0 :=
    (congrArg normSq zero).trans normSq_zero
  have impossible : (0 : Fraction.Rational) < 0 :=
    Eq.mp (congrArg (fun value : Fraction.Rational => 0 < value) reading) positive
  exact impossible.2 (Fraction.Order.Basic.le_refl _)

/-- The original cached radius pays two thousand forty-eight times its length from the same admitted quadrance floor.

The radius's retained linear Taylor cap and the coefficient floor one
first pay five hundred twelve radii from the clipped margin. The same
margin's lower-bound cap then pays the displayed original scalar floor.
-/
theorem radius_mul_2048_le_lower (budget : Budget lowerBound ceiling degree) :
    2048 * budget.radius ≤ budget.lower := by
  have fourPositive : (0 : Fraction.Rational) < 4 :=
    Fraction.Cast.Order.natCast_pos_direct (n := 4) (by decide)
  have eightPositive : (0 : Fraction.Rational) < 8 :=
    Fraction.Cast.Order.natCast_pos_direct (n := 8) (by decide)
  have sixtyFourPositive : (0 : Fraction.Rational) < 64 :=
    Fraction.Cast.Order.natCast_pos_direct (n := 64) (by decide)
  have taylorFloor : (1 : Fraction.Rational) ≤ budget.taylor := by
    rewrite [budget.taylor_eq]
    exact Fraction.Order.Basic.le_max_left _ _
  have radiusCap : budget.radius ≤ (margin budget.lower / (8 * budget.taylor)) / 64 := by
    rewrite [budget.radius_eq]
    exact Fraction.Order.Basic.min_le_right _ _
  have paidSixtyFour : budget.radius * 64 ≤ margin budget.lower / (8 * budget.taylor) :=
    (Fraction.Order.Field.le_div_iff_pos sixtyFourPositive).mp radiusCap
  have fullPaid : (budget.radius * 64) * (8 * budget.taylor) ≤ margin budget.lower :=
    (Fraction.Order.Field.le_div_iff_pos
      (Order.Arithmetic.mul_pos_direct eightPositive budget.taylor_positive)).mp paidSixtyFour
  have linearPaid : 512 * budget.radius ≤ margin budget.lower := by
    calc
      512 * budget.radius = (budget.radius * 64) * (8 * 1) := by ring1
      _ ≤ (budget.radius * 64) * (8 * budget.taylor) :=
        Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
          (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct taylorFloor eightPositive.1)
          (Order.Arithmetic.mul_nonneg_direct budget.radius_positive.1 sixtyFourPositive.1)
      _ ≤ margin budget.lower := fullPaid
  have marginPaid : margin budget.lower * 4 ≤ budget.lower :=
    (Fraction.Order.Field.le_div_iff_pos fourPositive).mp (Fraction.Order.Basic.min_le_right _ _)
  exact (show 2048 * budget.radius = (512 * budget.radius) * 4 by ring1).trans_le
    (Fraction.Order.Basic.le_trans _ _ _
      (Order.Arithmetic.mul_le_mul_of_nonneg_right_direct linearPaid fourPositive.1) marginPaid)

end Purelib.RootIsolation.Power.Frame.Preparation.Budget
