module

public import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Tactic.Ring

/-! # Absolute residual allowance for a signed branch pullback step -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.Cap.FixedSlopeSupport

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Field
  (div_eq_mul_inv_direct div_mul_cancel_of_ne mul_one_direct one_mul zero_mul_direct)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Geometric.QuarterRadius
  (quarterRadius quarterRadius_antitone quarterRadius_eq_mul_pow quarterRadius_nonneg)
open Purelib.Approximation.Rational.Geometric.Search (Selection)

/-- A positive bound for the ordinary coefficient multiplying the measured chord residual. -/
@[expose] public def residualCoefficient (ordinaryBound : Rational) : Rational := max 1 (8 * ordinaryBound)

/-- A positive scale for the two paid inverse readings when their common quarter radius is at most one. -/
@[expose] public def readingResidualScale (inverseFactor margin : Rational) : Rational :=
  max 1 ((2 * 128 * 4) * max 0 inverseFactor + 32 / margin)

/-- The equal allowance for each of the two original exact-base observations of a step. -/
@[expose] public def stepBaseAllowance (ordinaryBound target : Rational) : Rational :=
  target / (16 * residualCoefficient ordinaryBound)

/-- The original positive residual request pays a positive target at either endpoint. -/
public theorem stepBaseAllowance_positive (ordinaryBound : Rational) {target : Rational} (positive : 0 < target) :
    0 < stepBaseAllowance ordinaryBound target :=
  Field.div_pos_direct positive (Arithmetic.mul_pos_direct (by decide)
    ((show (0 : Rational) < 1 by decide).trans_le (Basic.le_max_left _ _)))

/-- Choose a common inverse reading floor to spend the remaining half of the absolute residual request. -/
public def prepareStepResidual (ordinaryBound inverseFactor margin target : Rational) (floor : Nat)
    (positive : 0 < target) :
    Selection (residualCoefficient ordinaryBound * readingResidualScale inverseFactor margin) floor (target / 2) :=
  Selection.build _ (Arithmetic.mul_nonneg_direct ((show (0 : Rational) ≤ 1 by decide).trans (Basic.le_max_left _ _))
    ((show (0 : Rational) ≤ 1 by decide).trans (Basic.le_max_left _ _))) floor _
    (Field.div_pos_direct positive (by decide))

/-- Both common inverse readings and both exact-base comparisons pay the measured chord's absolute residual. -/
public theorem stepResidual_lt {ordinaryBound inverseFactor margin target : Rational} {floor stage : Nat}
    (ordinaryNonnegative : 0 ≤ ordinaryBound)
    (paid : Selection (residualCoefficient ordinaryBound * readingResidualScale inverseFactor margin)
      floor (target / 2)) (later : paid.stage ≤ stage) :
    let q := quarterRadius 1 stage
    let base := stepBaseAllowance ordinaryBound target
    8 * ordinaryBound * (2 * (128 * inverseFactor * (q + q) ^ 2 + 8 * (q + q) / margin) +
      4 * (base + base)) < target := by
  intro q base
  let bound := residualCoefficient ordinaryBound
  let scale := readingResidualScale inverseFactor margin
  let inverseUpper := max 0 inverseFactor
  have qNonnegative := quarterRadius_nonneg
    (show (0 : Rational) ≤ 1 by decide) stage
  have qAtMostOne : q ≤ 1 := (quarterRadius_antitone (by decide) (Nat.zero_le stage)).trans_eq (by decide)
  have qSquare := Arithmetic.mul_le_mul_of_nonneg_left_direct qAtMostOne qNonnegative
  have squareBound : q ^ 2 ≤ q := (show q ^ 2 = q * q by ring1).trans_le
    (qSquare.trans_eq (mul_one_direct q))
  have inversePaid : inverseFactor * q ^ 2 ≤ inverseUpper * q :=
    Arithmetic.mul_le_mul_direct (Basic.le_max_right _ _) squareBound (Arithmetic.sq_nonneg_direct _)
      (Basic.le_max_left _ _)
  have c128 : 0 ≤ (128 : Rational) := by
    change (0 : Rational) ≤ ((128 : Nat) : Rational)
    rw [Purelib.Data.Rat.Fraction.Cast.natCast_eq_fromInt 128]
    decide +kernel
  have scaled : (2 * 128 * 4) * (inverseFactor * q ^ 2) ≤ (2 * 128 * 4) * (inverseUpper * q) :=
    Arithmetic.mul_le_mul_of_nonneg_left_direct inversePaid (Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct (by decide) c128) (by decide))
  have qBound : (2 * 128 * 4) * (inverseUpper * q) + (32 / margin) * q ≤ scale * q :=
    (show (2 * 128 * 4) * (inverseUpper * q) + (32 / margin) * q =
      ((2 * 128 * 4) * inverseUpper + 32 / margin) * q by ring1).trans_le
      (Arithmetic.mul_le_mul_of_nonneg_right_direct (Basic.le_max_right _ _) qNonnegative)
  have read : 2 * (128 * inverseFactor * (q + q) ^ 2 + 8 * (q + q) / margin) +
      4 * (base + base) = (2 * 128 * 4) * (inverseFactor * q ^ 2) + (32 / margin) * q + 8 * base := by
    rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
    ring1
  have residualBound := read.trans_le (Arithmetic.add_le_add_right_direct
    ((Arithmetic.add_le_add_right_direct scaled ((32 / margin) * q)).trans qBound) (8 * base))
  have factorNonnegative : 0 ≤ 8 * ordinaryBound := Arithmetic.mul_nonneg_direct (by decide) ordinaryNonnegative
  have paidBound := Arithmetic.mul_le_mul_of_nonneg_left_direct residualBound factorNonnegative
  have positive : 0 < target := by
    have paidPositive := (Field.lt_div_iff_pos (by decide : (0 : Rational) < 2)).mp paid.targetPositive
    rwa [zero_mul_direct] at paidPositive
  have baseNonnegative := (stepBaseAllowance_positive ordinaryBound positive).le
  have scaleNonnegative : 0 ≤ scale := (show (0 : Rational) ≤ 1 by decide).trans (Basic.le_max_left _ _)
  have sumNonnegative : 0 ≤ scale * q + 8 * base :=
    (show (0 : Rational) = 0 + 0 from rfl).trans_le
      (Arithmetic.add_le_add_direct (Arithmetic.mul_nonneg_direct scaleNonnegative qNonnegative)
        (Arithmetic.mul_nonneg_direct (by decide) baseNonnegative))
  have toBound := Arithmetic.mul_le_mul_of_nonneg_right_direct (Basic.le_max_right (1 : Rational) (8 * ordinaryBound))
    sumNonnegative
  have qRead : (bound * scale) * q = quarterRadius (bound * scale) stage := by
    dsimp only [q]
    rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, one_mul]
  have boundPositive : 0 < bound := (show (0 : Rational) < 1 by decide).trans_le (Basic.le_max_left _ _)
  have denominatorPositive := Arithmetic.mul_pos_direct (show (0 : Rational) < 16 by decide) boundPositive
  have basePaid : bound * (8 * base) = target / 2 := by
    have twice : (bound * (8 * base)) * 2 = target :=
      (show (bound * (8 * base)) * 2 = base * (16 * bound) by ring1).trans
        (div_mul_cancel_of_ne target _ denominatorPositive.ne')
    have cancel := div_mul_cancel_of_ne target 2 (by decide)
    exact Basic.le_antisymm _ _
      (Arithmetic.le_of_mul_le_mul_right_direct (twice.trans cancel.symm).le (by decide))
      (Arithmetic.le_of_mul_le_mul_right_direct (cancel.trans twice.symm).le (by decide))
  have readBound : bound * (scale * q + 8 * base) = quarterRadius (bound * scale) stage + target / 2 :=
    (show bound * (scale * q + 8 * base) = (bound * scale) * q + bound * (8 * base) by ring1).trans
      (congrArg₂ (· + ·) qRead basePaid)
  have total : target / 2 + target / 2 = target :=
    (show target / 2 + target / 2 = (target / 2) * 2 by ring1).trans
      (div_mul_cancel_of_ne target 2 (by decide))
  exact (paidBound.trans toBound).trans_lt (readBound.trans_lt
    ((Arithmetic.add_lt_add_right_direct (paid.later_accurate later) (target / 2)).trans_eq total))

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.Cap.FixedSlopeSupport
