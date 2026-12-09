module

import Purelib.Data.Rat.Fraction
import Purelib.Data.Nat.Subtraction
public import Purelib.Data.Rat.Fraction.Field
public import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Fraction.Order

/-!
# Scalar bounds for positive rational powers

Finite positive exponents retain predecessor powers and compare the original
nonnegative rational with its displayed power bounds.
-/

open Purelib.Data.Rat
open Purelib.Data.Nat

namespace Purelib.Data.Rat.Fraction.Power.Order

/-- A strict comparison of nonnegative bases remains strict at every positive power. -/
private theorem pow_succ_lt {left right : Rational} (nonnegative : 0 ≤ left) (strict : left < right) :
    (preceding : Nat) → left ^ (preceding + 1) < right ^ (preceding + 1)
  | 0 => by rw [pow_one, pow_one]; exact strict
  | preceding + 1 => by
      calc
        left ^ (preceding + 1 + 1) = left ^ (preceding + 1) * left := pow_succ _ _
        _ ≤ left ^ (preceding + 1) * right := Arithmetic.mul_le_mul_of_nonneg_left_direct strict.le
          (Arithmetic.pow_nonneg_direct nonnegative (preceding + 1))
        _ < right ^ (preceding + 1) * right :=
          Arithmetic.mul_lt_mul_of_pos_right_direct (pow_succ_lt nonnegative strict preceding)
            (nonnegative.trans_lt strict)
        _ = right ^ (preceding + 1 + 1) := (pow_succ _ _).symm

/-- A comparison of positive powers bounds the original base by the same nonnegative upper base.

The exponent is positive and the proposed upper base is nonnegative. If
the original base were larger, direct strict multiplication would reverse
the supplied power comparison. No root extraction is required.
-/
public theorem le_of_pow_le_pow {left right : Rational} {exponent : Nat}
    (nonnegative : 0 ≤ right) (positive : 0 < exponent) (powers : left ^ exponent ≤ right ^ exponent) :
    left ≤ right := by
  by_cases bounded : left ≤ right
  · exact bounded
  · have strict : right < left := Arithmetic.lt_of_not_ge_direct bounded
    obtain ⟨preceding, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
    exact (not_lt_of_ge powers (pow_succ_lt nonnegative strict preceding)).elim

/-- A lower bound on a positive power also bounds the predecessor power after capping the bound at one.

For a nonnegative value at most one, deleting its last factor increases the
power. For a value at least one, every predecessor power is at least one.
The displayed exponent remains positive, including the exponent-one case.
-/
public theorem min_one_le_power_predecessor
    {value lower : Rational} {exponent : Nat}
    (exponentPositive : 0 < exponent) (lowerLePower : lower ≤ value ^ exponent)
    (nonnegative : 0 ≤ value) : min 1 lower ≤ value ^ (exponent - 1) := by
  have predecessorSplit : exponent - 1 + 1 = exponent :=
    (Nat.add_comm _ _).trans (Subtraction.add_sub_of_le exponentPositive)
  by_cases atMostOne : value ≤ 1
  · have powerLePredecessor : value ^ exponent ≤ value ^ (exponent - 1) := by
      calc
        value ^ exponent = value ^ (exponent - 1 + 1) := congrArg (fun n => value ^ n) predecessorSplit.symm
        _ = value ^ (exponent - 1) * value := by rw [pow_succ]
        _ ≤ value ^ (exponent - 1) * 1 :=
          Arithmetic.mul_le_mul_of_nonneg_left_direct atMostOne
            (Arithmetic.pow_nonneg_direct nonnegative _)
        _ = value ^ (exponent - 1) := Field.mul_one_direct _
    exact (Basic.min_le_right _ _).trans (lowerLePower.trans powerLePredecessor)
  · have oneLe : (1 : Rational) ≤ value :=
      (Arithmetic.lt_of_not_ge_direct atMostOne).le
    have powered := Arithmetic.pow_le_pow_direct
      (show (0 : Rational) ≤ 1 by decide) oneLe (exponent - 1)
    rewrite [one_pow] at powered
    exact (Basic.min_le_left _ _).trans powered

/-- A quarter lower bound on a positive power implies an eighth lower bound on the predecessor power.

The retained positive exponent reconstructs its predecessor by bounded natural subtraction, and scalar power comparison
preserves the stated eighth bound. -/
public theorem one_eighth_le_power_predecessor
    {value : Rational} {exponent : Nat}
    (exponentPositive : 0 < exponent)
    (quarterLePower : (1 / 4 : Rational) ≤ value ^ exponent)
    (nonnegative : 0 ≤ value) :
    (1 / 8 : Rational) ≤ value ^ (exponent - 1) :=
  (show (1 / 8 : Rational) ≤ min 1 (1 / 4 : Rational) by decide).trans
    (min_one_le_power_predecessor exponentPositive quarterLePower nonnegative)

/-- The bound one at most twice the sum of a rational and one quarter forces that rational to be at least one quarter.
-/
public theorem one_fourth_le_of_unit_triangle
    {powerNorm : Rational}
    (bounded : (1 : Rational) ≤
      2 * (powerNorm + (1 / 4 : Rational))) :
    (1 / 4 : Rational) ≤ powerNorm := by
  have halfLe : (1 / 2 : Rational) ≤ powerNorm + 1 / 4 := by
    have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct bounded
      (show (0 : Rational) ≤ 1 / 2 by decide)
    calc
      (1 / 2 : Rational) = 1 / 2 * 1 := by decide
      _ ≤ 1 / 2 * (2 * (powerNorm + (1 / 4 : Rational))) := scaled
      _ = ((1 / 2 : Rational) * 2) * (powerNorm + 1 / 4) := by ring1
      _ = 1 * (powerNorm + 1 / 4) := congrArg (· * _) (by decide)
      _ = powerNorm + 1 / 4 := by ring1
  have shifted := Arithmetic.sub_le_sub_right_direct
    halfLe (1 / 4 : Rational)
  calc
    (1 / 4 : Rational) = 1 / 2 - 1 / 4 := by decide
    _ ≤ (powerNorm + 1 / 4) - 1 / 4 := shifted
    _ = powerNorm := by ring1

/-- A positive power of a rational in the unit interval is at most that rational. -/
public theorem pow_le_self_of_nonnegative_le_one
    {value : Rational} (nonnegative : 0 ≤ value) (atMostOne : value ≤ 1)
    {exponent : Nat} (positive : 0 < exponent) : value ^ exponent ≤ value := by
  obtain ⟨preceding, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.ne_of_gt positive)
  rw [pow_succ]
  have precedingPower := Arithmetic.pow_le_pow_direct
    nonnegative atMostOne preceding
  calc
    value ^ preceding * value ≤ 1 * value :=
      Arithmetic.mul_le_mul_of_nonneg_right_direct
        (by simpa only [one_pow] using precedingPower) nonnegative
    _ = value := by ring1

/-- A nonnegative rational whose positive power is at most five halves is itself at most five halves.

The positive exponent retains its predecessor; the unit comparison then bounds the same rational by its displayed power.
-/
public theorem value_le_five_halves_of_power_le
    {value : Rational} {exponent : Nat}
    (exponentPositive : 0 < exponent) (nonnegative : 0 ≤ value)
    (powerUpper : value ^ exponent ≤ (5 / 2 : Rational)) :
    value ≤ 5 / 2 := by
  by_cases atMostOne : value ≤ 1
  · exact atMostOne.trans (by decide)
  · have oneLe : (1 : Rational) ≤ value :=
      (Arithmetic.lt_of_not_ge_direct atMostOne).le
    have predecessorOne : (1 : Rational) ≤ value ^ (exponent - 1) := by
      have powered := Arithmetic.pow_le_pow_direct
        (show (0 : Rational) ≤ 1 by decide) oneLe (exponent - 1)
      simpa only [one_pow] using powered
    have split : exponent - 1 + 1 = exponent :=
      (Nat.add_comm _ _).trans (Subtraction.add_sub_of_le exponentPositive)
    have powerSplit : value ^ exponent =
        value ^ (exponent - 1) * value := by
      calc
        value ^ exponent = value ^ (exponent - 1 + 1) := by rw [split]
        _ = value ^ (exponent - 1) * value := by rw [pow_succ]
    have valueLePower : value ≤ value ^ exponent := by
      calc
        value = value * 1 := by ring1
        _ ≤ value * value ^ (exponent - 1) :=
          Arithmetic.mul_le_mul_of_nonneg_left_direct
            predecessorOne nonnegative
        _ = value ^ (exponent - 1) * value := by ring1
        _ = value ^ exponent := powerSplit.symm
    exact valueLePower.trans powerUpper

end Purelib.Data.Rat.Fraction.Power.Order
