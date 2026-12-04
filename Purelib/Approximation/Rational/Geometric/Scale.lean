module

import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Dyadic
public import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius

open Purelib.Data.Rat

/-! # Exact scale arithmetic for quarter-radius allowances -/

public section

namespace Purelib.Approximation.Rational.Geometric.Scale

open Fraction (Rational)
open Fraction.Order

/-- A nonnegative scale is bounded by the square of one plus that scale. -/
private theorem scale_le_shifted_sq (scale : Rational) (nonnegative : 0 ≤ scale) :
    scale ≤ (scale + 1) ^ 2 := by
  have scaleLe : scale ≤ scale + 1 := (show scale = scale + 0 by ring1).trans_le
    (Arithmetic.add_le_add_direct (Basic.le_refl _) (by decide +kernel))
  have oneLe : (1 : Rational) ≤ scale + 1 := (show (1 : Rational) = 0 + 1 by ring1).trans_le
    (Arithmetic.add_le_add_direct nonnegative (Basic.le_refl _))
  have paid := Arithmetic.mul_le_mul_direct scaleLe oneLe (by decide +kernel)
    (nonnegative.trans scaleLe)
  exact (show scale = scale * 1 by ring1).trans_le (paid.trans_eq (by ring1))

/-- The same squared quarter-radius allowance pays a rational absolute dyadic allowance. -/
theorem abs_le_halfPower {scale value : Rational} (nonnegative : 0 ≤ scale)
    (depth : Nat) (paid : value ^ 2 ≤ quarterRadius scale depth) :
    Fraction.abs value ≤ (scale + 1) * (1 / 2 : Rational) ^ depth := by
  let cap := scale + 1
  have capNonneg : 0 ≤ cap := ((show (0 : Rational) = 0 + 0 by ring1).trans_le
    (Arithmetic.add_le_add_direct nonnegative (by decide +kernel)))
  have halfNonneg : 0 ≤ (1 / 2 : Rational) ^ depth := Arithmetic.pow_nonneg_direct (by decide +kernel) _
  apply Arithmetic.nonnegative_le_of_sq_le_sq (Arithmetic.mul_nonneg_direct capNonneg halfNonneg)
  rw [Bounds.Abs.abs_sq_direct]
  apply paid.trans
  rw [quarterRadius_eq_mul_pow, Fraction.Field.mul_pow_direct, Dyadic.half_pow_sq]
  exact Arithmetic.mul_le_mul_of_nonneg_right_direct (scale_le_shifted_sq scale nonnegative)
    (Arithmetic.pow_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 1 / 4) depth)

/-- Move a rational amplification of the scale-ten quarter-radius into its scale. -/
theorem amplified_quarter (factor : Fraction.Rational) (depth :
  Nat) :
    factor * quarterRadius 10 depth = quarterRadius (10 * factor) depth := by
  rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
  ring1

/-- Scaling by four exactly compensates for one additional quarter-radius stage. -/
theorem
  quarterRadius_four_mul_succ
  (scale : Fraction.Rational)
    (index : Nat) :
    quarterRadius (4 * scale) (index + 1) =
      quarterRadius scale index := by
  rw [quarterRadius_eq_mul_pow,
    quarterRadius_eq_mul_pow, pow_succ]
  have quarterFour : (4 : Fraction.Rational) * (1 / 4) = 1 := by decide
  calc
    (4 * scale) * ((1 / 4 : Fraction.Rational) ^ index * (1 / 4)) =
        (scale * (1 / 4 : Fraction.Rational) ^ index) * (4 * (1 / 4)) := by
      ring1
    _ = scale * (1 / 4 : Fraction.Rational) ^ index := by
      rw [quarterFour]
      ring1

/-- Scaling a quarter-radius scale by four scales the radius by four. -/
theorem
  quarterRadius_four_mul
  (scale : Fraction.Rational) (index : Nat) :
    quarterRadius (4 * scale) index =
      4 * quarterRadius scale index := by
  rw [quarterRadius_eq_mul_pow,
    quarterRadius_eq_mul_pow]
  ring1

/-- The quarter-radius at twice the summed scale is twice the sum of the two quarter-radii. -/
theorem quarterRadius_sum_scale (left right
  : Fraction.Rational)
    (index : Nat) :
    quarterRadius
        (2 * (left + right)) index =
      2 * (quarterRadius left index +
        quarterRadius right index) := by
  rw [quarterRadius_eq_mul_pow,
    quarterRadius_eq_mul_pow,
    quarterRadius_eq_mul_pow]
  ring1

end Purelib.Approximation.Rational.Geometric.Scale
