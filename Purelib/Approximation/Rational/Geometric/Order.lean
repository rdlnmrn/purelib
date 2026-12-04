module

import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius

open Purelib.Data.Rat

/-!
# Finite stage order for quarter-radius allowances

At a nonnegative scale, advancing one finite quarter-power stage cannot increase
the original displayed radius.
-/

public section

namespace Purelib.Approximation.Rational.Geometric.Order

/-- A successor stage has no larger quarter-radius at a nonnegative scale. -/
theorem quarterRadius_succ_le (scale :
  Fraction.Rational)
    (scaleNonnegative : 0 ≤ scale) (index : Nat) :
    quarterRadius scale (index + 1) ≤
      quarterRadius scale index := by
  rw [quarterRadius_eq_mul_pow,
    quarterRadius_eq_mul_pow, pow_succ]
  calc
    scale * ((1 / 4 : Fraction.Rational) ^ index * (1 / 4)) =
        (scale * (1 / 4 : Fraction.Rational) ^ index) * (1 / 4) := by ring1
    _ ≤ (scale * (1 / 4 : Fraction.Rational) ^ index) * 1 :=
      Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct (by decide)
        (Fraction.Order.Arithmetic.mul_nonneg_direct scaleNonnegative
          (Fraction.Order.Arithmetic.pow_nonneg_direct (by decide) index))
    _ = scale * (1 / 4 : Fraction.Rational) ^ index :=
      Fraction.Field.mul_one_direct _

end Purelib.Approximation.Rational.Geometric.Order
