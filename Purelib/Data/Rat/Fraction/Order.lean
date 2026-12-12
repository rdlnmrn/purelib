module
import Purelib.Data.Rat.Fraction.Arithmetic
public import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring

import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Cast.Order
public import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field

import Purelib.Data.Nat.Order

open scoped Purelib.Data.Nat

public section

namespace Purelib.Data.Rat.Fraction.Order

open Purelib.Data.Rat

/-- The sum of two quarters of a rational is half of that rational. -/
public theorem quarter_add_quarter_eq_half (target : Rational) :
    target / 4 + target / 4 = target / 2 := by
  apply Field.mul_right_cancel_of_ne
    (show (4 : Rational) ≠ 0 by decide)
  calc
    (target / 4 + target / 4) * 4 =
        (target / 4) * 4 + (target / 4) * 4 := by rw [add_mul]
    _ = target + target := by
      rw [show target / 4 * 4 = target from
        Field.div_mul_cancel_of_ne target 4 (by decide)]
    _ = target * 2 := by ring1
    _ = ((target / 2) * 2) * 2 := by
      rw [show target / 2 * 2 = target from
        Field.div_mul_cancel_of_ne target 2 (by decide)]
    _ = (target / 2) * (2 * 2) :=
      Field.mul_assoc (target / 2) 2 2
    _ = (target / 2) * 4 := by
      rw [show (2 : Rational) * 2 = 4 by decide]

/-- Twice one quarter of a rational is half of that rational. -/
public theorem two_mul_quarter_eq_half (target : Rational) :
    2 * (target / 4) = target / 2 := by
  calc
    2 * (target / 4) = target / 4 + target / 4 := by ring1
    _ = target / 2 := quarter_add_quarter_eq_half target

/-- A nonnegative rational is at most twice its sum with any nonnegative rational. -/
public theorem le_twice_sum_of_nonneg
    (left right : Rational) (leftNonnegative : 0 ≤ left)
    (rightNonnegative : 0 ≤ right) :
    left ≤ 2 * (left + right) := by
  have sumNonnegative : 0 ≤ left + right :=
    add_nonneg leftNonnegative rightNonnegative
  calc
    left ≤ left + right := le_add_of_nonneg_right rightNonnegative
    _ = 1 * (left + right) :=
      (_root_.one_mul _).symm
    _ ≤ 2 * (left + right) :=
      Arithmetic.mul_le_mul_of_nonneg_right_direct
        (by decide) sumNonnegative

/-- Successive division by two fixed positive rational denominators preserves weak comparison. -/
public theorem div_div_le_div_div_of_le
    {left right firstDenominator secondDenominator : Rational}
    (order : left ≤ right)
    (firstPositive : 0 < firstDenominator)
    (secondPositive : 0 < secondDenominator) :
    (left / firstDenominator) / secondDenominator ≤
      (right / firstDenominator) / secondDenominator := by
  change (left * firstDenominator⁻¹) * secondDenominator⁻¹ ≤
    (right * firstDenominator⁻¹) * secondDenominator⁻¹
  exact Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Arithmetic.mul_le_mul_of_nonneg_right_direct order
      (Field.inv_pos_direct firstPositive).le)
    (Field.inv_pos_direct secondPositive).le

end Purelib.Data.Rat.Fraction.Order

/-!
# Finite monodromy for `Z^d - w`

This file specializes finite owner monodromy to the displayed power family.
The first layer records the exact off-zero Bézout identity.  It is uniform in
the displayed positive degree and uses only finite dense-polynomial
calculations:

`-w⁻¹ (Z^d-w) + (w⁻¹ d⁻¹ Z) (Z^d-w)' = 1`.

The later layers use that identity to carry every owner around one explicit
rational circuit of the parameter and to calculate the resulting finite
permutation.
-/

namespace Purelib.Data.Rat.Fraction.Order

open Purelib.Data.Rat in
/-- One over 128 is at most one over 32 in the canonical rational order. -/
theorem one_over_one_twenty_eight_le_one_over_thirty_two :
    (1 / 128 : Rational) ≤ 1 / 32 := by
  have denominatorPositive : (0 : Rational) < 128 :=
    Cast.Order.natCast_pos_direct (n := 128) (by decide)
  apply (Field.div_le_iff_pos denominatorPositive).2
  have thirtyTwoNonzero : (32 : Rational) ≠ 0 :=
    (Cast.Order.natCast_pos_direct
      (n := 32) (by decide)).ne'
  have inverseThirtyTwo : (1 / 32 : Rational) * 32 = 1 :=
    Field.div_mul_cancel_of_ne 1 32 thirtyTwoNonzero
  calc
    (1 : Rational) ≤ 4 := by decide
    _ = 1 * 4 := by ring1
    _ = ((1 / 32 : Rational) * 32) * 4 := by rw [inverseThirtyTwo]
    _ = (1 / 32 : Rational) * 128 := by ring1
end Purelib.Data.Rat.Fraction.Order

namespace Purelib.Data.Rat.Fraction.Order

open Purelib.Data.Rat in
/-- One over 32 is at most one quarter in the canonical rational order. -/
theorem one_over_thirty_two_le_one_over_four :
    (1 / 32 : Rational) ≤ 1 / 4 := by
  have denominatorPositive : (0 : Rational) < 32 :=
    Cast.Order.natCast_pos_direct (n := 32) (by decide)
  apply (Field.div_le_iff_pos denominatorPositive).2
  have fourNonzero : (4 : Rational) ≠ 0 :=
    (Cast.Order.natCast_pos_direct
      (n := 4) (by decide)).ne'
  have inverseFour : (1 / 4 : Rational) * 4 = 1 :=
    Field.div_mul_cancel_of_ne 1 4 fourNonzero
  calc
    (1 : Rational) ≤ 8 := by decide
    _ = 1 * 8 := by ring1
    _ = ((1 / 4 : Rational) * 4) * 8 := by rw [inverseFour]
    _ = (1 / 4 : Rational) * 32 := by ring1
end Purelib.Data.Rat.Fraction.Order

namespace Purelib.Data.Rat.Fraction.Order

open Purelib.Data.Rat in
/-- Twice the sum of two one-over-32 terms is one eighth. -/
theorem twice_two_thirty_seconds_eq_eighth :
    2 * ((1 / 32 : Rational) + 1 / 32) = 1 / 8 := by
  have eightNonzero : (8 : Rational) ≠ 0 :=
    (Cast.Order.natCast_pos_direct
      (n := 8) (by decide)).ne'
  have inverseEighth : (8 : Rational) * (1 / 8) = 1 := by
    calc
      (8 : Rational) * (1 / 8) = (1 / 8) * 8 := by ring1
      _ = 1 := Field.div_mul_cancel_of_ne
        1 8 eightNonzero
  have thirtyTwoNonzero : (32 : Rational) ≠ 0 :=
    (Cast.Order.natCast_pos_direct
      (n := 32) (by decide)).ne'
  have inverseThirtyTwo : (1 / 32 : Rational) * 32 = 1 :=
    Field.div_mul_cancel_of_ne 1 32 thirtyTwoNonzero
  have thirtySecond : (1 / 32 : Rational) =
      2 * (1 / 8 : Rational) ^ 2 := by
    apply Field.mul_right_cancel_of_ne thirtyTwoNonzero
    calc
      (1 / 32 : Rational) * 32 = 1 := inverseThirtyTwo
      _ = (8 * (1 / 8 : Rational)) *
          (8 * (1 / 8 : Rational)) := by rw [inverseEighth]; ring1
      _ = (2 * (1 / 8 : Rational) ^ 2) * 32 := by ring1
  rw [thirtySecond]
  calc
    2 * (2 * (1 / 8 : Rational) ^ 2 +
        2 * (1 / 8 : Rational) ^ 2) =
      (8 * (1 / 8 : Rational)) * (1 / 8 : Rational) := by ring1
    _ = 1 * (1 / 8 : Rational) := by rw [inverseEighth]
    _ = 1 / 8 := by ring1
end Purelib.Data.Rat.Fraction.Order

namespace Purelib.Approximation.Gaussian.Sequence.Geometric.Channel
section Channel

open Purelib.Data.Rat in
/-- Adding a nonnegative rational gives an upper bound for the left summand. -/
private theorem left_le_sum (left right :
  Fraction.Rational)
    (rightNonnegative : 0 ≤ right) : left ≤ left + right :=
  le_add_of_nonneg_right rightNonnegative
end Channel

end Purelib.Approximation.Gaussian.Sequence.Geometric.Channel

namespace Purelib.Approximation.Gaussian.Sequence.Geometric.Channel
section Channel

open Purelib.Data.Rat in
/-- Adding a nonnegative left rational gives an upper bound for the right summand. -/
private theorem right_le_sum (left right :
  Fraction.Rational)
    (leftNonnegative : 0 ≤ left) : right ≤ left + right :=
  le_add_of_nonneg_left leftNonnegative
end Channel

end Purelib.Approximation.Gaussian.Sequence.Geometric.Channel

section Purelib.CCL.Measure

end Purelib.CCL.Measure

section Purelib.CCL.Measure

section PrefixFamilyProcess

end PrefixFamilyProcess

end Purelib.CCL.Measure

section Purelib.CCL.Measure

end Purelib.CCL.Measure

section Purelib.CCL.Measure

section PrefixFamilyProcess

end PrefixFamilyProcess

end Purelib.CCL.Measure

section Purelib.CCL.Measure

section PrefixFamilyProcess

end PrefixFamilyProcess

end Purelib.CCL.Measure

section Purelib.CCL.Measure

section PrefixFamilyProcess

end PrefixFamilyProcess

end Purelib.CCL.Measure

section Purelib.CCL.Measure

end Purelib.CCL.Measure

section Purelib.CCL.Measure

end Purelib.CCL.Measure

section Purelib.CCL.Measure

end Purelib.CCL.Measure

section Purelib.CCL.Progressive.QuadraticTrace
section Trace

end Trace

end Purelib.CCL.Progressive.QuadraticTrace

namespace Purelib.Data.Rat.Fraction.Order

open Purelib.Data.Rat in
/-- The sum of two nonnegative rationals is nonnegative. -/
public theorem add_nonnegative
    {left right : Rational} (leftNonnegative : 0 ≤ left)
    (rightNonnegative : 0 ≤ right) : 0 ≤ left + right := by
  calc
    0 = 0 + 0 := by ring1
    _ ≤ left + right :=
      Arithmetic.add_le_add_direct leftNonnegative
        rightNonnegative

end Purelib.Data.Rat.Fraction.Order

namespace Purelib.Data.Rat.Fraction.Order

section TriangleSpreadRules

open Purelib.Data.Rat in
/-- A strictly positive rational is nonzero. -/
theorem rational_ne_zero_of_positive {value : Rational}
    (positive : 0 < value) : value ≠ 0 := by
  intro valueZero
  apply positive.2
  rw [valueZero]
end TriangleSpreadRules
end Purelib.Data.Rat.Fraction.Order

namespace Purelib.Data.Rat.Fraction

open Purelib.Data.Rat in
/-- The sum of two halves of a rational is the original rational. -/
public theorem half_add_half (epsilon : Rational) :
    epsilon / 2 + epsilon / 2 = epsilon := by
  calc
    epsilon / 2 + epsilon / 2 = (epsilon / 2) * 2 := by ring1
    _ = epsilon :=
      Field.div_mul_cancel_of_ne epsilon 2 (by decide)

end Purelib.Data.Rat.Fraction

namespace Purelib.Data.Rat.Fraction

open Purelib.Data.Rat in
/-- Half of a positive rational is positive. -/
public theorem half_positive {epsilon : Rational} (positive : 0 < epsilon) :
    0 < epsilon / 2 :=
  Fraction.Order.Field.div_pos_direct positive (by decide)

end Purelib.Data.Rat.Fraction

namespace Purelib.Data.Rat.Fraction

open Purelib.Data.Rat in
/-- For two rationals summing to one, a lower bound on the right complement gives the strict upper bound on the left. -/
theorem left_lt_of_add_eq_one_of_one_sub_lt_right
    (left right level : Rational) (sum : left + right = 1)
    (rightLarge : 1 - level < right) : left < level := by
  calc
    left = 1 - right := by
      rw [← sum]
      ring1
    _ < 1 - (1 - level) :=
      Fraction.Order.Arithmetic.sub_lt_sub_left_direct rightLarge 1
    _ = level := by ring1
end Purelib.Data.Rat.Fraction

namespace Purelib.Data.Rat.Fraction

open Purelib in
open Purelib.Data.Rat in
/-- One quarter of a positive rational is strictly smaller than half of it. -/
public theorem quarter_lt_half {target : Rational} (positive : 0 < target) :
    target / 4 < target / 2 := by
  have quarterPositive : (0 : Rational) < target / 4 :=
    Fraction.Order.Field.div_pos_direct positive (by decide)
  calc
    target / 4 = target / 4 + 0 := by ring1
    _ < target / 4 + target / 4 :=
      Fraction.Order.Arithmetic.add_lt_add_left_direct quarterPositive _
    _ = target / 2 := Order.quarter_add_quarter_eq_half target

end Purelib.Data.Rat.Fraction

section Purelib.Measure

section Distribution

end Distribution

end Purelib.Measure

section Purelib.Measure

section PointwiseEnclosureProcess

end PointwiseEnclosureProcess

end Purelib.Measure

section Purelib.Curves.Hyperelliptic.Integration.Positivity

end Purelib.Curves.Hyperelliptic.Integration.Positivity

end
