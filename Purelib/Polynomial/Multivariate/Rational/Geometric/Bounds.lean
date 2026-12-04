module

public import Purelib.Polynomial.Multivariate.Rational.Geometric
public import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Finite reciprocal error of original sparse geometric models

A displayed original parameter reading between zero and one half pays the
reciprocal error of its same retained finite model. The exact finite
remainder and original complement denominator determine the payment.
-/

public section

namespace Purelib.Polynomial.Multivariate.Sparse.Geometric

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order

/-- The actual original geometric model pays its reciprocal error with the scale-one finite quarter request.

The original complement has the explicit positive floor one half. Its
unchanged finite remainder bounds the actual coefficient reading; no
infinite sum or independently chosen reciprocal model is used.
-/
theorem reciprocal_error_le (parameter : Sparse Rational 2) (environment : Fin 2 → Rational) (depth : Nat)
    (lower : 0 ≤ eval environment parameter) (upper : eval environment parameter ≤ 1 / 2) :
    (1 / (1 - eval environment parameter) - eval environment (sum parameter depth)) ^ 2 ≤
      quarterRadius 1 depth := by
  let reading := eval environment parameter
  have floor : (1 / 2 : Rational) ≤ 1 - reading := by
    exact (show (1 / 2 : Rational) = 1 - 1 / 2 by decide).trans_le
      (Arithmetic.sub_le_sub_left_direct upper 1)
  have positive := (show (0 : Rational) < 1 / 2 by decide).trans_le floor
  have numeratorNonnegative := Arithmetic.pow_nonneg_direct lower (depth + 1)
  have numeratorUpper := Arithmetic.pow_le_pow_direct lower upper (depth + 1)
  have remainderNonnegative : 0 ≤ reading ^ (depth + 1) / (1 - reading) :=
    Field.div_nonneg_direct numeratorNonnegative positive.le
  have remainderUpper : reading ^ (depth + 1) / (1 - reading) ≤
      2 * (1 / 2 : Rational) ^ (depth + 1) := by
    apply (Field.div_le_iff_pos positive).mpr
    calc
      _ ≤ (1 / 2 : Rational) ^ (depth + 1) := numeratorUpper
      _ = (2 * (1 / 2 : Rational) ^ (depth + 1)) * (1 / 2) := by
        have half : (2 : Rational) * (1 / 2) = 1 := by decide
        calc
          _ = (1 / 2 : Rational) ^ (depth + 1) * 1 := (Fraction.Field.mul_one_direct _).symm
          _ = (1 / 2 : Rational) ^ (depth + 1) * (2 * (1 / 2)) := by rewrite [half]; rfl
          _ = _ := by ring1
      _ ≤ _ := Arithmetic.mul_le_mul_of_nonneg_left_direct floor
        (Arithmetic.mul_nonneg_direct (by decide) (Arithmetic.pow_nonneg_direct (by decide) (depth + 1)))
  have square := Arithmetic.pow_le_pow_direct remainderNonnegative remainderUpper 2
  rewrite [reciprocal_difference parameter environment depth positive.ne']
  calc
    _ ≤ (2 * (1 / 2 : Rational) ^ (depth + 1)) ^ 2 := square
    _ = ((1 / 2 : Rational) ^ depth) ^ 2 := by
      rewrite [pow_succ (1 / 2 : Rational) depth]
      have half : (2 : Rational) * (1 / 2) = 1 := by decide
      have factor : 2 * ((1 / 2 : Rational) ^ depth * (1 / 2)) = (1 / 2 : Rational) ^ depth := by
        calc
          _ = ((1 / 2 : Rational) ^ depth) * (2 * (1 / 2)) := by ring1
          _ = _ := by rewrite [half, Fraction.Field.mul_one_direct]; rfl
      rewrite [factor]
      rfl
    _ = ((1 / 2 : Rational) ^ 2) ^ depth := by
      rewrite [← pow_mul, Nat.mul_comm depth 2, pow_mul]
      rfl
    _ = _ := by
      rewrite [show (1 / 2 : Rational) ^ 2 = 1 / 4 by decide,
        quarterRadius_eq_mul_pow, Fraction.Field.one_mul]
      rfl

end Purelib.Polynomial.Multivariate.Sparse.Geometric
