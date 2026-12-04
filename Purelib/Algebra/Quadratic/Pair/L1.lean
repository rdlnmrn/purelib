module

public import Purelib.Algebra.Quadratic.Pair.Basic
public import Purelib.Data.Rat.Fraction.Field
public import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Algebra.Group.Negation
import Purelib.Tactic.Ring

/-!
# Rational L1 norm of original quadratic pairs

The sum of the two retained absolute coordinates is a positive rational for
every nonzero pair. It scales by the absolute value of the original scalar,
independently of the pair's quadratic parameter.
-/

public section

namespace Purelib.Algebra.Quadratic.Pair

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order

attribute [local instance high] Purelib.Algebra.Group.Negation.subNegZeroMonoid

variable {parameter : Rational}

/-- The sum of the two original rational absolute coordinates. -/
@[expose] def l1Norm (value : Pair Rational parameter) : Rational :=
  Fraction.abs value.re + Fraction.abs value.im

/-- The original zero pair has zero L1 norm. -/
theorem l1Norm_zero : l1Norm (0 : Pair Rational parameter) = 0 := by
  change Fraction.abs (0 : Rational) + Fraction.abs 0 = 0
  rewrite [Bounds.Abs.abs_of_nonnegative (Basic.le_refl 0), zero_add]
  rfl

/-- The L1 norm of a scalar pair is the absolute value of its original scalar. -/
theorem l1Norm_scalar (value : Rational) : (scalar value : Pair Rational parameter).l1Norm = Fraction.abs value := by
  change Fraction.abs value + Fraction.abs 0 = Fraction.abs value
  rewrite [Bounds.Abs.abs_of_nonnegative (Basic.le_refl 0), add_zero]
  rfl

/-- The L1 norm of every original rational pair is nonnegative. -/
theorem l1Norm_nonneg (value : Pair Rational parameter) : 0 ≤ value.l1Norm := by
  have total := Arithmetic.add_le_add_direct (Arithmetic.abs_nonneg_direct value.re)
    (Arithmetic.abs_nonneg_direct value.im)
  rewrite [zero_add] at total
  exact total

/-- Every nonzero original rational pair has strictly positive L1 norm. -/
theorem l1Norm_pos (value : Pair Rational parameter) (nonzero : value ≠ 0) : 0 < value.l1Norm := by
  by_cases realZero : value.re = 0
  · have imaginaryNonzero : value.im ≠ 0 := by
      intro imaginaryZero
      exact nonzero (Pair.ext realZero imaginaryZero)
    exact Arithmetic.add_pos_of_nonneg_of_pos_direct (Arithmetic.abs_nonneg_direct value.re)
      (Bounds.Abs.abs_pos_direct imaginaryNonzero)
  · exact Arithmetic.add_pos_of_pos_of_nonneg_direct (Bounds.Abs.abs_pos_direct realZero)
      (Arithmetic.abs_nonneg_direct value.im)

/-- Scaling the original coordinates scales their L1 norm by the scalar's absolute value. -/
theorem l1Norm_scale (factor : Rational) (value : Pair Rational parameter) :
    (scale factor value).l1Norm = Fraction.abs factor * value.l1Norm := by
  unfold l1Norm scale
  rewrite [Bounds.Abs.abs_mul_direct, Bounds.Abs.abs_mul_direct]
  ring1

/-- A nonnegative original coordinate scale multiplies L1 norm by that same scalar. -/
theorem l1Norm_scale_of_nonneg (factor : Rational) (nonnegative : 0 ≤ factor)
    (value : Pair Rational parameter) : (scale factor value).l1Norm = factor * value.l1Norm := by
  rewrite [l1Norm_scale, Bounds.Abs.abs_of_nonnegative nonnegative]
  rfl

/-- Negating both original coordinates preserves their L1 norm. -/
theorem l1Norm_neg (value : Pair Rational parameter) : (-value).l1Norm = value.l1Norm := by
  change Fraction.abs (-value.re) + Fraction.abs (-value.im) = value.l1Norm
  rewrite [Bounds.Abs.abs_neg_direct, Bounds.Abs.abs_neg_direct]
  rfl

/-- Conjugating the original quadratic pair preserves its L1 norm. -/
theorem l1Norm_conjugate (value : Pair Rational parameter) : value.conjugate.l1Norm = value.l1Norm := by
  change Fraction.abs value.re + Fraction.abs (-value.im) = value.l1Norm
  rewrite [Bounds.Abs.abs_neg_direct]
  rfl

end Purelib.Algebra.Quadratic.Pair
