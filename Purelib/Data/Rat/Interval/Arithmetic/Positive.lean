module

public import Purelib.Data.Rat.Interval.Arithmetic
public import Purelib.Data.Rat.Interval.Arithmetic.Reciprocal

/-! # Positive rational interval arithmetic -/

namespace Purelib.Data.Rat.Interval.Arithmetic

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

/-- Keep the given analytic lower bound in a rational range used for inversion. -/
@[expose] public def floorAt (raw : Bounds) (floor : Rational) : Bounds :=
  ⟨max floor raw.lower, max floor raw.upper,
    Basic.max_le (Basic.le_max_left _ _) (raw.valid.trans (Basic.le_max_right _ _))⟩

/-- Raising the stored lower bound preserves every original value above that analytic floor. -/
public theorem floorAt_contains {raw : Bounds} {floor value : Rational}
    (inside : raw.Contains value) (lower : floor ≤ value) : (floorAt raw floor).Contains value :=
  ⟨Basic.max_le lower inside.1, inside.2.trans (Basic.le_max_right _ _)⟩

/-- Raise the displayed nonnegative endpoints to a natural power. -/
@[expose] public def powNonnegative (base : Bounds) (nonnegative : 0 ≤ base.lower) (degree : Nat) : Bounds :=
  ⟨base.lower ^ degree, base.upper ^ degree, Arithmetic.pow_le_pow_direct nonnegative base.valid degree⟩

/-- The powered interval contains the same power of every admitted original value. -/
public theorem powNonnegative_contains {base : Bounds} {value : Rational} (nonnegative : 0 ≤ base.lower)
    (degree : Nat) (inside : base.Contains value) :
    (powNonnegative base nonnegative degree).Contains (value ^ degree) :=
  ⟨Arithmetic.pow_le_pow_direct nonnegative inside.1 degree,
    Arithmetic.pow_le_pow_direct (nonnegative.trans inside.1) inside.2 degree⟩

/-- Divide the original numerator range by the original positive denominator range. -/
@[expose] public def dividePositive (numerator denominator : Bounds) (positive : 0 < denominator.lower) : Bounds :=
  mul numerator (reciprocal denominator positive)

/-- The range computes division on the same original enclosed numerator and denominator. -/
public theorem dividePositive_contains {numerator denominator : Bounds} {p q : Rational}
    (positive : 0 < denominator.lower) (first : numerator.Contains p) (last : denominator.Contains q) :
    (dividePositive numerator denominator positive).Contains (p / q) := by
  rw [Fraction.Field.div_eq_mul_inv_direct]
  exact mul_contains _ _ first (reciprocal_contains _ positive last)

end Purelib.Data.Rat.Interval.Arithmetic
