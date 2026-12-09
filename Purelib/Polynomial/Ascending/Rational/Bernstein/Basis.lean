module

public import Purelib.Algebra.FiniteSum.Fin
public import Purelib.Data.Rat.Fraction.Order.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Fraction.Field
import Purelib.Algebra.Binomial
import Purelib.Algebra.FiniteSum.Prefix
import Purelib.Algebra.NatCast
import Purelib.Data.Nat.Choose
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # The rational Bernstein basis and its finite sums -/

namespace Purelib.Polynomial.Ascending.Rational.Bernstein.Basis

open Purelib.Data.Rat
open Purelib.Algebra.FiniteSum
open Fraction.Order

public section

/-- The binomial weight at an original bounded unit-grid index.

The coefficient is an executable natural binomial coefficient. The exponent zero
case is included, with its single weight equal to one. -/
@[expose] def weight (n : Nat) (t : Fraction.Rational) (k : Fin (n + 1)) : Fraction.Rational :=
  t ^ k.val * (1 - t) ^ (n - k.val) * (n.choose k.val : Fraction.Rational)

/-- The unique degree-zero weight is identically one. -/
theorem weight_degree_zero (t : Fraction.Rational) (k : Fin 1) : weight 0 t k = 1 := by
  have hk : k.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ k.isLt)
  change t ^ k.val * (1 - t) ^ (0 - k.val) * (Nat.choose 0 k.val : Fraction.Rational) = 1
  rw [hk, pow_zero, Nat.sub_zero, pow_zero, Nat.choose_zero_right, Nat.cast_one]
  ring1

/-- The first weight is one at the zero endpoint, in every degree. -/
theorem weight_zero_first (n : Nat) : weight n 0 0 = 1 := by
  change (0 : Fraction.Rational) ^ 0 * (1 - 0) ^ (n - 0) * (n.choose 0 : Fraction.Rational) = 1
  rewrite [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one]
  have h : (1 - 0 : Fraction.Rational) = 1 := by ring1
  rewrite [h, one_pow]
  ring1

/-- Every positive-index weight vanishes at zero. -/
theorem weight_zero_of_pos (n : Nat) {k : Fin (n + 1)} (positive : 0 < k.val) : weight n 0 k = 0 := by
  change (0 : Fraction.Rational) ^ k.val * (1 - 0) ^ (n - k.val) * (n.choose k.val : Fraction.Rational) = 0
  rw [zero_pow (Nat.ne_of_gt positive)]
  ring1

/-- The last weight is one at the one endpoint, in every degree. -/
theorem weight_one_last (n : Nat) : weight n 1 (Fin.last n) = 1 := by
  change (1 : Fraction.Rational) ^ n * (1 - 1) ^ (n - n) * (n.choose n : Fraction.Rational) = 1
  rewrite [Nat.sub_self, pow_zero, one_pow, Purelib.Data.Nat.Choose.choose_self, Nat.cast_one]
  ring1

/-- Every non-terminal weight vanishes at one. -/
theorem weight_one_of_lt (n : Nat) {k : Fin (n + 1)} (below : k.val < n) : weight n 1 k = 0 := by
  change (1 : Fraction.Rational) ^ k.val * (1 - 1) ^ (n - k.val) * (n.choose k.val : Fraction.Rational) = 0
  rw [sub_self, zero_pow (Nat.ne_of_gt (Nat.sub_pos_of_lt below))]
  ring1

/-- Each binomial weight is nonnegative on the closed unit interval. -/
theorem weight_nonnegative (n : Nat) (t : Fraction.Rational) (inside : 0 ≤ t ∧ t ≤ 1)
    (k : Fin (n + 1)) : 0 ≤ weight n t k := by
  apply Arithmetic.mul_nonneg_direct
  · exact Arithmetic.mul_nonneg_direct
      (Arithmetic.pow_nonneg_direct inside.1 _)
      (Arithmetic.pow_nonneg_direct
        (Arithmetic.sub_nonneg_direct inside.2) _)
  · exact Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _)

/-- The ordered finite weights sum exactly to one, including at degree zero. -/
theorem sum_weight (n : Nat) (t : Fraction.Rational) :
    Fin.sumFin (weight n t) = 1 := by
  change Fin.sumFin (fun k : Fin (n + 1) =>
    t ^ k.val * (1 - t) ^ (n - k.val) * (n.choose k.val : Fraction.Rational)) = 1
  rewrite [Prefix.sumFin_eq_prefixSum (n + 1)
    (fun k => t ^ k * (1 - t) ^ (n - k) * (n.choose k : Fraction.Rational))]
  change Purelib.Algebra.Binomial.binomialExpansion n (1 - t) t = 1
  rewrite [← Purelib.Algebra.Binomial.binomial_theorem]
  have h : (1 - t) + t = (1 : Fraction.Rational) := by ring1
  rewrite [h, one_pow]
  rfl

/-- Reassociate the coefficient factors of an indexed binomial term. -/
private theorem rearrange_first (x t y f c d : Fraction.Rational) :
    x * t * y * c * d * f = (x * t * y * f) * (c * d) := by ring1

/-- Reassociate the row factor after the binomial coefficient shift. -/
private theorem rearrange_second (x t y f n c : Fraction.Rational) :
    (x * t * y * f) * (n * c) = (n * t) * (x * y * c * f) := by ring1

/-- Multiplication by the index shifts a weighted sum to the preceding binomial row.

The shifted summand retains its original successor index in `f`; Pascal's
coefficient identity supplies the exact row and parameter factors. -/
theorem sum_weight_index_shift (n : Nat) (t : Fraction.Rational) (f : Nat → Fraction.Rational) :
    Fin.sumFin (fun k : Fin (n + 2) => weight (n + 1) t k * (k.val : Fraction.Rational) * f k.val) =
      ((n + 1 : Nat) : Fraction.Rational) * t *
        Fin.sumFin (fun k : Fin (n + 1) => weight n t k * f (k.val + 1)) := by
  rewrite [Fin.sumFin_succ]
  have zero : weight (n + 1) t (0 : Fin (n + 2)) * (0 : Fraction.Rational) * f 0 = 0 := by ring1
  change weight (n + 1) t (0 : Fin (n + 2)) * (0 : Fraction.Rational) * f 0 +
    Fin.sumFin (fun k : Fin (n + 1) => weight (n + 1) t k.succ *
      ((k.val + 1 : Nat) : Fraction.Rational) * f (k.val + 1)) = _
  rewrite [zero, zero_add, ← Fin.sumFin_mul_left]
  apply Fin.sumFin_congr
  intro k
  have choose := congrArg (fun x : Nat => (x : Fraction.Rational))
    (Purelib.Data.Nat.Choose.add_one_mul_choose_eq n k.val)
  rewrite [Purelib.Algebra.NatCast.mul, Purelib.Algebra.NatCast.mul] at choose
  change t ^ (k.val + 1) * (1 - t) ^ (n + 1 - (k.val + 1)) *
      ((n + 1).choose (k.val + 1) : Fraction.Rational) *
        ((k.val + 1 : Nat) : Fraction.Rational) * f (k.val + 1) =
    (((n + 1 : Nat) : Fraction.Rational) * t) *
      (t ^ k.val * (1 - t) ^ (n - k.val) * (n.choose k.val : Fraction.Rational) * f (k.val + 1))
  rewrite [Nat.add_sub_add_right, pow_succ]
  calc
    t ^ k.val * t * (1 - t) ^ (n - k.val) *
        ((n + 1).choose (k.val + 1) : Fraction.Rational) *
          ((k.val + 1 : Nat) : Fraction.Rational) * f (k.val + 1) =
      (t ^ k.val * t * (1 - t) ^ (n - k.val) * f (k.val + 1)) *
        (((n + 1).choose (k.val + 1) : Fraction.Rational) * ((k.val + 1 : Nat) : Fraction.Rational)) :=
      rearrange_first _ _ _ _ _ _
    _ = (t ^ k.val * t * (1 - t) ^ (n - k.val) * f (k.val + 1)) *
        (((n + 1 : Nat) : Fraction.Rational) * (n.choose k.val : Fraction.Rational)) :=
      congrArg (fun c => (t ^ k.val * t * (1 - t) ^ (n - k.val) * f (k.val + 1)) * c) choose.symm
    _ = _ := rearrange_second _ _ _ _ _ _

end

end Purelib.Polynomial.Ascending.Rational.Bernstein.Basis
