module

public import Purelib.Approximation.Rational.Grid.Unit
public import Purelib.Algebra.FiniteSum.Fin
public import Mathlib.Data.Nat.Choose.Basic
import Purelib.Algebra.Binomial
import Purelib.Algebra.NatCast
import Purelib.Data.Nat.Choose
import Purelib.Algebra.FiniteSum.Prefix
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Rounding.Floor
import Purelib.Tactic.Ring

/-! # Rational Bernstein weights on the unit interval -/

public section

namespace Purelib.Approximation.Rational.Bernstein.Weights

open Purelib.Data.Rat
open Purelib.Algebra.FiniteSum
open Fraction.Order

/-- The binomial weight at an original bounded unit-grid index.

The coefficient is an executable natural binomial coefficient. The exponent zero
case is included, with its single weight equal to one. -/
@[expose] def weight (n : Nat) (t : Fraction.Rational) (k : Fin (n + 1)) : Fraction.Rational :=
  t ^ k.val * (1 - t) ^ (n - k.val) * (n.choose k.val : Fraction.Rational)

/-- The first weight is one at the zero endpoint, in every degree. -/
theorem weight_zero_first (n : Nat) : weight n 0 0 = 1 := by
  change (0 : Fraction.Rational) ^ 0 * (1 - 0) ^ (n - 0) * (n.choose 0 : Fraction.Rational) = 1
  rewrite [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one]
  have h : (1 - 0 : Fraction.Rational) = 1 := by ring1
  rewrite [h, one_pow]
  ring1

/-- The last weight is one at the one endpoint, in every degree. -/
theorem weight_one_last (n : Nat) : weight n 1 (Fin.last n) = 1 := by
  change (1 : Fraction.Rational) ^ n * (1 - 1) ^ (n - n) * (n.choose n : Fraction.Rational) = 1
  rewrite [Nat.sub_self, pow_zero, one_pow, Purelib.Data.Nat.Choose.choose_self, Nat.cast_one]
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

/-- The weighted index sum is the degree times the parameter. -/
theorem sum_weight_index (n : Nat) (t : Fraction.Rational) :
    Fin.sumFin (fun k : Fin (n + 1) => weight n t k * (k.val : Fraction.Rational)) =
      (n : Fraction.Rational) * t := by
  cases n with
  | zero =>
      rewrite [Fin.sumFin_succ]
      change weight 0 t 0 * 0 + Fin.sumFin (fun _ : Fin 0 => (0 : Fraction.Rational)) = 0 * t
      rewrite [Fin.sumFin_zero]
      ring1
  | succ n =>
      have shift := sum_weight_index_shift n t (fun _ => 1)
      have left : Fin.sumFin (fun k : Fin (n + 2) =>
          weight (n + 1) t k * (k.val : Fraction.Rational) * 1) =
          Fin.sumFin (fun k : Fin (n + 2) => weight (n + 1) t k * (k.val : Fraction.Rational)) :=
        Fin.sumFin_congr (fun _ => by ring1)
      have right : Fin.sumFin (fun k : Fin (n + 1) => weight n t k * 1) = 1 := by
        exact (Fin.sumFin_congr (fun _ => by ring1)).trans (sum_weight n t)
      rewrite [left, right] at shift
      exact shift.trans (by ring1)

/-- The weighted squared-index sum has the binomial second-moment identity. -/
theorem sum_weight_index_square (n : Nat) (t : Fraction.Rational) :
    Fin.sumFin (fun k : Fin (n + 1) =>
      weight n t k * (k.val : Fraction.Rational) * (k.val : Fraction.Rational)) =
      (n : Fraction.Rational) * t * (1 + ((n - 1 : Nat) : Fraction.Rational) * t) := by
  cases n with
  | zero =>
      rewrite [Fin.sumFin_succ]
      change weight 0 t 0 * 0 * 0 + Fin.sumFin (fun _ : Fin 0 => (0 : Fraction.Rational)) = 0 * t * (1 + 0 * t)
      rewrite [Fin.sumFin_zero]
      ring1
  | succ n =>
      have shift := sum_weight_index_shift n t (fun k => (k : Fraction.Rational))
      have pointwise (k : Fin (n + 1)) :
          weight n t k * ((k.val + 1 : Nat) : Fraction.Rational) =
            weight n t k * (k.val : Fraction.Rational) + weight n t k := by
        rewrite [Purelib.Algebra.NatCast.add, Nat.cast_one]
        ring1
      have sums : Fin.sumFin (fun k : Fin (n + 1) =>
          weight n t k * ((k.val + 1 : Nat) : Fraction.Rational)) =
          (n : Fraction.Rational) * t + 1 := by
        rewrite [Fin.sumFin_congr pointwise, Fin.sumFin_add, sum_weight_index, sum_weight]
        rfl
      rewrite [sums] at shift
      change _ = ((n + 1 : Nat) : Fraction.Rational) * t * (1 + (n : Fraction.Rational) * t)
      exact shift.trans (by ring1)

/-- The squared displacement of the original integer indices has exact binomial variance. -/
theorem sum_weight_centered_index (n : Nat) (t : Fraction.Rational) :
    Fin.sumFin (fun k : Fin (n + 1) => weight n t k *
      ((k.val : Fraction.Rational) - (n : Fraction.Rational) * t) *
      ((k.val : Fraction.Rational) - (n : Fraction.Rational) * t)) =
      (n : Fraction.Rational) * t * (1 - t) := by
  cases n with
  | zero =>
      rewrite [Fin.sumFin_succ]
      change weight 0 t 0 * (0 - 0 * t) * (0 - 0 * t) +
        Fin.sumFin (fun _ : Fin 0 => (0 : Fraction.Rational)) = 0 * t * (1 - t)
      rewrite [Fin.sumFin_zero]
      ring1
  | succ n =>
      let a : Fraction.Rational := ((n + 1 : Nat) : Fraction.Rational) * t
      have expand (k : Fin (n + 2)) : weight (n + 1) t k *
          ((k.val : Fraction.Rational) - a) * ((k.val : Fraction.Rational) - a) =
          (weight (n + 1) t k * (k.val : Fraction.Rational) * (k.val : Fraction.Rational) -
            (2 * a) * (weight (n + 1) t k * (k.val : Fraction.Rational))) +
            (a * a) * weight (n + 1) t k := by ring1
      change Fin.sumFin (fun k : Fin (n + 2) => weight (n + 1) t k *
        ((k.val : Fraction.Rational) - a) * ((k.val : Fraction.Rational) - a)) = _
      rewrite [Fin.sumFin_congr expand, Fin.sumFin_add, Fin.sumFin_sub,
        Fin.sumFin_mul_left, Fin.sumFin_mul_left, sum_weight_index_square,
        sum_weight_index, sum_weight]
      change ((n + 1 : Nat) : Fraction.Rational) * t * (1 + (n : Fraction.Rational) * t) -
        (2 * a) * (((n + 1 : Nat) : Fraction.Rational) * t) + (a * a) * 1 = _
      dsimp only [a]
      rewrite [Purelib.Algebra.NatCast.add, Nat.cast_one]
      ring1

/-- The squared displacement from a unit-grid node has exact variance `t(1-t)/n`.

The index and node are the original `Fin (n+1)` grid, and positivity of the
degree supplies the nonzero denominator. -/
theorem variance_eq (n : Nat) (positive : 0 < n) (t : Fraction.Rational) :
    Fin.sumFin (fun k : Fin (n + 1) => weight n t k *
      (Grid.Unit.node n k - t) * (Grid.Unit.node n k - t)) = t * (1 - t) / n := by
  have nonzero : (n : Fraction.Rational) ≠ 0 :=
    (Fraction.Cast.Order.natCast_pos_direct positive).ne'
  have cancel := Fraction.Field.mul_inv_cancel (n : Fraction.Rational) nonzero
  have pointwise (k : Fin (n + 1)) : weight n t k *
      (Grid.Unit.node n k - t) * (Grid.Unit.node n k - t) =
      ((n : Fraction.Rational)⁻¹ * (n : Fraction.Rational)⁻¹) *
        (weight n t k * ((k.val : Fraction.Rational) - (n : Fraction.Rational) * t) *
          ((k.val : Fraction.Rational) - (n : Fraction.Rational) * t)) := by
    rewrite [Grid.Unit.node, Fraction.Arithmetic.normalizedDiv_eq, Fraction.Field.div_eq_mul_inv_direct]
    calc
      weight n t k * ((k.val : Fraction.Rational) * (n : Fraction.Rational)⁻¹ - t) *
          ((k.val : Fraction.Rational) * (n : Fraction.Rational)⁻¹ - t) =
        weight n t k * ((k.val : Fraction.Rational) * (n : Fraction.Rational)⁻¹ -
          ((n : Fraction.Rational) * (n : Fraction.Rational)⁻¹) * t) *
          ((k.val : Fraction.Rational) * (n : Fraction.Rational)⁻¹ -
          ((n : Fraction.Rational) * (n : Fraction.Rational)⁻¹) * t) := by rewrite [cancel]; ring1
      _ = _ := by ring1
  rewrite [Fin.sumFin_congr pointwise, Fin.sumFin_mul_left, sum_weight_centered_index,
    Fraction.Field.div_eq_mul_inv_direct]
  calc
    ((n : Fraction.Rational)⁻¹ * (n : Fraction.Rational)⁻¹) *
        ((n : Fraction.Rational) * t * (1 - t)) =
      ((n : Fraction.Rational) * (n : Fraction.Rational)⁻¹) *
        (t * (1 - t) * (n : Fraction.Rational)⁻¹) := by ring1
    _ = _ := by rewrite [cancel]; ring1

/-- The exact variance is at most the reciprocal degree throughout the unit interval. -/
theorem variance_le (n : Nat) (positive : 0 < n) (t : Fraction.Rational)
    (inside : 0 ≤ t ∧ t ≤ 1) :
    Fin.sumFin (fun k : Fin (n + 1) => weight n t k *
      (Grid.Unit.node n k - t) * (Grid.Unit.node n k - t)) ≤ 1 / n := by
  have complement : 1 - t ≤ (1 : Fraction.Rational) := by
    have bound := Arithmetic.sub_le_sub_left_direct inside.1 (1 : Fraction.Rational)
    exact bound.trans_eq (by ring1)
  have product : t * (1 - t) ≤ 1 := by
    calc
      t * (1 - t) ≤ t * 1 := Arithmetic.mul_le_mul_of_nonneg_left_direct complement inside.1
      _ = t := by ring1
      _ ≤ 1 := inside.2
  rewrite [variance_eq n positive t, Fraction.Field.div_eq_mul_inv_direct,
    Fraction.Field.div_eq_mul_inv_direct]
  exact Arithmetic.mul_le_mul_of_nonneg_right_direct product
    (Fraction.Order.Field.inv_pos_direct (Fraction.Cast.Order.natCast_pos_direct positive)).le

/-- A finite degree selected from a positive rational variance tolerance.

The natural ceiling of the reciprocal is increased by one, retaining an
explicit positive degree even for a large tolerance. -/
@[expose] def degree (tolerance : Fraction.Rational) : Nat :=
  Rounding.Floor.ceilNat (1 / tolerance) + 1

/-- The selected degree is positive. -/
theorem degree_positive (tolerance : Fraction.Rational) : 0 < degree tolerance :=
  Nat.zero_lt_succ _

/-- The reciprocal of the selected degree is at most the original positive tolerance. -/
theorem reciprocal_degree_le (tolerance : Fraction.Rational) (positive : 0 < tolerance) :
    1 / (degree tolerance : Fraction.Rational) ≤ tolerance := by
  have reciprocalPositive := Fraction.Order.Field.div_pos_direct
    (by decide : (0 : Fraction.Rational) < 1) positive
  have ceiling := Rounding.Floor.le_natCast_ceilNat_of_nonneg reciprocalPositive.le
  have selected : (Rounding.Floor.ceilNat (1 / tolerance) : Fraction.Rational) ≤
      (degree tolerance : Fraction.Rational) :=
    Fraction.Cast.Order.natCast_le_direct (Nat.le_succ _)
  have first := (Fraction.Order.Field.div_le_iff_pos positive).mp (ceiling.trans selected)
  have second : (1 : Fraction.Rational) ≤ tolerance * (degree tolerance : Fraction.Rational) := by
    exact first.trans_eq (by ring1)
  apply (Fraction.Order.Field.div_le_iff_pos
    (Fraction.Cast.Order.natCast_pos_direct (degree_positive tolerance))).mpr
  exact second

/-- The computed finite degree pays any positive rational second-moment tolerance. -/
theorem variance_le_tolerance (tolerance : Fraction.Rational) (positive : 0 < tolerance)
    (t : Fraction.Rational) (inside : 0 ≤ t ∧ t ≤ 1) :
    Fin.sumFin (fun k : Fin (degree tolerance + 1) => weight (degree tolerance) t k *
      (Grid.Unit.node (degree tolerance) k - t) * (Grid.Unit.node (degree tolerance) k - t)) ≤ tolerance :=
  (variance_le (degree tolerance) (degree_positive tolerance) t inside).trans
    (reciprocal_degree_le tolerance positive)

end Purelib.Approximation.Rational.Bernstein.Weights
