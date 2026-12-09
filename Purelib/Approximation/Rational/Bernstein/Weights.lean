module

public import Purelib.Approximation.Rational.Grid.Unit
public import Purelib.Polynomial.Ascending.Rational.Bernstein.Basis
public import Mathlib.Data.Nat.Choose.Basic
import Purelib.Algebra.NatCast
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

open Purelib.Polynomial.Ascending.Rational.Bernstein.Basis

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
