module

import Purelib.Data.Rat.Geometric.Depth
import Purelib.Algebra.Field.ExplicitField
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Cast
public import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Geometric.Quarter

import Init.Prelude
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Purelib.Data.Rat.Fraction.Arithmetic
public import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring

/-!
# Quarter powers and finite rational geometric allowances

The original rational powers, finite sums and scaled allowances retain their
exact arithmetic data. Their certificates concern supplied finite indices
and nonnegative or positive scales, without an infinite completion.
-/

namespace Purelib.Data.Rat.Geometric.QuarterRadius

open Purelib
open Purelib.Algebra
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction
open Purelib.Data.Rat.Geometric

/-- A rational squared-error allowance with quarter-power decay.

The supplied scale is divided by the original power of four at the
finite index. The returned rational is that same displayed squared-error allowance. -/
@[expose] public def quarterRadius (scale : Fraction.Rational) (index : Nat) : Fraction.Rational :=
  scale / (4 : Fraction.Rational) ^ index

/-- Express the quarter-radius as its scale times a quarter-power.

The inverse-power law identifies the original division by a power of
four with multiplication by the corresponding rational quarter power. -/
public theorem quarterRadius_eq_mul_pow (scale : Fraction.Rational) (index : Nat) :
    quarterRadius scale index = scale * (1 / 4 : Fraction.Rational) ^ index := by
  rw [quarterRadius, Algebra.Field.ExplicitField.div_eq_mul_inv,
    Fraction.Field.inv_pow_direct,
    Algebra.Field.ExplicitField.div_eq_mul_inv,
    _root_.one_mul]

/-- Splitting an actual finite quarter-radius index retains the same original two successive scalar decays. -/
public theorem quarterRadius_add (scale : Fraction.Rational) (first second : Nat) :
    quarterRadius scale (first + second) = quarterRadius (quarterRadius scale first) second := by
  rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, _root_.pow_add]
  exact (Fraction.Field.mul_assoc _ _ _).symm

/-- A nonnegative scale gives a nonnegative quarter-radius at every stage.

The retained scale is nonnegative, and every original denominator power
is positive. Their quotient retains the supplied scale's nonnegative sign. -/
public theorem quarterRadius_nonneg {scale : Fraction.Rational} (nonnegative : 0 ≤ scale)
    (index : Nat) :
    0 ≤ quarterRadius scale index := by
  exact Order.Field.div_nonneg_direct nonnegative
    (Order.Arithmetic.pow_nonneg_direct (by decide) index)

/-- A positive scale gives a positive quarter-radius at every stage.

The retained scale and every original denominator power are positive.
Their quotient is therefore positive at every finite index. -/
public theorem quarterRadius_pos {scale : Fraction.Rational} (positive : 0 < scale)
    (index : Nat) :
    0 < quarterRadius scale index := by
  exact Order.Field.div_pos_direct positive
    (Order.Arithmetic.pow_pos_direct (by decide) index)

/-- Every quarter-radius is at most its nonnegative initial scale.

Every nonnegative quarter power is at most one. Multiplication by the
supplied nonnegative scale bounds the original allowance by that same scale. -/
public theorem quarterRadius_le_scale {scale : Fraction.Rational} (nonnegative : 0 ≤ scale)
    (index : Nat) :
    quarterRadius scale index ≤ scale := by
  rw [quarterRadius_eq_mul_pow]
  have powerBound : (1 / 4 : Fraction.Rational) ^ index ≤ 1 := by
    have bound := Order.Arithmetic.pow_le_pow_direct
      (by decide : (0 : Fraction.Rational) ≤ 1 / 4)
      (by decide : (1 / 4 : Fraction.Rational) ≤ 1) index
    simpa only [one_pow] using bound
  have scaled := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
    powerBound nonnegative
  simpa only [Fraction.Field.mul_one_direct] using scaled

/-- Quarter-radii at a nonnegative scale decrease as the finite stage increases.

The supplied stage order bounds the original later quarter power by
the earlier one. The retained nonnegative scale transports that same
finite scalar bound to the original displayed allowances. -/
public theorem quarterRadius_antitone {scale : Fraction.Rational}
    (scaleNonnegative : 0 ≤ scale) {earlier later : Nat}
    (order : earlier ≤ later) :
    quarterRadius scale later ≤ quarterRadius scale earlier := by
  rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
  exact Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Quarter.quarterPower_antitone order) scaleNonnegative

/-- Quarter-radii are monotone in their scale at a fixed stage.

The two retained scales are ordered at the same finite index.
Multiplication by that original nonnegative quarter power preserves
the supplied order without altering either scale or allowance. -/
public theorem quarterRadius_scale_mono {small large : Fraction.Rational}
    (scaleOrder : small ≤ large) (index : Nat) :
    quarterRadius small index ≤
      quarterRadius large index := by
  rw [quarterRadius_eq_mul_pow,
    quarterRadius_eq_mul_pow]
  exact Order.Arithmetic.mul_le_mul_of_nonneg_right_direct scaleOrder
    (Order.Arithmetic.pow_nonneg_direct (by decide) _)

/-- Combine three quarter-radii at one stage using the displayed weights two, four and four.

All three original allowances use the same finite quarter power.
Distributing their displayed rational weights retains the exact
combined scale two times the sum with weights one, two and two. -/
public theorem quarterRadius_weighted_sum
    (left middle right : Fraction.Rational) (index : Nat) :
    2 * (quarterRadius left index +
      2 * (quarterRadius middle index +
        quarterRadius right index)) =
      quarterRadius
        (2 * (left + 2 * (middle + right))) index := by
  simp only [quarterRadius_eq_mul_pow]
  ring1

/-- Adding two scales adds their quarter-radius allowances at the same stage. -/
public theorem quarterRadius_add_scales (left right : Fraction.Rational) (index : Nat) :
    quarterRadius left index + quarterRadius right index = quarterRadius (left + right) index := by
  rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
  ring1

/-- Multiplying a quarter-radius multiplies its original scale at the same stage. -/
public theorem quarterRadius_mul (left right : Fraction.Rational) (index : Nat) :
    quarterRadius left index * right = quarterRadius (left * right) index := by
  rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
  ring1

/-- The doubled dyadic stage weight has a finite uniform bound. -/
public theorem doubled_weight (stage : Nat) :
    (((2 * stage + 1 : Nat) : Rational) * (1 / 2 : Rational) ^ stage) ≤ 2 := by
  induction stage with
  | zero => decide
  | succ stage induction =>
      have counts : 2 * (stage + 1) + 1 = (2 * stage + 1) + 2 := by
        rewrite [Nat.mul_succ]
        exact Nat.add_right_comm (2 * stage) 2 1
      rewrite [counts, Fraction.Cast.natCast_add_direct, pow_succ]
      have one := Order.Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1 / 2)
        (by decide : (1 / 2 : Rational) ≤ 1) stage
      rewrite [one_pow] at one
      have scaled := Order.Arithmetic.mul_le_mul_of_nonneg_right_direct induction (by decide : (0 : Rational) ≤ 1 / 2)
      have sum := Order.Arithmetic.add_le_add_direct scaled one
      have twoHalf : (2 : Rational) * (1 / 2) = 1 := by decide
      calc
        _ = (((2 * stage + 1 : Nat) : Rational) * (1 / 2 : Rational) ^ stage) * (1 / 2) +
            (2 * (1 / 2 : Rational)) * (1 / 2 : Rational) ^ stage := by ring1
        _ = _ := by rewrite [twoHalf]; ring1
        _ ≤ 2 * (1 / 2 : Rational) + 1 := sum
        _ = 2 := by decide

section Remainders

open Purelib.Data.Rat.Fraction.Order

/-- A finite gap-selected original geometric depth removes a nonnegative quarter-radius remainder. -/
public theorem le_of_le_add_quarterRadius (value target remainder : Rational) (nonnegative : 0 ≤ remainder)
    (estimate : ∀ stage, value ≤ target + quarterRadius remainder stage) : value ≤ target := by
  apply Arithmetic.le_of_not_gt_direct
  intro contrary
  let gap := value - target
  have positive : 0 < gap := Arithmetic.sub_pos_direct contrary
  let depth := Depth.geometricDepth remainder (gap / 2)
  have small := Depth.geometricDepth_sufficient nonnegative
    (Field.div_pos_direct positive (by decide : (0 : Rational) < 2))
  change (2 / 3 : Rational) ^ depth * remainder ≤ gap / 2 at small
  have power := Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1 / 4)
    (by decide : (1 / 4 : Rational) ≤ 2 / 3) depth
  have radius : quarterRadius remainder depth ≤ gap / 2 := by
    rewrite [quarterRadius_eq_mul_pow]
    exact (Arithmetic.mul_le_mul_of_nonneg_left_direct power nonnegative).trans
      ((Fraction.mul_comm _ _).trans_le small)
  have half : gap / 2 < gap := (Field.div_lt_iff_pos (by decide : (0 : Rational) < 2)).mpr
    ((show gap = gap * 1 by ring1).trans_lt
      (Arithmetic.mul_lt_mul_of_pos_left_direct positive (by decide : (1 : Rational) < 2)))
  have impossible : value < value :=
    (estimate depth).trans_lt
      ((Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl target) radius).trans_lt
        ((Arithmetic.add_lt_add_left_direct half target).trans_eq (by dsimp only [gap]; ring1)))
  exact impossible.2 (Fraction.Order.Basic.le_refl _)

end Remainders

end Purelib.Data.Rat.Geometric.QuarterRadius
