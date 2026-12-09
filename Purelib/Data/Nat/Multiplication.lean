module

import Init.Data.Nat.Basic
import Purelib.Data.Nat.Subtraction

namespace Purelib.Data.Nat.Multiplication

/-- The square of a natural value is its self-product.

The original natural power procedure takes two finite multiplication steps.
Removing the initial unit factor retains the same two occurrences of the
supplied natural value without generic ring normalization. -/
public theorem pow_two (value : Nat) : value ^ 2 = value * value := by
  change (1 * value) * value = value * value
  rewrite [Nat.one_mul]
  exact Eq.refl _

/-- Natural multiplication distributes over a sum in the right factor. -/
public theorem left_distrib (left first second : Nat) :
    left * (first + second) = left * first + left * second := by
  induction second with
  | zero => rfl
  | succ second ih =>
      rw [Nat.add_succ, Nat.mul_succ, ih, Nat.mul_succ, Nat.add_assoc]

/-- Natural multiplication distributes over a sum in the left factor. -/
public theorem right_distrib (first second right : Nat) :
    (first + second) * right = first * right + second * right := by
  rw [Nat.mul_comm (first + second) right, left_distrib,
    Nat.mul_comm right first, Nat.mul_comm right second]

/-- Regrouping three natural factors preserves their product. -/
public theorem mul_assoc (first second third : Nat) :
    first * second * third = first * (second * third) := by
  induction third with
  | zero => rfl
  | succ third ih =>
      rw [Nat.mul_succ, Nat.mul_succ, left_distrib, ih]

/-- Compute the power of two at a natural exponent by doubling a retained accumulator.

The exponent decreases by its immediate predecessor and each recursive step
adds the accumulated value to itself.
-/
@[expose] public def twoPow (exponent : Nat) : Nat :=
  loop exponent 1
where
  /-- Double the accumulator once for each remaining binary place. -/
  loop : Nat → Nat → Nat
    | 0, value => value
    | remaining + 1, value => loop remaining (value + value)

/-- Doubling through the remaining exponent scales the initial accumulator. -/
private theorem twoPow_loop_eq (exponent value : Nat) :
    twoPow.loop exponent value = value * Nat.pow 2 exponent := by
  induction exponent generalizing value with
  | zero => exact (Nat.mul_one value).symm
  | succ exponent ih =>
      change twoPow.loop exponent (value + value) = value * (Nat.pow 2 exponent * 2)
      calc
        _ = (value + value) * Nat.pow 2 exponent := ih (value + value)
        _ = value * Nat.pow 2 exponent + value * Nat.pow 2 exponent := right_distrib _ _ _
        _ = (value * Nat.pow 2 exponent) * 2 := (Nat.mul_two _).symm
        _ = value * (Nat.pow 2 exponent * 2) := mul_assoc _ _ _

/-- The computed power agrees pointwise with the original natural power of two. -/
public theorem twoPow_eq (exponent : Nat) : twoPow exponent = Nat.pow 2 exponent :=
  (twoPow_loop_eq exponent 1).trans (Nat.one_mul _)

/-- Subtract a power of two from a natural request with truncation at zero.

The accumulator only doubles below the request, and the loop returns zero
as soon as the accumulated power reaches or exceeds it. -/
@[expose] public def subTwoPow (requested exponent : @& Nat) : Nat :=
  loop exponent requested 1
where
  /-- Subtract the accumulated power or double it at the next remaining binary place. -/
  loop : Nat → (requested : @& Nat) → Nat → Nat
    | 0, requested, value => requested - value
    | remaining + 1, requested, value =>
        if requested ≤ value then 0 else loop remaining requested (value + value)

/-- Starting the bounded loop at a width scales that width by the remaining power. -/
private theorem subTwoPow_loop_eq (exponent requested value : Nat) :
    subTwoPow.loop exponent requested value = requested - value * Nat.pow 2 exponent := by
  induction exponent generalizing value with
  | zero =>
      change requested - value = requested - value * 1
      rw [Nat.mul_one]
  | succ exponent ih =>
      change (if requested ≤ value then 0 else subTwoPow.loop exponent requested (value + value)) =
        requested - value * (Nat.pow 2 exponent * 2)
      by_cases covered : requested ≤ value
      · rw [ite_eq_left covered]
        exact (Nat.sub_eq_zero_of_le
          (Nat.le_trans covered (Nat.le_mul_of_pos_right value (Nat.two_pow_pos (exponent + 1))))).symm
      · rw [ite_eq_right covered, ih, right_distrib, ← Nat.mul_two, mul_assoc]

/-- The bounded computation agrees with exact truncated subtraction at every request and exponent. -/
public theorem subTwoPow_eq (requested exponent : Nat) :
    subTwoPow requested exponent = requested - Nat.pow 2 exponent := by
  change subTwoPow.loop exponent requested 1 = requested - Nat.pow 2 exponent
  rw [subTwoPow_loop_eq, Nat.one_mul]

/-- Multiplying a natural predecessor subtracts one copy of the right factor. -/
private theorem pred_mul (left right : Nat) :
    left.pred * right = left * right - right := by
  cases left with
  | zero => rw [Nat.pred_zero, Nat.zero_mul, Nat.zero_sub]
  | succ left =>
      rw [Nat.pred_succ, Nat.succ_mul, Nat.add_comm (left * right) right,
        Subtraction.add_sub_cancel_left]

/-- Natural multiplication distributes over truncated subtraction in the left factor.

Subtracting the right-scaled subtrahend gives the same truncated natural
difference as scaling the original difference. -/
public theorem right_sub_distrib (first second right : Nat) :
    (first - second) * right = first * right - second * right := by
  induction second with
  | zero => rw [Nat.sub_zero, Nat.zero_mul, Nat.sub_zero]
  | succ second ih =>
      rw [Nat.sub_succ, pred_mul, ih, Nat.succ_mul, Subtraction.sub_sub]

/-- Natural multiplication distributes over truncated subtraction in the right factor.

The same left factor scales both terms of the displayed natural difference,
including differences that truncate to zero. -/
public theorem left_sub_distrib (left first second : Nat) :
    left * (first - second) = left * first - left * second := by
  rw [Nat.mul_comm left (first - second), right_sub_distrib,
    Nat.mul_comm first left, Nat.mul_comm second left]

/-- The product of two positive predecessors has the subtraction-free product balance.

Adding back the two original inputs gives their original product plus one.
The successor cases retain ordinary natural addition and multiplication.
-/
public theorem pred_product_add {left right : Nat}
    (leftPositive : 0 < left) (rightPositive : 0 < right) :
    (left - 1) * (right - 1) + left + right = left * right + 1 := by
  cases left with
  | zero => exact False.elim (Nat.not_lt_zero _ leftPositive)
  | succ left =>
      cases right with
      | zero => exact False.elim (Nat.not_lt_zero _ rightPositive)
      | succ right =>
          change left * right + (left + 1) + (right + 1) = (left + 1) * (right + 1) + 1
          rewrite [Nat.succ_mul, Nat.mul_succ]
          calc
            left * right + (left + 1) + (right + 1) =
                (left * right + left) + 1 + (right + 1) :=
              congrArg (fun value => value + (right + 1)) (Nat.add_assoc _ _ _).symm
            _ = (left * right + left) + (1 + (right + 1)) := Nat.add_assoc _ _ _
            _ = (left * right + left) + ((right + 1) + 1) :=
              congrArg ((left * right + left) + ·) (Nat.add_comm _ _)
            _ = (left * right + left + (right + 1)) + 1 := (Nat.add_assoc _ _ _).symm

end Purelib.Data.Nat.Multiplication
