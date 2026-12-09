module

public import Purelib.Data.Nat.GCD.Extended
import Purelib.Data.Nat.Parity
import Purelib.Data.Nat.Divisibility
import Purelib.Data.Nat.Remainder.Arithmetic
import Purelib.Tactic.QuotientFreeOmega

/-!
# Parity of the retained Euclidean common divisor

The original extended result supplies common divisibility and its Bézout
identity. Their parity laws also certify the even nonnegative difference
between a predecessor product and the predecessor of that same gcd.
-/

namespace Purelib.Data.Nat.GCD.Extended

open Purelib.Data.Nat

/-- Two divides the computed common divisor exactly when it divides both original inputs. -/
private theorem two_dvd_compute_gcd_iff (left right : Nat) :
    2 ∣ (compute left right).gcd ↔ 2 ∣ left ∧ 2 ∣ right := by
  constructor
  · intro divides
    exact ⟨Divisibility.trans divides (compute_spec left right).2.1,
      Divisibility.trans divides (compute_spec left right).2.2⟩
  · intro divides
    exact commonDivisor_dvd_compute_gcd left right 2 divides.1 divides.2

/-- The original common divisor is even exactly when both displayed inputs are even. -/
private theorem compute_gcd_mod_two (left right : Nat) :
    (compute left right).gcd % 2 =
      if left % 2 = 0 ∧ right % 2 = 0 then 0 else 1 := by
  by_cases bothEven : left % 2 = 0 ∧ right % 2 = 0
  · rewrite [ite_eq_left bothEven]
    exact Divisibility.mod_eq_zero_of_dvd ((two_dvd_compute_gcd_iff left right).mpr
      ⟨Divisibility.of_mod_eq_zero bothEven.1, Divisibility.of_mod_eq_zero bothEven.2⟩)
  · rewrite [ite_eq_right bothEven]
    have notEven : (compute left right).gcd % 2 ≠ 0 := by
      intro even
      have divides := (two_dvd_compute_gcd_iff left right).mp (Divisibility.of_mod_eq_zero even)
      exact bothEven ⟨Divisibility.mod_eq_zero_of_dvd divides.1,
        Divisibility.mod_eq_zero_of_dvd divides.2⟩
    have bounded := Nat.mod_lt (compute left right).gcd (show 0 < (2 : Nat) by decide)
    omega0

/-- The predecessor of the positive gcd is bounded by the product of the two predecessors. -/
public theorem gcd_pred_le_pred_product {left right : Nat}
    (leftPositive : 0 < left) (rightPositive : 0 < right) :
    (compute left right).gcd - 1 ≤ (left - 1) * (right - 1) := by
  have divisorPositive := compute_gcd_positive_right left rightPositive
  have divisorLeft := Divisibility.le_of_dvd leftPositive (compute_spec left right).2.1
  have divisorRight := Divisibility.le_of_dvd rightPositive (compute_spec left right).2.2
  by_cases rightOne : right = 1
  · have correctionZero : (compute left right).gcd - 1 = 0 := by omega0
    rewrite [correctionZero]
    exact Nat.zero_le _
  · have multiplierPositive : 1 ≤ right - 1 := by omega0
    have productLower : left - 1 ≤ (left - 1) * (right - 1) := by
      calc
        left - 1 = (left - 1) * 1 := (Nat.mul_one _).symm
        _ ≤ (left - 1) * (right - 1) := Nat.mul_le_mul_left _ multiplierPositive
    have predecessorBound : (compute left right).gcd - 1 ≤ left - 1 := by omega0
    exact Nat.le_trans predecessorBound productLower

/-- The predecessor product and the predecessor of its original gcd have the same parity. -/
private theorem pred_product_mod_two {left right : Nat}
    (leftPositive : 0 < left) (rightPositive : 0 < right) :
    ((left - 1) * (right - 1)) % 2 = ((compute left right).gcd - 1) % 2 := by
  have leftRestore : left - 1 + 1 = left :=
    Nat.sub_add_cancel (Nat.succ_le_of_lt leftPositive)
  have rightRestore : right - 1 + 1 = right :=
    Nat.sub_add_cancel (Nat.succ_le_of_lt rightPositive)
  have divisorPositive := compute_gcd_positive_right left rightPositive
  have divisorRestore : (compute left right).gcd - 1 + 1 = (compute left right).gcd :=
    Nat.sub_add_cancel (Nat.succ_le_of_lt divisorPositive)
  have leftParity := Parity.consecutive (left - 1)
  have rightParity := Parity.consecutive (right - 1)
  have divisorParity := Parity.consecutive ((compute left right).gcd - 1)
  rewrite [leftRestore] at leftParity
  rewrite [rightRestore] at rightParity
  rewrite [divisorRestore] at divisorParity
  have computedParity := compute_gcd_mod_two left right
  have productRead : ((left - 1) * (right - 1)) % 2 =
      ((left - 1) % 2 * ((right - 1) % 2)) % 2 :=
    (Remainder.Arithmetic.mul_mod_left (left - 1) (right - 1) 2).symm.trans
      (Remainder.Arithmetic.mul_mod_right ((left - 1) % 2) (right - 1) 2).symm
  rcases leftParity with ⟨leftPred, leftNext⟩ | ⟨leftPred, leftNext⟩
  · have notBoth : ¬(left % 2 = 0 ∧ right % 2 = 0) := by
      intro both
      have evenLeft := both.1
      omega0
    rewrite [ite_eq_right notBoth] at computedParity
    rcases rightParity with ⟨rightPred, rightNext⟩ | ⟨rightPred, rightNext⟩ <;>
      rewrite [leftPred, rightPred] at productRead <;>
      rcases divisorParity with ⟨divisorPred, divisorNext⟩ | ⟨divisorPred, divisorNext⟩ <;>
      omega0
  · rcases rightParity with ⟨rightPred, rightNext⟩ | ⟨rightPred, rightNext⟩
    · have notBoth : ¬(left % 2 = 0 ∧ right % 2 = 0) := by
        intro both
        have evenRight := both.2
        omega0
      rewrite [ite_eq_right notBoth] at computedParity
      rewrite [leftPred, rightPred] at productRead
      rcases divisorParity with ⟨divisorPred, divisorNext⟩ | ⟨divisorPred, divisorNext⟩ <;>
        omega0
    · rewrite [ite_eq_left ⟨leftNext, rightNext⟩] at computedParity
      rewrite [leftPred, rightPred] at productRead
      rcases divisorParity with ⟨divisorPred, divisorNext⟩ | ⟨divisorPred, divisorNext⟩ <;>
        omega0

/-- Subtracting the gcd predecessor from the predecessor product leaves an even natural number. -/
public theorem pred_product_sub_gcd_pred_mod_two {left right : Nat}
    (leftPositive : 0 < left) (rightPositive : 0 < right) :
    ((left - 1) * (right - 1) - ((compute left right).gcd - 1)) % 2 = 0 := by
  have bounded := gcd_pred_le_pred_product leftPositive rightPositive
  have parity := pred_product_mod_two leftPositive rightPositive
  omega0

end Purelib.Data.Nat.GCD.Extended
