module

import Init.Data.Nat.Basic
import Init.Data.Nat.Lemmas
import Purelib.Data.Nat.Division

/-!
# Decimal powers

Compute powers of ten over natural exponents with structural fuel and retain
the pointwise equality to the original natural-power equations.
-/

namespace Purelib.Data.Nat.Decimal

/-- Compute a decimal power by squaring the power at the halved exponent.

The original exponent supplies structural fuel. Each nonzero exponent recurs
at its half, without converting any exponent to a machine-sized integer. -/
public def power (exponent : Nat) : Nat :=
  loop exponent exponent
where
  /-- Use one structural fuel step for each nonzero binary place. -/
  loop : Nat → Nat → Nat
    | 0, _ => 1
    | fuel + 1, exponent =>
      if exponent = 0 then 1 else
        let half := loop fuel (exponent / 2)
        let square := half * half
        if exponent % 2 = 0 then square else square * 10

/-- Sufficient retained fuel agrees with the logical decimal power at every exponent. -/
private theorem powerLoop_eq (fuel exponent : Nat) (covered : exponent ≤ fuel) :
    power.loop fuel exponent = 10 ^ exponent := by
  induction fuel generalizing exponent with
  | zero =>
      have zeroExponent := Nat.eq_zero_of_le_zero covered
      cases zeroExponent
      rfl
  | succ fuel ih =>
      by_cases zeroExponent : exponent = 0
      · cases zeroExponent
        rfl
      · have positive := Nat.zero_lt_of_ne_zero zeroExponent
        have quotientLess := Division.div_lt_self positive (by decide +kernel : 1 < 2)
        have quotientCovered : exponent / 2 ≤ fuel :=
          Nat.le_of_lt_succ (Nat.lt_of_lt_of_le quotientLess covered)
        let half := exponent / 2
        have reconstruct : exponent = half + half + exponent % 2 := by
          calc
            exponent = exponent % 2 + 2 * half := (Division.mod_add_div exponent 2).symm
            _ = half + half + exponent % 2 := by rw [Nat.two_mul, Nat.add_comm (exponent % 2)]
        change (if exponent = 0 then 1 else
          let value := power.loop fuel half
          let square := value * value
          if exponent % 2 = 0 then square else square * 10) = 10 ^ exponent
        rw [ite_eq_right zeroExponent, ih half quotientCovered]
        rcases Nat.mod_two_eq_zero_or_one exponent with even | odd
        · rw [ite_eq_left even]
          have exponentEq : exponent = half + half := by
            rw [even, Nat.add_zero] at reconstruct
            exact reconstruct
          calc
            (10 : Nat) ^ half * 10 ^ half = 10 ^ (half + half) := (Nat.pow_add 10 half half).symm
            _ = 10 ^ exponent := congrArg (Nat.pow 10) exponentEq.symm
        · have parity : exponent % 2 ≠ 0 := by rw [odd]; decide +kernel
          rw [ite_eq_right parity]
          have exponentEq : exponent = half + half + 1 := by
            rw [odd] at reconstruct
            exact reconstruct
          calc
            (10 : Nat) ^ half * 10 ^ half * 10 = 10 ^ (half + half + 1) := by
              rw [Nat.pow_succ, Nat.pow_add]
            _ = 10 ^ exponent := congrArg (Nat.pow 10) exponentEq.symm

/-- The computed decimal power agrees pointwise with the original natural power. -/
public theorem power_eq (exponent : Nat) : power exponent = 10 ^ exponent :=
  powerLoop_eq exponent exponent (Nat.le_refl exponent)

end Purelib.Data.Nat.Decimal
