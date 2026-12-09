module

public import Purelib.Data.Fin.Bijection.Cycle
public import Purelib.Data.Nat.Coprime.Basic
import Purelib.Data.Nat.Division
import Purelib.Data.Nat.Divisibility
import Purelib.Tactic.QuotientFreeOmega

/-!
# Powers of retained finite bijections

Finite composition retains both maps and their original inverse laws. A power
of a single cycle is again a single cycle when the exponent and cycle length
have an executable Bézout certificate.
-/

public section

namespace Purelib.Data.Fin.Bijection

open Purelib.Data.Nat

/-- Compose a retained finite bijection with itself a displayed number of times.

Both maps are computed from the original bijection. The zero power retains
the identity maps, and each successor composes one further forward step. -/
@[expose] def power {count : Nat} (bijection : Bijection count count) :
    Nat → Bijection count count
  | 0 => Bijection.identity count
  | steps + 1 => bijection.comp (power bijection steps)

/-- The forward map of a retained power executes the original forward iteration. -/
theorem power_forward {count : Nat} (bijection : Bijection count count) :
    ∀ (steps : Nat) (index : Fin count),
      (power bijection steps).forward index = iterateForward bijection steps index
  | 0, _ => rfl
  | steps + 1, index => by
      change bijection.forward ((power bijection steps).forward index) =
        bijection.forward (iterateForward bijection steps index)
      rw [power_forward bijection steps index]

/-- The backward map of a retained power executes the original inverse iteration. -/
theorem power_backward {count : Nat} (bijection : Bijection count count) :
    ∀ (steps : Nat) (index : Fin count),
      (power bijection steps).backward index = iterateForward bijection.reverse steps index
  | 0, _ => rfl
  | steps + 1, index => by
      change (power bijection steps).backward (bijection.backward index) =
        bijection.backward (iterateForward bijection.reverse steps index)
      rw [power_backward bijection steps]
      exact Iteration.iterateForward_commutes_forward bijection.reverse steps index

/-- A power of the reversed bijection agrees pointwise with the inverse power. -/
theorem power_reverse_forward {count : Nat} (bijection : Bijection count count)
    (steps : Nat) (index : Fin count) :
    (power bijection.reverse steps).forward index = (power bijection steps).backward index :=
  (power_forward bijection.reverse steps index).trans (power_backward bijection steps index).symm

/-- Adjacent powers cancel to one original forward step.

The backward map of the preceding power uses that same retained power's
inverse law, so no independent inverse selection is involved. -/
theorem power_succ_cancel_forward {count : Nat} (bijection : Bijection count count)
    (steps : Nat) (index : Fin count) :
    (power bijection (steps + 1)).forward ((power bijection steps).backward index) =
      bijection.forward index := by
  change bijection.forward
      ((power bijection steps).forward ((power bijection steps).backward index)) =
    bijection.forward index
  rw [(power bijection steps).forward_backward]

/-- Repeated powered steps execute the product of the two original step counts. -/
theorem iterateForward_power {count : Nat} (bijection : Bijection count count)
    (steps repeats : Nat) (index : Fin count) :
    iterateForward (power bijection steps) repeats index =
      iterateForward bijection (steps * repeats) index := by
  induction repeats with
  | zero => rw [Nat.mul_zero]; rfl
  | succ repeats inductionHypothesis =>
      rw [iterateForward_succ, power_forward, inductionHypothesis, Nat.mul_succ]
      exact (iterateForward_add bijection (steps * repeats) steps index).symm

namespace IsSingleCycle

/-- Every natural multiple of the retained full cycle length returns to its start. -/
theorem return_at_multiple {count : Nat} {bijection : Bijection count count}
    (cycle : IsSingleCycle bijection) (multiple : Nat) (index : Fin count) :
    iterateForward bijection (count * multiple) index = index := by
  induction multiple with
  | zero => rw [Nat.mul_zero]; rfl
  | succ multiple inductionHypothesis =>
      rw [Nat.mul_succ, iterateForward_add, inductionHypothesis, cycle.return_at_count]

/-- Reducing a step count modulo the retained cycle length preserves its endpoint. -/
theorem iterateForward_mod {count : Nat} {bijection : Bijection count count}
    (cycle : IsSingleCycle bijection) (steps : Nat) (index : Fin count) :
    iterateForward bijection steps index = iterateForward bijection (steps % count) index := by
  calc
    iterateForward bijection steps index =
        iterateForward bijection (steps % count + count * (steps / count)) index :=
      congrArg (fun value => iterateForward bijection value index) (Division.mod_add_div steps count).symm
    _ = iterateForward bijection (count * (steps / count))
        (iterateForward bijection (steps % count) index) :=
      iterateForward_add bijection _ _ index
    _ = iterateForward bijection (steps % count) index := cycle.return_at_multiple _ _

/-- Every return time of a retained single cycle is divisible by its full length. -/
theorem length_dvd_of_return {count : Nat} {bijection : Bijection count count}
    (cycle : IsSingleCycle bijection) (steps : Nat) (index : Fin count)
    (returned : iterateForward bijection steps index = index) : count ∣ steps := by
  have countPositive : 0 < count := Nat.lt_of_le_of_lt (Nat.zero_le index.val) index.isLt
  have remainderReturns : iterateForward bijection (steps % count) index = index :=
    (cycle.iterateForward_mod steps index).symm.trans returned
  have remainderZero : steps % count = 0 := by
    by_cases zero : steps % count = 0
    · exact zero
    · have positive : 0 < steps % count := by omega0
      exact (cycle.no_early_return index (steps % count) positive
        (Nat.mod_lt steps countPositive) remainderReturns).elim
  exact Divisibility.of_mod_eq_zero remainderZero

/-- A Bézout-coprime power of a retained single cycle is again a single cycle.

An early return would make the cycle length divide the exponent times the
return time. The retained Bézout coefficients cancel the exponent and force
the original full cycle length to be no larger than that return time. -/
theorem power_coprime {count : Nat} {bijection : Bijection count count}
    (cycle : IsSingleCycle bijection) (steps : Nat)
    (coprime : Coprime.Basic.CoprimeCertificate count steps) :
    IsSingleCycle (power bijection steps) where
  return_at_count := by
    intro index
    rw [iterateForward_power, Nat.mul_comm steps count]
    exact cycle.return_at_multiple steps index
  no_early_return := by
    intro index repeats positive small returned
    rw [iterateForward_power] at returned
    have dividesProduct := cycle.length_dvd_of_return (steps * repeats) index returned
    rw [Nat.mul_comm steps repeats] at dividesProduct
    have divides := coprime.dvd_of_dvd_mul_right dividesProduct
    exact (Nat.not_le_of_gt small) (Divisibility.le_of_dvd positive divides)

end IsSingleCycle

end Purelib.Data.Fin.Bijection
