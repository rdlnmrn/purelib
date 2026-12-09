module

import Purelib.Tactic.Ring
import Purelib.Algebra.Semiring.Nat

public import Purelib.Data.Fin.Bijection.Power
public import Purelib.Data.Fin.Bijection.Decomposition.Complete
public import Purelib.Data.Nat.GCD.Coprime
import Purelib.Data.Nat.Division
import Purelib.Data.Nat.Divisibility

/-!
# Original first-return components of a powered single cycle

The same actual bijection and positive exponent determine every return.
The original extended-Euclid quotient gives the length of each retained
orbit. The complete original decomposition then counts its stored packets.
-/

public section

namespace Purelib.Data.Fin.Bijection

open Purelib.Data.Nat

variable {count : Nat} {matching : Bijection count count}

/-- Return under any power of a single cycle is exactly zero remainder by its computed gcd quotient. -/
theorem IsSingleCycle.power_return_iff (cycle : IsSingleCycle matching) (exponent : Nat)
    (steps : Nat) (base : Fin count) :
    iterateForward (power matching exponent) steps base = base ↔
      steps % (count / (GCD.Extended.compute count exponent).gcd) = 0 := by
  cases exponent with
  | zero =>
      have countPos : 0 < count := Nat.lt_of_le_of_lt (Nat.zero_le base.val) base.isLt
      have gcdZero : (GCD.Extended.compute count 0).gcd = count := rfl
      have divSelf : count / count = 1 := Division.div_self countPos
      have iterZero : iterateForward (power matching 0) steps base = base := by
        rw [iterateForward_power, Nat.zero_mul]
        rfl
      rw [iterZero, gcdZero, divSelf]
      exact ⟨fun _ => Nat.mod_one steps, fun _ => rfl⟩
  | succ pred =>
      have positive : 0 < pred + 1 := Nat.zero_lt_succ pred
      constructor
      · intro returned
        have divides := cycle.length_dvd_of_return ((pred + 1) * steps) base
          ((iterateForward_power matching (pred + 1) steps base).symm.trans returned)
        have zero : steps * (pred + 1) % count = 0 :=
          Divisibility.mod_eq_zero_of_dvd ((Nat.mul_comm (pred + 1) steps) ▸ divides)
        exact (GCD.Coprime.mul_mod_eq_zero_iff count positive steps).mp zero
      · intro zero
        have divides : count ∣ steps * (pred + 1) := Divisibility.of_mod_eq_zero
          ((GCD.Coprime.mul_mod_eq_zero_iff count positive steps).mpr zero)
        obtain ⟨multiple, equation⟩ := divides
        rewrite [iterateForward_power, Nat.mul_comm (pred + 1) steps, equation]
        exact cycle.return_at_multiple multiple base

/-- Each actual retained orbit of any power of a single cycle has length equal to the carrier
divided by its computed gcd. -/
theorem Orbit.length_power (cycle : IsSingleCycle matching) (exponent : Nat)
    {base : Fin count} (orbit : (power matching exponent).Orbit base) :
    orbit.labels.length = count / (GCD.Extended.compute count exponent).gcd := by
  have countPositive : 0 < count := Nat.lt_of_le_of_lt (Nat.zero_le base.val) base.isLt
  have specification := GCD.Extended.compute_spec count exponent
  have divisorPositive : 0 < (GCD.Extended.compute count exponent).gcd := by
    cases exponent with
    | zero => exact countPositive
    | succ pred => exact GCD.Extended.compute_gcd_positive_right count (Nat.zero_lt_succ pred)
  have lengthPositive : 0 < count / (GCD.Extended.compute count exponent).gcd :=
    Division.div_pos (Divisibility.le_of_dvd countPositive specification.2.1) divisorPositive
  apply Nat.le_antisymm
  · exact orbit.length_le_of_return _ lengthPositive
      ((cycle.power_return_iff exponent _ base).mpr
        (Divisibility.mod_eq_zero_of_dvd (Divisibility.refl _)))
  · exact Divisibility.le_of_dvd orbit.labels_positive (Divisibility.of_mod_eq_zero
      ((cycle.power_return_iff exponent orbit.labels.length base).mp orbit.returns))

/-- The original complete powered-cycle decomposition has exactly the computed gcd many actual orbit packets. -/
theorem CompleteDecomposition.components_length_power (cycle : IsSingleCycle matching) (exponent : Nat)
    (countPositive : 0 < count)
    (decomposition : (power matching exponent).CompleteDecomposition) :
    decomposition.components.length = (GCD.Extended.compute count exponent).gcd := by
  let divisor := (GCD.Extended.compute count exponent).gcd
  let length := count / divisor
  have specification := GCD.Extended.compute_spec count exponent
  have divisorPositive : 0 < divisor := by
    cases exponent with
    | zero => exact countPositive
    | succ pred => exact GCD.Extended.compute_gcd_positive_right count (Nat.zero_lt_succ pred)
  have lengthPositive : 0 < length := Division.div_pos
    (Divisibility.le_of_dvd countPositive specification.2.1) divisorPositive
  have balance := decomposition.components_length_mul length
    (fun component _ => component.2.length_power cycle exponent)
  have original : divisor * length = count :=
    (Nat.mul_comm divisor length).trans (Division.div_mul_cancel specification.2.1)
  exact Nat.eq_of_mul_eq_mul_right lengthPositive (balance.trans original.symm)

section

attribute [local instance high] Purelib.Algebra.Semiring.Nat.commSemiring
attribute [local instance high] CommSemiring.toSemiring Semiring.toMonoid

/-- A gcd-divisible original step reaches the same actual retained powered orbit.

The computed quotient Bézout coefficients give two nonnegative powered
step counts whose difference is the required step modulo the original
cycle length. The original orbit's inverse-membership law removes the
second count; no new orbit or label enumeration is constructed.
-/
theorem Orbit.mem_of_gcd_dvd_steps (cycle : IsSingleCycle matching) (exponent : Nat)
    {base : Fin count} (orbit : (power matching exponent).Orbit base)
    (steps : Nat) (divides : (GCD.Extended.compute count exponent).gcd ∣ steps) :
    iterateForward matching steps base ∈ orbit.labels := by
  cases exponent with
  | zero =>
      obtain ⟨multiple, stepRead⟩ := divides
      have stepEq : steps = count * multiple := stepRead
      rw [stepEq, cycle.return_at_multiple multiple base]
      exact orbit.base_mem
  | succ pred =>
      let exponent := pred + 1
      have positive : 0 < exponent := Nat.zero_lt_succ pred
      let result := GCD.Extended.compute count exponent
      let left := count / result.gcd
      let right := exponent / result.gcd
      let certificate := GCD.Coprime.quotientCoprimeCertificate count positive
      have specification := GCD.Extended.compute_spec count exponent
      have countRead : left * result.gcd = count := Division.div_mul_cancel specification.2.1
      have exponentRead : right * result.gcd = exponent := Division.div_mul_cancel specification.2.2
      obtain ⟨multiple, stepRead⟩ := divides
      let forward := certificate.right.toNat * multiple
      let reverse := (-certificate.right).toNat * multiple
      have balance : count * (certificate.left.toNat * multiple) + exponent * forward =
          (count * ((-certificate.left).toNat * multiple) + exponent * reverse) + steps := by
        calc
          _ = (left * result.gcd) * (certificate.left.toNat * multiple) +
              (right * result.gcd) * forward :=
            congrArg₂ (fun actualCount actualExponent : Nat =>
              actualCount * (certificate.left.toNat * multiple) + actualExponent * forward)
              countRead.symm exponentRead.symm
          _ = result.gcd * (left * certificate.left.toNat + right * certificate.right.toNat) * multiple := by
            dsimp only [forward]
            ring1
          _ = result.gcd *
              ((left * (-certificate.left).toNat + right * (-certificate.right).toNat) + 1) * multiple :=
            congrArg (fun value : Nat => result.gcd * value * multiple) certificate.balance
          _ = (left * result.gcd) * ((-certificate.left).toNat * multiple) +
              (right * result.gcd) * reverse + result.gcd * multiple := by
            dsimp only [reverse]
            ring1
          _ = count * ((-certificate.left).toNat * multiple) + exponent * reverse + result.gcd * multiple :=
            congrArg (fun value : Nat => value + result.gcd * multiple)
              (congrArg₂ (fun actualCount actualExponent : Nat =>
                actualCount * ((-certificate.left).toNat * multiple) + actualExponent * reverse)
                countRead exponentRead)
          _ = _ := congrArg (fun value : Nat =>
            count * ((-certificate.left).toNat * multiple) + exponent * reverse + value) stepRead.symm
      have leftRead :
          iterateForward matching (count * (certificate.left.toNat * multiple) + exponent * forward) base =
            iterateForward matching (exponent * forward) base :=
        (iterateForward_add matching _ _ base).trans
          (congrArg (iterateForward matching (exponent * forward))
            (cycle.return_at_multiple (certificate.left.toNat * multiple) base))
      have rightRead :
          iterateForward matching ((count * ((-certificate.left).toNat * multiple) + exponent * reverse) + steps) base =
            iterateForward matching (exponent * reverse) (iterateForward matching steps base) := by
        have reordered : (count * ((-certificate.left).toNat * multiple) + exponent * reverse) + steps =
            count * ((-certificate.left).toNat * multiple) + (steps + exponent * reverse) :=
          (Nat.add_assoc _ _ _).trans (congrArg (Nat.add (count * ((-certificate.left).toNat * multiple)))
            (Nat.add_comm (exponent * reverse) steps))
        exact (congrArg (fun value : Nat => iterateForward matching value base) reordered).trans
          ((iterateForward_add matching _ _ base).trans
            ((congrArg (iterateForward matching (steps + exponent * reverse))
              (cycle.return_at_multiple ((-certificate.left).toNat * multiple) base)).trans
                (iterateForward_add matching steps (exponent * reverse) base)))
      have same : iterateForward (power matching exponent) forward base =
          iterateForward (power matching exponent) reverse (iterateForward matching steps base) :=
        (iterateForward_power matching exponent forward base).trans
          ((leftRead.symm.trans
            (congrArg (fun value : Nat => iterateForward matching value base) balance)).trans
              (rightRead.trans (iterateForward_power matching exponent reverse _).symm))
      have common : iterateForward (power matching exponent) reverse (iterateForward matching steps base) ∈
          orbit.labels :=
        Eq.mp (congrArg (fun value : Fin count => value ∈ orbit.labels) same)
          (orbit.iterate_mem forward orbit.base_mem)
      exact orbit.mem_of_iterate_mem reverse common

end

end Purelib.Data.Fin.Bijection
