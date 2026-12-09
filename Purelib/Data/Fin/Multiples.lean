module

public import Purelib.Data.Fin
import Purelib.Data.Nat.Division
import Purelib.Data.Nat.Divisibility
import Purelib.Tactic.QuotientFreeOmega

/-!
# Ordered proper multiples in a finite prefix

The original positions represent positive powers one through size minus
one. Multiplying a bounded positive rank by the supplied positive factor
selects precisely the divisible positions, with a constructive quotient
inverse and the original increasing order.
-/

namespace Purelib.Data.Fin

open Purelib.Data.Nat

/-- Select a positive proper multiple inside the original predecessor-size prefix. -/
@[expose] public def properMultiple (factor blocks : Nat) (positive : 0 < factor)
    (rank : Fin (blocks - 1)) : Fin (factor * blocks - 1) :=
  ⟨factor * (rank.val + 1) - 1, by
    have rankBelow : rank.val + 1 < blocks := by have bounded := rank.isLt; omega0
    have scaled : factor * (rank.val + 1) < factor * blocks :=
      Nat.mul_lt_mul_of_pos_left rankBelow positive
    have productPositive : 0 < factor * (rank.val + 1) :=
      Nat.mul_pos positive (Nat.zero_lt_succ rank.val)
    omega0⟩

/-- The selected original positive position is its exact displayed multiple. -/
public theorem properMultiple_power (factor blocks : Nat) (positive : 0 < factor)
    (rank : Fin (blocks - 1)) :
    (properMultiple factor blocks positive rank).val + 1 = factor * (rank.val + 1) := by
  change factor * (rank.val + 1) - 1 + 1 = factor * (rank.val + 1)
  exact Nat.sub_add_cancel (Nat.mul_pos positive (Nat.zero_lt_succ rank.val))

/-- Increasing ranks select strictly increasing original positions. -/
public theorem properMultiple_lt (factor blocks : Nat) (positive : 0 < factor)
    {first last : Fin (blocks - 1)} (before : first.val < last.val) :
    (properMultiple factor blocks positive first).val < (properMultiple factor blocks positive last).val := by
  have scaled : factor * (first.val + 1) < factor * (last.val + 1) :=
    Nat.mul_lt_mul_of_pos_left (Nat.succ_lt_succ before) positive
  have firstRead := properMultiple_power factor blocks positive first
  have lastRead := properMultiple_power factor blocks positive last
  omega0

/-- Equal selected positions retain the same original bounded rank. -/
public theorem properMultiple_injective (factor blocks : Nat) (positive : 0 < factor) :
    Function.Injective (properMultiple factor blocks positive) := by
  intro first last same
  have powers := congrArg (fun index : Fin (factor * blocks - 1) => index.val + 1) same
  rewrite [properMultiple_power, properMultiple_power] at powers
  apply Fin.ext
  have ranks := Nat.eq_of_mul_eq_mul_left positive powers
  omega0

/-- Every selected position is divisible with its original displayed rank as witness. -/
public theorem properMultiple_divides (factor blocks : Nat) (positive : 0 < factor)
    (rank : Fin (blocks - 1)) : factor ∣ (properMultiple factor blocks positive rank).val + 1 :=
  ⟨rank.val + 1, properMultiple_power factor blocks positive rank⟩

/-- A divisible proper position recovers a bounded rank from its original quotient.

The rank is quotient minus one. Its two bounds come from the same positive
position and original product bound, not a search or a chosen inverse.
-/
public theorem properMultiple_complete (factor blocks : Nat) (positive : 0 < factor)
    (index : Fin (factor * blocks - 1)) (divides : factor ∣ index.val + 1) :
    ∃ rank : Fin (blocks - 1), properMultiple factor blocks positive rank = index := by
  have quotientPositive : 0 < (index.val + 1) / factor := Division.div_pos
    (Divisibility.le_of_dvd (Nat.zero_lt_succ index.val) divides) positive
  have powerBelow : index.val + 1 < factor * blocks := by
    have bounded := index.isLt
    clear divides
    omega0
  have quotientBelow : (index.val + 1) / factor < blocks :=
    Division.div_lt_of_lt_mul powerBelow
  let rank : Fin (blocks - 1) := ⟨(index.val + 1) / factor - 1, by
    clear divides
    omega0⟩
  refine ⟨rank, ?_⟩
  apply Fin.ext
  have rankRead : rank.val + 1 = (index.val + 1) / factor := by
    change (index.val + 1) / factor - 1 + 1 = (index.val + 1) / factor
    exact Nat.sub_add_cancel quotientPositive
  have power := properMultiple_power factor blocks positive rank
  have reconstructed := Division.div_mul_cancel divides
  rewrite [rankRead, Nat.mul_comm factor ((index.val + 1) / factor), reconstructed] at power
  clear divides
  omega0

end Purelib.Data.Fin
