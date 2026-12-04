module

import Purelib.Tactic.QuotientFreeOmega
public import Purelib.Data.Fin.Bijection.Basic
import Mathlib.Algebra.GroupWithZero.Nat

section
public section

/-!
# The finite permutation of a positive torus band

The ascending Artin band moves strand zero to the last position and every
other strand down by one.  This file proves that fact by evaluating each
displayed adjacent transposition.  The auxiliary arithmetic acts only on a
bounded natural prefix and is fully executable.
-/

namespace Purelib.Data.Fin.Cyclic.Predecessor

/-! ## The standard cyclic predecessor -/

/-- Move one step backwards in a nonempty cyclic finite index type.

Zero wraps to count - 1; a nonzero index decreases by one. The positive count certifies the wraparound index and both
branches retain the Fin count bound. -/
@[expose] def cyclicPredecessor {count : Nat} (positive : 0 < count)
    (index : Fin count) : Fin count :=
  if zero : index.val = 0 then
    ⟨count - 1, by omega⟩
  else
    ⟨index.val - 1, by omega⟩

open Purelib.Data.Fin.Cyclic
/-- The cyclic predecessor of zero is the last index. -/
@[simp] theorem cyclicPredecessor_zero {count : Nat} (positive : 0 < count) :
    cyclicPredecessor positive ⟨0, positive⟩ = ⟨count - 1, by omega⟩ := by
  unfold cyclicPredecessor
  rw [dite_eq_left rfl]

/-- The cyclic predecessor of a nonzero index decreases its value by one. -/
theorem cyclicPredecessor_of_ne_zero {count : Nat} (positive : 0 < count)
    (index : Fin count) (nonzero : index.val ≠ 0) :
    cyclicPredecessor positive index = ⟨index.val - 1, by omega⟩ := by
  unfold cyclicPredecessor
  rw [dite_eq_right nonzero]

/-- Advance one bounded position in the original nonempty cyclic index type.

The final position wraps to zero; every other original index advances
by one. The positive original count certifies the same bounded carrier.
-/
@[expose] def cyclicSuccessor {count : Nat} (positive : 0 < count) (index : Fin count) : Fin count :=
  if following : index.val + 1 < count then ⟨index.val + 1, following⟩ else ⟨0, positive⟩

/-- Advancing after the original cyclic predecessor recovers the same bounded index. -/
theorem cyclicSuccessor_predecessor {count : Nat} (positive : 0 < count) (index : Fin count) :
    cyclicSuccessor positive (cyclicPredecessor positive index) = index := by
  by_cases zero : index.val = 0
  · have terminal : ¬ count - 1 + 1 < count := by
      rewrite [Nat.sub_add_cancel (Nat.one_le_of_lt positive)]
      exact Nat.lt_irrefl count
    unfold cyclicPredecessor
    rewrite [dite_eq_left zero]
    unfold cyclicSuccessor
    rewrite [dite_eq_right terminal]
    exact Fin.ext zero.symm
  · have restored : index.val - 1 + 1 = index.val :=
      Nat.sub_add_cancel (Nat.one_le_of_lt (Nat.pos_of_ne_zero zero))
    have following : index.val - 1 + 1 < count := by
      rewrite [restored]
      exact index.isLt
    rewrite [cyclicPredecessor_of_ne_zero positive index zero]
    unfold cyclicSuccessor
    rewrite [dite_eq_left following]
    exact Fin.ext restored

/-- Retreating after the cyclic successor recovers the same original bounded index. -/
theorem cyclicPredecessor_successor {count : Nat} (positive : 0 < count) (index : Fin count) :
    cyclicPredecessor positive (cyclicSuccessor positive index) = index := by
  by_cases following : index.val + 1 < count
  · unfold cyclicSuccessor
    rewrite [dite_eq_left following]
    rewrite [cyclicPredecessor_of_ne_zero positive _ (Nat.succ_ne_zero index.val)]
    exact Fin.ext rfl
  · have terminal : count = index.val + 1 :=
      Nat.le_antisymm (Nat.le_of_not_gt following) (Nat.succ_le_of_lt index.isLt)
    have restored : count - 1 = index.val := congrArg (fun size : Nat => size - 1) terminal
    unfold cyclicSuccessor
    rewrite [dite_eq_right following, cyclicPredecessor_zero]
    exact Fin.ext restored

/-- The same original cyclic advance and retreat form an explicit finite bijection. -/
def cyclicBijection {count : Nat} (positive : 0 < count) : Purelib.Data.Fin.Bijection count count where
  forward := cyclicSuccessor positive
  backward := cyclicPredecessor positive
  backward_forward := cyclicPredecessor_successor positive
  forward_backward := cyclicSuccessor_predecessor positive

/-- The original cyclic bijection reads the actual forward bounded step. -/
theorem cyclicBijection_forward {count : Nat} (positive : 0 < count) (index : Fin count) :
    (cyclicBijection positive).forward index = cyclicSuccessor positive index := by rfl

/-- The original cyclic bijection reads its actual retained cyclic predecessor. -/
theorem cyclicBijection_backward {count : Nat} (positive : 0 < count) (index : Fin count) :
    (cyclicBijection positive).backward index = cyclicPredecessor positive index := by rfl

end Purelib.Data.Fin.Cyclic.Predecessor

end

section
public section

namespace Purelib.Data.Fin.Cyclic.Predecessor

/-! ## Finite wrap arithmetic -/

open Purelib.Data.Fin.Cyclic in
/-- Record the wrap count for one cyclic predecessor step.

The predecessor value plus one equals the original value plus a natural multiple of the cycle length. The witness is one
at zero and zero at every other index. -/
theorem cyclicPredecessor_balance {count : Nat} (positive : 0 < count)
    (index : Fin count) :
    ∃ wraps : Nat,
      (cyclicPredecessor positive index).val + 1 =
        index.val + wraps * count := by
  by_cases zero : index.val = 0
  · refine ⟨1, ?_⟩
    unfold cyclicPredecessor
    rw [dite_eq_left zero]
    change (count - 1) + 1 = index.val + 1 * count
    rw [Nat.one_mul]
    omega
  · refine ⟨0, ?_⟩
    unfold cyclicPredecessor
    rw [dite_eq_right zero]
    change (index.val - 1) + 1 = index.val + 0 * count
    rw [Nat.zero_mul, Nat.add_zero]
    omega
end Purelib.Data.Fin.Cyclic.Predecessor

end
