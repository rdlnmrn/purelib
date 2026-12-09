module

public import Purelib.Data.Fin.Cyclic.Successor
public import Purelib.Data.Fin.Cyclic.Predecessor
public import Purelib.Data.Fin.Bijection.Cycle
import Purelib.Tactic.QuotientFreeOmega

/-!
# Bijections and complete cycles of finite successors

The original successor and predecessor supply both retained directions.
Finite iterate arithmetic proves exact return at the original positive count
and excludes all smaller positive returns without selecting an inverse.
-/

public section

namespace Purelib.Data.Fin.Cyclic.Successor

/-- The cyclic predecessor cancels the successor at every original finite index. -/
theorem predecessor_successor {count : Nat} (positive : 0 < count) (index : Fin count) :
    Predecessor.cyclicPredecessor positive (cyclicSuccessor positive index) = index := by
  apply Fin.ext
  by_cases below : index.val + 1 < count
  · rw [cyclicSuccessor, dite_eq_left below, Predecessor.cyclicPredecessor,
      dite_eq_right (Nat.succ_ne_zero index.val)]
    change index.val + 1 - 1 = index.val
    omega0
  · rw [cyclicSuccessor, dite_eq_right below, Predecessor.cyclicPredecessor, dite_eq_left rfl]
    change count - 1 = index.val
    have bound := index.isLt
    omega0

/-- The cyclic successor cancels the predecessor at every original finite index. -/
theorem successor_predecessor {count : Nat} (positive : 0 < count) (index : Fin count) :
    cyclicSuccessor positive (Predecessor.cyclicPredecessor positive index) = index := by
  apply Fin.ext
  by_cases zero : index.val = 0
  · rw [Predecessor.cyclicPredecessor, dite_eq_left zero]
    have terminal : ¬count - 1 + 1 < count := by omega0
    rw [cyclicSuccessor, dite_eq_right terminal]
    exact zero.symm
  · rw [Predecessor.cyclicPredecessor, dite_eq_right zero]
    have below : index.val - 1 + 1 < count := by have bound := index.isLt; omega0
    rw [cyclicSuccessor, dite_eq_left below]
    change index.val - 1 + 1 = index.val
    omega0

/-- Successor and predecessor retain an executable two-sided bijection of the same finite cycle. -/
@[expose] def bijection {count : Nat} (positive : 0 < count) : Bijection count count where
  forward := cyclicSuccessor positive
  backward := Predecessor.cyclicPredecessor positive
  backward_forward := predecessor_successor positive
  forward_backward := successor_predecessor positive

/-- One successor reads the incremented original index modulo its retained positive count. -/
theorem cyclicSuccessor_val {count : Nat} (positive : 0 < count) (index : Fin count) :
    (cyclicSuccessor positive index).val = (index.val + 1) % count := by
  by_cases below : index.val + 1 < count
  · rw [cyclicSuccessor, dite_eq_left below]
    exact (Nat.mod_eq_of_lt below).symm
  · have terminal : index.val + 1 = count := by have bound := index.isLt; omega0
    rw [cyclicSuccessor, dite_eq_right below]
    change 0 = (index.val + 1) % count
    rw [terminal, Nat.mod_self]

/-- Every finite successor iterate reads its original index plus the supplied step count modulo the cycle length. -/
theorem iterateForward_val {count : Nat} (positive : 0 < count) (steps : Nat) (index : Fin count) :
    (Bijection.iterateForward (bijection positive) steps index).val = (index.val + steps) % count := by
  induction steps with
  | zero => exact (Nat.mod_eq_of_lt index.isLt).symm
  | succ steps ih =>
    rw [Bijection.iterateForward_succ]
    change (cyclicSuccessor positive (Bijection.iterateForward (bijection positive) steps index)).val = _
    rw [cyclicSuccessor_val, ih, Nat.mod_add_mod, Nat.add_assoc]

/-- Every positive finite successor bijection is one complete cycle, with no smaller positive return. -/
theorem bijection_isSingleCycle {count : Nat} (positive : 0 < count) :
    Bijection.IsSingleCycle (bijection positive) where
  return_at_count := by
    intro index
    apply Fin.ext
    rw [iterateForward_val, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt index.isLt
  no_early_return := by
    intro index steps stepPositive small returned
    have values := congrArg Fin.val returned
    rw [iterateForward_val] at values
    have bound := index.isLt
    by_cases below : index.val + steps < count
    · rw [Nat.mod_eq_of_lt below] at values
      omega0
    · have within : index.val + steps - count < count := by omega0
      rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt below), Nat.mod_eq_of_lt within] at values
      omega0

/-- In a cycle longer than three, two forward steps cannot reach the original predecessor. -/
theorem successor_successor_ne_predecessor {count : Nat} (positive : 0 < count) (long : 3 < count)
    (index : Fin count) :
    cyclicSuccessor positive (cyclicSuccessor positive index) ≠ Predecessor.cyclicPredecessor positive index := by
  intro same
  apply (bijection_isSingleCycle positive).no_early_return index 3 (by decide) long
  change cyclicSuccessor positive (cyclicSuccessor positive (cyclicSuccessor positive index)) = index
  rewrite [same, successor_predecessor]
  rfl

end Purelib.Data.Fin.Cyclic.Successor
