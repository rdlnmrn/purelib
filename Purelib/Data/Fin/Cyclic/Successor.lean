module

public import Init.Data.Fin.Basic
import Purelib.Tactic.QuotientFreeOmega

/-! # Successors in a nonempty finite cycle -/

public section

namespace Purelib.Data.Fin.Cyclic.Successor

/-- Increment a nonterminal finite index and wrap the final index to zero. -/
@[expose] def cyclicSuccessor {count : Nat} (positive : 0 < count) (index : Fin count) : Fin count :=
  if below : index.val + 1 < count then
    ⟨index.val + 1, below⟩
  else
    ⟨0, positive⟩

/-- A nonterminal cyclic index retains its ordinary successor and supplied bound. -/
theorem cyclicSuccessor_of_lt {count : Nat} (positive : 0 < count) (index : Fin count)
    (below : index.val + 1 < count) : cyclicSuccessor positive index = ⟨index.val + 1, below⟩ := by
  unfold cyclicSuccessor
  exact dite_eq_left below

/-- A terminal cyclic index returns zero with the original positivity witness. -/
theorem cyclicSuccessor_of_not_lt {count : Nat} (positive : 0 < count) (index : Fin count)
    (notBelow : ¬index.val + 1 < count) : cyclicSuccessor positive index = ⟨0, positive⟩ := by
  unfold cyclicSuccessor
  exact dite_eq_right notBelow

/-- The cyclic successor of a nonterminal index is its ordinary successor. -/
theorem cyclicSuccessor_castSucc {count : Nat} (positive : 0 < count + 1) (index : Fin count) :
    cyclicSuccessor positive index.castSucc = index.succ := by
  apply Fin.ext
  unfold cyclicSuccessor
  split
  · rfl
  · rename_i notBelow
    exact (notBelow (Nat.succ_lt_succ index.isLt)).elim

/-- The cyclic successor of the final index is zero. -/
theorem cyclicSuccessor_last {count : Nat} (positive : 0 < count + 1) :
    cyclicSuccessor positive (Fin.last count) = 0 := by
  apply Fin.ext
  unfold cyclicSuccessor
  split
  · rename_i below
    have lastValue : (Fin.last count).val = count := rfl
    omega0
  · rfl

end Purelib.Data.Fin.Cyclic.Successor
