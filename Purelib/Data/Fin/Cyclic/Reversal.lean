module

public import Purelib.Data.Fin.Cyclic.Bijection
import Purelib.Tactic.QuotientFreeOmega

/-!
# Reversing an original finite cycle about its retained zero occurrence

The same bounded indices remain the labels. Reversal is an explicit
involution fixing zero and exchanges cyclic successor with predecessor.
-/

public section

namespace Purelib.Data.Fin.Cyclic.Reversal

/-- Reverse the original positive cycle while retaining its zero occurrence as the same anchor. -/
@[expose] def index {count : Nat} (positive : 0 < count) (position : Fin count) : Fin count :=
  if zero : position.val = 0 then ⟨0, positive⟩
  else ⟨count - position.val, by have bound := position.isLt; omega0⟩

/-- The reversed original scalar index is zero at the anchor and the complementary count elsewhere. -/
theorem index_val {count : Nat} (positive : 0 < count) (position : Fin count) :
    (index positive position).val = if position.val = 0 then 0 else count - position.val := by
  unfold index
  split <;> rfl

/-- Reversal fixes the original zero occurrence. -/
theorem index_zero {count : Nat} (positive : 0 < count) : index positive ⟨0, positive⟩ = ⟨0, positive⟩ := rfl

/-- Applying the same anchored reversal twice restores every original bounded index. -/
theorem index_involutive {count : Nat} (positive : 0 < count) (position : Fin count) :
    index positive (index positive position) = position := by
  have bound := position.isLt
  apply Fin.ext
  rewrite [index_val, index_val]
  repeat' split
  all_goals omega0

/-- Anchored reversal preserves distinct original finite occurrences. -/
theorem index_injective {count : Nat} (positive : 0 < count) : Function.Injective (index positive) := by
  intro first last same
  exact (index_involutive positive first).symm.trans
    ((congrArg (index positive) same).trans (index_involutive positive last))

/-- The original successor reads its next scalar value, wrapping precisely at the retained bound. -/
private theorem successor_val {count : Nat} (positive : 0 < count) (position : Fin count) :
    (Successor.cyclicSuccessor positive position).val = if position.val + 1 < count then position.val + 1 else 0 := by
  unfold Successor.cyclicSuccessor
  split <;> rfl

/-- The original predecessor reads its previous scalar value, wrapping precisely at the retained zero occurrence. -/
private theorem predecessor_val {count : Nat} (positive : 0 < count) (position : Fin count) :
    (Predecessor.cyclicPredecessor positive position).val =
      if position.val = 0 then count - 1 else position.val - 1 := by
  unfold Predecessor.cyclicPredecessor
  split <;> rfl

/-- Reversing an original successor gives the predecessor of its same reversed original occurrence. -/
theorem index_successor {count : Nat} (positive : 0 < count) (position : Fin count) :
    index positive (Successor.cyclicSuccessor positive position) =
      Predecessor.cyclicPredecessor positive (index positive position) := by
  have bound := position.isLt
  apply Fin.ext
  rewrite [index_val, successor_val, predecessor_val, index_val]
  repeat' split
  all_goals omega0

/-- The original forward edge after reversal ends at the reversed original source. -/
theorem successor_index_successor {count : Nat} (positive : 0 < count) (position : Fin count) :
    Successor.cyclicSuccessor positive (index positive (Successor.cyclicSuccessor positive position)) =
      index positive position := by
  rewrite [index_successor, Successor.successor_predecessor]
  rfl

end Purelib.Data.Fin.Cyclic.Reversal
