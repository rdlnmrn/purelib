module

public import Purelib.Data.Fin
public import Purelib.Data.Fin.Remove
import Purelib.Tactic.QuotientFreeOmega
import Mathlib.Tactic.SplitIfs

/-! Skipping and compressing original finite positions. -/

public section

namespace Purelib.Data.Fin

/-- Read the value of a finite index selected by a conditional. -/
private theorem val_ite {n : Nat} (condition : Prop) [Decidable condition] (left right : Fin n) :
    (if condition then left else right).val = if condition then left.val else right.val := by
  by_cases holds : condition
  · rw [ite_eq_left holds, ite_eq_left holds]
  · rw [ite_eq_right holds, ite_eq_right holds]

/-- Read the value of a finite index selected by a dependent conditional. -/
private theorem val_dite {n : Nat} (condition : Prop) [Decidable condition]
    (left : condition → Fin n) (right : ¬ condition → Fin n) :
    (if holds : condition then left holds else right holds).val =
      if holds : condition then (left holds).val else (right holds).val := by
  by_cases holds : condition
  · rw [dite_eq_left holds, dite_eq_left holds]
  · rw [dite_eq_right holds, dite_eq_right holds]

/-- Compressing a distinct original index and skipping the removed index restores it. -/
theorem skip_remove {n : Nat} (removed value : Fin (n + 1)) (different : value ≠ removed) :
    skipIndex removed (Remove.removeFinIndex removed value different) = value := by
  apply Fin.ext
  have unequal : value.val ≠ removed.val := fun eq => different (Fin.ext eq)
  unfold Remove.removeFinIndex skipIndex
  simp only [val_ite, val_dite]
  split_ifs <;> omega0

/-- Skipping an index and then compressing it at the same original position restores it. -/
theorem remove_skip {n : Nat} (removed : Fin (n + 1)) (index : Fin n) :
    Remove.removeFinIndex removed (skipIndex removed index) (skipIndex_ne removed index) = index := by
  apply Fin.ext
  unfold Remove.removeFinIndex skipIndex
  simp only [val_ite, val_dite]
  split_ifs <;> omega0

/-- Deleting two distinct positions in either order preserves the retained index.

The second original position is the actual index produced by the first skip;
the reverse order uses its computed compressed index for the first position. -/
theorem skip_skip_comm {n : Nat} (first : Fin (n + 2)) (second : Fin (n + 1)) (index : Fin n) :
    skipIndex first (skipIndex second index) =
      skipIndex (skipIndex first second)
        (skipIndex (Remove.removeFinIndex (skipIndex first second) first
          (Ne.symm (skipIndex_ne first second))) index) := by
  apply Fin.ext
  unfold Remove.removeFinIndex skipIndex
  simp only [val_ite, val_dite]
  split_ifs <;> omega0

/-- Reversing two deleted positions shifts exactly one of the two rank sums by one.

The two alternatives retain the original first position, the second position
selected by `skipIndex`, and the first position compressed in the reverse order. -/
theorem skip_remove_rank_sum {n : Nat} (first : Fin (n + 2)) (second : Fin (n + 1)) :
    first.val + second.val + 1 =
        (skipIndex first second).val +
          (Remove.removeFinIndex (skipIndex first second) first
            (Ne.symm (skipIndex_ne first second))).val ∨
      first.val + second.val =
        (skipIndex first second).val +
          (Remove.removeFinIndex (skipIndex first second) first
            (Ne.symm (skipIndex_ne first second))).val + 1 := by
  unfold Remove.removeFinIndex skipIndex
  simp only [val_ite, val_dite]
  split_ifs <;> omega0

end Purelib.Data.Fin
