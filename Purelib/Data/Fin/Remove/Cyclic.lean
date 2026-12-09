module

public import Purelib.Data.Fin.Remove
public import Purelib.Data.Fin.Cyclic.Bijection
import Purelib.Tactic.QuotientFreeOmega

/-!
# Restoring cyclic neighbors after one finite deletion

The original retained order fixes the smaller cyclic successor. Restoration
follows the original successor and skips precisely the deleted occurrence.
-/

public section

namespace Purelib.Data.Fin.Remove

open Purelib.Data.Fin.Cyclic

/-- Restoration reads the same original scalar index below the deletion and its successor above it. -/
theorem restoreFinIndex_val {size : Nat} (removed : Fin (size + 1)) (index : Fin size) :
    (restoreFinIndex removed index).val = if index.val < removed.val then index.val else index.val + 1 := by
  unfold restoreFinIndex
  split <;> rfl

/-- A cyclic successor reads its next scalar index, wrapping precisely at the original bound. -/
private theorem successor_val {size : Nat} (positive : 0 < size) (index : Fin size) :
    (Successor.cyclicSuccessor positive index).val = if index.val + 1 < size then index.val + 1 else 0 := by
  unfold Successor.cyclicSuccessor
  split <;> rfl

/-- The restored smaller successor follows the original cycle, skipping exactly the removed occurrence. -/
theorem restoreFinIndex_cyclicSuccessor {size : Nat} (positive : 0 < size)
    (removed : Fin (size + 1)) (index : Fin size) :
    restoreFinIndex removed (Successor.cyclicSuccessor positive index) =
      if Successor.cyclicSuccessor (Nat.succ_pos size) (restoreFinIndex removed index) = removed then
        Successor.cyclicSuccessor (Nat.succ_pos size) removed
      else Successor.cyclicSuccessor (Nat.succ_pos size) (restoreFinIndex removed index) := by
  have bound := index.isLt
  have removedBound := removed.isLt
  by_cases skipped : Successor.cyclicSuccessor (Nat.succ_pos size) (restoreFinIndex removed index) = removed
  · rewrite [ite_eq_left skipped]
    have values := congrArg Fin.val skipped
    rewrite [successor_val, restoreFinIndex_val] at values
    apply Fin.ext
    rewrite [restoreFinIndex_val, successor_val, successor_val]
    repeat' (first | split at values | split)
    all_goals omega0
  · rewrite [ite_eq_right skipped]
    have unequal :
        (Successor.cyclicSuccessor (Nat.succ_pos size) (restoreFinIndex removed index)).val ≠ removed.val :=
      fun same => skipped (Fin.ext same)
    rewrite [successor_val, restoreFinIndex_val] at unequal
    apply Fin.ext
    rewrite [restoreFinIndex_val, successor_val, successor_val, restoreFinIndex_val]
    repeat' (first | split at unequal | split)
    all_goals omega0

end Purelib.Data.Fin.Remove
