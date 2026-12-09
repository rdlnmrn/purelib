module

public import Mathlib.Order.Basic
public import Mathlib.Data.Nat.Basic
import Purelib.Data.Nat.Subtraction
import Purelib.Data.Nat.Addition
import Purelib.Tactic.QuotientFreeOmega

open Purelib.Data.Nat

/-!
# Removing a retained finite position

The original comparison removes one index and compresses the other indices.
Direct predecessor reconstruction proves injectivity on the retained domain.
-/

namespace Purelib.Data.Fin.Remove

/-- Delete one finite position and compress every distinct retained index.

Indices below the removed position keep their value; indices above it move down by
one. The displayed inequality witness rules out the removed position and certifies
the smaller bound. -/
@[expose] public def removeFinIndex {m : Nat} (removed value : Fin (m + 1))
    (different : value ≠ removed) : Fin m :=
  if lower : value.val < removed.val then
    ⟨value.val, lower.trans_le (Nat.le_of_lt_succ removed.isLt)⟩
  else
    ⟨value.val - 1, by
      have greater : removed.val < value.val := by
        have unequal : value.val ≠ removed.val := fun equal =>
          different (Fin.ext equal)
        exact Nat.lt_of_le_of_ne (Nat.le_of_not_gt lower) (Ne.symm unequal)
      exact (Nat.sub_lt (Nat.zero_lt_of_lt greater) (by decide)).trans_le
        (Nat.le_of_lt_succ value.isLt)⟩

/-- Deleting one position remains injective on indices different from that position.

The two value ranges remain separated at the removed position. Within either range,
equality of compressed natural values recovers equality of the original retained
indices. -/
public theorem removeFinIndex_injective {m : Nat}
    (removed : Fin (m + 1)) :
    ∀ {x y : Fin (m + 1)} (xDifferent : x ≠ removed)
      (yDifferent : y ≠ removed),
      removeFinIndex removed x xDifferent =
        removeFinIndex removed y yDifferent → x = y := by
  intro x y xDifferent yDifferent equal
  unfold removeFinIndex at equal
  split at equal <;> split at equal
  · have values := congrArg Fin.val equal
    change x.val = y.val at values
    exact Fin.ext values
  · rename_i xLower yNotLower
    have yGreater : removed.val < y.val := by
      have unequal : y.val ≠ removed.val := fun values =>
        yDifferent (Fin.ext values)
      exact Nat.lt_of_le_of_ne (Nat.le_of_not_gt yNotLower) (Ne.symm unequal)
    have values := congrArg Fin.val equal
    change x.val = y.val - 1 at values
    have removedLeYPredecessor : removed.val ≤ y.val - 1 :=
      by
        have restored : y.val - 1 + 1 = y.val :=
          (Nat.add_comm (y.val - 1) 1).trans
            (Subtraction.add_sub_of_le
              (Nat.succ_le_of_lt (Nat.zero_lt_of_lt yGreater)))
        have shifted : removed.val + 1 ≤ y.val - 1 + 1 :=
          restored.symm ▸ Nat.succ_le_of_lt yGreater
        obtain ⟨extra, equation⟩ := Nat.le.dest shifted
        rewrite [Nat.add_assoc, Nat.add_comm 1 extra, ← Nat.add_assoc] at equation
        exact Nat.le.intro (Addition.add_right_cancel equation)
    rw [← values] at removedLeYPredecessor
    exact False.elim ((Nat.not_le_of_gt xLower) removedLeYPredecessor)
  · rename_i xNotLower yLower
    have xGreater : removed.val < x.val := by
      have unequal : x.val ≠ removed.val := fun values =>
        xDifferent (Fin.ext values)
      exact Nat.lt_of_le_of_ne (Nat.le_of_not_gt xNotLower) (Ne.symm unequal)
    have values := congrArg Fin.val equal
    change x.val - 1 = y.val at values
    have removedLeXPredecessor : removed.val ≤ x.val - 1 :=
      by
        have restored : x.val - 1 + 1 = x.val :=
          (Nat.add_comm (x.val - 1) 1).trans
            (Subtraction.add_sub_of_le
              (Nat.succ_le_of_lt (Nat.zero_lt_of_lt xGreater)))
        have shifted : removed.val + 1 ≤ x.val - 1 + 1 :=
          restored.symm ▸ Nat.succ_le_of_lt xGreater
        obtain ⟨extra, equation⟩ := Nat.le.dest shifted
        rewrite [Nat.add_assoc, Nat.add_comm 1 extra, ← Nat.add_assoc] at equation
        exact Nat.le.intro (Addition.add_right_cancel equation)
    rw [values] at removedLeXPredecessor
    exact False.elim ((Nat.not_le_of_gt yLower) removedLeXPredecessor)
  · rename_i xNotLower yNotLower
    have xGreater : removed.val < x.val := by
      have unequal : x.val ≠ removed.val := fun values =>
        xDifferent (Fin.ext values)
      exact Nat.lt_of_le_of_ne (Nat.le_of_not_gt xNotLower) (Ne.symm unequal)
    have yGreater : removed.val < y.val := by
      have unequal : y.val ≠ removed.val := fun values =>
        yDifferent (Fin.ext values)
      exact Nat.lt_of_le_of_ne (Nat.le_of_not_gt yNotLower) (Ne.symm unequal)
    have values := congrArg Fin.val equal
    change x.val - 1 = y.val - 1 at values
    have xPredecessor : x.val - 1 + 1 = x.val :=
      (Nat.add_comm (x.val - 1) 1).trans
        (Subtraction.add_sub_of_le
          (Nat.succ_le_of_lt (Nat.zero_lt_of_lt xGreater)))
    have yPredecessor : y.val - 1 + 1 = y.val :=
      (Nat.add_comm (y.val - 1) 1).trans
        (Subtraction.add_sub_of_le
          (Nat.succ_le_of_lt (Nat.zero_lt_of_lt yGreater)))
    apply Fin.ext
    calc
      x.val = x.val - 1 + 1 := xPredecessor.symm
      _ = y.val - 1 + 1 := congrArg (fun value => value + 1) values
      _ = y.val := yPredecessor

/-- Restore an original position after deleting one finite occurrence.

Positions below the removed occurrence retain their values. Later
positions shift up by one, preserving their order and original bounds.
-/
@[expose] public def restoreFinIndex {size : Nat} (removed : Fin (size + 1)) (index : Fin size) :
    Fin (size + 1) :=
  if index.val < removed.val then index.castSucc else index.succ

/-- A restored position never reads the deleted original occurrence. -/
public theorem restoreFinIndex_ne {size : Nat} (removed : Fin (size + 1)) (index : Fin size) :
    restoreFinIndex removed index ≠ removed := by
  intro same
  have values := congrArg Fin.val same
  unfold restoreFinIndex at values
  split at values <;> simp only [Fin.val_castSucc, Fin.val_succ] at values <;> omega0

/-- Compressing a restored original position recovers its same retained smaller index. -/
public theorem removeFinIndex_restoreFinIndex {size : Nat} (removed : Fin (size + 1)) (index : Fin size) :
    removeFinIndex removed (restoreFinIndex removed index) (restoreFinIndex_ne removed index) = index := by
  apply Fin.ext
  by_cases lower : index.val < removed.val
  · have restored : (restoreFinIndex removed index).val = index.val := by
      unfold restoreFinIndex
      rewrite [ite_eq_left lower]
      rfl
    unfold removeFinIndex
    split
    · exact restored
    · rename_i notLower
      exact (notLower (restored ▸ lower)).elim
  · have restored : (restoreFinIndex removed index).val = index.val + 1 := by
      unfold restoreFinIndex
      rewrite [ite_eq_right lower]
      rfl
    unfold removeFinIndex
    split
    · rename_i below
      have bound : index.val + 1 < removed.val := restored ▸ below
      omega0
    · change (restoreFinIndex removed index).val - 1 = index.val
      rewrite [restored]
      omega0

/-- Restoring a compressed position recovers that same distinct original occurrence. -/
public theorem restoreFinIndex_removeFinIndex {size : Nat} (removed value : Fin (size + 1))
    (different : value ≠ removed) : restoreFinIndex removed (removeFinIndex removed value different) = value :=
  removeFinIndex_injective removed (restoreFinIndex_ne removed _) different
    (removeFinIndex_restoreFinIndex removed _)

/-- Original positions restored from the retained smaller index family remain distinct. -/
public theorem restoreFinIndex_injective {size : Nat} (removed : Fin (size + 1)) :
    Function.Injective (restoreFinIndex removed) := by
  intro first last same
  have values := congrArg Fin.val same
  unfold restoreFinIndex at values
  split at values <;> split at values <;>
    simp only [Fin.val_castSucc, Fin.val_succ] at values <;> apply Fin.ext <;> omega0

/-- Removing zero restores every retained index as its original successor. -/
public theorem restoreFinIndex_zero {size : Nat} (index : Fin size) :
    restoreFinIndex (0 : Fin (size + 1)) index = index.succ := by
  unfold restoreFinIndex
  rewrite [ite_eq_right (show ¬index.val < (0 : Fin (size + 1)).val by change ¬index.val < 0; omega0)]
  rfl

/-- Removing a successor occurrence keeps the original zero position. -/
public theorem restoreFinIndex_succ_zero {size : Nat} (removed : Fin (size + 1)) :
    restoreFinIndex removed.succ (0 : Fin (size + 1)) = (0 : Fin (size + 2)) := by
  unfold restoreFinIndex
  rewrite [ite_eq_left (show (0 : Fin (size + 1)).val < removed.succ.val by change 0 < removed.val + 1; omega0)]
  rfl

/-- Restoring two successor positions preserves the same original head and shifted tail coordinates. -/
public theorem restoreFinIndex_succ_succ {size : Nat} (removed : Fin (size + 1)) (index : Fin size) :
    restoreFinIndex removed.succ index.succ = (restoreFinIndex removed index).succ := by
  apply Fin.ext
  unfold restoreFinIndex
  by_cases below : index.val < removed.val
  · have shifted : index.succ.val < removed.succ.val := Nat.succ_lt_succ below
    rewrite [ite_eq_left shifted, ite_eq_left below]
    rfl
  · have shifted : ¬index.succ.val < removed.succ.val :=
      fun before => below (Nat.lt_of_succ_lt_succ before)
    rewrite [ite_eq_right shifted, ite_eq_right below]
    rfl

end Purelib.Data.Fin.Remove
