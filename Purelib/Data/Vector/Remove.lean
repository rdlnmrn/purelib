module

public import Purelib.Data.Vector.Basic
public import Purelib.Data.Fin.Remove

/-!
# Deleting one retained structural vector occurrence

Deletion copies only the prefix preceding the selected occurrence. Its
unchanged suffix is the original stored tail, and every remaining entry
reads the same original bounded position through finite restoration.
-/

public section

namespace Purelib.Data.Vector.Remove

open Purelib.Data renaming Vector → Vec
open Purelib.Data.Vector.Basic
open Purelib.Data.Fin.Remove

variable {K : Type*}

/-- Delete one original vector occurrence by structural recursion, retaining the exact suffix after it. -/
@[expose] def erase : {size : Nat} → Vec K (size + 1) → Fin (size + 1) → Vec K size
  | 0, .cons _ tail, _ => tail
  | _ + 1, .cons head tail, index => Fin.cases tail (fun position => .cons head (erase tail position)) index

/-- Deleting the head returns its same original retained tail literally. -/
theorem erase_zero {size : Nat} (head : K) (tail : Vec K size) : erase (.cons head tail) 0 = tail := by
  cases size <;> rfl

/-- Deleting a successor position retains the original head and recurses only on its original tail. -/
theorem erase_succ {size : Nat} (head : K) (tail : Vec K (size + 1)) (index : Fin (size + 1)) :
    erase (.cons head tail) index.succ = .cons head (erase tail index) := rfl

/-- Each remaining lookup reads the same original entry at its restored bounded position. -/
theorem erase_apply {size : Nat} (values : Vec K (size + 1)) (removed : Fin (size + 1)) (index : Fin size) :
    erase values removed index = values (restoreFinIndex removed index) := by
  induction size with
  | zero => exact Fin.elim0 index
  | succ size previous =>
      cases values with
      | cons head tail =>
          refine Fin.cases ?_ (fun removed => ?_) removed
          · rewrite [erase_zero, restoreFinIndex_zero]
            rfl
          · refine Fin.cases ?_ (fun index => ?_) index
            · rewrite [erase_succ, restoreFinIndex_succ_zero]
              rfl
            · rewrite [erase_succ, restoreFinIndex_succ_succ]
              exact previous tail removed index

/-- Every distinct original occurrence survives at its exact compressed position. -/
theorem erase_original {size : Nat} (values : Vec K (size + 1)) (removed index : Fin (size + 1))
    (different : index ≠ removed) : erase values removed (removeFinIndex removed index different) = values index :=
  (erase_apply values removed _).trans
    (congrArg (fun position => values position) (restoreFinIndex_removeFinIndex removed index different))

/-- Deleting one occurrence preserves injectivity of the original stored entry family. -/
theorem erase_injective {size : Nat} (values : Vec K (size + 1)) (removed : Fin (size + 1))
    (unique : Function.Injective (fun index => values index)) :
    Function.Injective (fun index => erase values removed index) := by
  intro first last same
  have original := (erase_apply values removed first).symm.trans (same.trans (erase_apply values removed last))
  exact restoreFinIndex_injective removed (unique original)

end Purelib.Data.Vector.Remove
