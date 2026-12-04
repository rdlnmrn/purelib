module

public import Purelib.Data.Fin.Cyclic.Predecessor
import Purelib.Data.List.OfFn.Basic

/-! # Materialization of cyclic finite words and their consecutive pairs -/

namespace Purelib.Data.List.OfFn.Cyclic

open Purelib.Data.Fin.Cyclic.Predecessor (cyclicSuccessor)

/-- Materializing two indexed words and zipping them pairs their actual original indices. -/
public theorem zip_ofFn {Alpha Beta : Type} : ∀ {count : Nat} (left : Fin count → Alpha) (right : Fin count → Beta),
    List.zip (List.ofFn left) (List.ofFn right) = List.ofFn (fun index => (left index, right index))
  | 0, _, _ => rfl
  | count + 1, left, right => by
    rw [Basic.ofFn_succ, Basic.ofFn_succ, Basic.ofFn_succ]
    exact congrArg (List.cons (left 0, right 0)) (zip_ofFn (fun index : Fin count => left index.succ)
      (fun index => right index.succ))

/-- The original cyclic successor word is the actual tail followed by the first original value. -/
public theorem successorWord {Alpha : Type} {count : Nat} (positive : 0 < count)
    (read : Fin count → Alpha) :
    List.ofFn (fun index => read (cyclicSuccessor positive index)) =
      (List.ofFn read).tail ++ (List.ofFn read).take 1 := by
  cases count with
  | zero => exact (Nat.not_lt_zero _ positive).elim
  | succ count =>
    have next (index : Fin count) : cyclicSuccessor positive index.castSucc = index.succ := by
      unfold cyclicSuccessor
      have bound : index.castSucc.val + 1 < count + 1 := index.succ.isLt
      rw [dite_eq_left bound]
      exact Fin.ext rfl
    have terminal : cyclicSuccessor positive (Fin.last count) = ⟨0, positive⟩ := by
      unfold cyclicSuccessor
      have terminal : ¬ (Fin.last count).val + 1 < count + 1 := Nat.lt_irrefl (count + 1)
      rw [dite_eq_right terminal]
    have tail : List.ofFn (fun index : Fin count => read (cyclicSuccessor positive index.castSucc)) =
        List.ofFn (fun index : Fin count => read index.succ) :=
      Basic.ofFn_congr fun index => congrArg read (next index)
    rw [Basic.ofFn_succ_last, tail, congrArg read terminal, Basic.ofFn_succ (function := read)]
    rfl

end Purelib.Data.List.OfFn.Cyclic
