module

public import Init.Data.Fin.Basic
public import Purelib.Data.Nat.Subtraction

/-! # Dependent cases for a bounded sum index -/

public section

namespace Purelib.Data.Fin

open Purelib.Data.Nat

universe u

/-- Split a bounded sum index while retaining its dependent result type.

The left branch keeps the original natural coordinate. The right branch subtracts
the left size. In either branch the embedding equality transports the supplied
result to the original finite index.
-/
@[expose, elab_as_elim] def addCasesDependent {leftSize rightSize : Nat}
    {motive : Fin (leftSize + rightSize) → Sort u}
    (left : (index : Fin leftSize) → motive (index.castAdd rightSize))
    (right : (index : Fin rightSize) → motive (index.natAdd leftSize))
    (index : Fin (leftSize + rightSize)) : motive index :=
  if below : index.val < leftSize then
    let first : Fin leftSize := ⟨index.val, below⟩
    have embedding : first.castAdd rightSize = index := Fin.eq_of_val_eq rfl
    embedding ▸ left first
  else
    have leftAtMost : leftSize ≤ index.val := Nat.le_of_not_lt below
    let last : Fin rightSize := ⟨index.val - leftSize,
      Subtraction.sub_lt_left_of_lt_add leftAtMost index.isLt⟩
    have embedding : last.natAdd leftSize = index :=
      Fin.eq_of_val_eq (Subtraction.add_sub_of_le leftAtMost)
    embedding ▸ right last

end Purelib.Data.Fin
