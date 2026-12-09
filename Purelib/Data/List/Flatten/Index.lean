module

import Purelib.Data.List.Flatten
import Purelib.Data.List.Append
import Purelib.Data.List.Permutation

/-! Uniform retained list blocks have an exact product-coordinate lookup.
The supplied rows and their actual child lists remain unchanged. -/

namespace Purelib.Data.List.Flatten

open Purelib.Data.List

universe u v

/-- A bounded row and child give a bounded product-coordinate position in uniform concatenated blocks. -/
public theorem flatMap_index_lt {Alpha : Type u} {Beta : Type v}
    (values : List Alpha) (fiber : Alpha → List Beta) (count : Nat)
    (fiberLength : ∀ value ∈ values, (fiber value).length = count)
    (row : Fin values.length) (column : Fin count) :
    row.val * count + column.val < (values.flatMap fiber).length := by
  have first : row.val * count + column.val < row.val * count + count :=
    Nat.add_lt_add_left column.isLt (row.val * count)
  have shift : row.val * count + count = (row.val + 1) * count := (Nat.succ_mul row.val count).symm
  have paid : (row.val + 1) * count ≤ values.length * count :=
    Nat.mul_le_mul_right count (Nat.succ_le_of_lt row.isLt)
  exact Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_eq first shift) paid)
    (flatMap_length_of_constant values fiber count fiberLength).symm

/-- Reading a uniform concatenation uses the same original row and native child position.

The index is the row number times its retained block width plus the child
number. Structural recursion follows the original rows, preserving their
child lists and repeated row values without another search or enumeration.
-/
public theorem getElem_flatMap_uniform {Alpha : Type u} {Beta : Type v}
    (values : List Alpha) (fiber : Alpha → List Beta) (count : Nat)
    (fiberLength : ∀ value ∈ values, (fiber value).length = count)
    (row : Nat) (rowBound : row < values.length) (column : Nat) (columnBound : column < count)
    (combinedBound : row * count + column < (values.flatMap fiber).length) :
    (values.flatMap fiber)[row * count + column]'combinedBound =
      (fiber (values[row]'rowBound))[column]'
        (Nat.lt_of_lt_of_eq columnBound (fiberLength _ (List.getElem_mem rowBound)).symm) := by
  induction values generalizing row column with
  | nil => exact (Nat.not_lt_zero row rowBound).elim
  | cons head tail retained =>
      have word := flatMap_cons fiber head tail
      have headLength := fiberLength head List.mem_cons_self
      cases row with
      | zero =>
          have indexEq : 0 * count + column = column := by rewrite [Nat.zero_mul, Nat.zero_add]; rfl
          have bound : column < (fiber head ++ tail.flatMap fiber).length :=
            Nat.lt_of_lt_of_eq (indexEq ▸ combinedBound) (congrArg List.length word)
          exact (getElem_congr word indexEq combinedBound).trans
            (Append.getElem_append_left (fiber head) (tail.flatMap fiber) column
              (Nat.lt_of_lt_of_eq columnBound headLength.symm) bound)
      | succ row =>
          have shift : (row + 1) * count + column = (fiber head).length + (row * count + column) := by
            rewrite [headLength, Nat.succ_mul]
            exact (Nat.add_assoc (row * count) count column).trans
              (Nat.add_left_comm (row * count) count column)
          have shifted : (fiber head).length + (row * count + column) <
              (fiber head ++ tail.flatMap fiber).length :=
            Nat.lt_of_lt_of_eq (shift ▸ combinedBound) (congrArg List.length word)
          have tailBound : row * count + column < (tail.flatMap fiber).length :=
            Nat.lt_of_add_lt_add_left (Nat.lt_of_lt_of_eq shifted (Append.length_append _ _))
          have original := retained
            (fiberLength := fun value member => fiberLength value (List.mem_cons_of_mem head member))
            (row := row) (rowBound := Nat.lt_of_succ_lt_succ rowBound)
            (column := column) (columnBound := columnBound) (combinedBound := tailBound)
          exact (getElem_congr word shift combinedBound).trans
            ((Append.getElem_append_right (fiber head) (tail.flatMap fiber) (row * count + column)
              tailBound shifted).trans original)

/-- A common member of duplicate-free concatenated blocks identifies its original block index.

Both positions refer to the same retained list of blocks. Duplicate-freeness
excludes a member shared by different occurrences, including equal blocks
appearing at distinct positions.
-/
public theorem index_eq_of_common_member {Alpha : Type u} {Beta : Type v}
    (values : List Alpha) (fiber : Alpha → List Beta)
    (unique : (values.flatMap fiber).Nodup)
    (first last : Fin values.length) (label : Beta)
    (firstMember : label ∈ fiber (values[first.val]'first.isLt))
    (lastMember : label ∈ fiber (values[last.val]'last.isLt)) : first = last := by
  induction values with
  | nil => exact Fin.elim0 first
  | cons head tail ih =>
      have parts := Permutation.nodup_append_parts
        ((congrArg (fun word : List Beta => word.Nodup) (flatMap_cons fiber head tail)).mp unique)
      rcases first with ⟨first, firstBound⟩
      rcases last with ⟨last, lastBound⟩
      cases first with
      | zero =>
          cases last with
          | zero => rfl
          | succ last =>
              have member : label ∈ tail.flatMap fiber := mem_flatMap.mpr
                ⟨tail[last]'(Nat.lt_of_succ_lt_succ lastBound),
                  List.getElem_mem (Nat.lt_of_succ_lt_succ lastBound), lastMember⟩
              exact (parts.2.2 label firstMember label member rfl).elim
      | succ first =>
          cases last with
          | zero =>
              have member : label ∈ tail.flatMap fiber := mem_flatMap.mpr
                ⟨tail[first]'(Nat.lt_of_succ_lt_succ firstBound),
                  List.getElem_mem (Nat.lt_of_succ_lt_succ firstBound), firstMember⟩
              exact (parts.2.2 label lastMember label member rfl).elim
          | succ last =>
              have same := ih parts.2.1
                ⟨first, Nat.lt_of_succ_lt_succ firstBound⟩
                ⟨last, Nat.lt_of_succ_lt_succ lastBound⟩ firstMember lastMember
              exact Fin.ext (congrArg (fun index : Fin tail.length => index.val + 1) same)

end Purelib.Data.List.Flatten
