module

public import Purelib.LinearAlgebra.Matrix.Blocks
public import Purelib.LinearAlgebra.Matrix.Multiplication
import Purelib.Algebra.FiniteSum.Fin

/-! Multiplication of original finite matrix blocks. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Blocks

open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix
open Purelib.Algebra.FiniteSum.Fin (sumFin_congr sumFin_split)
open Purelib.Data.Fin (addCases_split)

variable {K : Type*} [CommRing K]

/-- Multiply four compatible blocks by four blocks with the same split.

Each output entry is the sum of two original rectangular products; the finite
sum in the original full product is split at the retained block boundary.
-/
theorem block_mul {m n : Nat}
    (aa : SquareMatrix K m) (ab : Rectangular K m n)
    (ba : Rectangular K n m) (bb : SquareMatrix K n)
    (cc : SquareMatrix K m) (cd : Rectangular K m n)
    (dc : Rectangular K n m) (dd : SquareMatrix K n) :
    Multiplication.mul (block aa ab ba bb) (block cc cd dc dd) =
      block
        (Rectangular.ofFn fun i j => Rectangular.mul aa cc i j + Rectangular.mul ab dc i j)
        (Rectangular.ofFn fun i j => Rectangular.mul aa cd i j + Rectangular.mul ab dd i j)
        (Rectangular.ofFn fun i j => Rectangular.mul ba cc i j + Rectangular.mul bb dc i j)
        (Rectangular.ofFn fun i j => Rectangular.mul ba cd i j + Rectangular.mul bb dd i j) := by
  apply Rectangular.ext
  intro row column
  rcases addCases_split row with ⟨row, rfl⟩ | ⟨row, rfl⟩ <;>
    rcases addCases_split column with ⟨column, rfl⟩ | ⟨column, rfl⟩ <;>
    rw [Multiplication.mul_apply, sumFin_split]
  all_goals
    conv_rhs => first | rw [block_ll] | rw [block_lr] | rw [block_rl] | rw [block_rr]
    rw [Rectangular.ofFn_apply, Rectangular.mul_at, Rectangular.mul_at]
    apply congrArg₂ (· + ·) <;> apply sumFin_congr <;> intro index <;>
      simp only [-eq_self, -iff_self, block_ll, block_lr, block_rl, block_rr] <;> rfl

/-- A block diagonal of two identity matrices is the identity on the combined coordinates. -/
theorem block_identity (m n : Nat) :
    block (SquareMatrix.Multiplication.identity : SquareMatrix K m) (Rectangular.ofFn fun _ _ => 0)
      (Rectangular.ofFn fun _ _ => 0) (SquareMatrix.Multiplication.identity : SquareMatrix K n) =
      SquareMatrix.Multiplication.identity := by
  apply Rectangular.ext
  intro i j
  rcases addCases_split i with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases addCases_split j with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [block_ll]
    unfold SquareMatrix.Multiplication.identity
    rw [matrixOfFn_apply, matrixOfFn_apply]
    by_cases eq : i = j
    · subst j; rw [ite_eq_left rfl, ite_eq_left rfl]
    · have ne : Fin.castAdd n i ≠ Fin.castAdd n j := fun h => eq (Fin.ext (congrArg (@Fin.val (m + n)) h))
      rw [ite_eq_right eq, ite_eq_right ne]
  · rw [block_lr, Rectangular.ofFn_apply, SquareMatrix.Multiplication.identity, matrixOfFn_apply, ite_eq_right]
    intro h
    have e := congrArg Fin.val h
    change i.val = m + j.val at e
    exact (Nat.not_le_of_lt i.isLt) (e.symm ▸ Nat.le_add_right m j.val)
  · rw [block_rl, Rectangular.ofFn_apply, SquareMatrix.Multiplication.identity, matrixOfFn_apply, ite_eq_right]
    intro h
    have e := congrArg Fin.val h
    change m + i.val = j.val at e
    exact (Nat.not_le_of_lt j.isLt) (e ▸ Nat.le_add_right m i.val)
  · rw [block_rr]
    unfold SquareMatrix.Multiplication.identity
    rw [matrixOfFn_apply, matrixOfFn_apply]
    by_cases eq : i = j
    · subst j; rw [ite_eq_left rfl, ite_eq_left rfl]
    · have ne : Fin.natAdd m i ≠ Fin.natAdd m j := fun h => eq (Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)))
      rw [ite_eq_right eq, ite_eq_right ne]

end Purelib.LinearAlgebra.Matrix.Blocks

end
