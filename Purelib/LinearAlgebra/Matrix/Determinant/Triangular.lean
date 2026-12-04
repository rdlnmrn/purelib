module

public import Purelib.LinearAlgebra.Matrix.Determinant.Rows

/-! Determinants of finite unit triangular matrices. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Determinant.Laplace

open Purelib.Algebra.Field (ExplicitField)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix
open Purelib.Data.Fin (addCases_split)
open Purelib.LinearAlgebra.Matrix.Multiplication (scaleIdentity)

variable {K : Type*} [ExplicitField K]

/-- An upper triangular matrix with unit diagonal has determinant one.

The triangular conditions refer to the original bounded row and column
indices. The proof recursively expands the same matrix along its first column.
-/
theorem scalarDeterminant_unitUpper : ∀ {n : Nat} (matrix : SquareMatrix K n),
    (∀ row column, column.val < row.val → matrix row column = 0) →
    (∀ index, matrix index index = 1) → scalarDeterminant n matrix = 1
  | 0, _, _, _ => rfl
  | n + 1, matrix, upper, diagonal => by
      rw [scalarDeterminant_clearFirstColumn matrix (fun row =>
        upper row.succ 0 (Nat.zero_lt_succ row.val)), diagonal 0, one_mul]
      apply scalarDeterminant_unitUpper (Blocks.tail matrix)
      · intro row column before
        rw [Blocks.tail_apply]
        exact upper row.succ column.succ (Nat.succ_lt_succ before)
      · intro index
        rw [Blocks.tail_apply, diagonal]

/-- A lower triangular matrix with unit diagonal has determinant one.

The triangular conditions refer to the original bounded row and column
indices. The proof recursively expands the same matrix along its first row.
-/
theorem scalarDeterminant_unitLower : ∀ {n : Nat} (matrix : SquareMatrix K n),
    (∀ row column, row.val < column.val → matrix row column = 0) →
    (∀ index, matrix index index = 1) → scalarDeterminant n matrix = 1
  | 0, _, _, _ => rfl
  | n + 1, matrix, lower, diagonal => by
      rw [scalarDeterminant_clearFirstRow matrix (fun column =>
        lower 0 column.succ (Nat.zero_lt_succ column.val)), diagonal 0, one_mul]
      apply scalarDeterminant_unitLower (Blocks.tail matrix)
      · intro row column before
        rw [Blocks.tail_apply]
        exact lower row.succ column.succ (Nat.succ_lt_succ before)
      · intro index
        rw [Blocks.tail_apply, diagonal]

/-- An upper block shear has determinant one for independently sized blocks.

The upper-right rectangle is retained exactly, while both diagonal blocks are
the original unit identities and the lower-left rectangle is zero.
-/
theorem scalarDeterminant_blockUpperUnit {m n : Nat} (upper : Rectangular K m n) :
    scalarDeterminant (m + n) (Blocks.block (scaleIdentity 1) upper
      (Rectangular.ofFn fun _ _ => 0) (scaleIdentity 1)) = 1 := by
  apply scalarDeterminant_unitUpper
  · intro row column before
    rcases addCases_split row with ⟨row, rfl⟩ | ⟨row, rfl⟩ <;>
      rcases addCases_split column with ⟨column, rfl⟩ | ⟨column, rfl⟩
    · rw [Blocks.block_ll, Multiplication.scaleIdentity_apply, ite_eq_right]
      intro same
      cases same
      exact Nat.lt_irrefl _ before
    · change m + column.val < row.val at before
      exact False.elim ((Nat.not_lt_of_ge
        (Nat.le_trans (Nat.le_of_lt row.isLt) (Nat.le_add_right m column.val))) before)
    · rw [Blocks.block_rl, Rectangular.ofFn_apply]
    · rw [Blocks.block_rr, Multiplication.scaleIdentity_apply, ite_eq_right]
      intro same
      cases same
      exact Nat.lt_irrefl _ before
  · intro index
    rcases addCases_split index with ⟨index, rfl⟩ | ⟨index, rfl⟩
    · rw [Blocks.block_ll, Multiplication.scaleIdentity_apply, ite_eq_left rfl]
    · rw [Blocks.block_rr, Multiplication.scaleIdentity_apply, ite_eq_left rfl]

/-- A lower block shear has determinant one for independently sized blocks.

The lower-left rectangle is retained exactly, with unit diagonal blocks and a
zero upper-right rectangle.
-/
theorem scalarDeterminant_blockLowerUnit {m n : Nat} (lower : Rectangular K n m) :
    scalarDeterminant (m + n) (Blocks.block (scaleIdentity 1)
      (Rectangular.ofFn fun _ _ => 0) lower (scaleIdentity 1)) = 1 := by
  apply scalarDeterminant_unitLower
  · intro row column before
    rcases addCases_split row with ⟨row, rfl⟩ | ⟨row, rfl⟩ <;>
      rcases addCases_split column with ⟨column, rfl⟩ | ⟨column, rfl⟩
    · rw [Blocks.block_ll, Multiplication.scaleIdentity_apply, ite_eq_right]
      intro same
      cases same
      exact Nat.lt_irrefl _ before
    · rw [Blocks.block_lr, Rectangular.ofFn_apply]
    · change m + row.val < column.val at before
      exact False.elim ((Nat.not_lt_of_ge
        (Nat.le_trans (Nat.le_of_lt column.isLt) (Nat.le_add_right m row.val))) before)
    · rw [Blocks.block_rr, Multiplication.scaleIdentity_apply, ite_eq_right]
      intro same
      cases same
      exact Nat.lt_irrefl _ before
  · intro index
    rcases addCases_split index with ⟨index, rfl⟩ | ⟨index, rfl⟩
    · rw [Blocks.block_ll, Multiplication.scaleIdentity_apply, ite_eq_left rfl]
    · rw [Blocks.block_rr, Multiplication.scaleIdentity_apply, ite_eq_left rfl]

end Purelib.LinearAlgebra.Matrix.Determinant.Laplace

end
