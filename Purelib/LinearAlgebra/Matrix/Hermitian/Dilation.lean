module

public import Purelib.LinearAlgebra.Matrix.Hermitian.Pullback
public import Purelib.LinearAlgebra.Matrix.Blocks
import Purelib.LinearAlgebra.Matrix.Blocks.Multiplication
import Purelib.LinearAlgebra.Matrix.Rectangular.Blocks

/-! The Hermitian dilation of a rectangular Gaussian matrix and products of dilations. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Hermitian

open Purelib.Data
open Gaussian.Basic (Canonical)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix (Rectangular)
open Purelib.LinearAlgebra.Matrix.Multiplication (mul)
open Purelib.LinearAlgebra.Matrix.Blocks (block block_ll block_lr block_rl block_rr)
open Data.Fin (addCases_split)

/-- The Hermitian dilation has the given matrix and its adjoint as opposite off-diagonal blocks. -/
@[expose] def dilation {m n : Nat} (A : Rectangular Canonical m n) : SquareMatrix Canonical (m + n) :=
  block (Rectangular.ofFn fun _ _ => 0) A (Rectangular.adjoint A) (Rectangular.ofFn fun _ _ => 0)

/-- The conjugate transpose fixes the dilation, including when the original matrix is rectangular. -/
theorem dilation_hermitian {m n : Nat} (A : Rectangular Canonical m n) : IsHermitian (dilation A) := by
  intro i j
  rcases addCases_split i with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases addCases_split j with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [dilation, block_ll, block_ll, Rectangular.ofFn_apply, Rectangular.ofFn_apply, Gaussian.Basic.conj_zero]
  · rw [dilation, block_lr, block_rl, Rectangular.adjoint_at, Gaussian.Basic.conj_conj]
  · rw [dilation, block_rl, block_lr, Rectangular.adjoint_at]
  · rw [dilation, block_rr, block_rr, Rectangular.ofFn_apply, Rectangular.ofFn_apply, Gaussian.Basic.conj_zero]

/-- Multiplying two dilations acts diagonally by AB* and A*B. -/
theorem dilation_mul {m n : Nat} (A B : Rectangular Canonical m n) :
    mul (dilation A) (dilation B) =
      block (Rectangular.mul A (Rectangular.adjoint B)) (Rectangular.ofFn fun _ _ => 0)
        (Rectangular.ofFn fun _ _ => 0) (Rectangular.mul (Rectangular.adjoint A) B) := by
  unfold dilation
  rw [SquareMatrix.Blocks.block_mul]
  apply Rectangular.ext
  intro i j
  rcases addCases_split i with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases addCases_split j with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [block_ll, block_ll, Rectangular.ofFn_apply, Rectangular.zeros_mul, Rectangular.ofFn_apply, zero_add]
  · rw [block_lr, block_lr, Rectangular.ofFn_apply, Rectangular.zeros_mul, Rectangular.mul_zeros,
      Rectangular.ofFn_apply, add_zero]
  · rw [block_rl, block_rl, Rectangular.ofFn_apply, Rectangular.mul_zeros, Rectangular.zeros_mul,
      Rectangular.ofFn_apply, add_zero]
  · rw [block_rr, block_rr, Rectangular.ofFn_apply, Rectangular.zeros_mul, Rectangular.ofFn_apply, add_zero]

end Purelib.LinearAlgebra.Matrix.Hermitian
