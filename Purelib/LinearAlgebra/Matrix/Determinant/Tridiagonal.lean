module

public import Purelib.LinearAlgebra.Matrix.Determinant.Laplace
public import Purelib.LinearAlgebra.Matrix.Blocks
import Purelib.LinearAlgebra.Matrix.Determinant.Rows
import Purelib.Tactic.Ring

/-! Continuant expansion at the end of a tridiagonal matrix. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Determinant.Laplace

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_succ sumFin_congr sumFin_zero)
open Purelib.Data.Fin (skipIndex)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix (matrixOfFn_apply)

variable {K : Type*} [ExplicitField K]

omit [ExplicitField K] in
/-- Removing row zero and column zero gives the principal tail. -/
private theorem firstMinor_zero {n : Nat} (A : SquareMatrix K (n + 1)) :
    Minor.scalarFirstColumnMinor A 0 = Blocks.tail A := by
  apply matrix_ext
  intro i j
  rw [Minor.scalarFirstColumnMinor, matrixOfFn_apply, Blocks.tail_apply]
  have skip : skipIndex (0 : Fin (n + 1)) i = i.succ := by
    unfold skipIndex
    split
    · rename_i before; exact (Nat.not_lt_zero i.val before).elim
    · rfl
  rw [skip]

/-- Only the first two entries of the leading row and column enter this two-term expansion.
No pivot or determinant is required to be nonzero. -/
theorem scalarDeterminant_tridiagonal_step {n : Nat} (A : SquareMatrix K (n + 2))
    (col : ∀ i : Fin n, A i.succ.succ 0 = 0) (row : ∀ j : Fin n, A 0 j.succ.succ = 0) :
    scalarDeterminant (n + 2) A = A 0 0 * scalarDeterminant (n + 1) (Blocks.tail A) -
      A (0 : Fin (n + 1)).succ 0 * A 0 (0 : Fin (n + 1)).succ * scalarDeterminant n (Blocks.tail (Blocks.tail A)) := by
  let second := (0 : Fin (n + 1)).succ
  let B := Minor.scalarFirstColumnMinor A second
  have first (j : Fin (n + 1)) : B 0 j = A 0 j.succ := by
    rw [show B = Minor.scalarFirstColumnMinor A second from rfl, Minor.scalarFirstColumnMinor, matrixOfFn_apply]
    rfl
  have tail : Blocks.tail B = Blocks.tail (Blocks.tail A) := by
    apply matrix_ext
    intro i j
    rw [Blocks.tail_apply, Blocks.tail_apply, Blocks.tail_apply]
    dsimp only [B, Minor.scalarFirstColumnMinor]
    rw [matrixOfFn_apply]
    have skip : skipIndex second i.succ = i.succ.succ := by
      unfold skipIndex
      split
      · rename_i before; exact (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.zero_le i.val)) before).elim
      · rfl
    rw [skip]
  have minor := scalarDeterminant_clearFirstRow B (fun j => (first j.succ).trans (row j))
  rw [first, tail] at minor
  let term (i : Fin (n + 2)) := (-1 : K) ^ i.val * A i 0 * scalarDeterminant (n + 1) (Minor.scalarFirstColumnMinor A i)
  change sumFin term = _
  rw [sumFin_succ, sumFin_succ]
  have zeros : sumFin (fun i : Fin n => term i.succ.succ) = 0 := by
    calc
      _ = sumFin (fun _ : Fin n => (0 : K)) := by
        apply sumFin_congr
        intro i
        dsimp only [term]
        rw [col i, mul_zero, zero_mul]
      _ = 0 := sumFin_zero
  rw [zeros, add_zero]
  change (-1 : K) ^ 0 * A 0 0 * scalarDeterminant (n + 1) (Minor.scalarFirstColumnMinor A 0) +
    (-1 : K) ^ 1 * A second 0 * scalarDeterminant (n + 1) B = _
  rw [pow_zero, one_mul, pow_one, firstMinor_zero, minor]
  ring1

end Purelib.LinearAlgebra.Matrix.Determinant.Laplace
