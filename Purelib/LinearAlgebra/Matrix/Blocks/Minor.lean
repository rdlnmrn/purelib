module

public import Purelib.LinearAlgebra.Matrix.Blocks
public import Purelib.LinearAlgebra.Matrix.Minor

/-! First-column minors of the original independent-dimension block matrix. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Blocks

open Purelib.Data.Fin (skipIndex)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix

variable {K : Type*}

private theorem skip_left {m n : Nat} (removed : Fin (m + 1)) (index : Fin m) :
    skipIndex (Fin.cast (Nat.succ_add m n) (Fin.castAdd n removed)) (Fin.castAdd n index) =
      Fin.cast (Nat.succ_add m n) (Fin.castAdd n (skipIndex removed index)) := by
  apply Fin.ext
  simp only [skipIndex, Fin.val_cast, Fin.val_castAdd]
  split <;> rfl

private theorem skip_right {m n : Nat} (removed : Fin (m + 1)) (index : Fin n) :
    skipIndex (Fin.cast (Nat.succ_add m n) (Fin.castAdd n removed)) (Fin.natAdd m index) =
      Fin.cast (Nat.succ_add m n) (Fin.natAdd (m + 1) index) := by
  apply Fin.ext
  simp only [skipIndex, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
  rw [ite_eq_right (Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_lt_succ removed.isLt) (Nat.le_add_right m index.val)))]
  exact Nat.add_right_comm m index.val 1

/-- A first-column minor retains its original upper-left minor entries.

The removed row and both retained coordinates remain indexed in the original
upper-left block. The cast only identifies the two finite dimension sums.
-/
theorem firstColumnMinor_ll {m n : Nat} (aa : SquareMatrix K (m + 1))
    (ab : Rectangular K (m + 1) n) (ba : Rectangular K n (m + 1)) (bb : SquareMatrix K n)
    (removed : Fin (m + 1)) (row column : Fin m) :
    Minor.scalarFirstColumnMinor
      (matrixOfFn fun i j => block aa ab ba bb
        (Fin.cast (Nat.succ_add m n).symm i) (Fin.cast (Nat.succ_add m n).symm j))
      (Fin.cast (Nat.succ_add m n) (Fin.castAdd n removed))
      (Fin.castAdd n row) (Fin.castAdd n column) =
    Minor.scalarFirstColumnMinor aa removed row column := by
  rw [Minor.scalarFirstColumnMinor, matrixOfFn_apply, matrixOfFn_apply, skip_left]
  rw [Minor.scalarFirstColumnMinor, matrixOfFn_apply]
  have row_eq : Fin.cast (Nat.succ_add m n).symm
      (Fin.cast (Nat.succ_add m n) (Fin.castAdd n (skipIndex removed row))) =
        Fin.castAdd n (skipIndex removed row) := by apply Fin.ext; rfl
  have column_eq : Fin.cast (Nat.succ_add m n).symm (Fin.castAdd n column).succ =
      Fin.castAdd n column.succ := by apply Fin.ext; rfl
  rw [row_eq, column_eq, block_ll]

/-- A first-column minor retains the upper-right entries at their skipped rows. -/
theorem firstColumnMinor_lr {m n : Nat} (aa : SquareMatrix K (m + 1))
    (ab : Rectangular K (m + 1) n) (ba : Rectangular K n (m + 1)) (bb : SquareMatrix K n)
    (removed : Fin (m + 1)) (row : Fin m) (column : Fin n) :
    Minor.scalarFirstColumnMinor
      (matrixOfFn fun i j => block aa ab ba bb
        (Fin.cast (Nat.succ_add m n).symm i) (Fin.cast (Nat.succ_add m n).symm j))
      (Fin.cast (Nat.succ_add m n) (Fin.castAdd n removed))
      (Fin.castAdd n row) (Fin.natAdd m column) = ab (skipIndex removed row) column := by
  rw [Minor.scalarFirstColumnMinor, matrixOfFn_apply, matrixOfFn_apply, skip_left]
  have row_eq : Fin.cast (Nat.succ_add m n).symm
      (Fin.cast (Nat.succ_add m n) (Fin.castAdd n (skipIndex removed row))) =
        Fin.castAdd n (skipIndex removed row) := by apply Fin.ext; rfl
  have column_eq : Fin.cast (Nat.succ_add m n).symm (Fin.natAdd m column).succ =
      Fin.natAdd (m + 1) column := by
    apply Fin.ext
    exact Nat.add_right_comm m column.val 1
  rw [row_eq, column_eq, block_lr]

/-- A first-column minor retains the lower-left entries at their successor columns. -/
theorem firstColumnMinor_rl {m n : Nat} (aa : SquareMatrix K (m + 1))
    (ab : Rectangular K (m + 1) n) (ba : Rectangular K n (m + 1)) (bb : SquareMatrix K n)
    (removed : Fin (m + 1)) (row : Fin n) (column : Fin m) :
    Minor.scalarFirstColumnMinor
      (matrixOfFn fun i j => block aa ab ba bb
        (Fin.cast (Nat.succ_add m n).symm i) (Fin.cast (Nat.succ_add m n).symm j))
      (Fin.cast (Nat.succ_add m n) (Fin.castAdd n removed))
      (Fin.natAdd m row) (Fin.castAdd n column) = ba row column.succ := by
  rw [Minor.scalarFirstColumnMinor, matrixOfFn_apply, matrixOfFn_apply, skip_right]
  have row_eq : Fin.cast (Nat.succ_add m n).symm
      (Fin.cast (Nat.succ_add m n) (Fin.natAdd (m + 1) row)) =
        Fin.natAdd (m + 1) row := by apply Fin.ext; rfl
  have column_eq : Fin.cast (Nat.succ_add m n).symm (Fin.castAdd n column).succ =
      Fin.castAdd n column.succ := by apply Fin.ext; rfl
  rw [row_eq, column_eq, block_rl]

/-- A first-column minor retains every original lower-right block entry.

The deleted row belongs to the upper-left block, so both lower coordinates
remain attached to their original lower-right indices.
-/
theorem firstColumnMinor_rr {m n : Nat} (aa : SquareMatrix K (m + 1))
    (ab : Rectangular K (m + 1) n) (ba : Rectangular K n (m + 1)) (bb : SquareMatrix K n)
    (removed : Fin (m + 1)) (row column : Fin n) :
    Minor.scalarFirstColumnMinor
      (matrixOfFn fun i j => block aa ab ba bb
        (Fin.cast (Nat.succ_add m n).symm i) (Fin.cast (Nat.succ_add m n).symm j))
      (Fin.cast (Nat.succ_add m n) (Fin.castAdd n removed))
      (Fin.natAdd m row) (Fin.natAdd m column) = bb row column := by
  rw [Minor.scalarFirstColumnMinor, matrixOfFn_apply, matrixOfFn_apply, skip_right]
  have row_eq : Fin.cast (Nat.succ_add m n).symm
      (Fin.cast (Nat.succ_add m n) (Fin.natAdd (m + 1) row)) =
        Fin.natAdd (m + 1) row := by apply Fin.ext; rfl
  have column_eq : Fin.cast (Nat.succ_add m n).symm (Fin.natAdd m column).succ =
      Fin.natAdd (m + 1) column := by
    apply Fin.ext
    exact Nat.add_right_comm m column.val 1
  rw [row_eq, column_eq, block_rr]

/-- Deleting an upper-block row and the first column preserves the four blocks.

The resulting upper-left block is the original first-column minor, the
off-diagonal blocks retain the skipped row and successor columns, and the
lower-right block is unchanged.
-/
theorem firstColumnMinor_block {m n : Nat} (aa : SquareMatrix K (m + 1))
    (ab : Rectangular K (m + 1) n) (ba : Rectangular K n (m + 1)) (bb : SquareMatrix K n)
    (removed : Fin (m + 1)) :
    Minor.scalarFirstColumnMinor
      (matrixOfFn fun i j => block aa ab ba bb
        (Fin.cast (Nat.succ_add m n).symm i) (Fin.cast (Nat.succ_add m n).symm j))
      (Fin.cast (Nat.succ_add m n) (Fin.castAdd n removed)) =
    block (Minor.scalarFirstColumnMinor aa removed)
      (Rectangular.ofFn fun row column => ab (skipIndex removed row) column)
      (Rectangular.ofFn fun row column => ba row column.succ) bb := by
  apply Rectangular.ext
  intro row column
  rcases Purelib.Data.Fin.addCases_split row with ⟨row, rfl⟩ | ⟨row, rfl⟩ <;>
    rcases Purelib.Data.Fin.addCases_split column with ⟨column, rfl⟩ | ⟨column, rfl⟩
  · rw [firstColumnMinor_ll, block_ll]
  · rw [firstColumnMinor_lr, block_lr, Rectangular.ofFn_apply]
  · rw [firstColumnMinor_rl, block_rl, Rectangular.ofFn_apply]
  · rw [firstColumnMinor_rr, block_rr]

end Purelib.LinearAlgebra.Matrix.Blocks

end
