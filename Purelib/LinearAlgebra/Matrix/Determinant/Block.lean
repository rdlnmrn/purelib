module

public import Purelib.LinearAlgebra.Matrix.Determinant.Operations
public import Purelib.LinearAlgebra.Matrix.Blocks.Minor
import Purelib.Tactic.Ring

/-! Determinants of finite block matrices with a clear lower-left block. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Determinant.Laplace

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_split sumFin_zero sumFin_mul_right sumFin_cast)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix

variable {K : Type*} [ExplicitField K]

/-- Transport a determinant across an exact equality of finite dimensions. -/
private theorem determinant_cast {p q : Nat} (same : p = q) (matrix : SquareMatrix K p) :
    scalarDeterminant p matrix = scalarDeterminant q
      (matrixOfFn fun row column => matrix (Fin.cast same.symm row) (Fin.cast same.symm column)) := by
  cases same
  apply scalarDeterminant_congr
  intro row column
  rw [matrixOfFn_apply]
  rfl

/-- The determinant of an upper block-triangular matrix is the product of its diagonal determinants.

The diagonal blocks have independent finite dimensions; no invertibility is required.
-/
theorem scalarDeterminant_blockUpper : ∀ (m n : Nat) (aa : SquareMatrix K m)
    (ab : Rectangular K m n) (bb : SquareMatrix K n),
    scalarDeterminant (m + n) (Blocks.block aa ab (Rectangular.ofFn fun _ _ => 0) bb) =
      scalarDeterminant m aa * scalarDeterminant n bb
  | 0, n, aa, ab, bb => by
      change scalarDeterminant (0 + n)
          (Blocks.block aa ab (Rectangular.ofFn fun _ _ => 0) bb) = 1 * scalarDeterminant n bb
      rw [one_mul, determinant_cast (Nat.zero_add n)]
      apply scalarDeterminant_congr
      intro row column
      rw [matrixOfFn_apply]
      have row_eq : Fin.cast (Nat.zero_add n).symm row = Fin.natAdd 0 row := by
        apply Fin.ext
        rw [Fin.val_cast, Fin.val_natAdd, Nat.zero_add]
      have col_eq : Fin.cast (Nat.zero_add n).symm column = Fin.natAdd 0 column := by
        apply Fin.ext
        rw [Fin.val_cast, Fin.val_natAdd, Nat.zero_add]
      rw [row_eq, col_eq, Blocks.block_rr]
  | m + 1, n, aa, ab, bb => by
      rw [determinant_cast (Nat.succ_add m n)]
      change sumFin (fun row : Fin ((m + n) + 1) => (-1 : K) ^ row.val *
        (matrixOfFn fun i j => Blocks.block aa ab (Rectangular.ofFn fun _ _ => 0) bb
          (Fin.cast (Nat.succ_add m n).symm i) (Fin.cast (Nat.succ_add m n).symm j)) row 0 *
        scalarDeterminant (m + n) (Minor.scalarFirstColumnMinor
          (matrixOfFn fun i j => Blocks.block aa ab (Rectangular.ofFn fun _ _ => 0) bb
            (Fin.cast (Nat.succ_add m n).symm i) (Fin.cast (Nat.succ_add m n).symm j)) row)) = _
      rw [← sumFin_cast (Nat.succ_add m n), sumFin_split]
      let full : SquareMatrix K (m + n + 1) := matrixOfFn fun i j =>
        Blocks.block aa ab (Rectangular.ofFn fun _ _ => 0) bb
          (Fin.cast (Nat.succ_add m n).symm i) (Fin.cast (Nat.succ_add m n).symm j)
      have leftEntry (row : Fin (m + 1)) :
          full (Fin.cast (Nat.succ_add m n) (Fin.castAdd n row)) 0 = aa row 0 := by
        dsimp only [full]
        rw [matrixOfFn_apply]
        have row_eq : Fin.cast (Nat.succ_add m n).symm
            (Fin.cast (Nat.succ_add m n) (Fin.castAdd n row)) = Fin.castAdd n row := by
          apply Fin.ext
          rfl
        have col_eq : Fin.cast (Nat.succ_add m n).symm 0 = Fin.castAdd n (0 : Fin (m + 1)) := by
          apply Fin.ext
          rfl
        rw [row_eq, col_eq, Blocks.block_ll]
      have rightEntry (row : Fin n) :
          full (Fin.cast (Nat.succ_add m n) (Fin.natAdd (m + 1) row)) 0 = 0 := by
        dsimp only [full]
        rw [matrixOfFn_apply]
        have row_eq : Fin.cast (Nat.succ_add m n).symm
            (Fin.cast (Nat.succ_add m n) (Fin.natAdd (m + 1) row)) = Fin.natAdd (m + 1) row := by
          apply Fin.ext
          rfl
        have col_eq : Fin.cast (Nat.succ_add m n).symm 0 = Fin.castAdd n (0 : Fin (m + 1)) := by
          apply Fin.ext
          rfl
        rw [row_eq, col_eq, Blocks.block_rl, Rectangular.ofFn_apply]
      have minorFactor (row : Fin (m + 1)) :
          scalarDeterminant (m + n) (Minor.scalarFirstColumnMinor full
            (Fin.cast (Nat.succ_add m n) (Fin.castAdd n row))) =
            scalarDeterminant m (Minor.scalarFirstColumnMinor aa row) * scalarDeterminant n bb := by
        dsimp only [full]
        rw [Blocks.firstColumnMinor_block]
        have cleared : (Rectangular.ofFn fun i j =>
            (Rectangular.ofFn fun _ _ => (0 : K) : Rectangular K n (m + 1)) i j.succ) =
            (Rectangular.ofFn fun _ _ => 0 : Rectangular K n m) := by
          apply Rectangular.ext
          intro i j
          rw [Rectangular.ofFn_apply, Rectangular.ofFn_apply, Rectangular.ofFn_apply]
        rw [cleared, scalarDeterminant_blockUpper]
      have rightZero : sumFin (fun row : Fin n =>
          (-1 : K) ^ (Fin.cast (Nat.succ_add m n) (Fin.natAdd (m + 1) row)).val *
          full (Fin.cast (Nat.succ_add m n) (Fin.natAdd (m + 1) row)) 0 *
          scalarDeterminant (m + n) (Minor.scalarFirstColumnMinor full
            (Fin.cast (Nat.succ_add m n) (Fin.natAdd (m + 1) row)))) = 0 := by
        calc
          _ = sumFin (fun _ : Fin n => (0 : K)) := by
            apply sumFin_congr
            intro row
            rw [rightEntry, mul_zero, zero_mul]
          _ = 0 := sumFin_zero
      change sumFin (fun row : Fin (m + 1) =>
          (-1 : K) ^ (Fin.cast (Nat.succ_add m n) (Fin.castAdd n row)).val *
          full (Fin.cast (Nat.succ_add m n) (Fin.castAdd n row)) 0 *
          scalarDeterminant (m + n) (Minor.scalarFirstColumnMinor full
            (Fin.cast (Nat.succ_add m n) (Fin.castAdd n row)))) + _ = _
      rw [rightZero, add_zero]
      calc
        _ = sumFin (fun row : Fin (m + 1) =>
            ((-1 : K) ^ row.val * aa row 0 * scalarDeterminant m (Minor.scalarFirstColumnMinor aa row)) *
              scalarDeterminant n bb) := by
          apply sumFin_congr
          intro row
          rw [leftEntry, minorFactor]
          rw [Fin.val_cast, Fin.val_castAdd]
          exact (mul_assoc _ _ _).symm
        _ = _ := by
          rw [sumFin_mul_right]
          rfl

end Purelib.LinearAlgebra.Matrix.Determinant.Laplace

end
