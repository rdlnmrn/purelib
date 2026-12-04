module

public import Purelib.LinearAlgebra.Matrix.Determinant.Operations
public import Purelib.LinearAlgebra.Matrix.Permutation
public import Purelib.LinearAlgebra.Matrix.Blocks
import Purelib.LinearAlgebra.Matrix.Triangular
import Purelib.LinearAlgebra.Matrix.Pivot
import Purelib.Tactic.Ring

/-! Determinants of the original finite row transpositions. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Determinant.Laplace

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Data.Fin (swapZero swapZero_involutive swapZero_zero skipIndex)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix (matrixOfFn matrixOfFn_apply)
open Purelib.LinearAlgebra.Matrix.Multiplication (mul)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_ite_eq sumFin_zero sumFin_succ)
open Purelib.Data.Fin.Bijection.Transposition (swapIndices)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)

variable {K : Type*} [ExplicitField K]

/-- The retained leading-coordinate transposition matrix has its computed sign.

Its original row-swapped identity is entrywise the same as the corresponding
column-swapped identity; the sign is read from the original column theorem. -/
theorem scalarDeterminant_permutation {n : Nat} (pivot : Fin (n + 1)) :
    scalarDeterminant (n + 1) (Permutation.matrix (K := K) pivot) =
      if (0 : Fin (n + 1)) = pivot then 1 else -1 := by
  have compare : scalarDeterminant (n + 1) (Permutation.matrix (K := K) pivot) =
      scalarDeterminant (n + 1) (matrixOfFn fun row column =>
        (Multiplication.identity : SquareMatrix K (n + 1)) row (swapIndices 0 pivot column)) := by
    apply scalarDeterminant_congr
    intro row column
    rw [Permutation.matrix, Permutation.swapRows_apply, Multiplication.scaleIdentity_apply,
      matrixOfFn_apply]
    unfold Multiplication.identity
    rw [matrixOfFn_apply]
    change (if swapZero pivot row = column then (1 : K) else 0) =
      (if row = swapZero pivot column then (1 : K) else 0)
    by_cases same : swapZero pivot row = column
    · have reverse : row = swapZero pivot column := by
        have applied := congrArg (swapZero pivot) same
        rw [swapZero_involutive] at applied
        exact applied
      rw [ite_eq_left same, ite_eq_left reverse]
    · have different : row ≠ swapZero pivot column := by
        intro reverse
        apply same
        have applied := congrArg (swapZero pivot) reverse
        rw [swapZero_involutive] at applied
        exact applied
      rw [ite_eq_right same, ite_eq_right different]
  rw [compare, columns_swapIndices, scalarDeterminant_identity, mul_one]

/-- Swapping the leading row with its retained pivot has the corresponding sign.

The row-swapped original matrix is the actual product with the same retained
transposition matrix. Multiplicativity and its computed determinant give the
result without assuming transpose invariance. -/
theorem scalarDeterminant_swapRows {n : Nat} (matrix : SquareMatrix K (n + 1))
    (pivot : Fin (n + 1)) :
    scalarDeterminant (n + 1) (Permutation.swapRows matrix pivot) =
      (if (0 : Fin (n + 1)) = pivot then (1 : K) else -1) * scalarDeterminant (n + 1) matrix := by
  have product : mul (Permutation.matrix (K := K) pivot) matrix = Permutation.swapRows matrix pivot :=
    Permutation.matrix_mul pivot matrix
  rw [← product, scalarDeterminant_mul, scalarDeterminant_permutation]

/-- A displayed all-zero row forces the original finite determinant to vanish.

The identity projector that removes this row has a zero selected column;
it fixes the original matrix precisely because the retained row is zero. -/
theorem scalarDeterminant_zeroRow {n : Nat} (matrix : SquareMatrix K n) (selected : Fin n)
    (zero : ∀ column, matrix selected column = 0) : scalarDeterminant n matrix = 0 := by
  let projector : SquareMatrix K n := matrixOfFn fun row column =>
    if row = selected then 0 else (Multiplication.identity : SquareMatrix K n) row column
  have determinantZero : scalarDeterminant n projector = 0 := by
    have scale := column_scale (Multiplication.identity : SquareMatrix K n) projector selected 0
      (by
        intro row column different
        change (matrixOfFn fun row column => if row = selected then (0 : K) else
          (Multiplication.identity : SquareMatrix K n) row column) row column = _
        rw [matrixOfFn_apply]
        by_cases atSelected : row = selected
        · subst row
          rw [ite_eq_left rfl]
          unfold Multiplication.identity
          rw [matrixOfFn_apply, ite_eq_right (Ne.symm different)]
        · rw [ite_eq_right atSelected])
      (by
        intro row
        change (matrixOfFn fun row column => if row = selected then (0 : K) else
          (Multiplication.identity : SquareMatrix K n) row column) row selected = _
        rw [matrixOfFn_apply, zero_mul]
        by_cases atSelected : row = selected
        · rw [ite_eq_left atSelected]
        · rw [ite_eq_right atSelected]
          unfold Multiplication.identity
          rw [matrixOfFn_apply, ite_eq_right atSelected])
    rw [zero_mul] at scale
    exact scale
  have fixed : scalarDeterminant n (mul projector matrix) = scalarDeterminant n matrix := by
    apply scalarDeterminant_congr
    intro row column
    rw [Multiplication.mul_apply]
    by_cases atSelected : row = selected
    · subst row
      have allZero : sumFin (fun middle => projector selected middle * matrix middle column) = 0 := by
        calc
          _ = sumFin (fun _ : Fin n => (0 : K)) := by
            apply sumFin_congr
            intro middle
            change (matrixOfFn fun row column => if row = selected then (0 : K) else
              (Multiplication.identity : SquareMatrix K n) row column) selected middle * _ = 0
            rw [matrixOfFn_apply, ite_eq_left rfl, zero_mul]
          _ = 0 := sumFin_zero
      rw [allZero, zero column]
    · calc
        _ = sumFin (fun middle => if middle = row then matrix middle column else 0) := by
          apply sumFin_congr
          intro middle
          change (matrixOfFn fun row column => if row = selected then (0 : K) else
            (Multiplication.identity : SquareMatrix K n) row column) row middle * _ = _
          rw [matrixOfFn_apply, ite_eq_right atSelected]
          unfold Multiplication.identity
          rw [matrixOfFn_apply]
          by_cases same : middle = row
          · rw [ite_eq_left same, ite_eq_left same.symm, one_mul]
          · rw [ite_eq_right same, ite_eq_right (Ne.symm same), zero_mul]
        _ = matrix row column := sumFin_ite_eq row _
  have product := scalarDeterminant_mul projector matrix
  rw [fixed, determinantZero, zero_mul] at product
  exact product

/-- Expanding a matrix with a clear first row leaves its original tail determinant.

The remaining first-column minors retain a zero row; the retained top-left
entry multiplies the determinant of the original tail. -/
theorem scalarDeterminant_clearFirstRow {n : Nat} (matrix : SquareMatrix K (n + 1))
    (clear : ∀ column : Fin n, matrix 0 column.succ = 0) :
    scalarDeterminant (n + 1) matrix = matrix 0 0 * scalarDeterminant n (Blocks.tail matrix) := by
  have firstMinor : scalarDeterminant n (Minor.scalarFirstColumnMinor matrix 0) =
      scalarDeterminant n (Blocks.tail matrix) := by
    apply scalarDeterminant_congr
    intro row column
    rw [Minor.scalarFirstColumnMinor, matrixOfFn_apply, Blocks.tail_apply]
    have skipped : skipIndex (0 : Fin (n + 1)) row = row.succ := by
      unfold skipIndex
      split
      · rename_i before
        exact (Nat.not_lt_zero row.val before).elim
      · rfl
    rw [skipped]
  change sumFin (fun row : Fin (n + 1) => (-1 : K) ^ (row : Nat) * matrix row 0 *
    scalarDeterminant n (Minor.scalarFirstColumnMinor matrix row)) = _
  rw [sumFin_succ]
  have tailZero : sumFin (fun row : Fin n => (-1 : K) ^ (row.succ : Nat) * matrix row.succ 0 *
      scalarDeterminant n (Minor.scalarFirstColumnMinor matrix row.succ)) = 0 := by
    calc
      _ = sumFin (fun _ : Fin n => (0 : K)) := by
        apply sumFin_congr
        intro row
        let first : Fin n := ⟨0, Nat.zero_lt_of_lt row.isLt⟩
        have minorZero : scalarDeterminant n (Minor.scalarFirstColumnMinor matrix row.succ) = 0 := by
          apply scalarDeterminant_zeroRow _ first
          intro column
          rw [Minor.scalarFirstColumnMinor, matrixOfFn_apply]
          have skipped : skipIndex row.succ first = 0 := by
            unfold skipIndex
            split
            · rfl
            · rename_i notBefore
              apply False.elim
              apply notBefore
              change 0 < row.val + 1
              exact Nat.zero_lt_succ row.val
          rw [skipped, clear column]
        rw [minorZero, mul_zero]
      _ = 0 := sumFin_zero
  rw [tailZero, add_zero]
  change (-1 : K) ^ (0 : Nat) * matrix 0 0 *
    scalarDeterminant n (Minor.scalarFirstColumnMinor matrix 0) = _
  rw [pow_zero, one_mul, firstMinor]

/-- Expanding a matrix with a clear first column leaves its original tail determinant. -/
theorem scalarDeterminant_clearFirstColumn {n : Nat} (matrix : SquareMatrix K (n + 1))
    (clear : ∀ row : Fin n, matrix row.succ 0 = 0) :
    scalarDeterminant (n + 1) matrix = matrix 0 0 * scalarDeterminant n (Blocks.tail matrix) := by
  have firstMinor : scalarDeterminant n (Minor.scalarFirstColumnMinor matrix 0) =
      scalarDeterminant n (Blocks.tail matrix) := by
    apply scalarDeterminant_congr
    intro row column
    rw [Minor.scalarFirstColumnMinor, matrixOfFn_apply, Blocks.tail_apply]
    have skipped : skipIndex (0 : Fin (n + 1)) row = row.succ := by
      unfold skipIndex
      split
      · rename_i before
        exact (Nat.not_lt_zero row.val before).elim
      · rfl
    rw [skipped]
  change sumFin (fun row : Fin (n + 1) => (-1 : K) ^ (row : Nat) * matrix row 0 *
    scalarDeterminant n (Minor.scalarFirstColumnMinor matrix row)) = _
  rw [sumFin_succ]
  have tailZero : sumFin (fun row : Fin n => (-1 : K) ^ (row.succ : Nat) * matrix row.succ 0 *
      scalarDeterminant n (Minor.scalarFirstColumnMinor matrix row.succ)) = 0 := by
    calc
      _ = sumFin (fun _ : Fin n => (0 : K)) := by
        apply sumFin_congr
        intro row
        rw [clear row, mul_zero, zero_mul]
      _ = 0 := sumFin_zero
  rw [tailZero, add_zero]
  change (-1 : K) ^ (0 : Nat) * matrix 0 0 *
    scalarDeterminant n (Minor.scalarFirstColumnMinor matrix 0) = _
  rw [pow_zero, one_mul, firstMinor]

/-- A unit lower border and its transpose both have determinant one. -/
private theorem lowerUnitDet {n : Nat} (column : Purelib.Data.Vector K n) :
    scalarDeterminant (n + 1) (Triangular.lower 1 column 1) = 1 ∧
    scalarDeterminant (n + 1) (Rectangular.transpose (Triangular.lower 1 column 1)) = 1 := by
  have tailEqual : scalarDeterminant n (Blocks.tail (Triangular.lower 1 column 1)) =
      scalarDeterminant n (Multiplication.identity : SquareMatrix K n) := by
    apply scalarDeterminant_congr
    intro row last
    rw [Blocks.tail_apply, Triangular.lower_succ_succ, Multiplication.scaleIdentity_apply]
    unfold Multiplication.identity
    rw [matrixOfFn_apply]
  have transposeTailEqual : scalarDeterminant n
      (Blocks.tail (Rectangular.transpose (Triangular.lower 1 column 1))) =
      scalarDeterminant n (Multiplication.identity : SquareMatrix K n) := by
    apply scalarDeterminant_congr
    intro row last
    rw [Blocks.tail_apply, Rectangular.transpose_apply, Triangular.lower_succ_succ,
      Multiplication.scaleIdentity_apply]
    unfold Multiplication.identity
    rw [matrixOfFn_apply]
    by_cases same : row = last
    · rw [ite_eq_left same, ite_eq_left same.symm]
    · rw [ite_eq_right same, ite_eq_right (Ne.symm same)]
  constructor
  · rw [scalarDeterminant_clearFirstRow _ (fun index => Triangular.lower_zero_succ 1 column 1 index),
      Triangular.lower_zero_zero, one_mul, tailEqual, scalarDeterminant_identity]
  · rw [scalarDeterminant_clearFirstColumn _ (fun index => by
        rw [Rectangular.transpose_apply, Triangular.lower_zero_succ]),
      Rectangular.transpose_apply, Triangular.lower_zero_zero, one_mul,
      transposeTailEqual, scalarDeterminant_identity]

/-- A leading column swap has the same sign as its retained row transposition. -/
private theorem swapColumnsDet {n : Nat} (matrix : SquareMatrix K (n + 1)) (pivot : Fin (n + 1)) :
    scalarDeterminant (n + 1) (Permutation.swapColumns matrix pivot) =
      (if (0 : Fin (n + 1)) = pivot then (1 : K) else -1) * scalarDeterminant (n + 1) matrix := by
  have compare : scalarDeterminant (n + 1) (Permutation.swapColumns matrix pivot) =
      scalarDeterminant (n + 1) (matrixOfFn fun row column => matrix row (swapIndices 0 pivot column)) := by
    apply scalarDeterminant_congr
    intro row column
    rw [Permutation.swapColumns_apply, matrixOfFn_apply]
    rfl
  rw [compare, columns_swapIndices]

/-- Transposing the original finite matrix preserves its Laplace determinant.

A finite scan either certifies the leading column zero or selects an original
nonzero entry. The retained row transposition moves that entry to the corner,
and a unit lower border clears the remaining column. Both the border and its
transpose have determinant one, so dimension induction compares the same tail. -/
theorem scalarDeterminant_transpose [DecidableEq K] :
    ∀ {n : Nat} (matrix : SquareMatrix K n),
      scalarDeterminant n (Rectangular.transpose matrix) = scalarDeterminant n matrix
  | 0, _ => rfl
  | n + 1, matrix => by
      cases Pivot.scanRow (fun row : Fin (n + 1) => matrix row 0) with
      | zero allZero =>
          have determinantZero : scalarDeterminant (n + 1) matrix = 0 := by
            rw [scalarDeterminant_clearFirstColumn matrix (fun row => allZero row.succ), allZero 0, zero_mul]
          have transposeZero : scalarDeterminant (n + 1) (Rectangular.transpose matrix) = 0 := by
            apply scalarDeterminant_zeroRow _ 0
            intro column
            rw [Rectangular.transpose_apply]
            exact allZero column
          exact transposeZero.trans determinantZero.symm
      | found pivot nonzero =>
          let pivoted := Permutation.swapRows matrix pivot
          have cornerNonzero : pivoted 0 0 ≠ 0 := by
            change Permutation.swapRows matrix pivot 0 0 ≠ 0
            rw [Permutation.swapRows_apply, swapZero_zero]
            exact nonzero
          let column := vectorOfFn fun row : Fin n => -pivoted row.succ 0 * (pivoted 0 0)⁻¹
          let lower := Triangular.lower 1 column 1
          let reduced := mul lower pivoted
          have lowerSign := lowerUnitDet column
          have clear : ∀ row : Fin n, reduced row.succ 0 = 0 := by
            intro row
            change Rectangular.mul (Triangular.lower 1 column 1) pivoted row.succ 0 = 0
            rw [Triangular.lower_mul_succ, one_mul]
            dsimp only [column]
            rw [vectorOfFn_apply]
            have inverse : (pivoted 0 0)⁻¹ * pivoted 0 0 = 1 :=
              (mul_comm _ _).trans (ExplicitField.mul_inv_cancel _ cornerNonzero)
            calc
              _ = -pivoted row.succ 0 * ((pivoted 0 0)⁻¹ * pivoted 0 0) + pivoted row.succ 0 := by ring1
              _ = 0 := by rw [inverse]; ring1
          have reducedTranspose : scalarDeterminant (n + 1) (Rectangular.transpose reduced) =
              scalarDeterminant (n + 1) reduced := by
            calc
              _ = (Rectangular.transpose reduced) 0 0 *
                  scalarDeterminant n (Blocks.tail (Rectangular.transpose reduced)) :=
                scalarDeterminant_clearFirstRow _ (fun index => by
                  rw [Rectangular.transpose_apply]
                  exact clear index)
              _ = reduced 0 0 * scalarDeterminant n (Rectangular.transpose (Blocks.tail reduced)) := by
                rw [Rectangular.transpose_apply]
                congr 1
                apply scalarDeterminant_congr
                intro row last
                rw [Blocks.tail_apply, Rectangular.transpose_apply,
                  Rectangular.transpose_apply, Blocks.tail_apply]
              _ = reduced 0 0 * scalarDeterminant n (Blocks.tail reduced) := by
                rw [scalarDeterminant_transpose (Blocks.tail reduced)]
              _ = scalarDeterminant (n + 1) reduced := (scalarDeterminant_clearFirstColumn reduced clear).symm
          have reducedDet : scalarDeterminant (n + 1) reduced = scalarDeterminant (n + 1) pivoted := by
            change scalarDeterminant (n + 1) (mul lower pivoted) = _
            rw [scalarDeterminant_mul, lowerSign.1, one_mul]
          have transposeReducedDet : scalarDeterminant (n + 1) (Rectangular.transpose reduced) =
              scalarDeterminant (n + 1) (Rectangular.transpose pivoted) := by
            change scalarDeterminant (n + 1) (Rectangular.transpose (Rectangular.mul lower pivoted)) = _
            rw [Rectangular.transpose_mul]
            change scalarDeterminant (n + 1) (mul (Rectangular.transpose pivoted)
              (Rectangular.transpose lower)) = _
            rw [scalarDeterminant_mul, lowerSign.2, mul_one]
          have pivotedTranspose : scalarDeterminant (n + 1) (Rectangular.transpose pivoted) =
              scalarDeterminant (n + 1) pivoted :=
            transposeReducedDet.symm.trans (reducedTranspose.trans reducedDet)
          have transposePivoted : Rectangular.transpose pivoted =
              Permutation.swapColumns (Rectangular.transpose matrix) pivot := by
            apply Rectangular.ext
            intro row last
            change Rectangular.transpose (Permutation.swapRows matrix pivot) row last = _
            rw [Rectangular.transpose_apply, Permutation.swapRows_apply,
              Permutation.swapColumns_apply, Rectangular.transpose_apply]
          have swappedTranspose := swapColumnsDet (Rectangular.transpose matrix) pivot
          rw [← transposePivoted] at swappedTranspose
          have swappedOriginal := scalarDeterminant_swapRows matrix pivot
          have signed := swappedTranspose.symm.trans (pivotedTranspose.trans swappedOriginal)
          by_cases first : (0 : Fin (n + 1)) = pivot
          · rw [ite_eq_left first, one_mul, one_mul] at signed
            exact signed
          · rw [ite_eq_right first] at signed
            have negative (value : K) : (-1 : K) * value = -value := by ring1
            rw [negative, negative] at signed
            have negated := congrArg Neg.neg signed
            rw [neg_neg, neg_neg] at negated
            exact negated

end Purelib.LinearAlgebra.Matrix.Determinant.Laplace
