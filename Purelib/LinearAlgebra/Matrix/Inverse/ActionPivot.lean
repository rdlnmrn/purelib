module
public import Purelib.LinearAlgebra.Matrix.Permutation
import Purelib.Algebra.NatCast
import Purelib.Data.Rat.Fraction
public import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Algebra.FiniteSum.Fin
public import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Cast.Order
public import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
public import Purelib.Data.Vector.Basic
public import Purelib.LinearAlgebra.Gaussian.Norm
public import Purelib.LinearAlgebra.Matrix.Basic
public import Purelib.LinearAlgebra.Matrix.Blocks
public import Purelib.LinearAlgebra.Matrix.Multiplication

public import Purelib.Data.Fin.Permutation
import Mathlib.Algebra.Ring.Defs
import Purelib.Data.Rat.Fraction.Arithmetic
public import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring

open Purelib.Data.Gaussian

public section

/-! A quantitatively nonzero pivot from a finite action lower bound, with column-pivot invariance. -/
namespace Purelib.LinearAlgebra.Matrix.Inverse.ActionPivot

open Purelib.Algebra
open Purelib
open Purelib.Data.Rat
open Purelib.LinearAlgebra renaming Matrix -> SquareMatrix
open Purelib.LinearAlgebra.Gaussian.Norm (coefficientNormSq)

/-- Find an entry meeting a rational threshold or certify the strict finite-sum bound.

The list of coordinates is nonempty, and decidable comparisons produce the displayed disjunction. -/
private theorem entry_or_sum_lt (threshold : Fraction.Rational) : ∀ {count : Nat} (values : Fin (count + 1) →
  Fraction.Rational),
    (∃ index, threshold ≤ values index) ∨ FiniteSum.Fin.sumFin values < ((count + 1 : Nat) : Fraction.Rational) *
      threshold := by
  intro count
  induction count with
  | zero =>
      intro values
      by_cases large : threshold ≤ values 0
      · exact .inl ⟨0, large⟩
      · apply Or.inr
        rw [FiniteSum.Fin.sumFin_succ]
        change values 0 + 0 < 1 * threshold
        rw [add_zero, Fraction.Field.one_mul]
        exact lt_of_not_ge large
  | succ count ih =>
      intro values
      by_cases large : threshold ≤ values 0
      · exact .inl ⟨0, large⟩
      · rcases ih (fun index => values index.succ) with ⟨index, found⟩ | small
        · exact .inl ⟨index.succ, found⟩
        · apply Or.inr
          rw [FiniteSum.Fin.sumFin_succ]
          apply (Fraction.Order.Arithmetic.add_lt_add_direct (lt_of_not_ge large) small).trans_eq
          simp only [NatCast.add, Nat.cast_one]
          ring1

/-- A lower bound on a nonempty finite sum yields an entry at least that bound divided by the count. -/
theorem exists_entry_ge_mean {count : Nat} (values : Fin (count + 1) → Fraction.Rational) (lower : Fraction.Rational)
    (bounded : lower ≤ FiniteSum.Fin.sumFin values) : ∃ index, lower / ((count + 1 : Nat) : Fraction.Rational) ≤ values
      index := by
  rcases entry_or_sum_lt (lower / ((count + 1 : Nat) :
    Fraction.Rational)) values with found | small
  · exact found
  · have positive := Fraction.Cast.Order.natCast_pos_direct (Nat.zero_lt_succ count)
    have read : ((count + 1 : Nat) : Fraction.Rational) * (lower / ((count + 1 : Nat) : Fraction.Rational)) = lower :=
      (Fraction.Field.mul_comm _ _).trans (Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne')
    rw [read] at small
    exact (not_lt_of_ge bounded small).elim

/-- An action lower bound bounds the squared norm of the first matrix row.

The estimate is obtained by evaluating the supplied coefficient inequality on the first coordinate unit. -/
theorem first_row_norm_lower {size : Nat} (matrix : SquareMatrix Basic.Canonical (size + 1)) (lower :
  Fraction.Rational)
    (coercive : ∀ coefficients, lower * coefficientNormSq coefficients ≤
      coefficientNormSq (SquareMatrix.Multiplication.vectorMatrix
      coefficients matrix)) :
    lower ≤ FiniteSum.Fin.sumFin (fun column => Norm.Basic.normSq (matrix 0 column)) := by
  let unit : Data.Vector Basic.Canonical (size + 1) := .cons 1 (Data.Vector.Basic.vectorOfFn fun
    _ => 0)
  have norm : coefficientNormSq unit = 1 := by
    unfold coefficientNormSq
    rw [FiniteSum.Fin.sumFin_succ]
    change Basic.Canonical.normSq 1 + FiniteSum.Fin.sumFin (fun index : Fin size =>
      Basic.Canonical.normSq (Data.Vector.Basic.vectorOfFn (fun _ : Fin size => (0 :
      Basic.Canonical)) index)) = 1
    have zero : FiniteSum.Fin.sumFin (fun index : Fin size => Basic.Canonical.normSq
      (Data.Vector.Basic.vectorOfFn (fun _ : Fin size => (0 : Basic.Canonical)) index)) = 0 := by
      apply (FiniteSum.Fin.sumFin_congr (fun index => ?_)).trans FiniteSum.Fin.sumFin_zero
      rw [Data.Vector.Basic.vectorOfFn_apply]
      rfl
    rw [zero]
    decide
  have read (column : Fin (size + 1)) : SquareMatrix.Multiplication.vectorMatrix unit matrix column = matrix 0
    column := by
    rw [Multiplication.vectorMatrix_apply, FiniteSum.Fin.sumFin_succ]
    change 1 * matrix 0 column + FiniteSum.Fin.sumFin (fun index : Fin size => Data.Vector.Basic.vectorOfFn (fun _ : Fin
      size => (0 : Basic.Canonical)) index * matrix index.succ column) = _
    have zero : FiniteSum.Fin.sumFin (fun index : Fin size => Data.Vector.Basic.vectorOfFn (fun _ : Fin size => (0 :
      Basic.Canonical)) index * matrix index.succ column) = 0 := by
      apply (FiniteSum.Fin.sumFin_congr (fun index => ?_)).trans FiniteSum.Fin.sumFin_zero
      rw [Data.Vector.Basic.vectorOfFn_apply, zero_mul]
    rw [zero, Basic.one_mul, Basic.add_zero]
  have bound := coercive unit
  rw [norm, mul_one] at bound
  exact bound.trans_eq (FiniteSum.Fin.sumFin_congr (fun column =>
    (congrArg Basic.Canonical.normSq (read column)).trans
      (Norm.Basic.normSq_eq_canonical (matrix 0 column)).symm))

/-- An action lower bound yields a first-row entry with a quantitative squared-norm bound.

The bound is divided by the exact positive matrix dimension. -/
theorem exists_first_row_pivot {size : Nat} (matrix : SquareMatrix Basic.Canonical (size + 1)) (lower :
  Fraction.Rational)
    (coercive : ∀ coefficients, lower * coefficientNormSq coefficients ≤
      coefficientNormSq (SquareMatrix.Multiplication.vectorMatrix
      coefficients matrix)) :
    ∃ column, lower / ((size + 1 : Nat) : Fraction.Rational) ≤ Norm.Basic.normSq (matrix 0
      column) :=
  exists_entry_ge_mean _ _ (first_row_norm_lower
    matrix lower coercive)

/-- Swapping matrix columns permutes the coordinates of its row-vector action. -/
theorem swapColumns_action {size : Nat} (matrix : SquareMatrix Basic.Canonical (size + 1)) (pivot : Fin
  (size + 1))
    (coefficients : Data.Vector Basic.Canonical (size + 1)) (column : Fin (size + 1)) :
    SquareMatrix.Multiplication.vectorMatrix coefficients (SquareMatrix.Permutation.swapColumns
      matrix pivot) column = SquareMatrix.Multiplication.vectorMatrix coefficients matrix
      (Data.Fin.swapZero pivot column) := by
  rw [Multiplication.vectorMatrix_apply, Multiplication.vectorMatrix_apply]
  exact FiniteSum.Fin.sumFin_congr (fun row => congrArg (fun value : Basic.Canonical => coefficients row *
    value)
    (SquareMatrix.Permutation.swapColumns_apply matrix pivot row column))

/-- A column pivot preserves the squared norm of every row-vector action. -/
theorem swapColumns_action_norm {size : Nat} (matrix : SquareMatrix Basic.Canonical (size + 1)) (pivot :
  Fin (size + 1))
    (coefficients : Data.Vector Basic.Canonical (size + 1)) :
    coefficientNormSq (SquareMatrix.Multiplication.vectorMatrix
      coefficients (SquareMatrix.Permutation.swapColumns matrix pivot)) =
      coefficientNormSq (SquareMatrix.Multiplication.vectorMatrix
      coefficients matrix) := by
  apply (FiniteSum.Fin.sumFin_congr (fun column => congrArg Basic.Canonical.normSq
    (swapColumns_action matrix pivot coefficients column))).trans
    (Data.Fin.sumFin_swapZero pivot (fun column => Basic.Canonical.normSq
      (SquareMatrix.Multiplication.vectorMatrix coefficients matrix column)))

/-- A pivot using the first row only swaps the selected column with the first column. -/
theorem pivotMatrix_zero {size : Nat} (matrix : SquareMatrix Basic.Canonical (size + 1)) (pivot : Fin
  (size + 1)) :
    SquareMatrix.Permutation.pivotMatrix matrix 0 pivot =
      SquareMatrix.Permutation.swapColumns matrix pivot := by
  apply matrix_ext
  intro row column
  unfold SquareMatrix.Permutation.pivotMatrix
  rw [SquareMatrix.Permutation.swapColumns_apply,
    SquareMatrix.Permutation.swapRows_apply,
    SquareMatrix.Permutation.swapColumns_apply]
  have fixed : Data.Fin.swapZero 0 row = row := by
    by_cases zero : row = 0
    · cases zero
      rfl
    · rw [Data.Fin.swapZero, ite_eq_right zero, ite_eq_right zero]
  rw [fixed]

/-- Read the leading entry after pivoting a selected first-row column. -/
theorem pivotMatrix_zero_head {size : Nat} (matrix : SquareMatrix Basic.Canonical (size + 1)) (pivot :
  Fin (size + 1)) :
    Blocks.head (SquareMatrix.Permutation.pivotMatrix matrix 0 pivot) = matrix 0 pivot :=
      by
  rw [pivotMatrix_zero]
  change SquareMatrix.Permutation.swapColumns matrix pivot 0 0 = _
  rw [SquareMatrix.Permutation.swapColumns_apply,
    Data.Fin.swapZero_zero]

/-- A first-row column pivot preserves the supplied action lower bound. -/
theorem pivotMatrix_zero_action_lower {size : Nat} (matrix : SquareMatrix Basic.Canonical (size + 1))
  (pivot : Fin (size + 1)) (lower : Fraction.Rational)
    (coercive : ∀ coefficients, lower * coefficientNormSq coefficients ≤
      coefficientNormSq (SquareMatrix.Multiplication.vectorMatrix
      coefficients matrix))
    (coefficients : Data.Vector Basic.Canonical (size + 1)) :
    lower * coefficientNormSq coefficients ≤
      coefficientNormSq (SquareMatrix.Multiplication.vectorMatrix
      coefficients (SquareMatrix.Permutation.pivotMatrix matrix 0 pivot)) := by
  rw [pivotMatrix_zero, swapColumns_action_norm]
  exact coercive coefficients

end Purelib.LinearAlgebra.Matrix.Inverse.ActionPivot
