module

public import Purelib.LinearAlgebra.Matrix.Hermitian.Coercivity
public import Purelib.LinearAlgebra.Matrix.Hermitian.Elimination
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Vector.Basic

/-! Transfer a coercive quadratic form to its retained Hermitian Schur tail. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Hermitian

open Purelib.Data
open Gaussian.Basic (Canonical conj)
open Rat.Fraction (Rational)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Gaussian
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_succ sumFin_congr)
open Multiplication (matrixVector matrixVector_apply matrixVector_scaleIdentity)
open Vector.Dot (dot)

/-- A diagonal border evaluates on a zero-headed vector as its actual tail form. -/
theorem quadraticForm_diagonal_cons {n : Nat} (corner : Canonical)
    (tail : SquareMatrix Canonical n) (vector : Data.Vector Canonical n) :
    quadraticForm (Blocks.diagonal corner tail) (.cons 0 vector) = quadraticForm tail vector := by
  unfold quadraticForm dot
  rw [sumFin_succ]
  change conjugateVector (.cons 0 vector) 0 * _ + _ = _
  rw [conjugateVector_apply]
  change (0 : Canonical) * _ + _ = _
  rw [zero_mul, zero_add]
  apply sumFin_congr
  intro row
  rw [conjugateVector_apply, conjugateVector_apply]
  change conj (vector row) * _ = conj (vector row) * _
  congr 1
  rw [matrixVector_apply, matrixVector_apply, sumFin_succ]
  rw [Blocks.diagonal_succ_zero]
  change (0 : Canonical) * 0 + _ = _
  rw [zero_mul, zero_add]
  apply sumFin_congr
  intro column
  rw [Blocks.diagonal_succ_succ]
  rfl

/-- The actual clearing basis preserves the original tail coordinates of a zero-headed vector. -/
theorem clearingBasis_cons_succ {n : Nat} (matrix : SquareMatrix Canonical (n + 1))
    (inverse : Canonical) (vector : Data.Vector Canonical n) (row : Fin n) :
    matrixVector (clearingBasis matrix inverse) (.cons 0 vector) row.succ = vector row := by
  rw [matrixVector_apply, sumFin_succ]
  have first :
      clearingBasis matrix inverse row.succ 0 *
        (.cons 0 vector : Data.Vector Canonical (n + 1)) 0 = 0 := by
    change _ * (0 : Canonical) = 0
    rw [mul_zero]
  rw [first, zero_add]
  have tail : sumFin (fun column : Fin n =>
      clearingBasis matrix inverse row.succ column.succ *
        (.cons 0 vector : Data.Vector Canonical (n + 1)) column.succ) =
      matrixVector (Multiplication.scaleIdentity (1 : Canonical)) vector row := by
    rw [matrixVector_apply]
    apply sumFin_congr
    intro column
    unfold clearingBasis
    rw [Rectangular.transpose_apply, Triangular.lower_succ_succ]
    change Multiplication.scaleIdentity (1 : Canonical) column row * vector column = _
    rw [Multiplication.scaleIdentity_apply, Multiplication.scaleIdentity_apply]
    by_cases equal : row = column
    · rw [ite_eq_left equal, ite_eq_left equal.symm]
    · rw [ite_eq_right equal, ite_eq_right (Ne.symm equal)]
  rw [tail]
  have action := congrArg (fun values : Data.Vector Canonical n => values row)
    (matrixVector_scaleIdentity (1 : Canonical) vector)
  rw [action, Vector.Basic.vectorOfFn_apply, one_mul]

/-- The clearing-basis action has at least the squared norm of the retained tail vector. -/
theorem clearingBasis_cons_norm_lower {n : Nat} (matrix : SquareMatrix Canonical (n + 1))
    (inverse : Canonical) (vector : Data.Vector Canonical n) :
    Norm.vector vector ≤ Norm.vector (matrixVector (clearingBasis matrix inverse) (.cons 0 vector)) := by
  unfold Norm.vector
  rw [sumFin_succ]
  have tail : sumFin (fun index : Fin n =>
      Gaussian.Norm.Basic.normSq (matrixVector (clearingBasis matrix inverse) (.cons 0 vector) index.succ)) =
      sumFin (fun index => Gaussian.Norm.Basic.normSq (vector index)) :=
    sumFin_congr (fun index => congrArg Gaussian.Norm.Basic.normSq
      (clearingBasis_cons_succ matrix inverse vector index))
  rw [tail]
  have bound := Rat.Fraction.Order.Arithmetic.add_le_add_direct
    (Gaussian.Norm.Basic.normSq_nonneg (matrixVector (clearingBasis matrix inverse) (.cons 0 vector) 0))
    (Rat.Fraction.Order.Basic.le_refl (sumFin (fun index => Gaussian.Norm.Basic.normSq (vector index))))
  rw [zero_add] at bound
  exact bound

/-- A nonnegative lower bound on a Hermitian form transfers to its retained leading Schur tail.

The same reduction supplies the clearing basis, its congruence and the tail;
the original vector is retained at all successor indices. -/
theorem LeadingReduction.tail_coercive {n : Nat} {matrix : SquareMatrix Canonical (n + 1)}
    (reduction : LeadingReduction matrix) (lower : Rational) (nonnegative : 0 ≤ lower)
    (coercive : ∀ vector, lower * Norm.vector vector ≤ (quadraticForm matrix vector).re)
    (vector : Data.Vector Canonical n) :
    lower * Norm.vector vector ≤ (quadraticForm reduction.tail vector).re := by
  have basis : reduction.basis = clearingBasis matrix reduction.inverse := by
    rw [reduction.basis_eq, reduction.column_eq]
    rfl
  have form := quadraticForm_congruence matrix reduction.basis (.cons 0 vector)
  rw [reduction.congruence, quadraticForm_diagonal_cons] at form
  have lifted := coercive (matrixVector reduction.basis (.cons 0 vector))
  rw [← form] at lifted
  have comparison := Rat.Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
    (clearingBasis_cons_norm_lower matrix reduction.inverse vector) nonnegative
  rw [← basis] at comparison
  exact comparison.trans lifted

end Purelib.LinearAlgebra.Matrix.Hermitian
