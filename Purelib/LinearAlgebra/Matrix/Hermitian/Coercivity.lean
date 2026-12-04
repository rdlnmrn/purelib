module

public import Purelib.LinearAlgebra.Matrix.Hermitian.Gram
public import Purelib.LinearAlgebra.Vector.Unit
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! Coordinate readbacks for finite coercive Hermitian forms. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Hermitian

open Purelib.Data
open Gaussian.Basic (Canonical conj)
open Rat.Fraction (Rational)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Gaussian
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_ite_eq)
open Vector.Unit (unitVector unitVector_apply)
open Vector.Dot (dot)
open Multiplication (matrixVector matrixVector_apply)

/-- The original unit coordinate vector has squared norm one. -/
theorem unitVector_norm {n : Nat} (index : Fin n) :
    Norm.vector (unitVector (K := Canonical) index) = 1 := by
  unfold Norm.vector
  calc
    sumFin (fun position => Gaussian.Norm.Basic.normSq (unitVector (K := Canonical) index position)) =
        sumFin (fun position => if position = index then (1 : Rational) else 0) := by
      apply sumFin_congr
      intro position
      rw [unitVector_apply]
      by_cases equal : position = index
      · rw [ite_eq_left equal, ite_eq_left equal, Gaussian.Norm.Basic.normSq_one]
      · rw [ite_eq_right equal, ite_eq_right equal, Gaussian.Norm.Basic.normSq_zero]
    _ = 1 := sumFin_ite_eq index _

/-- A matrix acts on a unit coordinate vector by selecting its original column. -/
theorem matrixVector_unitVector {n : Nat} (matrix : SquareMatrix Canonical n)
    (index row : Fin n) : matrixVector matrix (unitVector index) row = matrix row index := by
  rw [matrixVector_apply]
  calc
    sumFin (fun column => matrix row column * unitVector index column) =
        sumFin (fun column => if column = index then matrix row column else 0) := by
      apply sumFin_congr
      intro column
      rw [unitVector_apply]
      by_cases equal : column = index
      · rw [ite_eq_left equal, ite_eq_left equal, mul_one]
      · rw [ite_eq_right equal, ite_eq_right equal, mul_zero]
    _ = matrix row index := sumFin_ite_eq index _

/-- The quadratic form at an original unit vector reads the corresponding diagonal entry. -/
theorem quadraticForm_unitVector {n : Nat} (matrix : SquareMatrix Canonical n) (index : Fin n) :
    quadraticForm matrix (unitVector index) = matrix index index := by
  unfold quadraticForm dot
  calc
    sumFin (fun row => conjugateVector (unitVector index) row * matrixVector matrix (unitVector index) row) =
        sumFin (fun row => if row = index then matrix row index else 0) := by
      apply sumFin_congr
      intro row
      rw [conjugateVector_apply, unitVector_apply, matrixVector_unitVector]
      by_cases equal : row = index
      · rw [ite_eq_left equal, ite_eq_left equal]
        change (1 : Canonical) * matrix row index = _
        rw [one_mul]
      · rw [ite_eq_right equal, ite_eq_right equal]
        change (0 : Canonical) * matrix row index = 0
        rw [zero_mul]
    _ = matrix index index := sumFin_ite_eq index _

/-- A finite quadratic-form lower bound also bounds each original diagonal coordinate.

The result uses the same matrix and a displayed coordinate, without requiring
Hermitian symmetry, invertibility or a chosen basis change. -/
theorem diagonal_lower {n : Nat} (matrix : SquareMatrix Canonical n) (lower : Rational)
    (coercive : ∀ vector, lower * Norm.vector vector ≤ (quadraticForm matrix vector).re)
    (index : Fin n) : lower ≤ (matrix index index).re := by
  have bound := coercive (unitVector index)
  rw [unitVector_norm, mul_one, quadraticForm_unitVector] at bound
  exact bound

/-- A positive quadratic-form lower bound makes every original diagonal entry nonzero. -/
theorem diagonal_ne_zero {n : Nat} (matrix : SquareMatrix Canonical n) (lower : Rational)
    (positive : 0 < lower)
    (coercive : ∀ vector, lower * Norm.vector vector ≤ (quadraticForm matrix vector).re)
    (index : Fin n) : matrix index index ≠ 0 := by
  have diagonalPositive := positive.trans_le (diagonal_lower matrix lower coercive index)
  intro zero
  exact diagonalPositive.ne' (congrArg Canonical.re zero)

/-- Every diagonal entry of the actual shifted Hermitian Gram matrix is bounded by the shift quadrance. -/
theorem shifted_gram_diagonal_lower {n : Nat} {matrix : SquareMatrix Canonical n}
    (hermitian : IsHermitian matrix) (z : Canonical) (index : Fin n) :
    z.im ^ 2 ≤ (gram (shifted matrix z) index index).re :=
  diagonal_lower (gram (shifted matrix z)) (z.im ^ 2)
    (shifted_gram_quadratic_lower hermitian z) index

end Purelib.LinearAlgebra.Matrix.Hermitian
