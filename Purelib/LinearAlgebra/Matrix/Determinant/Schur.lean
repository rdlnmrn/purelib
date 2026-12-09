module

public import Purelib.LinearAlgebra.Matrix.Determinant.Rows
public import Purelib.LinearAlgebra.Matrix.Arithmetic
public import Purelib.LinearAlgebra.Matrix.Schur.Reduction
import Purelib.Tactic.Ring

/-! Determinants of the retained fraction-free Schur reduction. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Determinant.Laplace

open Purelib.Algebra.Field (ExplicitField)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix (Rectangular)
open Purelib.LinearAlgebra.Matrix.Multiplication (mul scaleIdentity)
open Purelib.LinearAlgebra.Matrix
open Purelib.Data.Vector.Basic (vectorOfFn)

variable {K : Type*} [ExplicitField K]

/-- The original scaled identity has its scalar raised to the finite dimension. -/
theorem scalarDeterminant_scaleIdentity (value : K) : ∀ n : Nat,
    scalarDeterminant n (scaleIdentity value : SquareMatrix K n) = value ^ n
  | 0 => by
      change (1 : K) = value ^ 0
      rw [pow_zero]
  | n + 1 => by
      have clear : ∀ column : Fin n,
          (scaleIdentity value : SquareMatrix K (n + 1)) 0 column.succ = 0 := by
        intro column
        rw [Multiplication.scaleIdentity_apply]
        have different : (0 : Fin (n + 1)) ≠ column.succ := by
          intro same
          have valEqual := congrArg Fin.val same
          exact Nat.noConfusion valEqual
        rw [ite_eq_right different]
      have tail : scalarDeterminant n (Blocks.tail (scaleIdentity value : SquareMatrix K (n + 1))) =
          scalarDeterminant n (scaleIdentity value : SquareMatrix K n) := by
        apply scalarDeterminant_congr
        intro row column
        rw [Blocks.tail_apply, Multiplication.scaleIdentity_apply, Multiplication.scaleIdentity_apply]
        by_cases same : row = column
        · subst column
          rw [ite_eq_left rfl, ite_eq_left rfl]
        · have succDifferent : row.succ ≠ column.succ := by
            intro sameSucc
            apply same
            apply Fin.ext
            exact Nat.succ.inj (congrArg Fin.val sameSucc)
          rw [ite_eq_right succDifferent, ite_eq_right same]
      rw [scalarDeterminant_clearFirstRow _ clear, Multiplication.scaleIdentity_apply,
        ite_eq_left rfl, tail, scalarDeterminant_scaleIdentity, pow_succ]
      ring1

/-- Scaling every entry contributes one scalar factor per dimension. -/
theorem scalarDeterminant_scale {n : Nat} (value : K) (matrix : SquareMatrix K n) :
    scalarDeterminant n (Arithmetic.scale value matrix) = value ^ n * scalarDeterminant n matrix := by
  have eq : Arithmetic.scale value matrix = mul (scaleIdentity value) matrix := by
    rw [Multiplication.scaleIdentity_mul]
    apply matrix_ext
    intro i j
    rw [Arithmetic.scale_apply, matrixOfFn_apply]
  rw [eq, scalarDeterminant_mul, scalarDeterminant_scaleIdentity]

/-- A lower triangular border has the determinant of its original diagonal entries. -/
theorem scalarDeterminant_lower {n : Nat} (corner diagonal : K) (column : Purelib.Data.Vector K n) :
    scalarDeterminant (n + 1) (Triangular.lower corner column diagonal) = corner * diagonal ^ n := by
  have tail : scalarDeterminant n (Blocks.tail (Triangular.lower corner column diagonal)) =
      scalarDeterminant n (scaleIdentity diagonal : SquareMatrix K n) := by
    apply scalarDeterminant_congr
    intro row last
    rw [Blocks.tail_apply, Triangular.lower_succ_succ, Multiplication.scaleIdentity_apply]
  rw [scalarDeterminant_clearFirstRow _ (fun index => Triangular.lower_zero_succ corner column diagonal index),
    Triangular.lower_zero_zero, tail, scalarDeterminant_scaleIdentity]

/-- A diagonal border has the product of its corner and retained tail determinants.

The tail is the original square matrix, including the zero-dimensional case;
neither the corner nor the tail is required to be invertible.
-/
theorem scalarDeterminant_diagonal {n : Nat} (corner : K) (tail : SquareMatrix K n) :
    scalarDeterminant (n + 1) (Blocks.diagonal corner tail) =
      corner * scalarDeterminant n tail := by
  rw [scalarDeterminant_clearFirstRow _ (fun column => Blocks.diagonal_zero_succ corner tail column),
    Blocks.diagonal_zero_zero]
  congr 1
  apply scalarDeterminant_congr
  intro row column
  rw [Blocks.tail_apply, Blocks.diagonal_succ_succ]

/-- The retained fraction-free Schur tail has the determinant prescribed by its pivot.

The given inverse is the same witness consumed by the original unit reduction.
The formula retains the original matrix and its computed Schur tail, including
zero-dimensional tails and matrices whose determinant vanishes.
-/
theorem scalarDeterminant_schur [DecidableEq K] {n : Nat} (matrix : SquareMatrix K (n + 1))
    (inverse : K) (unit : Blocks.head matrix * inverse = 1) :
    Blocks.head matrix * scalarDeterminant n (Schur.schur matrix) =
      Blocks.head matrix ^ n * scalarDeterminant (n + 1) matrix := by
  let left := Triangular.lower inverse (Purelib.Data.Vector.map Neg.neg (Blocks.leftColumn matrix))
    (Blocks.head matrix)
  let right := Triangular.lower 1 (vectorOfFn fun column => -inverse * Blocks.topRow matrix column) 1
  have factor := congrArg (scalarDeterminant (n + 1)) (Schur.unit_factor matrix inverse unit)
  have blockDet : scalarDeterminant (n + 1) (Blocks.diagonal 1 (Schur.schur matrix)) =
      scalarDeterminant n (Schur.schur matrix) := by
    rw [scalarDeterminant_diagonal, one_mul]
  change scalarDeterminant (n + 1) (Blocks.diagonal 1 (Schur.schur matrix)) =
    scalarDeterminant (n + 1) (mul (mul left matrix) (Rectangular.transpose right)) at factor
  rw [blockDet, scalarDeterminant_mul, scalarDeterminant_mul,
    scalarDeterminant_transpose, scalarDeterminant_lower, scalarDeterminant_lower] at factor
  rw [one_pow, mul_one, mul_one] at factor
  calc
    Blocks.head matrix * scalarDeterminant n (Schur.schur matrix) =
        Blocks.head matrix * ((inverse * Blocks.head matrix ^ n) * scalarDeterminant (n + 1) matrix) := by rw [factor]
    _ = (Blocks.head matrix * inverse) * (Blocks.head matrix ^ n * scalarDeterminant (n + 1) matrix) := by ring1
    _ = Blocks.head matrix ^ n * scalarDeterminant (n + 1) matrix := by rw [unit, one_mul]

end Purelib.LinearAlgebra.Matrix.Determinant.Laplace

end
