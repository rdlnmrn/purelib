module

public import Purelib.LinearAlgebra.Matrix.Hermitian
public import Purelib.LinearAlgebra.Vector.Dot
public import Purelib.LinearAlgebra.Matrix.Arithmetic
import Purelib.Algebra.FiniteSum.Gaussian
import Purelib.Data.Vector.Basic

/-! The finite Gaussian quadratic form of a structural matrix. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Hermitian

open Purelib.Data
open Gaussian.Basic (Canonical conj conj_mul)
open Purelib.Algebra.FiniteSum.Fin (sumFin_congr sumFin_mul_left sumFin_add sumFin_neg)
open Purelib.Algebra.FiniteSum.Gaussian (conj_sumFin)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply vector_ext)
open Purelib.LinearAlgebra renaming Matrix -> SquareMatrix
open Vector.Dot (dot)
open Multiplication (matrixVector_add mul matrixVector vectorMatrix matrixVector_apply vectorMatrix_apply
  matrixVector_mul dot_vectorMatrix_matrixVector)

/-- Conjugate each coordinate of a finite Gaussian vector. -/
@[expose] def conjugateVector {n : Nat} (vector : Data.Vector Canonical n) : Data.Vector Canonical n :=
  vectorOfFn fun index => conj (vector index)

/-- A conjugated vector reads the conjugate of the original coordinate. -/
theorem conjugateVector_apply {n : Nat} (vector : Data.Vector Canonical n) (index : Fin n) :
    conjugateVector vector index = conj (vector index) := vectorOfFn_apply _ _

/-- Evaluate the finite Hermitian quadratic expression for the original matrix and vector. -/
@[expose] def quadraticForm {n : Nat} (matrix : SquareMatrix Canonical n)
    (vector : Data.Vector Canonical n) : Canonical :=
  dot (conjugateVector vector) (matrixVector matrix vector)

/-- Exact quadratic-form additivity `quadraticForm (A + B) v = quadraticForm A v + quadraticForm B v`. -/
theorem quadraticForm_add_mat {n : Nat} (A B : SquareMatrix Canonical n)
    (v : Data.Vector Canonical n) :
    quadraticForm (SquareMatrix.add A B) v = quadraticForm A v + quadraticForm B v := by
  unfold quadraticForm Vector.Dot.dot
  rw [← sumFin_add]
  apply sumFin_congr; intro k
  rw [matrixVector_add, mul_add]

/-- Exact quadratic-form additivity for `Matrix.Arithmetic.add`. -/
theorem quadraticForm_add_arith {n : Nat} (A B : SquareMatrix Canonical n)
    (v : Data.Vector Canonical n) :
    quadraticForm (Arithmetic.add A B) v = quadraticForm A v + quadraticForm B v := by
  have eq : Arithmetic.add A B = SquareMatrix.add A B := by
    apply matrix_ext; intro i j
    rw [Arithmetic.add_apply, SquareMatrix.add_apply]
  rw [eq, quadraticForm_add_mat]

/-- Negating the matrix negates its quadratic form. -/
theorem quadraticForm_neg_mat {n : Nat} (A : SquareMatrix Canonical n)
    (v : Data.Vector Canonical n) :
    quadraticForm (Arithmetic.neg A) v = -quadraticForm A v := by
  unfold quadraticForm dot
  rw [← sumFin_neg]
  apply sumFin_congr; intro i
  have row : matrixVector (Arithmetic.neg A) v i = -matrixVector A v i := by
    rw [matrixVector_apply, matrixVector_apply, ← sumFin_neg]
    apply sumFin_congr; intro j
    rw [Arithmetic.neg_apply, neg_mul]
  rw [row, mul_neg]

/-- Scalar multiplication of the original matrix scales its quadratic expression by the same value. -/
theorem quadraticForm_scale {n : Nat} (c : Canonical) (A : SquareMatrix Canonical n) (v : Data.Vector Canonical n) :
    quadraticForm (Arithmetic.scale c A) v = c * quadraticForm A v := by
  unfold quadraticForm dot
  rw [← sumFin_mul_left]
  apply sumFin_congr
  intro i
  have row : matrixVector (Arithmetic.scale c A) v i = c * matrixVector A v i := by
    rw [matrixVector_apply, matrixVector_apply, ← sumFin_mul_left]
    apply sumFin_congr
    intro j
    rw [Arithmetic.scale_apply, mul_assoc]
  rw [row, mul_left_comm]

/-- Conjugating a matrix action gives the row action of its adjoint. -/
theorem conjugateVector_matrixVector {n : Nat} (basis : SquareMatrix Canonical n)
    (vector : Data.Vector Canonical n) :
    conjugateVector (matrixVector basis vector) = vectorMatrix (conjugateVector vector) (adjoint basis) := by
  apply vector_ext
  intro index
  rw [conjugateVector_apply, matrixVector_apply, conj_sumFin, vectorMatrix_apply]
  apply sumFin_congr
  intro entry
  rw [conj_mul, conjugateVector_apply, adjoint_apply, _root_.mul_comm]

/-- Congruence of a matrix transports its quadratic form along the same basis action. -/
theorem quadraticForm_congruence {n : Nat} (matrix basis : SquareMatrix Canonical n)
    (vector : Data.Vector Canonical n) :
    quadraticForm (mul (mul (adjoint basis) matrix) basis) vector =
      quadraticForm matrix (matrixVector basis vector) := by
  unfold quadraticForm
  rw [matrixVector_mul, matrixVector_mul, ← dot_vectorMatrix_matrixVector,
    ← conjugateVector_matrixVector]

end Purelib.LinearAlgebra.Matrix.Hermitian
