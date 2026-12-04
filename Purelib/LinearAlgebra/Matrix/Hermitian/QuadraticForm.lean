module

public import Purelib.LinearAlgebra.Matrix.Hermitian
public import Purelib.LinearAlgebra.Vector.Dot
import Purelib.Algebra.FiniteSum.Gaussian
import Purelib.Data.Vector.Basic

/-! The finite Gaussian quadratic form of a structural matrix. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Hermitian

open Purelib.Data
open Gaussian.Basic (Canonical conj conj_mul)
open Purelib.Algebra.FiniteSum.Fin (sumFin_congr)
open Purelib.Algebra.FiniteSum.Gaussian (conj_sumFin)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply vector_ext)
open Purelib.LinearAlgebra renaming Matrix -> SquareMatrix
open Vector.Dot (dot)
open Multiplication (mul matrixVector vectorMatrix matrixVector_apply vectorMatrix_apply matrixVector_mul
  dot_vectorMatrix_matrixVector)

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
