module

public import Purelib.LinearAlgebra.Matrix.Hermitian.QuadraticForm.Reality
public import Purelib.LinearAlgebra.Matrix.Determinant.Gaussian
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Vector.Basic
import Purelib.Tactic.Ring

/-! The original finite Gram matrix, its quadratic form and determinant. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Hermitian

open Purelib.Data
open Gaussian.Basic (Canonical conj)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr map_sumFin)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Gaussian
open Multiplication (mul matrixVector matrixVector_mul dot_vectorMatrix_matrixVector scaleIdentity
  matrixVector_add matrixVector_scaleIdentity)
open Vector.Dot (dot)
open Determinant.Laplace (scalarDeterminant scalarDeterminant_mul scalarDeterminant_adjoint)

/-- Form the adjoint product of the same finite Gaussian matrix. -/
@[expose] def gram {n : Nat} (matrix : SquareMatrix Canonical n) : SquareMatrix Canonical n :=
  mul (adjoint matrix) matrix

/-- The Gram quadratic form is the pairing of the original matrix action with itself. -/
theorem quadraticForm_gram {n : Nat} (matrix : SquareMatrix Canonical n)
    (vector : Data.Vector Canonical n) :
    quadraticForm (gram matrix) vector =
      dot (conjugateVector (matrixVector matrix vector)) (matrixVector matrix vector) := by
  unfold gram quadraticForm
  rw [matrixVector_mul, ← dot_vectorMatrix_matrixVector, ← conjugateVector_matrixVector]

/-- The real Gram quadratic form is the squared norm of the original matrix action. -/
theorem quadraticForm_gram_re {n : Nat} (matrix : SquareMatrix Canonical n)
    (vector : Data.Vector Canonical n) :
    (quadraticForm (gram matrix) vector).re = Norm.vector (matrixVector matrix vector) := by
  rw [quadraticForm_gram]
  unfold dot Norm.vector
  rw [map_sumFin Canonical.re rfl Gaussian.Basic.add_re]
  apply sumFin_congr
  intro index
  rw [conjugateVector_apply, _root_.mul_comm]
  change ((matrixVector matrix vector index) * Canonical.conj (matrixVector matrix vector index)).re = _
  rw [Gaussian.Basic.Canonical.mul_conj]
  exact (Gaussian.Norm.Basic.normSq_eq_canonical _).symm

/-- The determinant of the original Gram matrix is its determinant quadrance.

Both factors use the original matrix, including in dimension zero. -/
theorem scalarDeterminant_gram {n : Nat} (matrix : SquareMatrix Canonical n) :
    scalarDeterminant n (gram matrix) =
      ⟨Gaussian.Basic.Canonical.normSq (scalarDeterminant n matrix), 0⟩ := by
  unfold gram
  rw [scalarDeterminant_mul, scalarDeterminant_adjoint, _root_.mul_comm]
  change scalarDeterminant n matrix * Canonical.conj (scalarDeterminant n matrix) = _
  exact Gaussian.Basic.Canonical.mul_conj _

/-- The real coordinate of the Gram determinant reads the original determinant squared norm. -/
theorem scalarDeterminant_gram_re {n : Nat} (matrix : SquareMatrix Canonical n) :
    (scalarDeterminant n (gram matrix)).re = Gaussian.Norm.Basic.normSq (scalarDeterminant n matrix) := by
  rw [scalarDeterminant_gram, Gaussian.Norm.Basic.normSq_eq_canonical]

/-- Shift the original matrix by the scalar identity at the same dimension. -/
@[expose] def shifted {n : Nat} (matrix : SquareMatrix Canonical n) (z : Canonical) :
    SquareMatrix Canonical n := Matrix.add matrix (scaleIdentity (-z))

/-- The shifted matrix acts by subtracting the same scalar multiple of the original vector. -/
theorem shifted_matrixVector_apply {n : Nat} (matrix : SquareMatrix Canonical n)
    (z : Canonical) (vector : Data.Vector Canonical n) (index : Fin n) :
    matrixVector (shifted matrix z) vector index = matrixVector matrix vector index - z * vector index := by
  unfold shifted
  rw [matrixVector_add]
  have scaled := congrArg (fun values : Data.Vector Canonical n => values index)
    (matrixVector_scaleIdentity (-z) vector)
  rw [scaled, Data.Vector.Basic.vectorOfFn_apply]
  ring1

/-- The Gram form of the actual shifted Hermitian matrix retains the imaginary-part lower bound. -/
theorem shifted_gram_quadratic_lower {n : Nat} {matrix : SquareMatrix Canonical n}
    (hermitian : IsHermitian matrix) (z : Canonical) (vector : Data.Vector Canonical n) :
    z.im ^ 2 * Norm.vector vector ≤ (quadraticForm (gram (shifted matrix z)) vector).re := by
  rw [quadraticForm_gram_re]
  have same : Norm.vector (matrixVector (shifted matrix z) vector) =
      Norm.vector (Data.Vector.Basic.vectorOfFn fun index =>
        matrixVector matrix vector index - z * vector index) := by
    apply Norm.vector_congr
    intro index
    rw [shifted_matrixVector_apply, Data.Vector.Basic.vectorOfFn_apply]
  rw [same]
  exact shifted_action_norm_lower hermitian z vector

end Purelib.LinearAlgebra.Matrix.Hermitian
