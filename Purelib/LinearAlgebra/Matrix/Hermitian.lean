module

public import Purelib.Data.Gaussian.Basic
public import Purelib.LinearAlgebra.Matrix.Multiplication
import Purelib.Algebra.FiniteSum.Gaussian

/-! Finite Gaussian adjoints and Hermitian congruences on structural matrices. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Hermitian

open Purelib.Data.Gaussian.Basic (Canonical conj conj_conj conj_mul conj_add)
open Purelib.Algebra.FiniteSum.Fin (sumFin_congr)
open Purelib.Algebra.FiniteSum.Gaussian (conj_sumFin)
open Purelib.LinearAlgebra renaming Matrix -> SquareMatrix
open Purelib.LinearAlgebra.Matrix.Multiplication (mul mul_apply)

/-- Conjugate and transpose the entries of the original Gaussian matrix. -/
@[expose] def adjoint {n : Nat} (matrix : SquareMatrix Canonical n) : SquareMatrix Canonical n :=
  matrixOfFn fun row column => conj (matrix column row)

/-- An adjoint entry reads the conjugate of the transposed original entry. -/
theorem adjoint_apply {n : Nat} (matrix : SquareMatrix Canonical n) (row column : Fin n) :
    adjoint matrix row column = conj (matrix column row) := matrixOfFn_apply _ _ _

/-- Applying the Gaussian adjoint twice recovers the original structural matrix. -/
theorem adjoint_adjoint {n : Nat} (matrix : SquareMatrix Canonical n) :
    adjoint (adjoint matrix) = matrix := by
  apply matrix_ext
  intro row column
  rw [adjoint_apply, adjoint_apply, conj_conj]

/-- A Gaussian matrix is Hermitian when its entries agree with its adjoint. -/
@[expose] def IsHermitian {n : Nat} (matrix : SquareMatrix Canonical n) : Prop :=
  ∀ row column, matrix row column = conj (matrix column row)

/-- Hermitian entry equations are equivalent to equality with the actual adjoint. -/
theorem isHermitian_iff_adjoint {n : Nat} (matrix : SquareMatrix Canonical n) :
    IsHermitian matrix ↔ adjoint matrix = matrix := by
  constructor
  · intro hermitian
    apply matrix_ext
    intro row column
    rw [adjoint_apply]
    exact (hermitian row column).symm
  · intro equal row column
    exact (matrix_eq_at equal row column).symm.trans (adjoint_apply matrix row column)

/-- Taking an adjoint reverses the order of an actual finite matrix product. -/
theorem adjoint_mul {n : Nat} (left right : SquareMatrix Canonical n) :
    adjoint (mul left right) = mul (adjoint right) (adjoint left) := by
  apply matrix_ext
  intro row column
  rw [adjoint_apply, mul_apply, conj_sumFin, mul_apply]
  apply sumFin_congr
  intro middle
  rw [conj_mul, adjoint_apply, adjoint_apply, _root_.mul_comm]

/-- The sum of two Hermitian matrices is Hermitian at the same dimension. -/
theorem add {n : Nat} {left right : SquareMatrix Canonical n}
    (leftHermitian : IsHermitian left) (rightHermitian : IsHermitian right) :
    IsHermitian (Matrix.add left right) := by
  intro row column
  rw [Matrix.add_apply, Matrix.add_apply, conj_add]
  exact congrArg₂ (· + ·) (leftHermitian row column) (rightHermitian row column)

/-- An adjoint congruence of a Hermitian matrix remains Hermitian.

The retained basis matrix need not be invertible for this algebraic identity. -/
theorem congruence {n : Nat} (basis : SquareMatrix Canonical n)
    {matrix : SquareMatrix Canonical n} (hermitian : IsHermitian matrix) :
    IsHermitian (mul (mul (adjoint basis) matrix) basis) := by
  apply (isHermitian_iff_adjoint _).mpr
  rw [adjoint_mul, adjoint_mul, adjoint_adjoint,
    (isHermitian_iff_adjoint matrix).mp hermitian, Multiplication.mul_assoc]

end Purelib.LinearAlgebra.Matrix.Hermitian
