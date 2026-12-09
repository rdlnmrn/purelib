module

import Purelib.LinearAlgebra.Matrix.Determinant.Operations
public import Purelib.LinearAlgebra.Matrix.Determinant.Rows
public import Purelib.Data.Gaussian.Field
public import Purelib.LinearAlgebra.Matrix.Hermitian.Pivot
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Power
import Purelib.Algebra.FiniteSum.Gaussian

/-! Gaussian conjugation of the original finite Laplace determinant. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Determinant.Laplace

open Purelib.Data.Gaussian.Basic (Canonical conj conj_mul)
open Purelib.Data.Gaussian.Power (conj_pow)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr)
open Purelib.Algebra.FiniteSum.Gaussian (conj_sumFin)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix (matrixOfFn matrixOfFn_apply)
open Purelib.LinearAlgebra.Matrix.Hermitian (adjoint adjoint_apply shear shear_apply)
open Purelib.LinearAlgebra.Matrix.Multiplication (identity mul)

/-- Conjugation commutes with the original finite Gaussian Laplace determinant.

The transformed matrix uses the same rows and columns with each original
entry conjugated. The proof follows the original first-column minors. -/
theorem scalarDeterminant_conj : ∀ {n : Nat} (matrix : SquareMatrix Canonical n),
    scalarDeterminant n (matrixOfFn fun row column => conj (matrix row column)) =
      conj (scalarDeterminant n matrix)
  | 0, _ => rfl
  | n + 1, matrix => by
      change sumFin (fun row : Fin (n + 1) => (-1 : Canonical) ^ (row : Nat) *
        (matrixOfFn fun row column => conj (matrix row column)) row 0 *
        scalarDeterminant n (Minor.scalarFirstColumnMinor
          (matrixOfFn fun row column => conj (matrix row column)) row)) =
        conj (sumFin (fun row : Fin (n + 1) => (-1 : Canonical) ^ (row : Nat) *
          matrix row 0 * scalarDeterminant n (Minor.scalarFirstColumnMinor matrix row)))
      rw [conj_sumFin]
      apply sumFin_congr
      intro row
      rw [conj_mul, conj_mul, conj_pow]
      have sign : conj (-1 : Canonical) = -1 := by decide +kernel
      rw [sign, matrixOfFn_apply]
      apply congrArg (fun value => (-1 : Canonical) ^ (row : Nat) * conj (matrix row 0) * value)
      rw [← scalarDeterminant_conj (Minor.scalarFirstColumnMinor matrix row)]
      apply scalarDeterminant_congr
      intro minorRow column
      rw [Minor.scalarFirstColumnMinor, matrixOfFn_apply, matrixOfFn_apply,
        matrixOfFn_apply, Minor.scalarFirstColumnMinor, matrixOfFn_apply]

/-- An original Gaussian shear at distinct indices has determinant one.

The actual shear differs from the identity by adding a multiple of its
retained source column to its retained target column. -/
theorem scalarDeterminant_shear {n : Nat} (first last : Fin n)
    (different : first ≠ last) (coefficient : Canonical) :
    scalarDeterminant n (shear first last coefficient) = 1 := by
  have changed : scalarDeterminant n (shear first last coefficient) =
      scalarDeterminant n (identity : SquareMatrix Canonical n) := by
    apply column_shear (identity : SquareMatrix Canonical n) _ last first coefficient different
    · intro row column notFirst
      rw [shear_apply]
      have absent : ¬ (row = last ∧ column = first) := fun both => notFirst both.2
      rw [ite_eq_right absent, add_zero]
      unfold identity
      rw [matrixOfFn_apply]
    · intro row
      rw [shear_apply]
      unfold identity
      rw [matrixOfFn_apply, matrixOfFn_apply]
      by_cases atLast : row = last
      · have selected : row = last ∧ first = first := ⟨atLast, rfl⟩
        rw [ite_eq_left selected, ite_eq_left atLast, mul_one]
      · have absent : ¬ (row = last ∧ first = first) := fun both => atLast both.1
        rw [ite_eq_right absent, ite_eq_right atLast, mul_zero, add_zero]
  rw [changed, scalarDeterminant_identity]

/-- Left multiplication by the actual distinct-index Gaussian shear preserves determinant.

The original multiplication and shear matrix are retained, so this proves the
row operation without assuming transpose invariance. -/
theorem scalarDeterminant_shear_mul {n : Nat} (matrix : SquareMatrix Canonical n)
    (first last : Fin n) (different : first ≠ last) (coefficient : Canonical) :
    scalarDeterminant n (mul (shear first last coefficient) matrix) = scalarDeterminant n matrix := by
  rw [scalarDeterminant_mul, scalarDeterminant_shear first last different coefficient, one_mul]

/-- The determinant of the actual Gaussian adjoint is the conjugate determinant.

Conjugating entries and transposing are compared on the original matrix;
the finite transpose and conjugation theorems supply the two equalities. -/
theorem scalarDeterminant_adjoint {n : Nat} (matrix : SquareMatrix Canonical n) :
    scalarDeterminant n (adjoint matrix) = conj (scalarDeterminant n matrix) := by
  have compare : scalarDeterminant n (adjoint matrix) = scalarDeterminant n
      (Rectangular.transpose (matrixOfFn fun row column => conj (matrix row column))) := by
    apply scalarDeterminant_congr
    intro row column
    rw [adjoint_apply, Rectangular.transpose_apply, matrixOfFn_apply]
  rw [compare, scalarDeterminant_transpose, scalarDeterminant_conj]

/-- A Gaussian congruence has the determinants of its three actual factors. -/
theorem scalarDeterminant_congruence {n : Nat} (basis matrix : SquareMatrix Canonical n) :
    scalarDeterminant n (mul (mul (adjoint basis) matrix) basis) =
      conj (scalarDeterminant n basis) * scalarDeterminant n matrix * scalarDeterminant n basis := by
  rw [scalarDeterminant_mul, scalarDeterminant_mul, scalarDeterminant_adjoint]

/-- A Gaussian congruence scales the determinant by the real quadrance of the basis determinant. -/
theorem scalarDeterminant_congruence_normSq {n : Nat} (basis matrix : SquareMatrix Canonical n) :
    scalarDeterminant n (mul (mul (adjoint basis) matrix) basis) =
      (⟨Purelib.Data.Gaussian.Norm.Basic.normSq (scalarDeterminant n basis), 0⟩ : Canonical) *
        scalarDeterminant n matrix := by
  let b := scalarDeterminant n basis
  rw [scalarDeterminant_congruence]
  change b.conj * _ * b = _
  rw [mul_right_comm, mul_comm b.conj b, Canonical.mul_conj, Purelib.Data.Gaussian.Norm.Basic.normSq_eq_canonical]

end Purelib.LinearAlgebra.Matrix.Determinant.Laplace
