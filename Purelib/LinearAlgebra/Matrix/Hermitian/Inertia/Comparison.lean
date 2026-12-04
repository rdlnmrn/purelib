module

public import Purelib.LinearAlgebra.Matrix.Hermitian.QuadraticForm.Diagonal
public import Purelib.LinearAlgebra.Matrix.NormalForm.Kernel
import Purelib.Data.Gaussian.Field
import Purelib.LinearAlgebra.Matrix.Pivot

/-! Dimension comparison for positive and nonpositive Hermitian coordinate families. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Hermitian

open Purelib.Data
open Gaussian.Basic (Canonical)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply vector_ext)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Multiplication (mul matrixVector matrixVector_apply)
open Purelib.LinearAlgebra.Matrix

/-- The square matrix action is the same original rectangular action. -/
theorem matrixVector_eq_rectangular {n : Nat} (matrix : SquareMatrix Canonical n)
    (vector : Data.Vector Canonical n) : matrixVector matrix vector = Rectangular.apply matrix vector := by
  apply vector_ext
  intro index
  rw [matrixVector_apply, Rectangular.apply_at]

/-- Positive source coordinates cannot inject through fewer target tests than their number.

The first diagonal is the actual congruence of the second by the retained
basis. The source rectangle embeds its original finite coordinate family.
The target tests are an actual rectangle; their common kernel is supported on
nonpositive entries of the second diagonal. The proof constructs a nonzero
kernel vector of the composite rectangle when the proposed dimension bound
fails, then compares the same vector's two quadratic-form readings. -/
theorem positive_family_le_tests {n sourceSize testSize : Nat}
    (first second basis : SquareMatrix Canonical n)
    (firstDiagonal : IsDiagonal first) (secondDiagonal : IsDiagonal second)
    (firstReal : ∀ index, (first index index).im = 0)
    (secondReal : ∀ index, (second index index).im = 0)
    (congruence : mul (mul (adjoint basis) second) basis = first)
    (source : Rectangular Canonical n sourceSize) (tests : Rectangular Canonical testSize n)
    (sourceInjective : ∀ left right, Rectangular.apply source left = Rectangular.apply source right → left = right)
    (positiveSupport : ∀ values index,
      0 < (first index index).re ∨ Rectangular.apply source values index = 0)
    (nonpositiveKernel : ∀ values, Rectangular.apply tests values = vectorOfFn (fun _ => 0) →
      ∀ index, (second index index).re ≤ 0 ∨ values index = 0) : sourceSize ≤ testSize := by
  by_cases bounded : sourceSize ≤ testSize
  · exact bounded
  · have wide : testSize < sourceSize := Nat.lt_of_not_ge bounded
    let composite := Rectangular.mul tests (Rectangular.mul basis source)
    let coordinates := NormalForm.computeWideKernel composite wide
    have coordinatesNonzero : coordinates ≠ vectorOfFn (fun _ => 0) :=
      NormalForm.computeWideKernel_ne_zero composite wide (by decide +kernel)
    let original := Rectangular.apply source coordinates
    have originalNonzero : original ≠ vectorOfFn (fun _ => 0) := by
      intro zero
      apply coordinatesNonzero
      apply sourceInjective
      rw [Rectangular.apply_zero]
      exact zero
    have inKernel := NormalForm.matrix_computeWideKernel composite wide
    change Rectangular.apply (Rectangular.mul tests (Rectangular.mul basis source)) coordinates = _ at inKernel
    rw [Rectangular.apply_mul, Rectangular.apply_mul, ← matrixVector_eq_rectangular] at inKernel
    change Rectangular.apply tests (matrixVector basis original) = _ at inKernel
    have targetNonpositive := quadraticForm_diagonal_nonpos_support secondDiagonal secondReal
      (matrixVector basis original) (nonpositiveKernel _ inKernel)
    cases Pivot.scanRow (fun index => original index) with
    | zero allZero =>
      apply (originalNonzero ?_).elim
      apply vector_ext
      intro index
      rw [vectorOfFn_apply]
      exact allZero index
    | found index nonzero =>
      have positive : 0 < (first index index).re := by
        cases positiveSupport coordinates index with
        | inl sign => exact sign
        | inr zero => exact (nonzero zero).elim
      have sourceSupport : ∀ index, 0 ≤ (first index index).re ∨ original index = 0 := by
        intro index
        cases positiveSupport coordinates index with
        | inl sign => exact Or.inl sign.le
        | inr zero => exact Or.inr zero
      have sourcePositive := quadraticForm_diagonal_pos_support firstDiagonal firstReal original sourceSupport
        index positive nonzero
      have sameForm : quadraticForm first original = quadraticForm second (matrixVector basis original) := by
        rw [← congruence]
        exact quadraticForm_congruence second basis original
      have positiveTarget : 0 < (quadraticForm second (matrixVector basis original)).re := by
        rw [← sameForm]
        exact sourcePositive
      exact (not_lt_of_ge targetNonpositive positiveTarget).elim

end Purelib.LinearAlgebra.Matrix.Hermitian
