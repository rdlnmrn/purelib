module

public import Purelib.LinearAlgebra.Matrix.Hermitian.QuadraticForm
public import Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization
public import Purelib.LinearAlgebra.Matrix.Rectangular
import Purelib.LinearAlgebra.Matrix.Hermitian.QuadraticForm.Diagonal
import Purelib.LinearAlgebra.Matrix.NormalForm.Kernel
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

/-- A linear map which dominates a positive source form requires at least as many target tests.

A nonzero vector in the finite kernel of the composite would have a positive source value
and a nonpositive target value, contradicting the supplied pointwise comparison. -/
theorem positive_family_le_tests_of_rectangular_form_le {m n sourceSize testSize : Nat}
    (first : SquareMatrix Canonical m) (second : SquareMatrix Canonical n) (basis : Rectangular Canonical n m)
    (firstDiagonal : IsDiagonal first) (secondDiagonal : IsDiagonal second)
    (firstReal : ∀ index, (first index index).im = 0)
    (secondReal : ∀ index, (second index index).im = 0)
    (dominated : ∀ v, (quadraticForm first v).re ≤ (quadraticForm second (Rectangular.apply basis v)).re)
    (source : Rectangular Canonical m sourceSize) (tests : Rectangular Canonical testSize n)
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
    rw [Rectangular.apply_mul, Rectangular.apply_mul] at inKernel
    change Rectangular.apply tests (Rectangular.apply basis original) = _ at inKernel
    have targetNonpositive := quadraticForm_diagonal_nonpos_support secondDiagonal secondReal
      (Rectangular.apply basis original) (nonpositiveKernel _ inKernel)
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
      exact (not_lt_of_ge ((dominated original).trans targetNonpositive) sourcePositive).elim

/-- Square specialization of the finite-dimensional positive subspace comparison. -/
theorem positive_family_le_tests_of_form_le {n sourceSize testSize : Nat}
    (first second basis : SquareMatrix Canonical n)
    (firstDiagonal : IsDiagonal first) (secondDiagonal : IsDiagonal second)
    (firstReal : ∀ index, (first index index).im = 0)
    (secondReal : ∀ index, (second index index).im = 0)
    (dominated : ∀ v, (quadraticForm first v).re ≤ (quadraticForm second (matrixVector basis v)).re)
    (source : Rectangular Canonical n sourceSize) (tests : Rectangular Canonical testSize n)
    (sourceInjective : ∀ left right, Rectangular.apply source left = Rectangular.apply source right → left = right)
    (positiveSupport : ∀ values index,
      0 < (first index index).re ∨ Rectangular.apply source values index = 0)
    (nonpositiveKernel : ∀ values, Rectangular.apply tests values = vectorOfFn (fun _ => 0) →
      ∀ index, (second index index).re ≤ 0 ∨ values index = 0) : sourceSize ≤ testSize :=
  positive_family_le_tests_of_rectangular_form_le first second basis firstDiagonal secondDiagonal firstReal secondReal
    (fun v => by rw [← matrixVector_eq_rectangular]; exact dominated v) source tests sourceInjective
    positiveSupport nonpositiveKernel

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
      ∀ index, (second index index).re ≤ 0 ∨ values index = 0) : sourceSize ≤ testSize :=
  positive_family_le_tests_of_form_le first second basis firstDiagonal secondDiagonal firstReal secondReal
    (fun v => (congrArg Canonical.re (by rw [← congruence, quadraticForm_congruence])).le)
    source tests sourceInjective positiveSupport nonpositiveKernel

end Purelib.LinearAlgebra.Matrix.Hermitian
