module

public import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia.Indices
public import Purelib.LinearAlgebra.Matrix.Hermitian.QuadraticForm
import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia.Comparison
import Purelib.Algebra.FiniteSum.Fin

/-! Positive diagonal coordinates as original finite matrix families. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Hermitian.SignCounts

open Purelib.Data
open Rat.Fraction (Rational)
open Gaussian.Basic (Canonical)
open Purelib.Data.Vector.Basic (vectorOfFn_apply vector_ext)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_ite_eq sumFin_zero)
open Purelib.LinearAlgebra.Matrix

/-- Embed the positive-coordinate family into the original finite coordinates. -/
@[expose] def positiveEmbedding {n : Nat} (values : Fin n → Rational) :
    Rectangular Canonical n (ofFamily values).positive :=
  let entries := positiveIndices values
  Rectangular.ofFn fun row column =>
    if row = entries[column.val]'(by rw [positiveIndices_length]; exact column.isLt) then 1 else 0

/-- Read the same original positive coordinates as rows of a finite projection. -/
@[expose] def positiveProjection {n : Nat} (values : Fin n → Rational) :
    Rectangular Canonical (ofFamily values).positive n :=
  let entries := positiveIndices values
  Rectangular.ofFn fun row column =>
    if column = entries[row.val]'(by rw [positiveIndices_length]; exact row.isLt) then 1 else 0

/-- An embedded positive-coordinate vector reads back its original value at each selected index. -/
theorem positiveEmbedding_readback {n : Nat} (values : Fin n → Rational)
    (coordinates : Data.Vector Canonical (ofFamily values).positive)
    (position : Fin (ofFamily values).positive) :
    Rectangular.apply (positiveEmbedding values) coordinates (positiveIndex values position) =
      coordinates position := by
  rw [Rectangular.apply_at]
  calc
    sumFin (fun column => positiveEmbedding values (positiveIndex values position) column * coordinates column) =
        sumFin (fun column => if column = position then coordinates column else 0) := by
          apply sumFin_congr
          intro column
          rw [positiveEmbedding, Rectangular.ofFn_apply]
          change (if positiveIndex values position = positiveIndex values column then 1 else 0) *
            coordinates column = if column = position then coordinates column else 0
          by_cases same : column = position
          · subst column
            rw [ite_eq_left rfl, ite_eq_left rfl, one_mul]
          · have different : positiveIndex values position ≠ positiveIndex values column := fun equal =>
              same ((positiveIndex_injective values equal).symm)
            rw [ite_eq_right different, ite_eq_right same, zero_mul]
    _ = coordinates position := sumFin_ite_eq position _

/-- The positive-coordinate embedding is injective on its original finite vectors. -/
theorem positiveEmbedding_injective {n : Nat} (values : Fin n → Rational)
    (left right : Data.Vector Canonical (ofFamily values).positive)
    (equal : Rectangular.apply (positiveEmbedding values) left =
      Rectangular.apply (positiveEmbedding values) right) : left = right := by
  apply vector_ext
  intro position
  have coordinate := congrArg (fun vector => vector (positiveIndex values position)) equal
  rw [positiveEmbedding_readback, positiveEmbedding_readback] at coordinate
  exact coordinate

/-- An embedded vector is supported only on positive original coordinates. -/
theorem positiveEmbedding_support {n : Nat} (values : Fin n → Rational)
    (coordinates : Data.Vector Canonical (ofFamily values).positive) (index : Fin n) :
    0 < values index ∨ Rectangular.apply (positiveEmbedding values) coordinates index = 0 := by
  by_cases positive : 0 < values index
  · exact Or.inl positive
  · apply Or.inr
    rw [Rectangular.apply_at]
    calc
      sumFin (fun column => positiveEmbedding values index column * coordinates column) =
          sumFin (fun _ : Fin (ofFamily values).positive => (0 : Canonical)) := by
            apply sumFin_congr
            intro column
            rw [positiveEmbedding, Rectangular.ofFn_apply]
            change (if index = positiveIndex values column then 1 else 0) * coordinates column = 0
            have different : index ≠ positiveIndex values column := fun equal =>
              positive (equal ▸ positiveIndex_positive values column)
            rw [ite_eq_right different, zero_mul]
      _ = 0 := sumFin_zero

/-- The projection reads the selected original coordinate, without changing its owner. -/
theorem positiveProjection_readback {n : Nat} (values : Fin n → Rational)
    (vector : Data.Vector Canonical n) (position : Fin (ofFamily values).positive) :
    Rectangular.apply (positiveProjection values) vector position = vector (positiveIndex values position) := by
  rw [Rectangular.apply_at]
  calc
    sumFin (fun column => positiveProjection values position column * vector column) =
        sumFin (fun column => if column = positiveIndex values position then vector column else 0) := by
          apply sumFin_congr
          intro column
          rw [positiveProjection, Rectangular.ofFn_apply]
          change (if column = positiveIndex values position then 1 else 0) * vector column =
            if column = positiveIndex values position then vector column else 0
          by_cases same : column = positiveIndex values position
          · rw [ite_eq_left same, ite_eq_left same, one_mul]
          · rw [ite_eq_right same, ite_eq_right same, zero_mul]
    _ = vector (positiveIndex values position) := sumFin_ite_eq _ _

/-- A vector annihilated by the positive projection is supported on nonpositive original values. -/
theorem positiveProjection_kernel_support {n : Nat} (values : Fin n → Rational)
    (vector : Data.Vector Canonical n)
    (kernel : Rectangular.apply (positiveProjection values) vector =
      Purelib.Data.Vector.Basic.vectorOfFn (fun _ => 0)) (index : Fin n) :
    values index ≤ 0 ∨ vector index = 0 := by
  by_cases positive : 0 < values index
  · apply Or.inr
    rcases positiveIndex_complete values index positive with ⟨position, equal⟩
    have reading := congrArg (fun entries => entries position) kernel
    rw [positiveProjection_readback, vectorOfFn_apply, equal] at reading
    exact reading
  · apply Or.inl
    by_cases nonpositive : values index ≤ 0
    · exact nonpositive
    · cases Rat.Fraction.Order.Basic.le_total (values index) 0 with
      | inl bound => exact (nonpositive bound).elim
      | inr bound => exact (positive ⟨bound, nonpositive⟩).elim

/-- An adjoint congruence of real diagonals cannot increase the positive count. -/
theorem positive_congruence_le {n : Nat}
    (first second basis : Purelib.LinearAlgebra.Matrix Canonical n)
    (firstDiagonal : IsDiagonal first) (secondDiagonal : IsDiagonal second)
    (firstReal : ∀ index, (first index index).im = 0)
    (secondReal : ∀ index, (second index index).im = 0)
    (congruence : Multiplication.mul (Multiplication.mul (adjoint basis) second) basis = first) :
    (ofFamily fun index => (first index index).re).positive ≤
      (ofFamily fun index => (second index index).re).positive := by
  let firstValues := fun index => (first index index).re
  let secondValues := fun index => (second index index).re
  exact positive_family_le_tests first second basis firstDiagonal secondDiagonal firstReal secondReal congruence
    (positiveEmbedding firstValues) (positiveProjection secondValues)
    (positiveEmbedding_injective firstValues)
    (positiveEmbedding_support firstValues)
    (positiveProjection_kernel_support secondValues)

end Purelib.LinearAlgebra.Matrix.Hermitian.SignCounts

namespace Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Multiplication (mul)

/-- The original matrix is recovered by congruence with the retained inverse basis. -/
theorem inverse_congruence {n : Nat} {matrix : SquareMatrix Canonical n}
    (result : Diagonalization matrix) :
    mul (mul (adjoint result.basisInverse.inverse) result.diagonal) result.basisInverse.inverse = matrix := by
  rw [← result.congruence, ← congruence_mul, result.basisInverse.right_identity,
    result.basisInverse_scalar, adjoint_unit, Multiplication.unit_mul, Multiplication.mul_unit]

/-- A linear change of vectors which increases every quadratic-form value preserves a lower
bound on the number of positive directions. The change itself may have a kernel. -/
theorem positiveCount_le_of_rectangular_form_le {m n : Nat}
    {A : SquareMatrix Canonical m} {B : SquareMatrix Canonical n}
    (hA : IsHermitian A) (hB : IsHermitian B) (a : Diagonalization A) (b : Diagonalization B)
    (T : Rectangular Canonical n m)
    (dominated : ∀ v, (quadraticForm A v).re ≤ (quadraticForm B (Rectangular.apply T v)).re) :
    a.signCounts.positive ≤ b.signCounts.positive := by
  let basis := Rectangular.mul b.basisInverse.inverse (Rectangular.mul T a.basis)
  let f := fun i => (a.diagonal i i).re
  let g := fun i => (b.diagonal i i).re
  apply positive_family_le_tests_of_rectangular_form_le a.diagonal b.diagonal basis a.diagonal_valid b.diagonal_valid
    (a.diagonal_entry_im_zero hA) (b.diagonal_entry_im_zero hB) _
    (SignCounts.positiveEmbedding f) (SignCounts.positiveProjection g)
    (SignCounts.positiveEmbedding_injective f) (SignCounts.positiveEmbedding_support f)
    (SignCounts.positiveProjection_kernel_support g)
  intro v
  have lower := dominated (Multiplication.matrixVector a.basis v)
  rw [← quadraticForm_congruence, a.congruence] at lower
  change _ ≤ (quadraticForm b.diagonal (Rectangular.apply (Rectangular.mul _ (Rectangular.mul _ _)) v)).re
  rw [Rectangular.apply_mul, Rectangular.apply_mul, ← matrixVector_eq_rectangular b.basisInverse.inverse,
    ← matrixVector_eq_rectangular a.basis, ← quadraticForm_congruence, b.inverse_congruence]
  exact lower

/-- Positive inertia is monotone under a square map dominating the source quadratic form. -/
theorem positiveCount_le_of_form_le {n : Nat} {A B : SquareMatrix Canonical n}
    (hA : IsHermitian A) (hB : IsHermitian B) (a : Diagonalization A) (b : Diagonalization B)
    (T : SquareMatrix Canonical n)
    (dominated : ∀ v, (quadraticForm A v).re ≤ (quadraticForm B (Multiplication.matrixVector T v)).re) :
    a.signCounts.positive ≤ b.signCounts.positive :=
  positiveCount_le_of_rectangular_form_le hA hB a b T
    (fun v => by rw [← matrixVector_eq_rectangular]; exact dominated v)

/-- Two retained diagonalizations of one Hermitian matrix have the same positive count. -/
theorem positiveCount_eq {n : Nat} {matrix : SquareMatrix Canonical n}
    (hermitian : IsHermitian matrix) (first second : Diagonalization matrix) :
    first.signCounts.positive = second.signCounts.positive := by
  have compare (left right : Diagonalization matrix) : left.signCounts.positive ≤ right.signCounts.positive := by
    let basis := mul right.basisInverse.inverse left.basis
    have related : mul (mul (adjoint basis) right.diagonal) basis = left.diagonal := by
      dsimp only [basis]
      rw [congruence_mul, right.inverse_congruence, left.congruence]
    exact SignCounts.positive_congruence_le left.diagonal right.diagonal basis
      left.diagonal_valid right.diagonal_valid (left.diagonal_entry_im_zero hermitian)
      (right.diagonal_entry_im_zero hermitian) related
  exact Nat.le_antisymm (compare first second) (compare second first)

end Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization
