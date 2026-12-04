module

public import Purelib.LinearAlgebra.Matrix.Hermitian.QuadraticForm
public import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia
public import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! Quadratic forms of real Gaussian diagonals. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Hermitian

open Purelib.Data
open Gaussian.Basic (Canonical conj)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_ite_eq map_sumFin)
open Purelib.Algebra.FiniteSum.Rational.Order (weight_sum_nonnegative weight_le_sum)
open Purelib.Data.Rat.Fraction.Order
open Purelib.LinearAlgebra renaming Matrix -> SquareMatrix
open Multiplication (matrixVector matrixVector_apply)
open Vector.Dot (dot)

/-- A diagonal matrix acts coordinatewise on the original finite vector. -/
theorem diagonal_matrixVector_apply {n : Nat} {matrix : SquareMatrix Canonical n}
    (diagonal : IsDiagonal matrix) (vector : Data.Vector Canonical n) (index : Fin n) :
    matrixVector matrix vector index = matrix index index * vector index := by
  rw [matrixVector_apply]
  calc
    sumFin (fun column => matrix index column * vector column) =
        sumFin (fun column => if column = index then matrix index column * vector column else 0) := by
          apply sumFin_congr
          intro column
          by_cases same : column = index
          · rw [ite_eq_left same]
          · rw [ite_eq_right same, diagonal index column (Ne.symm same), zero_mul]
    _ = matrix index index * vector index := sumFin_ite_eq index _

/-- A diagonal quadratic form is the finite sum of its original coordinate contributions. -/
theorem quadraticForm_diagonal {n : Nat} {matrix : SquareMatrix Canonical n}
    (diagonal : IsDiagonal matrix) (vector : Data.Vector Canonical n) :
    quadraticForm matrix vector = sumFin (fun index =>
      conj (vector index) * (matrix index index * vector index)) := by
  unfold quadraticForm dot
  apply sumFin_congr
  intro index
  rw [conjugateVector_apply, diagonal_matrixVector_apply diagonal]

/-- A real diagonal contribution has coefficient times quadrance as its real part. -/
theorem diagonal_contribution_re (entry vector : Canonical) (real : entry.im = 0) :
    (conj vector * (entry * vector)).re = entry.re * Canonical.normSq vector := by
  change vector.re * (entry.re * vector.re - entry.im * vector.im) -
      (-vector.im) * (entry.re * vector.im + entry.im * vector.re) =
    entry.re * (vector.re * vector.re + vector.im * vector.im)
  rw [real]
  ring1

/-- A real Gaussian diagonal contribution has zero imaginary part. -/
theorem diagonal_contribution_im (entry vector : Canonical) (real : entry.im = 0) :
    (conj vector * (entry * vector)).im = 0 := by
  change vector.re * (entry.re * vector.im + entry.im * vector.re) +
    (-vector.im) * (entry.re * vector.re - entry.im * vector.im) = 0
  rw [real]
  ring1

/-- The real reading of a real Gaussian diagonal quadratic form is its weighted quadrance sum. -/
theorem quadraticForm_diagonal_re {n : Nat} {matrix : SquareMatrix Canonical n}
    (diagonal : IsDiagonal matrix) (real : ∀ index, (matrix index index).im = 0)
    (vector : Data.Vector Canonical n) :
    (quadraticForm matrix vector).re = sumFin (fun index =>
      (matrix index index).re * Canonical.normSq (vector index)) := by
  rw [quadraticForm_diagonal diagonal]
  rw [map_sumFin Canonical.re rfl Gaussian.Basic.add_re]
  apply sumFin_congr
  intro index
  exact diagonal_contribution_re _ _ (real index)

/-- A real Gaussian diagonal quadratic form has zero imaginary coordinate. -/
theorem quadraticForm_diagonal_im {n : Nat} {matrix : SquareMatrix Canonical n}
    (diagonal : IsDiagonal matrix) (real : ∀ index, (matrix index index).im = 0)
    (vector : Data.Vector Canonical n) : (quadraticForm matrix vector).im = 0 := by
  rw [quadraticForm_diagonal diagonal]
  rw [map_sumFin Canonical.im rfl Gaussian.Basic.add_im]
  calc
    sumFin (fun index => (conj (vector index) * (matrix index index * vector index)).im) =
        sumFin (fun _ : Fin n => (0 : Rat.Fraction.Rational)) :=
      sumFin_congr (fun index => diagonal_contribution_im _ _ (real index))
    _ = 0 := Purelib.Algebra.FiniteSum.Fin.sumFin_zero

/-- Nonnegative real diagonal entries give a nonnegative quadratic-form real coordinate. -/
theorem quadraticForm_diagonal_nonneg {n : Nat} {matrix : SquareMatrix Canonical n}
    (diagonal : IsDiagonal matrix) (real : ∀ index, (matrix index index).im = 0)
    (nonnegative : ∀ index, 0 ≤ (matrix index index).re) (vector : Data.Vector Canonical n) :
    0 ≤ (quadraticForm matrix vector).re := by
  rw [quadraticForm_diagonal_re diagonal real]
  apply weight_sum_nonnegative
  intro index
  exact Arithmetic.mul_nonneg_direct (nonnegative index)
    (Canonical.normSq_nonneg (vector index))

/-- A positive diagonal entry at a nonzero coordinate makes a nonnegative diagonal form strictly positive. -/
theorem quadraticForm_diagonal_pos {n : Nat} {matrix : SquareMatrix Canonical n}
    (diagonal : IsDiagonal matrix) (real : ∀ index, (matrix index index).im = 0)
    (nonnegative : ∀ index, 0 ≤ (matrix index index).re) (vector : Data.Vector Canonical n)
    (index : Fin n) (positive : 0 < (matrix index index).re) (nonzero : vector index ≠ 0) :
    0 < (quadraticForm matrix vector).re := by
  rw [quadraticForm_diagonal_re diagonal real]
  let terms : Fin n → Rat.Fraction.Rational := fun index =>
    (matrix index index).re * Canonical.normSq (vector index)
  change 0 < sumFin terms
  have termsNonnegative : ∀ index, 0 ≤ terms index := fun index =>
    Arithmetic.mul_nonneg_direct (nonnegative index) (Canonical.normSq_nonneg (vector index))
  have normPositive : 0 < Canonical.normSq (vector index) := by
    rw [← Gaussian.Norm.Basic.normSq_eq_canonical]
    exact Gaussian.Norm.Basic.normSq_pos nonzero
  have termPositive : 0 < terms index := Arithmetic.mul_pos_direct positive normPositive
  exact termPositive.trans_le (weight_le_sum terms termsNonnegative index)

/-- A vector supported on nonnegative diagonal entries has a nonnegative diagonal quadratic form. -/
theorem quadraticForm_diagonal_nonneg_support {n : Nat} {matrix : SquareMatrix Canonical n}
    (diagonal : IsDiagonal matrix) (real : ∀ index, (matrix index index).im = 0)
    (vector : Data.Vector Canonical n)
    (supported : ∀ index, 0 ≤ (matrix index index).re ∨ vector index = 0) :
    0 ≤ (quadraticForm matrix vector).re := by
  rw [quadraticForm_diagonal_re diagonal real]
  apply weight_sum_nonnegative
  intro index
  cases supported index with
  | inl nonnegative =>
    exact Arithmetic.mul_nonneg_direct nonnegative (Canonical.normSq_nonneg (vector index))
  | inr zero =>
    rewrite [zero, Canonical.normSq_zero, mul_zero]
    exact Rat.Fraction.Order.Basic.le_refl 0

/-- A nonzero coordinate at a positive entry makes a nonnegative-supported diagonal form positive. -/
theorem quadraticForm_diagonal_pos_support {n : Nat} {matrix : SquareMatrix Canonical n}
    (diagonal : IsDiagonal matrix) (real : ∀ index, (matrix index index).im = 0)
    (vector : Data.Vector Canonical n)
    (supported : ∀ index, 0 ≤ (matrix index index).re ∨ vector index = 0)
    (index : Fin n) (positive : 0 < (matrix index index).re) (nonzero : vector index ≠ 0) :
    0 < (quadraticForm matrix vector).re := by
  rw [quadraticForm_diagonal_re diagonal real]
  let terms : Fin n → Rat.Fraction.Rational := fun index =>
    (matrix index index).re * Canonical.normSq (vector index)
  change 0 < sumFin terms
  have termsNonnegative : ∀ index, 0 ≤ terms index := by
    intro index
    cases supported index with
    | inl nonnegative =>
      exact Arithmetic.mul_nonneg_direct nonnegative (Canonical.normSq_nonneg (vector index))
    | inr zero =>
      dsimp only [terms]
      rewrite [zero, Canonical.normSq_zero, mul_zero]
      exact Rat.Fraction.Order.Basic.le_refl 0
  have normPositive : 0 < Canonical.normSq (vector index) := by
    rw [← Gaussian.Norm.Basic.normSq_eq_canonical]
    exact Gaussian.Norm.Basic.normSq_pos nonzero
  have termPositive : 0 < terms index := Arithmetic.mul_pos_direct positive normPositive
  exact termPositive.trans_le (weight_le_sum terms termsNonnegative index)

/-- A vector supported on nonpositive diagonal entries has a nonpositive diagonal quadratic form. -/
theorem quadraticForm_diagonal_nonpos_support {n : Nat} {matrix : SquareMatrix Canonical n}
    (diagonal : IsDiagonal matrix) (real : ∀ index, (matrix index index).im = 0)
    (vector : Data.Vector Canonical n)
    (supported : ∀ index, (matrix index index).re ≤ 0 ∨ vector index = 0) :
    (quadraticForm matrix vector).re ≤ 0 := by
  rw [quadraticForm_diagonal_re diagonal real]
  have bounded := Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget.sumFin_le
    (left := fun index => (matrix index index).re * Canonical.normSq (vector index))
    (right := fun _ : Fin n => 0) (fun index => by
      cases supported index with
      | inl nonpositive =>
        have bound := Arithmetic.mul_le_mul_of_nonneg_right_direct
          nonpositive (Canonical.normSq_nonneg (vector index))
        rw [zero_mul] at bound
        exact bound
      | inr zero =>
        rewrite [zero, Canonical.normSq_zero, mul_zero]
        exact Rat.Fraction.Order.Basic.le_refl 0)
  rw [Purelib.Algebra.FiniteSum.Fin.sumFin_zero] at bounded
  exact bounded

/-- A nonzero coordinate at a negative entry makes a nonpositive-supported diagonal form negative. -/
theorem quadraticForm_diagonal_neg_support {n : Nat} {matrix : SquareMatrix Canonical n}
    (diagonal : IsDiagonal matrix) (real : ∀ index, (matrix index index).im = 0)
    (vector : Data.Vector Canonical n)
    (supported : ∀ index, (matrix index index).re ≤ 0 ∨ vector index = 0)
    (index : Fin n) (negative : (matrix index index).re < 0) (nonzero : vector index ≠ 0) :
    (quadraticForm matrix vector).re < 0 := by
  rw [quadraticForm_diagonal_re diagonal real]
  let terms : Fin n → Rat.Fraction.Rational := fun index =>
    (matrix index index).re * Canonical.normSq (vector index)
  change sumFin terms < 0
  have termsNonpositive : ∀ index, terms index ≤ 0 := by
    intro index
    cases supported index with
    | inl nonpositive =>
      have bound := Arithmetic.mul_le_mul_of_nonneg_right_direct
        nonpositive (Canonical.normSq_nonneg (vector index))
      rw [zero_mul] at bound
      exact bound
    | inr zero =>
      dsimp only [terms]
      rewrite [zero, Canonical.normSq_zero, mul_zero]
      exact Rat.Fraction.Order.Basic.le_refl 0
  have sumBound := Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget.sumFin_le
    (left := terms) (right := fun other => if other = index then terms other else 0)
    (fun other => by
      by_cases same : other = index
      · rewrite [ite_eq_left same]
        exact Rat.Fraction.Order.Basic.le_refl _
      · rw [ite_eq_right same]
        exact termsNonpositive other)
  rw [sumFin_ite_eq] at sumBound
  have normPositive : 0 < Canonical.normSq (vector index) := by
    rw [← Gaussian.Norm.Basic.normSq_eq_canonical]
    exact Gaussian.Norm.Basic.normSq_pos nonzero
  have termNegative : terms index < 0 :=
    Arithmetic.mul_neg_of_neg_of_pos_direct negative normPositive
  exact sumBound.trans_lt termNegative

end Purelib.LinearAlgebra.Matrix.Hermitian
