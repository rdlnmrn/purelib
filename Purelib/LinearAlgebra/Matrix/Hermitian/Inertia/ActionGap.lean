module

import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia.Positive
public import Purelib.LinearAlgebra.Matrix.Hermitian.Gram
public import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia
import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia.Stability
import Purelib.LinearAlgebra.Matrix.Determinant.Rows
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Vector.Basic
import Purelib.Tactic.Ring

/-! Comparing inertia by moving a vector in the direction of its Hermitian matrix action. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization

open Purelib.Data
open Rat.Fraction (Rational)
open Rat.Fraction.Order.Arithmetic
open Gaussian.Basic (Canonical)
open Vector.Basic (vectorOfFn vectorOfFn_apply vector_ext)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Gaussian.Norm (vector)
open Multiplication (mul matrixVector matrixVector_add matrixVector_mul matrixVector_scaleIdentity scaleIdentity)

/-- Nonsingularity of a Hermitian matrix rules out every zero diagonal direction. -/
theorem zeroCount_eq_zero_of_det_ne_zero {n : Nat} {A : SquareMatrix Canonical n}
    (h : IsHermitian A) (d : Diagonalization A) (regular : Determinant.Laplace.scalarDeterminant n A ≠ 0) :
    d.signCounts.zero = 0 := by
  apply ClearInverse.signCounts_zero h
  apply d.prepareClear
  intro i zero
  apply regular
  have rowZero := Determinant.Laplace.scalarDeterminant_zeroRow d.diagonal i (fun j => by
    by_cases same : i = j
    · subst j
      exact zero
    · exact d.diagonal_valid i j same)
  rw [← d.inverse_congruence, Determinant.Laplace.scalarDeterminant_congruence, rowZero, mul_zero, zero_mul]

/-- A rational step along the matrix action transports positive directions between Hermitian forms.

The lower bound on the target form controls the second-order term of that step. The first-order
gain pays for the difference between the source and target form at the original vector. -/
theorem positiveCount_le_of_action_bound {n : Nat} {A B : SquareMatrix Canonical n}
    (hA : IsHermitian A) (hB : IsHermitian B) (a : Diagonalization A) (b : Diagonalization B)
    {step : Rational} (positive : 0 < step)
    (lower : ∀ w, -vector w ≤ step * (quadraticForm B w).re)
    (difference : ∀ v, (quadraticForm A v).re ≤ (quadraticForm B v).re + step * vector (matrixVector B v)) :
    a.signCounts.positive ≤ b.signCounts.positive := by
  let T := SquareMatrix.add (scaleIdentity (1 : Canonical))
    (mul (scaleIdentity (-(⟨-step, 0⟩ : Canonical))) B)
  apply positiveCount_le_of_form_le hA hB a b T
  intro v
  let w := matrixVector B v
  have action : matrixVector T v = vectorOfFn (fun i => v i - (⟨-step, 0⟩ : Canonical) * w i) := by
    apply vector_ext
    intro i
    dsimp only [T]
    rw [vectorOfFn_apply, matrixVector_add, matrixVector_mul,
      matrixVector_scaleIdentity, matrixVector_scaleIdentity, vectorOfFn_apply, vectorOfFn_apply]
    change 1 * v i + -_ * w i = _
    ring1
  have cross : (Purelib.LinearAlgebra.Vector.Dot.dot (conjugateVector v) (matrixVector B w)).re = vector w := by
    have gramEq : gram B = mul B B := by rw [gram, (isHermitian_iff_adjoint B).mp hB]
    have reading := quadraticForm_gram_re B v
    rw [gramEq, quadraticForm, matrixVector_mul] at reading
    exact reading
  rw [action, quadraticForm_linear_comb_re hB, cross]
  have paid := mul_le_mul_of_nonneg_left_direct (lower w) positive.le
  calc
    _ ≤ (quadraticForm B v).re + step * vector w := difference v
    _ = ((quadraticForm B v).re - 2 * (-step) * vector w) + step * (-vector w) := by ring1
    _ ≤ ((quadraticForm B v).re - 2 * (-step) * vector w) + step * (step * (quadraticForm B w).re) :=
      add_le_add_direct le_rfl paid
    _ = _ := by ring1

end Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization

end
