module

public import Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization.Perturbation
public import Purelib.LinearAlgebra.Matrix.Hermitian.Gram
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! Scalar shifts of a Hermitian matrix with a retained inverse. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization

open Purelib.Data
open Gaussian.Basic (Canonical conj)
open Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_ite_eq sumFin_mul_left)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Gaussian
open Multiplication (scaleIdentity scaleIdentity_apply)

/-- Each row of a scalar identity has the quadrance of its original scalar. -/
theorem scalarIdentity_row_norm {n : Nat} (value : Canonical) (row : Fin n) :
    Norm.vector (scaleIdentity value row) = Gaussian.Norm.Basic.normSq value := by
  unfold Norm.vector
  calc
    _ = sumFin (fun column => if column = row then Gaussian.Norm.Basic.normSq value else 0) := by
      apply sumFin_congr
      intro column
      rw [scaleIdentity_apply]
      by_cases same : column = row
      · rw [ite_eq_left same, ite_eq_left same.symm]
      · rw [ite_eq_right same, ite_eq_right (Ne.symm same), Gaussian.Norm.Basic.normSq_zero]
    _ = _ := sumFin_ite_eq row _

/-- The scalar identity's matrix quadrance uses the same finite unit identity. -/
theorem scalarIdentity_norm {n : Nat} (value : Canonical) :
    Norm.matrix (scaleIdentity value : SquareMatrix Canonical n) =
      Gaussian.Norm.Basic.normSq value * Norm.matrix (scaleIdentity (1 : Canonical) : SquareMatrix Canonical n) := by
  unfold Norm.matrix
  calc
    _ = sumFin (fun _ : Fin n => Gaussian.Norm.Basic.normSq value) :=
      sumFin_congr (fun row => scalarIdentity_row_norm value row)
    _ = sumFin (fun row : Fin n => Gaussian.Norm.Basic.normSq value *
        Norm.vector (scaleIdentity (1 : Canonical) row)) := by
      apply sumFin_congr
      intro row
      rw [scalarIdentity_row_norm, Gaussian.Norm.Basic.normSq_one, mul_one]
    _ = _ := sumFin_mul_left _ _

/-- The original matrix is the sum of its shift and the same scalar identity. -/
theorem shifted_add_scalarIdentity {n : Nat} (matrix : SquareMatrix Canonical n) (value : Canonical) :
    matrix = SquareMatrix.add (shifted matrix value) (scaleIdentity value) := by
  apply SquareMatrix.matrix_ext
  intro row column
  rw [SquareMatrix.add_apply]
  unfold shifted
  rw [SquareMatrix.add_apply, scaleIdentity_apply, scaleIdentity_apply]
  by_cases same : row = column
  · rw [ite_eq_left same, ite_eq_left same]
    ring1
  · rw [ite_eq_right same, ite_eq_right same]
    ring1

/-- A real scalar identity is Hermitian in every dimension. -/
theorem realScalarIdentity_hermitian {n : Nat} (value : Rational) :
    IsHermitian (scaleIdentity (⟨value, 0⟩ : Canonical) : SquareMatrix Canonical n) := by
  intro row column
  rw [scaleIdentity_apply, scaleIdentity_apply]
  by_cases same : row = column
  · rw [ite_eq_left same, ite_eq_left same.symm]
    change (⟨value, 0⟩ : Canonical) = ⟨value, -0⟩
    rw [neg_zero]
  · rw [ite_eq_right same, ite_eq_right (Ne.symm same)]
    rfl

/-- A real scalar shift preserves Hermitian symmetry of the original matrix. -/
theorem shifted_real_hermitian {n : Nat} {matrix : SquareMatrix Canonical n}
    (hermitian : IsHermitian matrix) (value : Rational) :
    IsHermitian (shifted matrix (⟨value, 0⟩ : Canonical)) := by
  unfold shifted
  have same : -(⟨value, 0⟩ : Canonical) = ⟨-value, 0⟩ := by
    apply Gaussian.Basic.ext
    · rfl
    · exact neg_zero
  rw [same]
  exact Hermitian.add hermitian (realScalarIdentity_hermitian (-value))

/-- The squared shift radius computed from the retained inverse and unit identity. -/
@[expose] def ClearInverse.shiftRadiusSq {n : Nat} {matrix : SquareMatrix Canonical n}
    {result : Diagonalization matrix} (clear : ClearInverse result) : Rational :=
  clear.actionGap / (4 * (1 + (n : Rational) *
    Norm.matrix (scaleIdentity (1 : Canonical) : SquareMatrix Canonical n)))

/-- The computed squared shift radius is strictly positive, including dimension zero. -/
theorem ClearInverse.shiftRadiusSq_pos {n : Nat} {matrix : SquareMatrix Canonical n}
    {result : Diagonalization matrix} (clear : ClearInverse result) : 0 < clear.shiftRadiusSq := by
  have dimension : (0 : Rational) ≤ (n : Rational) :=
    Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le n)
  have cost : 0 ≤ (n : Rational) * Norm.matrix (scaleIdentity (1 : Canonical) : SquareMatrix Canonical n) :=
    mul_nonneg_direct dimension (Norm.matrix_nonnegative _)
  have denominator : 0 < 4 * (1 + (n : Rational) *
      Norm.matrix (scaleIdentity (1 : Canonical) : SquareMatrix Canonical n)) :=
    mul_pos_direct (by decide +kernel) (add_pos_of_pos_of_nonneg_direct (by decide +kernel) cost)
  exact Rat.Fraction.Order.Field.div_pos_direct clear.actionGap_pos denominator

/-- Every scalar inside the computed squared radius pays the original perturbation budget. -/
theorem ClearInverse.shift_budget {n : Nat} {matrix : SquareMatrix Canonical n}
    {result : Diagonalization matrix} (clear : ClearInverse result) (value : Canonical)
    (small : Gaussian.Norm.Basic.normSq value ≤ clear.shiftRadiusSq) :
    4 * ((n : Rational) * Norm.matrix (scaleIdentity value : SquareMatrix Canonical n)) ≤
      clear.actionGap := by
  let cost : Rational := (n : Rational) *
    Norm.matrix (scaleIdentity (1 : Canonical) : SquareMatrix Canonical n)
  have dimension : (0 : Rational) ≤ (n : Rational) :=
    Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le n)
  have costNonnegative : 0 ≤ cost := mul_nonneg_direct dimension (Norm.matrix_nonnegative _)
  have oneCost : 0 < 1 + cost := add_pos_of_pos_of_nonneg_direct (by decide +kernel) costNonnegative
  have denominator : 0 < 4 * (1 + cost) := mul_pos_direct (by decide +kernel) oneCost
  have paid : Gaussian.Norm.Basic.normSq value * (4 * (1 + cost)) ≤ clear.actionGap := by
    apply (Rat.Fraction.Order.Field.le_div_iff_pos denominator).mp
    exact small
  have costBound : 4 * cost ≤ 4 * (1 + cost) := by
    apply mul_le_mul_of_nonneg_left_direct _ (by decide +kernel)
    have h := add_le_add_right_direct (show (0 : Rational) ≤ 1 by decide +kernel) cost
    rw [zero_add] at h
    exact h
  calc
    _ = Gaussian.Norm.Basic.normSq value * (4 * cost) := by
      rw [scalarIdentity_norm]
      dsimp [cost]
      ring1
    _ ≤ Gaussian.Norm.Basic.normSq value * (4 * (1 + cost)) :=
      mul_le_mul_of_nonneg_left_direct costBound (Gaussian.Norm.Basic.normSq_nonneg value)
    _ ≤ clear.actionGap := paid

/-- The same positive action margin holds for every shift inside the computed radius. -/
theorem ClearInverse.shift_action_lower {n : Nat} {matrix : SquareMatrix Canonical n}
    {result : Diagonalization matrix} (clear : ClearInverse result) (value : Canonical)
    (small : Gaussian.Norm.Basic.normSq value ≤ clear.shiftRadiusSq)
    (vector : Data.Vector Canonical n) :
    (clear.actionGap / 4) * Norm.vector vector ≤
      Norm.vector (Multiplication.matrixVector (shifted matrix value) vector) :=
  clear.perturbation_action_lower (shifted matrix value) (scaleIdentity value)
    (shifted_add_scalarIdentity matrix value) (clear.shift_budget value small) vector

/-- Compute the actual inverse of a real shift inside the retained squared radius.

The shifted matrix and its diagonalization use the original matrix and the
same displayed scalar. The resulting cache retains a two-sided unit inverse. -/
@[expose] def ClearInverse.shiftInverse {n : Nat} {matrix : SquareMatrix Canonical n}
    {result : Diagonalization matrix} (clear : ClearInverse result) (hermitian : IsHermitian matrix)
    (value : Rational) (small : Gaussian.Norm.Basic.normSq (⟨value, 0⟩ : Canonical) ≤ clear.shiftRadiusSq) :
    ClearInverse (Diagonalization.build (shifted matrix (⟨value, 0⟩ : Canonical))
      (shifted_real_hermitian hermitian value)) :=
  clear.perturbationInverse (shifted matrix (⟨value, 0⟩ : Canonical))
    (scaleIdentity (⟨value, 0⟩ : Canonical)) (shifted_real_hermitian hermitian value)
    (shifted_add_scalarIdentity matrix (⟨value, 0⟩ : Canonical))
    (clear.shift_budget (⟨value, 0⟩ : Canonical) small)

end Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization
