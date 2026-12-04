module

public import Purelib.LinearAlgebra.Matrix.Inverse.Scaled.Basic
public import Purelib.LinearAlgebra.Gaussian.Norm
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! Quantitative action bounds from a retained Gaussian scaled inverse. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Inverse.Scaled.Basic.ScaledInverse

open Purelib.Data
open Gaussian.Basic (Canonical)
open Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Gaussian
open Purelib.LinearAlgebra.Matrix.Multiplication (matrixVector)

/-- A positive majorant for the actual inverse action, including dimension zero. -/
@[expose] def actionMajorant {n : Nat} {matrix : SquareMatrix Canonical n}
    (inverse : ScaledInverse matrix) : Rational :=
  1 + (n : Rational) * Norm.matrix inverse.inverse

/-- The computed inverse majorant is strictly positive in every dimension. -/
theorem actionMajorant_pos {n : Nat} {matrix : SquareMatrix Canonical n}
    (inverse : ScaledInverse matrix) : 0 < actionMajorant inverse := by
  have dimension : (0 : Rational) ≤ (n : Rational) := by
    have h := Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le n)
    exact h
  exact add_pos_of_pos_of_nonneg_direct (by decide +kernel)
    (mul_nonneg_direct dimension (Norm.matrix_nonnegative inverse.inverse))

/-- The retained inverse bounds the norm of the original input by its matrix action.

The coefficient is computed from the actual inverse and includes the finite
dimension factor of the matrix-vector estimate. -/
theorem action_upper {n : Nat} {matrix : SquareMatrix Canonical n}
    (inverse : ScaledInverse matrix) (unit : inverse.scalar = 1)
    (vector : Data.Vector Canonical n) :
    Norm.vector vector ≤ actionMajorant inverse * Norm.vector (matrixVector matrix vector) := by
  have same : Norm.vector vector =
      Norm.vector (matrixVector inverse.inverse (matrixVector matrix vector)) := by
    apply Norm.vector_congr
    intro index
    have component := inverse.action_component vector index
    rw [unit, one_mul] at component
    exact component
  have coefficient : (n : Rational) * Norm.matrix inverse.inverse ≤ actionMajorant inverse := by
    have h := add_le_add_right_direct (show (0 : Rational) ≤ 1 by decide +kernel)
      ((n : Rational) * Norm.matrix inverse.inverse)
    rw [zero_add] at h
    exact h
  exact same.le.trans ((Norm.matrixVector_le inverse.inverse (matrixVector matrix vector)).trans
    (mul_le_mul_of_nonneg_right_direct coefficient (Norm.vector_nonnegative _)))

/-- The reciprocal majorant is a positive squared-norm action gap for the original matrix. -/
theorem action_lower {n : Nat} {matrix : SquareMatrix Canonical n}
    (inverse : ScaledInverse matrix) (unit : inverse.scalar = 1)
    (vector : Data.Vector Canonical n) :
    (actionMajorant inverse)⁻¹ * Norm.vector vector ≤ Norm.vector (matrixVector matrix vector) := by
  have divided := (Rat.Fraction.Order.Field.div_le_iff_pos (actionMajorant_pos inverse)).2
    (by simpa only [mul_comm] using action_upper inverse unit vector)
  change Norm.vector vector * (actionMajorant inverse)⁻¹ ≤ _ at divided
  rw [mul_comm]
  exact divided

end Purelib.LinearAlgebra.Matrix.Inverse.Scaled.Basic.ScaledInverse
