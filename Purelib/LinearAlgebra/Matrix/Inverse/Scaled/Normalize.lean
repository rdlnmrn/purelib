module

public import Purelib.LinearAlgebra.Matrix.Inverse.Scaled.Construction
public import Purelib.Algebra.Field.ExplicitField

/-! Normalize the scalar of the original retained two-sided inverse. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Inverse.Scaled.Basic.ScaledInverse

open Purelib.Algebra.Field (ExplicitField)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix

variable {K : Type*} [ExplicitField K]

/-- Scaling a nonzero scalar identity by its reciprocal yields the same unit identity. -/
private theorem normalize_scalarIdentity {n : Nat} (value : K) (nonzero : value ≠ 0) :
    Arithmetic.scale value⁻¹ (Multiplication.scaleIdentity value : SquareMatrix K n) =
      Multiplication.scaleIdentity 1 := by
  apply Rectangular.ext
  intro row column
  rw [Arithmetic.scale_apply, Multiplication.scaleIdentity_apply, Multiplication.scaleIdentity_apply]
  by_cases same : row = column
  · rw [ite_eq_left same, ite_eq_left same, mul_comm, ExplicitField.mul_inv_cancel value nonzero]
  · rw [ite_eq_right same, ite_eq_right same, mul_zero]

/-- Normalize a retained nonzero scaled inverse of the same original matrix.

The result scales the original cached inverse entries by the reciprocal of its
actual scalar. Both unit product identities follow from the two retained
scaled identities; no matrix inverse is recomputed.
-/
@[expose] def normalize {n : Nat} {matrix : SquareMatrix K n}
    (inverse : ScaledInverse matrix) (nonzero : inverse.scalar ≠ 0) : ScaledInverse matrix where
  scalar := 1
  inverse := Arithmetic.scale inverse.scalar⁻¹ inverse.inverse
  left_identity := by
    rw [Arithmetic.scale_mul, inverse.left_identity]
    exact normalize_scalarIdentity inverse.scalar nonzero
  right_identity := by
    rw [Arithmetic.mul_scale, inverse.right_identity]
    exact normalize_scalarIdentity inverse.scalar nonzero

/-- Normalization retains scalar one. -/
theorem normalize_scalar {n : Nat} {matrix : SquareMatrix K n}
    (inverse : ScaledInverse matrix) (nonzero : inverse.scalar ≠ 0) :
    (inverse.normalize nonzero).scalar = 1 := rfl

/-- Read an entry of the normalized original cached inverse. -/
theorem normalize_inverse_apply {n : Nat} {matrix : SquareMatrix K n}
    (inverse : ScaledInverse matrix) (nonzero : inverse.scalar ≠ 0) (row column : Fin n) :
    (inverse.normalize nonzero).inverse row column = inverse.scalar⁻¹ * inverse.inverse row column := by
  exact Arithmetic.scale_apply _ _ _ _

end Purelib.LinearAlgebra.Matrix.Inverse.Scaled.Basic.ScaledInverse

end
