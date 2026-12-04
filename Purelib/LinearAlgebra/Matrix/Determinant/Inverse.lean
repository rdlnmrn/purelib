module

public import Purelib.LinearAlgebra.Matrix.Determinant.Schur
public import Purelib.LinearAlgebra.Matrix.Inverse.Scaled.Normalize

/-! Determinants of original matrices and their retained inverses. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Determinant.Laplace

open Purelib.Algebra.Field (ExplicitField)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix
open Purelib.LinearAlgebra.Matrix.Inverse.Scaled.Basic (ScaledInverse)

variable {K : Type*} [ExplicitField K] {n : Nat} {matrix : SquareMatrix K n}

/-- The determinants of a unit-scaled inverse and its original matrix multiply to one. -/
theorem scalarDeterminant_inverse_mul (inverse : ScaledInverse matrix) (unit : inverse.scalar = 1) :
    scalarDeterminant n inverse.inverse * scalarDeterminant n matrix = 1 := by
  have product := congrArg (scalarDeterminant n) inverse.left_identity
  rw [scalarDeterminant_mul, unit, scalarDeterminant_scaleIdentity, one_pow] at product
  exact product

/-- A matrix with a retained nonzero scaled inverse has nonzero determinant.

The normalized inverse uses the original scalar and cached inverse. Nonzero
of that scalar also supplies the nontriviality needed for the conclusion.
-/
theorem scalarDeterminant_ne_zero_of_scaledInverse (inverse : ScaledInverse matrix)
    (nonzero : inverse.scalar ≠ 0) : scalarDeterminant n matrix ≠ 0 := by
  have oneNonzero : (1 : K) ≠ 0 := by
    intro oneZero
    apply nonzero
    calc
      inverse.scalar = inverse.scalar * 1 := (mul_one _).symm
      _ = inverse.scalar * 0 := congrArg (fun value => inverse.scalar * value) oneZero
      _ = 0 := mul_zero _
  have product := scalarDeterminant_inverse_mul (inverse.normalize nonzero) rfl
  intro determinantZero
  rw [determinantZero, mul_zero] at product
  exact oneNonzero product.symm

/-- The normalized cached inverse has the reciprocal determinant of its original matrix. -/
theorem scalarDeterminant_normalized_inverse (inverse : ScaledInverse matrix)
    (nonzero : inverse.scalar ≠ 0) :
    scalarDeterminant n (inverse.normalize nonzero).inverse = (scalarDeterminant n matrix)⁻¹ := by
  have determinantNonzero := scalarDeterminant_ne_zero_of_scaledInverse inverse nonzero
  apply ExplicitField.eq_of_mul_eq_mul_right determinantNonzero
  rw [scalarDeterminant_inverse_mul (inverse.normalize nonzero) rfl,
    mul_comm, ExplicitField.mul_inv_cancel _ determinantNonzero]

end Purelib.LinearAlgebra.Matrix.Determinant.Laplace

end
