module

import Purelib.LinearAlgebra.Matrix.Determinant.Schur
public import Purelib.LinearAlgebra.Matrix.Determinant.Adjugate
public import Purelib.LinearAlgebra.Matrix.Inverse.Scaled.Normalize

/-! Constructing a two-sided inverse of a square matrix from its nonzero determinant and its adjugate. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Determinant.Laplace

open Purelib.Algebra.Field (ExplicitField)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix
open Purelib.LinearAlgebra.Matrix.Inverse.Scaled.Basic (ScaledInverse)

variable {K : Type*} [ExplicitField K] {n : Nat}

/-- A left inverse forces both determinants in the product to be nonzero over a nontrivial explicit field. -/
theorem determinants_of_left_inverse (L A : SquareMatrix K n)
    (unit : Multiplication.mul L A = Multiplication.scaleIdentity 1)
    (nontrivial : (1 : K) ≠ 0) : scalarDeterminant n L ≠ 0 ∧ scalarDeterminant n A ≠ 0 := by
  have product := congrArg (scalarDeterminant n) unit
  rw [scalarDeterminant_mul, scalarDeterminant_scaleIdentity, one_pow] at product
  constructor
  · intro zero
    rw [zero, zero_mul] at product
    exact nontrivial product.symm
  · intro zero
    rw [zero, mul_zero] at product
    exact nontrivial product.symm

private theorem normalized_adjugate_left [DecidableEq K] (A : SquareMatrix K n) (d : K)
    (read : scalarDeterminant n A = d) (nz : d ≠ 0) :
    Multiplication.mul (Arithmetic.scale d⁻¹ (adjugate A)) A = Multiplication.scaleIdentity 1 := by
  rw [Arithmetic.scale_mul, adjugate_mul, read]
  exact ScaledInverse.normalize_scalarIdentity d nz

/-- A left inverse of a finite square matrix over any explicit field is also a right inverse.

Over a trivial field every matrix entry vanishes; otherwise the normalized adjugate of the left inverse
supplies a left cancellation witness. -/
theorem reverse_left_inverse [DecidableEq K] (L A : SquareMatrix K n)
    (left : Multiplication.mul L A = Multiplication.scaleIdentity 1) :
    Multiplication.mul A L = Multiplication.scaleIdentity 1 := by
  by_cases trivial : (1 : K) = 0
  · apply Rectangular.ext
    intro i j
    have zero (x : K) : x = 0 := (mul_one x).symm.trans ((congrArg (x * ·) trivial).trans (mul_zero x))
    exact (zero _).trans (zero _).symm
  · let d := scalarDeterminant n L
    let S := Arithmetic.scale d⁻¹ (adjugate L)
    have sl := normalized_adjugate_left L d rfl (determinants_of_left_inverse L A left trivial).1
    have same : S = A := by
      calc
        S = Multiplication.mul S (Multiplication.scaleIdentity 1) := (Multiplication.mul_unit _).symm
        _ = Multiplication.mul S (Multiplication.mul L A) := congrArg (Multiplication.mul S) left.symm
        _ = Multiplication.mul (Multiplication.mul S L) A := (Multiplication.mul_assoc _ _ _).symm
        _ = A := (congrArg (fun X => Multiplication.mul X A) sl).trans (Multiplication.unit_mul _)
    exact (congrArg (fun X => Multiplication.mul X L) same).symm.trans sl

/-- Left and right matrix inverses coincide for finite square matrices over any explicit field. -/
theorem left_inverse_iff_right_inverse [DecidableEq K] (L A : SquareMatrix K n) :
    Multiplication.mul L A = Multiplication.scaleIdentity 1 ↔
      Multiplication.mul A L = Multiplication.scaleIdentity 1 :=
  ⟨reverse_left_inverse L A, reverse_left_inverse A L⟩

/-- Construct a two-sided inverse from the supplied nonzero value of the original determinant. -/
def inverseOfDeterminant [DecidableEq K] (A : SquareMatrix K n) (d : K) (read : scalarDeterminant n A = d)
    (nz : d ≠ 0) : ScaledInverse A :=
  let L := Arithmetic.scale d⁻¹ (adjugate A)
  have left := normalized_adjugate_left A d read nz
  { scalar := 1, inverse := L, left_identity := left, right_identity := reverse_left_inverse L A left }

/-- The inverse constructed from a nonzero determinant is unit-scaled. -/
theorem inverseOfDeterminant_scalar [DecidableEq K] (A : SquareMatrix K n) (d : K)
    (read : scalarDeterminant n A = d) (nz : d ≠ 0) : (inverseOfDeterminant A d read nz).scalar = 1 := (rfl)

end Purelib.LinearAlgebra.Matrix.Determinant.Laplace

end
