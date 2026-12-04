module
import Purelib.LinearAlgebra.Matrix.Permutation
public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Rat.Fraction
public import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
public import Purelib.LinearAlgebra.Gaussian.Norm
import Purelib.LinearAlgebra.Matrix.Blocks
import Purelib.LinearAlgebra.Matrix.Schur

public import Purelib.LinearAlgebra.Matrix.Inverse.PivotedScaledInverse
import Purelib.LinearAlgebra.Matrix.Inverse.SchurActionLower
import Purelib.LinearAlgebra.Matrix.Inverse.ActionPivot
import Purelib.LinearAlgebra.Matrix.Inverse.InverseAggregateLower
import Mathlib.Algebra.Ring.Defs
import Purelib.Data.Rat.Fraction.Arithmetic
public import Purelib.Data.Rat.Fraction.Field
public import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.LinearAlgebra.Matrix.Inverse.Scaled.Basic

open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Norm

open Purelib

open Purelib.Data.Rat

open Purelib.LinearAlgebra renaming Matrix -> SquareMatrix

@[expose] public section

/-! An explicit positive lower bound for the actual pivot-complete inverse scalar in every finite dimension. -/
namespace Purelib.LinearAlgebra.Matrix.Inverse.InverseScalarLower

open Purelib.LinearAlgebra.Gaussian.Norm (coefficientNormSq)

/-- The recursive bound pays the finite pivot count and both conjugate-weighted aggregations. -/
def scalarNormLower : Nat →
  Fraction.Rational → Fraction.Rational
  | 0, _ => 1
  | size + 1, lower =>
      let pivot := lower / ((size + 1 : Nat) : Fraction.Rational)
      (pivot * InverseScalarLower.scalarNormLower size (lower *
        pivot)) ^ 4

/-- The recursive scalar norm bound is positive for every positive supplied action bound. -/
theorem scalarNormLower_positive : ∀
  (size : Nat) (lower : Fraction.Rational), 0 < lower → 0 < scalarNormLower size
  lower
  | 0, _, _ => by
      change (0 : Fraction.Rational) < 1
      decide
  | size + 1, lower, positive => by
      have pivotPositive := Field.div_pos_direct positive (Fraction.Cast.Order.natCast_pos_direct
        (Nat.zero_lt_succ size))
      exact Arithmetic.pow_pos_direct (Arithmetic.mul_pos_direct pivotPositive
        (InverseScalarLower.scalarNormLower_positive size _
          (Arithmetic.mul_pos_direct positive pivotPositive))) 4

/-- The finite sum of coefficient squared norms is nonnegative. -/
private theorem
  coefficientNorm_nonnegative {size :
  Nat} (coefficients : Data.Vector Data.Gaussian.Basic.Canonical size) :
    0 ≤ coefficientNormSq coefficients :=
  Gaussian.Norm.coefficientNormSq_nonnegative coefficients

/-- Quantitative completeness of the canonical fraction-free inverse, without a caller pivot or determinant certificate.
-/
theorem
  completeScaledInverse_norm_lower :
  ∀ {size : Nat} (matrix : PivotedScaledInverse.Square size) (lower : Fraction.Rational),
    0 < lower →
    (∀ coefficients, lower * coefficientNormSq coefficients ≤
      coefficientNormSq (SquareMatrix.Multiplication.vectorMatrix
      coefficients matrix)) →
    scalarNormLower size lower ≤ Basic.normSq
      (PivotedScaledInverse.completeScaledInverse matrix).scalar
  | 0, _, _, _, _ => by
      change (1 : Fraction.Rational) ≤ Basic.normSq (1 : Data.Gaussian.Basic.Canonical)
      decide
  | size + 1, matrix, lower, positive, coercive => by
      obtain ⟨pivot, pivotBound⟩ := ActionPivot.exists_first_row_pivot matrix lower coercive
      let pivotFloor := lower / ((size + 1 : Nat) : Fraction.Rational)
      have pivotPositive : 0 < pivotFloor := Field.div_pos_direct positive
        (Fraction.Cast.Order.natCast_pos_direct (Nat.zero_lt_succ size))
      let pivoted := SquareMatrix.Permutation.pivotMatrix matrix 0 pivot
      have headBound : pivotFloor ≤ Basic.normSq (Blocks.head pivoted) := by
        rw [ActionPivot.pivotMatrix_zero_head]
        exact pivotBound
      have pivotCoercive := ActionPivot.pivotMatrix_zero_action_lower matrix pivot lower coercive
      have smallerCoercive (coefficients : Data.Vector Data.Gaussian.Basic.Canonical size) :
          (lower * pivotFloor) * coefficientNormSq coefficients ≤
            coefficientNormSq (SquareMatrix.Multiplication.vectorMatrix
            coefficients (Schur.schur pivoted)) :=
        (Arithmetic.mul_le_mul_of_nonneg_right_direct
          (Arithmetic.mul_le_mul_of_nonneg_left_direct headBound positive.le)
          (coefficientNorm_nonnegative
            coefficients)).trans
          (SchurActionLower.schur_action_lower pivoted lower positive.le pivotCoercive
            coefficients)
      have smaller :=
        InverseScalarLower.completeScaledInverse_norm_lower
        (Schur.schur pivoted) (lower * pivotFloor)
        (Arithmetic.mul_pos_direct positive pivotPositive) smallerCoercive
      have smallerPositive := scalarNormLower_positive size (lower * pivotFloor)
        (Arithmetic.mul_pos_direct positive pivotPositive)
      have branchBound : pivotFloor * scalarNormLower size (lower * pivotFloor)
        ≤ Basic.normSq (PivotedScaledInverse.completeExactBranch matrix
        0 pivot).scalar :=
        ((Arithmetic.mul_le_mul_of_nonneg_right_direct headBound smallerPositive.le).trans
          (Arithmetic.mul_le_mul_of_nonneg_left_direct smaller (Basic.normSq_nonneg
            (Blocks.head pivoted)))).trans_eq
          (InverseAggregateLower.completeExactBranch_norm matrix 0 pivot).symm
      exact InverseAggregateLower.completeScaledInverse_branch_lower matrix 0 pivot _
        (Arithmetic.mul_nonneg_direct pivotPositive.le smallerPositive.le) branchBound

end Purelib.LinearAlgebra.Matrix.Inverse.InverseScalarLower
