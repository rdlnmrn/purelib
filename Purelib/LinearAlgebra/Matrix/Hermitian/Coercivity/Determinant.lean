module

public import Purelib.LinearAlgebra.Matrix.Hermitian.Coercivity.Reduction
import Purelib.LinearAlgebra.Matrix.Determinant.Gaussian
import Purelib.LinearAlgebra.Matrix.Determinant.Schur
import Purelib.LinearAlgebra.Matrix.Hermitian.QuadraticForm.Reality
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Algebra.Ring.Normalization

/-! Determinants of the retained Hermitian leading reduction. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Hermitian

open Purelib.Data.Gaussian.Basic (Canonical conj)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix.Determinant.Laplace
open Purelib.LinearAlgebra.Gaussian
open Purelib.LinearAlgebra.Vector.Unit (unitVector)

/-- The retained clearing basis has determinant one. -/
theorem LeadingReduction.basis_determinant {n : Nat}
    {matrix : SquareMatrix Canonical (n + 1)} (reduction : LeadingReduction matrix) :
    scalarDeterminant (n + 1) reduction.basis = 1 := by
  rw [reduction.basis_eq, scalarDeterminant_transpose, scalarDeterminant_lower,
    one_pow, mul_one]

/-- A leading reduction factors the original determinant through its retained tail.

The basis and tail are those stored by the reduction of the same matrix. -/
theorem LeadingReduction.determinant {n : Nat}
    {matrix : SquareMatrix Canonical (n + 1)} (reduction : LeadingReduction matrix) :
    scalarDeterminant (n + 1) matrix = matrix 0 0 * scalarDeterminant n reduction.tail := by
  have factor := congrArg (scalarDeterminant (n + 1)) reduction.congruence
  have conjOne : conj (1 : Canonical) = 1 := by decide +kernel
  rw [scalarDeterminant_congruence, reduction.basis_determinant,
    conjOne, one_mul, mul_one,
    scalarDeterminant_diagonal] at factor
  exact factor

/-- A positive lower bound for a Hermitian form bounds its determinant.

The induction reduces the actual matrix at its leading pivot and carries the
same lower bound through the retained Schur tail. -/
theorem coercive_determinant_lower (lower : Rational) (positive : 0 < lower) :
    ∀ {n : Nat} (matrix : SquareMatrix Canonical n), IsHermitian matrix →
      (∀ vector, lower * Norm.vector vector ≤ (quadraticForm matrix vector).re) →
      lower ^ n ≤ (scalarDeterminant n matrix).re
  | 0, _, _, _ => by
      change lower ^ 0 ≤ (1 : Rational)
      rw [pow_zero]
  | n + 1, matrix, hermitian, coercive => by
      have nonnegative : 0 ≤ lower := positive.le
      have pivotLower := diagonal_lower matrix lower coercive 0
      have pivotNonzero := diagonal_ne_zero matrix lower positive coercive 0
      let reduction := LeadingReduction.build matrix hermitian pivotNonzero
      have tailLower := coercive_determinant_lower lower positive reduction.tail
        (reduction.tail_hermitian hermitian) (reduction.tail_coercive lower nonnegative coercive)
      have pivotReal : (matrix 0 0).im = 0 := by
        have h := quadraticForm_im_zero hermitian (unitVector (0 : Fin (n + 1)))
        rw [quadraticForm_unitVector] at h
        exact h
      have bound := mul_le_mul_direct pivotLower tailLower
        (pow_nonneg_direct nonnegative n) (nonnegative.trans pivotLower)
      rw [reduction.determinant, Purelib.Data.Gaussian.Basic.mul_re, pivotReal, zero_mul,
        Purelib.Algebra.Ring.Normalization.sub_zero]
      rw [pow_succ, mul_comm]
      exact bound

/-- The determinant of a shifted Hermitian matrix has a finite imaginary-height clearance.

The bound uses the determinant of the original shifted matrix, including
zero imaginary height and the empty matrix. -/
theorem shifted_determinant_lower {n : Nat} {matrix : SquareMatrix Canonical n}
    (hermitian : IsHermitian matrix) (z : Canonical) :
    (z.im ^ 2) ^ n ≤
      Purelib.Data.Gaussian.Norm.Basic.normSq (scalarDeterminant n (shifted matrix z)) := by
  by_cases zero : z.im = 0
  · cases n with
    | zero =>
        change (z.im ^ 2) ^ 0 ≤ Purelib.Data.Gaussian.Norm.Basic.normSq (1 : Canonical)
        rw [pow_zero, Purelib.Data.Gaussian.Norm.Basic.normSq_one]
    | succ n =>
        rw [zero, zero_pow (by decide : 2 ≠ 0), zero_pow (Nat.succ_ne_zero n)]
        exact Purelib.Data.Gaussian.Norm.Basic.normSq_nonneg _
  · have gramHermitian : IsHermitian (gram (shifted matrix z)) := by
      apply (isHermitian_iff_adjoint _).mpr
      unfold gram
      rw [adjoint_mul, adjoint_adjoint]
    have bound := coercive_determinant_lower (z.im ^ 2) (exact_rational_sq_pos zero)
      (gram (shifted matrix z)) gramHermitian (shifted_gram_quadratic_lower hermitian z)
    rw [scalarDeterminant_gram_re] at bound
    exact bound

end Purelib.LinearAlgebra.Matrix.Hermitian
