module

public import Purelib.LinearAlgebra.PolynomialMatrix.Determinant
public import Purelib.Polynomial.Dense.Leading
public import Purelib.LinearAlgebra.PolynomialMatrix.Leading.Triangular
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Nat.Order
import Mathlib.Algebra.GroupWithZero.NeZero

/-! Finite degree bounds for the actual polynomial Laplace determinant. -/

public section

namespace Purelib.LinearAlgebra.PolynomialMatrix.Determinant

open Purelib.Algebra.Field
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix.Bivariate renaming Square → BivariateMatrix
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Leading

variable {K : Type*} [ExplicitField K] [DecidableEq K]

private theorem add_atMost {p q : CoefficientPolynomial K} {degree : Nat}
    (left : DegreeAtMost p degree) (right : DegreeAtMost q degree) :
    DegreeAtMost (p + q) degree where
  normalized := DensePolynomial.normalize_add p q
  count_le := (DensePolynomial.degreeCount_add_le_of_normalized left.normalized right.normalized).trans
    (Purelib.Data.Nat.Order.max_le left.count_le right.count_le)

private theorem scale_atMost (scalar : K) {p : CoefficientPolynomial K} {degree : Nat}
    (bound : DegreeAtMost p degree) : DegreeAtMost (DensePolynomial.scale scalar p) degree where
  normalized := DensePolynomial.normalize_scale scalar p
  count_le := by
    change (DensePolynomial.scale scalar p).normalize.coeffs.length ≤ degree + 1
    rw [DensePolynomial.normalize_scale]
    exact (DensePolynomial.coeffs_length_scale_le scalar p).trans bound.count_le

private theorem fold_atMost (values : List (CoefficientPolynomial K)) (degree : Nat)
    (bounded : ∀ p ∈ values, DegreeAtMost p degree) (accumulator : CoefficientPolynomial K)
    (accBound : DegreeAtMost accumulator degree) :
    DegreeAtMost (values.foldl (fun a b => a + b) accumulator) degree := by
  induction values generalizing accumulator with
  | nil => exact accBound
  | cons head tail ih =>
      apply ih
      · intro p member
        exact bounded p (List.mem_cons_of_mem head member)
      · exact add_atMost accBound (bounded head List.mem_cons_self)

private theorem scale_below (scalar : K) {p : CoefficientPolynomial K} {degree : Nat}
    (bound : DegreeBelow p degree) : DegreeBelow (DensePolynomial.scale scalar p) degree where
  normalized := DensePolynomial.normalize_scale scalar p
  count_le := by
    change (DensePolynomial.scale scalar p).normalize.coeffs.length ≤ degree
    rw [DensePolynomial.normalize_scale]
    exact (DensePolynomial.coeffs_length_scale_le scalar p).trans bound.count_le

private theorem fold_leading (values : List (CoefficientPolynomial K)) (degree : Nat)
    (bounded : ∀ p ∈ values, DegreeBelow p degree) (accumulator : CoefficientPolynomial K)
    {coefficient : K} (accLeading : LeadingTerm accumulator degree coefficient) :
    LeadingTerm (values.foldl (fun a b => a + b) accumulator) degree coefficient := by
  induction values generalizing accumulator with
  | nil => exact accLeading
  | cons head tail ih =>
      apply ih
      · intro p member
        exact bounded p (List.mem_cons_of_mem head member)
      · exact accLeading.addBelow (bounded head List.mem_cons_self)

variable [Nontrivial K]

/-- The actual Laplace determinant has degree at most the matrix dimension.

Every original entry has degree at most one. The proof follows the same
bounded row enumeration and first-column minors as the determinant program. -/
theorem degreeAtMost : ∀ (n : Nat) (matrix : BivariateMatrix (CoefficientPolynomial K) n),
    (∀ row column, DegreeAtMost (matrix row column) 1) →
    DegreeAtMost (determinant n matrix) n
  | 0, _, _ => (LeadingTerm.constant (K := K) one_ne_zero).atMost
  | n + 1, matrix, entries => by
      rw [determinant]
      apply fold_atMost _ _ ?_ _ (DegreeAtMost.zero _)
      intro p member
      rcases Purelib.Data.List.OfFn.Basic.mem_ofFn.mp member with ⟨row, rfl⟩
      apply scale_atMost
      have minorBound : ∀ i j, DegreeAtMost (firstColumnMinor matrix row i j) 1 := by
        intro i j
        rw [firstColumnMinor, SquareMatrix.matrixOfFn_apply]
        exact entries _ _
      have product := (entries row 0).mul (degreeAtMost n _ minorBound)
      exact DegreeAtMost.of_equal rfl (Nat.add_comm 1 n).symm product

omit [Nontrivial K] in
/-- The first principal minor retains the original triangular leading data.

Rows and columns in the minor use the successor indices of the same matrix;
their diagonal leading coefficients and strict lower bounds are unchanged. -/
theorem firstColumnMinor_zero_leading {n : Nat}
    {matrix : BivariateMatrix (CoefficientPolynomial K) (n + 1)}
    {degrees : Fin (n + 1) → Nat} {diagonal : Fin (n + 1) → K}
    (leading : Leading.Triangular.UpperTriangularLeading matrix degrees diagonal) :
    Leading.Triangular.UpperTriangularLeading (firstColumnMinor matrix 0)
      (fun i => degrees i.succ) (fun i => diagonal i.succ) := by
  have entry (i j : Fin n) : firstColumnMinor matrix 0 i j = matrix i.succ j.succ := by
    rw [firstColumnMinor, SquareMatrix.matrixOfFn_apply]
    have skipped : Purelib.Data.Fin.skipIndex (0 : Fin (n + 1)) i = i.succ := by
      unfold Purelib.Data.Fin.skipIndex
      split
      · rename_i before
        exact (Nat.not_lt_zero i.val before).elim
      · rfl
    rw [skipped]
  constructor
  · intro i j
    rw [entry]
    exact leading.atMost i.succ j.succ
  · intro i j below
    rw [entry]
    exact leading.below i.succ j.succ (Fin.succ_lt_succ_iff.mpr below)
  · intro i
    rw [entry]
    exact leading.diagonalLeading i.succ

/-- A monic leading-triangular polynomial matrix has a monic Laplace determinant.

Every entry has degree at most one, the diagonal entries have leading term
`z`, and entries below the diagonal have degree below one. The first-column
expansion retains the principal minor as its unique highest-degree term. -/
theorem monicLeading : ∀ (n : Nat) (matrix : BivariateMatrix (CoefficientPolynomial K) n),
    Leading.Triangular.UpperTriangularLeading matrix (fun _ => 1) (fun _ => 1) →
    LeadingTerm (determinant n matrix) n 1
  | 0, _, _ => LeadingTerm.constant one_ne_zero
  | n + 1, matrix, leading => by
      have principal := (leading.diagonalLeading 0).mul
        (monicLeading n (firstColumnMinor matrix 0) (firstColumnMinor_zero_leading leading))
      have principalLeading : LeadingTerm
          ((0 : CoefficientPolynomial K) + DensePolynomial.scale ((-1 : K) ^ (0 : Nat))
            (matrix 0 0 * determinant n (firstColumnMinor matrix 0))) (n + 1) 1 := by
        rw [pow_zero, DensePolynomial.scale_one_left, DensePolynomial.zero_add_normalize,
          DensePolynomial.normalize_normalize, DensePolynomial.normalize_mul]
        have result := principal
        rw [one_mul] at result
        exact LeadingTerm.of_equal rfl (Nat.add_comm 1 n).symm rfl result
      rw [determinant, Purelib.Data.List.OfFn.Basic.ofFn_succ, List.foldl_cons]
      apply fold_leading _ _ ?_ _ principalLeading
      intro p member
      rcases Purelib.Data.List.OfFn.Basic.mem_ofFn.mp member with ⟨row, rfl⟩
      apply scale_below
      have minorBound : ∀ i j, DegreeAtMost (firstColumnMinor matrix row.succ i j) 1 := by
        intro i j
        rw [firstColumnMinor, SquareMatrix.matrixOfFn_apply]
        exact leading.atMost _ _
      have product := (leading.below row.succ 0 (by
        change 0 < row.val + 1
        exact Nat.zero_lt_succ row.val)).mulAtMost (degreeAtMost n _ minorBound)
      exact DegreeBelow.of_equal rfl (Nat.add_comm 1 n).symm product

end Purelib.LinearAlgebra.PolynomialMatrix.Determinant
