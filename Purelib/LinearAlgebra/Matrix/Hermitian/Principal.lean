module

public import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia
public import Purelib.LinearAlgebra.Matrix.Determinant.Laplace
import Purelib.LinearAlgebra.Matrix.Hermitian.Permutation
import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia.ActionGap
import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia.Positive
import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia.Stability
import Purelib.LinearAlgebra.Matrix.Hermitian.Pullback
import Purelib.LinearAlgebra.Matrix.Rectangular.Blocks
import Purelib.LinearAlgebra.Matrix.Determinant.Tridiagonal
import Purelib.Tactic.QuotientFreeOmega

/-! Leading principal minors and inertia bounds for nested Hermitian forms. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Hermitian

open Purelib.Data
open Gaussian.Basic (Canonical)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_ite_eq)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Determinant.Laplace (scalarDeterminant)

/-- The matrix restricted to the first `k` coordinates in their original order. -/
@[expose] def leadingPrincipal {n : Nat} (A : SquareMatrix Canonical n) (k : Nat) (bound : k ≤ n) :
    SquareMatrix Canonical k := matrixOfFn fun i j => A (Fin.castLE bound i) (Fin.castLE bound j)

/-- A leading principal restriction retains the Hermitian symmetry of the original matrix. -/
theorem leadingPrincipal_hermitian {n k : Nat} {A : SquareMatrix Canonical n} (h : IsHermitian A) (b : k ≤ n) :
    IsHermitian (leadingPrincipal A k b) := by
  intro i j
  simp only [leadingPrincipal, matrixOfFn_apply]
  exact h _ _

/-- Restricting to all the original coordinates recovers the matrix. -/
theorem leadingPrincipal_self {n : Nat} (A : SquareMatrix Canonical n) : leadingPrincipal A n (Nat.le_refl _) = A := by
  apply matrix_ext
  intro i j
  rw [leadingPrincipal, matrixOfFn_apply]
  rfl

/-- Nested leading restrictions select the same original bounded indices. -/
theorem leadingPrincipal_nested {n k m : Nat} (A : SquareMatrix Canonical n) (a : k ≤ m) (b : m ≤ n) :
    leadingPrincipal (leadingPrincipal A m b) k a = leadingPrincipal A k (a.trans b) := by
  apply matrix_ext
  intro i j
  unfold leadingPrincipal
  rw [matrixOfFn_apply, matrixOfFn_apply, matrixOfFn_apply]
  rfl

/-- Restriction to the initial coordinates is a quadratic pullback by zero extension. -/
private theorem leading_pullback {n m : Nat} (A : SquareMatrix Canonical n) (bound : m ≤ n) :
    let R := Rectangular.reindex (K := Canonical) (Fin.castLE bound)
    leadingPrincipal A m bound = pullback A (Rectangular.adjoint R) := by
  let R := Rectangular.reindex (K := Canonical) (Fin.castLE bound)
  let T := Rectangular.adjoint R
  have act (i : Fin n) (j : Fin m) : Rectangular.mul A T i j = A i (Fin.castLE bound j) := by
    rw [Rectangular.mul_at]
    calc
      _ = sumFin (fun k => if k = Fin.castLE bound j then A i k else 0) := by
        apply sumFin_congr
        intro k
        dsimp only [T, R]
        rw [Rectangular.adjoint_at, Rectangular.reindex, Rectangular.ofFn_apply]
        by_cases eq : k = Fin.castLE bound j
        · rw [ite_eq_left eq, ite_eq_left eq, show Gaussian.Basic.conj (1 : Canonical) = 1 from rfl, mul_one]
        · rw [ite_eq_right eq, ite_eq_right eq, Gaussian.Basic.conj_zero, mul_zero]
      _ = _ := sumFin_ite_eq _ _
  change leadingPrincipal A m bound = pullback A (Rectangular.adjoint R)
  rw [pullback, Rectangular.adjoint_adjoint]
  apply matrix_ext
  intro i j
  rw [leadingPrincipal, matrixOfFn_apply, Rectangular.mul_at]
  symm
  calc
    _ = sumFin (fun k => if k = Fin.castLE bound i then A k (Fin.castLE bound j) else 0) := by
      apply sumFin_congr
      intro k
      change R i k * Rectangular.mul A T k j = _
      rw [act]
      dsimp only [R, Rectangular.reindex]
      rw [Rectangular.ofFn_apply]
      by_cases eq : k = Fin.castLE bound i
      · rw [ite_eq_left eq, ite_eq_left eq, one_mul]
      · rw [ite_eq_right eq, ite_eq_right eq, zero_mul]
    _ = _ := sumFin_ite_eq _ _

/-- A regular leading principal restriction can gain at most one negative direction per added coordinate.
The lower and upper bounds apply even if the larger matrix is singular. -/
theorem leadingPrincipal_negative_bounds {n m : Nat} {A : SquareMatrix Canonical n} (hA : IsHermitian A)
    (bound : m ≤ n) (regular : scalarDeterminant m (leadingPrincipal A m bound) ≠ 0)
    (large : Diagonalization A) (small : Diagonalization (leadingPrincipal A m bound)) :
    small.signCounts.negative ≤ large.signCounts.negative ∧
      large.signCounts.negative + m ≤ small.signCounts.negative + n := by
  let B := leadingPrincipal A m bound
  let hB := leadingPrincipal_hermitian hA bound
  let T := Rectangular.adjoint (Rectangular.reindex (K := Canonical) (Fin.castLE bound))
  have read (v : Data.Vector Canonical m) : quadraticForm B v = quadraticForm A (Rectangular.apply T v) := by
    dsimp only [B]
    rw [leading_pullback, quadraticForm_pullback]
  have pos := Diagonalization.positiveCount_le_of_rectangular_form_le hB hA small large T
    (fun v => (congrArg Canonical.re (read v)).le)
  let negB := isHermitian_scale_real hB (-1)
  let negA := isHermitian_scale_real hA (-1)
  let sb := Diagonalization.build _ negB
  let la := Diagonalization.build _ negA
  have neg := Diagonalization.positiveCount_le_of_rectangular_form_le negB negA sb la T (fun v => by
    rw [quadraticForm_scale, quadraticForm_scale, read])
  rw [Diagonalization.signCounts_scale_neg hB (by decide : (-1 : Rat.Fraction.Rational) < 0) small sb,
    Diagonalization.signCounts_scale_neg hA (by decide : (-1 : Rat.Fraction.Rational) < 0) large la] at neg
  have zero := Diagonalization.zeroCount_eq_zero_of_det_ne_zero hB small regular
  have s := small.signCounts_total
  have l := large.signCounts_total
  exact ⟨neg, by omega0⟩

private def reverseIndices (n : Nat) : Fin.Bijection n n :=
  ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩

private theorem reverse_succ {m : Nat} (i : Fin m) : i.succ.rev = i.rev.castSucc := by
  apply Fin.ext
  simp only [Fin.rev, Fin.val_castSucc, Fin.val_succ]
  omega0

private def reversedPrincipal {n : Nat} (A : SquareMatrix Canonical n) (k : Nat) (b : k ≤ n) :=
  permuteMatrix (reverseIndices k) (leadingPrincipal A k b)

private theorem reversed_entry {n k : Nat} (A : SquareMatrix Canonical n) (b : k ≤ n) (i j : Fin k) :
    reversedPrincipal A k b i j = A (Fin.castLE b i.rev) (Fin.castLE b j.rev) := by
  rw [reversedPrincipal, permuteMatrix_apply, leadingPrincipal, matrixOfFn_apply]
  rfl

private theorem reversed_tail {n k : Nat} (A : SquareMatrix Canonical n) (b : k + 1 ≤ n) :
    Blocks.tail (reversedPrincipal A (k + 1) b) = reversedPrincipal A k (by omega0) := by
  apply matrix_ext
  intro i j
  rw [Blocks.tail_apply, reversed_entry, reversed_entry, reverse_succ, reverse_succ]
  rfl

private theorem reversed_det {n k : Nat} (A : SquareMatrix Canonical n) (b : k ≤ n) :
    scalarDeterminant k (reversedPrincipal A k b) = scalarDeterminant k (leadingPrincipal A k b) :=
  scalarDeterminant_permute (reverseIndices k) rfl _

/-- Extending a leading principal minor by one tridiagonal site gives the continuant recurrence.
The previous minors need no regularity assumption. -/
theorem leadingPrincipal_tridiagonal_step {n k : Nat} (A : SquareMatrix Canonical n) (b : k + 2 ≤ n)
    (sparse : ∀ i j : Fin n, i.val + 1 < j.val ∨ j.val + 1 < i.val → A i j = 0) :
    let last : Fin n := ⟨k + 1, by omega0⟩
    let prev : Fin n := ⟨k, by omega0⟩
    scalarDeterminant (k + 2) (leadingPrincipal A (k + 2) b) =
      A last last * scalarDeterminant (k + 1) (leadingPrincipal A (k + 1) (by omega0)) -
        A prev last * A last prev * scalarDeterminant k (leadingPrincipal A k (by omega0)) := by
  let R := reversedPrincipal A (k + 2) b
  let last : Fin n := ⟨k + 1, by omega0⟩
  let prev : Fin n := ⟨k, by omega0⟩
  have corner : Fin.castLE b (0 : Fin (k + 2)).rev = last := by
    apply Fin.ext; change k + 2 - (0 + 1) = k + 1; omega0
  have adjacent : Fin.castLE b (0 : Fin (k + 1)).succ.rev = prev := by
    apply Fin.ext; change k + 2 - (1 + 1) = k; omega0
  have dist (i : Fin k) : (Fin.castLE b i.succ.succ.rev).val + 1 < last.val := by
    change k + 2 - (i.val + 2 + 1) + 1 < k + 1
    have := i.isLt
    omega0
  have col (i : Fin k) : R i.succ.succ 0 = 0 := by
    dsimp only [R]; rw [reversed_entry, corner]
    exact sparse _ _ (.inl (dist i))
  have row (i : Fin k) : R 0 i.succ.succ = 0 := by
    dsimp only [R]; rw [reversed_entry, corner]
    exact sparse _ _ (.inr (dist i))
  have eq := Determinant.Laplace.scalarDeterminant_tridiagonal_step R col row
  dsimp only [R] at eq
  rwa [reversed_tail, reversed_tail, reversed_det, reversed_det, reversed_det, reversed_entry, reversed_entry,
    reversed_entry, corner, adjacent] at eq

end Purelib.LinearAlgebra.Matrix.Hermitian
