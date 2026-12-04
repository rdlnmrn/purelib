module

public import Purelib.LinearAlgebra.Matrix.Hermitian
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! Elementary Gaussian basis shears for finite Hermitian reductions. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Hermitian

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical conj conj_add conj_conj)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_add sumFin_congr sumFin_ite_eq)
open Purelib.LinearAlgebra renaming Matrix -> SquareMatrix
open Multiplication (mul identity)

/-- A one-entry Gaussian shear adds a multiple of column `last` to column `first`.

Its extra entry is at row `last` and column `first`; the remaining entries
are those of the identity matrix at the original finite dimension. -/
@[expose] def shear {n : Nat} (first last : Fin n) (coefficient : Canonical) : SquareMatrix Canonical n :=
  matrixOfFn fun row column => (if row = column then 1 else 0) +
    (if row = last ∧ column = first then coefficient else 0)

/-- Read the identity and correction terms of a Gaussian shear at the same coordinates. -/
theorem shear_apply {n : Nat} (first last : Fin n) (coefficient : Canonical) (row column : Fin n) :
    shear first last coefficient row column = (if row = column then 1 else 0) +
      (if row = last ∧ column = first then coefficient else 0) := matrixOfFn_apply _ _ _

/-- Multiplying on the right by a Gaussian shear updates only its selected column. -/
theorem mul_shear_apply {n : Nat} (matrix : SquareMatrix Canonical n)
    (first last : Fin n) (coefficient : Canonical) (row column : Fin n) :
    mul matrix (shear first last coefficient) row column =
      matrix row column + (if column = first then matrix row last * coefficient else 0) := by
  rw [Multiplication.mul_apply]
  calc
    _ = sumFin (fun middle => matrix row middle * (if middle = column then 1 else 0)) +
        sumFin (fun middle => if middle = last then
          (if column = first then matrix row middle * coefficient else 0) else 0) := by
      rw [← sumFin_add]
      apply sumFin_congr
      intro middle
      rw [shear_apply, mul_add]
      congr 1
      by_cases hm : middle = last
      · by_cases hc : column = first
        · rw [ite_eq_left (show middle = last ∧ column = first from ⟨hm, hc⟩), ite_eq_left hm, ite_eq_left hc]
        · rw [ite_eq_right (show ¬(middle = last ∧ column = first) from fun h => hc h.2),
            ite_eq_left hm, ite_eq_right hc, mul_zero]
      · rw [ite_eq_right (show ¬(middle = last ∧ column = first) from fun h => hm h.1), ite_eq_right hm, mul_zero]
    _ = _ := by
      have diagonal : sumFin (fun middle => matrix row middle * (if middle = column then 1 else 0)) =
          matrix row column := by
        calc
          _ = sumFin (fun middle => if middle = column then matrix row middle else 0) := by
            apply sumFin_congr
            intro middle
            by_cases h : middle = column
            · rw [ite_eq_left h, ite_eq_left h, mul_one]
            · rw [ite_eq_right h, ite_eq_right h, mul_zero]
          _ = _ := sumFin_ite_eq column _
      rw [diagonal, sumFin_ite_eq]

/-- Multiplying on the left by a Gaussian shear updates only its selected row. -/
theorem shear_mul_apply {n : Nat} (matrix : SquareMatrix Canonical n)
    (first last : Fin n) (coefficient : Canonical) (row column : Fin n) :
    mul (shear first last coefficient) matrix row column =
      matrix row column + (if row = last then coefficient * matrix first column else 0) := by
  rw [Multiplication.mul_apply]
  calc
    _ = sumFin (fun middle => (if middle = row then 1 else 0) * matrix middle column) +
        sumFin (fun middle => if middle = first then
          (if row = last then coefficient * matrix middle column else 0) else 0) := by
      rw [← sumFin_add]
      apply sumFin_congr
      intro middle
      rw [shear_apply, add_mul]
      have diagonal : (if row = middle then (1 : Canonical) else 0) =
          (if middle = row then 1 else 0) := by
        by_cases h : row = middle
        · rw [ite_eq_left h, ite_eq_left h.symm]
        · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
      rw [diagonal]
      congr 1
      by_cases hr : row = last
      · by_cases hm : middle = first
        · rw [ite_eq_left (show row = last ∧ middle = first from ⟨hr, hm⟩), ite_eq_left hm, ite_eq_left hr]
        · rw [ite_eq_right (show ¬(row = last ∧ middle = first) from fun h => hm h.2), ite_eq_right hm, zero_mul]
      · rw [ite_eq_right (show ¬(row = last ∧ middle = first) from fun h => hr h.1), zero_mul]
        by_cases hm : middle = first
        · rw [ite_eq_left hm, ite_eq_right hr]
        · rw [ite_eq_right hm]
    _ = _ := by
      have diagonal : sumFin (fun middle => (if middle = row then 1 else 0) * matrix middle column) =
          matrix row column := by
        calc
          _ = sumFin (fun middle => if middle = row then matrix middle column else 0) := by
            apply sumFin_congr
            intro middle
            by_cases h : middle = row
            · rw [ite_eq_left h, ite_eq_left h, one_mul]
            · rw [ite_eq_right h, ite_eq_right h, zero_mul]
          _ = _ := sumFin_ite_eq row _
      rw [diagonal, sumFin_ite_eq]

/-- A shear with distinct indices has the shear with negated coefficient as a two-sided inverse. -/
theorem shear_inverse {n : Nat} (first last : Fin n) (distinct : first ≠ last)
    (coefficient : Canonical) :
    mul (shear first last coefficient) (shear first last (-coefficient)) = identity ∧
    mul (shear first last (-coefficient)) (shear first last coefficient) = identity := by
  constructor <;> apply matrix_ext <;> intro row column
  all_goals
    rw [mul_shear_apply, shear_apply]
    unfold identity
    rw [matrixOfFn_apply]
    by_cases hr : row = last
    · by_cases hc : column = first
      · have hbad : ¬(row = last ∧ last = first) := fun h => distinct h.2.symm
        simp only [ite_eq_left (show row = last ∧ column = first from ⟨hr, hc⟩),
          ite_eq_left hc, shear_apply, ite_eq_left hr, ite_eq_right hbad, add_zero, one_mul, -eq_self, -iff_self]
        ring1
      · simp only [ite_eq_right (show ¬(row = last ∧ column = first) from fun h => hc h.2),
          ite_eq_right hc, add_zero, -eq_self, -iff_self]
        rfl
    · have hbad : ¬(row = last ∧ last = first) := fun h => hr h.1
      by_cases hc : column = first
      · simp only [ite_eq_right (show ¬(row = last ∧ column = first) from fun h => hr h.1),
          ite_eq_left hc, shear_apply, ite_eq_right hr, ite_eq_right hbad, zero_mul, add_zero, -eq_self, -iff_self]
        rfl
      · simp only [ite_eq_right (show ¬(row = last ∧ column = first) from fun h => hr h.1),
          ite_eq_right hc, add_zero, -eq_self, -iff_self]
        rfl

/-- The adjoint of a Gaussian shear exchanges its indices and conjugates its coefficient. -/
theorem adjoint_shear {n : Nat} (first last : Fin n) (coefficient : Canonical) :
    adjoint (shear first last coefficient) = shear last first (conj coefficient) := by
  apply matrix_ext
  intro row column
  rw [adjoint_apply, shear_apply, shear_apply, conj_add]
  have diagonal : conj (if column = row then (1 : Canonical) else 0) =
      (if row = column then 1 else 0) := by
    by_cases h : row = column
    · rw [ite_eq_left h.symm, ite_eq_left h]
      apply Gaussian.Basic.ext
      · rfl
      · exact neg_zero
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, Gaussian.Basic.conj_zero]
  have correction : conj (if column = last ∧ row = first then coefficient else 0) =
      (if row = first ∧ column = last then conj coefficient else 0) := by
    by_cases h : row = first ∧ column = last
    · rw [ite_eq_left ⟨h.2, h.1⟩, ite_eq_left h]
    · rw [ite_eq_right (fun reversed => h ⟨reversed.2, reversed.1⟩), ite_eq_right h,
        Gaussian.Basic.conj_zero]
  rw [diagonal, correction]

/-- The selected diagonal of a shear congruence is the original two-coordinate quadratic expression. -/
theorem shear_congruence_diagonal {n : Nat} (matrix : SquareMatrix Canonical n)
    (first last : Fin n) (coefficient : Canonical) :
    mul (mul (adjoint (shear first last coefficient)) matrix) (shear first last coefficient) first first =
      (matrix first first + conj coefficient * matrix last first) +
        (matrix first last + conj coefficient * matrix last last) * coefficient := by
  rw [mul_shear_apply, ite_eq_left rfl, adjoint_shear, shear_mul_apply, ite_eq_left rfl,
    shear_mul_apply, ite_eq_left rfl]

/-- A nonzero off-diagonal entry supplies a nonzero diagonal after an invertible shear.

Both original displayed diagonal entries must vanish. The chosen coefficient
is the conjugate of the original off-diagonal entry; the resulting diagonal is
twice its squared norm, while `shear_inverse` supplies the same basis inverse. -/
theorem shear_pivot_ne_zero {n : Nat} (matrix : SquareMatrix Canonical n)
    (hermitian : IsHermitian matrix) (first last : Fin n)
    (firstZero : matrix first first = 0) (lastZero : matrix last last = 0)
    (nonzero : matrix first last ≠ 0) :
    mul (mul (adjoint (shear first last (conj (matrix first last)))) matrix)
      (shear first last (conj (matrix first last))) first first ≠ 0 := by
  rw [shear_congruence_diagonal, conj_conj, firstZero, lastZero,
    hermitian last first, mul_zero, add_zero, zero_add]
  rw [Gaussian.Basic.conj_eq_canonical, Canonical.mul_conj]
  intro zero
  have realZero := congrArg Canonical.re zero
  change Canonical.normSq (matrix first last) + Canonical.normSq (matrix first last) = 0 at realZero
  have positive := Gaussian.Norm.Basic.normSq_pos nonzero
  rw [Gaussian.Norm.Basic.normSq_eq_canonical] at positive
  have sumPositive := Rat.Fraction.Order.Arithmetic.add_pos_of_pos_of_nonneg_direct
    positive (Canonical.normSq_nonneg (matrix first last))
  rw [realZero] at sumPositive
  exact (lt_irrefl _ sumPositive)

/-- The shear selected by a nonzero off-diagonal pivot has its explicit two-sided inverse.

The nonzero entry and vanishing first diagonal prove that the retained indices
are distinct; the inverse uses the negation of the same selected coefficient. -/
theorem shear_pivot_inverse {n : Nat} (matrix : SquareMatrix Canonical n)
    (first last : Fin n) (firstZero : matrix first first = 0)
    (nonzero : matrix first last ≠ 0) :
    mul (shear first last (conj (matrix first last)))
        (shear first last (-conj (matrix first last))) = identity ∧
      mul (shear first last (-conj (matrix first last)))
        (shear first last (conj (matrix first last))) = identity := by
  have distinct : first ≠ last := by
    intro equal
    apply nonzero
    rw [← equal, firstZero]
  exact shear_inverse first last distinct _

end Purelib.LinearAlgebra.Matrix.Hermitian
