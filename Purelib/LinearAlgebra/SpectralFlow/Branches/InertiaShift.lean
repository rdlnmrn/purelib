module

public import Purelib.LinearAlgebra.SpectralFlow.Branches.Inertia
import Purelib.LinearAlgebra.SpectralFlow.Crossings.Clearance
import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia.Congruence
import Purelib.LinearAlgebra.Matrix.Arithmetic
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.List.Minimum
import Purelib.Tactic.Ring

/-! One-sided stability of strict negative inertia at rational spectral thresholds. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Branches

open Purelib.Data
open Gaussian.Basic (Canonical)
open Rat.Fraction (Rational)
open Rat.Fraction.Order.Arithmetic Rat.Fraction.Order.Field
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix
open Multiplication (mul matrixVector scaleIdentity scaleIdentity_apply)
open Hermitian
open Purelib.LinearAlgebra.Gaussian
open Purelib.LinearAlgebra.SpectralFlow.Algebra

private theorem negative_margin {n : Nat} (f : Fin n → Rational) :
    ∃ η : Rational, 0 < η ∧ ∀ i, f i < 0 → η < -(f i) := by
  let margin := fun i => if f i < 0 then -(f i) else 1
  let margins := List.ofFn margin
  let m := Rat.List.Minimum.positiveMinimum margins
  have pos : 0 < m := Rat.List.Minimum.positiveMinimum_pos _ (fun t member => by
    obtain ⟨i, rfl⟩ := Purelib.Data.List.OfFn.Basic.mem_ofFn.mp member
    change 0 < (if f i < 0 then -(f i) else 1)
    by_cases neg : f i < 0
    · rw [ite_eq_left neg]
      exact (neg_zero (G := Rational)) ▸ neg_lt_neg_direct neg
    · rw [ite_eq_right neg]; decide)
  refine ⟨m / 2, div_pos_direct pos (by decide), fun i neg => (half_lt_self pos).trans_le ?_⟩
  have bound := Rat.List.Minimum.positiveMinimum_le_of_mem
    (Purelib.Data.List.OfFn.Basic.mem_ofFn.mpr (show ∃ j, margin j = margin i from ⟨i, rfl⟩))
  exact bound.trans_eq (ite_eq_left neg)

private theorem negative_head {n : Nat} (f : Fin (n + 1) → Rational) :
    (SignCounts.ofFamily f).negative =
      (SignCounts.ofFamily (fun i : Fin n => f i.succ)).negative + (if f 0 < 0 then 1 else 0) := by
  rw [SignCounts.ofFamily]
  by_cases neg : f 0 < 0
  · rw [ite_eq_left neg, ite_eq_left neg]
  · rw [ite_eq_right neg, ite_eq_right neg]
    by_cases pos : 0 < f 0
    · rw [ite_eq_left pos]; exact (Nat.add_zero _).symm
    · rw [ite_eq_right pos]; exact (Nat.add_zero _).symm

private theorem negatives_le {n : Nat} (f g : Fin n → Rational) (keeps : ∀ i, f i < 0 → g i < 0) :
    (SignCounts.ofFamily f).negative ≤ (SignCounts.ofFamily g).negative := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    rw [negative_head f, negative_head g]
    apply Nat.add_le_add (ih _ _ (fun i => keeps i.succ))
    by_cases neg : f 0 < 0
    · rw [ite_eq_left neg, ite_eq_left (keeps 0 neg)]
    · rw [ite_eq_right neg]; exact Nat.zero_le _

private theorem form_shift {n : Nat} (A : SquareMatrix Canonical n) (x : Rational) (v : Data.Vector Canonical n) :
    (quadraticForm (shiftHermitian A x) v).re = (quadraticForm A v).re - x * Norm.vector v := by
  rw [shiftHermitian, quadraticForm_add, quadraticForm_neg, Gaussian.Basic.add_re, Gaussian.Basic.neg_re,
    quadraticForm_scaleIdentity_re]
  ring1

/-- Some rational parameter strictly below a given threshold has the same negative inertia,
including when the shifted matrix has a kernel at the threshold.

In a diagonalizing basis a positive rational margin protects every negative
entry. The squared basis norm converts that margin into a scalar shift. -/
theorem exists_left_same_negInertiaAt {n : Nat} (H : SquareMatrix Canonical n) (h : IsHermitian H) (x : Rational) :
    ∃ t : Rational, t < x ∧ negInertiaAt H h t = negInertiaAt H h x := by
  let A := shiftHermitian H x
  let d := Diagonalization.build A (isHermitian_shiftHermitian h x)
  let f := fun i => (d.diagonal i i).re
  obtain ⟨η, pos, margin⟩ := negative_margin f
  let C := (n : Rational) * Norm.matrix d.basis + 1
  have nn := mul_nonneg_direct (Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le n))
    (Norm.matrix_nonnegative d.basis)
  have onePos : (0 : Rational) < 1 := by decide
  have cp : 0 < C := add_pos_of_nonneg_of_pos_direct nn onePos
  let δ := η / C
  have dp : 0 < δ := div_pos_direct pos cp
  let t := x - δ
  have lt : t < x := by
    have s := sub_lt_sub_left_direct dp x
    rwa [Purelib.Algebra.Ring.Normalization.sub_zero] at s
  let D := shiftHermitian d.diagonal (-η)
  have dh := isHermitian_shiftHermitian (d.diagonal_hermitian (isHermitian_shiftHermitian h x)) (-η)
  let b := Diagonalization.build D dh
  have diagonal : IsDiagonal D := by
    intro i j ne
    dsimp only [D, shiftHermitian]
    rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply, scaleIdentity_apply,
      ite_eq_right ne, d.diagonal_valid i j ne, neg_zero, add_zero]
  have real (i : Fin n) : (D i i).im = 0 := by
    dsimp only [D, shiftHermitian]
    rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply, scaleIdentity_apply, ite_eq_left rfl,
      Gaussian.Basic.add_im, Gaussian.Basic.neg_im, d.diagonal_entry_im_zero (isHermitian_shiftHermitian h x)]
    exact (by decide : (0 : Rational) + -0 = 0)
  have retained := negatives_le f (fun i => (D i i).re) (fun i neg => by
    dsimp only [D, shiftHermitian]
    rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply, scaleIdentity_apply, ite_eq_left rfl,
      Gaussian.Basic.add_re, Gaussian.Basic.neg_re]
    change f i + -(-η) < 0
    have less := add_lt_add_left_direct (margin i neg) (f i)
    rw [neg_neg]
    exact less.trans_eq (by ring1))
  have lower := SignCounts.negative_congruence_le D b.diagonal b.basisInverse.inverse diagonal b.diagonal_valid real
    (b.diagonal_entry_im_zero dh) b.inverse_congruence
  let M := mul (mul (adjoint d.basis) (shiftHermitian H t)) d.basis
  have mh := Hermitian.congruence d.basis (isHermitian_shiftHermitian h t)
  have order : LoewnerLe M D := by
    apply (loewnerLe_iff_quadraticForm_le _ _).mpr
    intro v
    change (quadraticForm (mul (mul (adjoint d.basis) (shiftHermitian H t)) d.basis) v).re ≤ _
    rw [quadraticForm_congruence, form_shift, form_shift, ← d.congruence, quadraticForm_congruence, form_shift]
    let w := matrixVector d.basis v
    have cap : (n : Rational) * Norm.matrix d.basis ≤ C := by
      have plus := add_le_add_direct (le_refl ((n : Rational) * Norm.matrix d.basis)) onePos.le
      rwa [add_zero] at plus
    have bound : Norm.vector w ≤ C * Norm.vector v :=
      (Norm.matrixVector_le d.basis v).trans (mul_le_mul_of_nonneg_right_direct cap (Norm.vector_nonnegative v))
    have step := mul_le_mul_of_nonneg_left_direct bound dp.le
    have cancel : δ * C = η := Rat.Fraction.Field.div_mul_cancel_of_ne _ _ cp.ne'
    rw [← mul_assoc, cancel] at step
    have add := add_le_add_direct (le_refl ((quadraticForm H w).re - x * Norm.vector w)) step
    calc
      _ = (quadraticForm H w).re - x * Norm.vector w + δ * Norm.vector w := by dsimp only [t, w]; ring1
      _ ≤ _ := add
      _ = _ := by dsimp only [w]; ring1
  have anti := negInertia_anti_of_loewnerLe mh dh order
  have basis := Diagonalization.signCounts_congruence (isHermitian_shiftHermitian h t) d.basisInverse
    d.basisInverse_scalar (Diagonalization.build _ (isHermitian_shiftHermitian h t)) (Diagonalization.build M mh)
  refine ⟨t, lt, Nat.le_antisymm (negInertiaAt_mono H h lt.le) ?_⟩
  exact ((retained.trans lower).trans anti).trans_eq (congrArg SignCounts.negative basis.symm)

/-- Sign counts of `(-H) - t I` swap positive and negative inertia relative to `H - (-t) I`
while preserving zero inertia. -/
theorem signCounts_shiftHermitian_neg {n : Nat} (H : SquareMatrix Canonical n) (h : IsHermitian H)
    (t : Rational) :
    (Diagonalization.build (shiftHermitian (SquareMatrix.Arithmetic.neg H) t)
      (isHermitian_shiftHermitian (isHermitian_neg h) t)).signCounts =
      ⟨(Diagonalization.build (shiftHermitian H (-t)) (isHermitian_shiftHermitian h (-t))).signCounts.negative,
       (Diagonalization.build (shiftHermitian H (-t)) (isHermitian_shiftHermitian h (-t))).signCounts.positive,
       (Diagonalization.build (shiftHermitian H (-t)) (isHermitian_shiftHermitian h (-t))).signCounts.zero⟩ := by
  have shiftNeg : shiftHermitian (SquareMatrix.Arithmetic.neg H) t =
      SquareMatrix.Arithmetic.scale (⟨-1, 0⟩ : Canonical) (shiftHermitian H (-t)) := by
    apply SquareMatrix.matrix_ext
    intro r c
    unfold shiftHermitian
    rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply, SquareMatrix.Arithmetic.neg_apply,
      SquareMatrix.Arithmetic.scale_apply, SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply,
      scaleIdentity_apply, scaleIdentity_apply]
    by_cases eq : r = c
    · rw [ite_eq_left eq, ite_eq_left eq]
      apply Gaussian.Basic.ext
      · change -(H r c).re + -t = (-1 : Rational) * ((H r c).re + -(-t)) - 0 * ((H r c).im + -0); ring1
      · change -(H r c).im + -(0 : Rational) = (-1 : Rational) * ((H r c).im + -0) + 0 * ((H r c).re + -(-t)); ring1
    · rw [ite_eq_right eq, ite_eq_right eq]
      apply Gaussian.Basic.ext
      · change -(H r c).re + -(0 : Rational) = (-1 : Rational) * ((H r c).re + -0) - 0 * ((H r c).im + -0); ring1
      · change -(H r c).im + -(0 : Rational) = (-1 : Rational) * ((H r c).im + -0) + 0 * ((H r c).re + -0); ring1
  have h1 := Crossings.signCounts_eq_of_matrix_eq shiftNeg
    (isHermitian_shiftHermitian (isHermitian_neg h) t)
    (isHermitian_scale_real (isHermitian_shiftHermitian h (-t)) (-1))
  have h2 := Diagonalization.signCounts_scale_neg (isHermitian_shiftHermitian h (-t))
    (by decide : (-1 : Rational) < 0)
    (Diagonalization.build (shiftHermitian H (-t)) (isHermitian_shiftHermitian h (-t)))
    (Diagonalization.build _ (isHermitian_scale_real (isHermitian_shiftHermitian h (-t)) (-1)))
  exact h1.trans h2

/-- Negative inertia of `-H` at `t` equals positive inertia of `H` at `-t`. -/
theorem negInertiaAt_neg {n : Nat} (H : SquareMatrix Canonical n) (h : IsHermitian H) (t : Rational) :
    negInertiaAt (SquareMatrix.Arithmetic.neg H) (isHermitian_neg h) t = posInertiaAt H h (-t) :=
  congrArg SignCounts.negative (signCounts_shiftHermitian_neg H h t)

/-- Positive inertia of `-H` at `t` equals negative inertia of `H` at `-t`. -/
theorem posInertiaAt_neg {n : Nat} (H : SquareMatrix Canonical n) (h : IsHermitian H) (t : Rational) :
    posInertiaAt (SquareMatrix.Arithmetic.neg H) (isHermitian_neg h) t = negInertiaAt H h (-t) :=
  congrArg SignCounts.positive (signCounts_shiftHermitian_neg H h t)

/-- Zero inertia of `-H` at `t` equals zero inertia of `H` at `-t`. -/
theorem zeroInertiaAt_neg {n : Nat} (H : SquareMatrix Canonical n) (h : IsHermitian H) (t : Rational) :
    zeroInertiaAt (SquareMatrix.Arithmetic.neg H) (isHermitian_neg h) t = zeroInertiaAt H h (-t) := by
  unfold zeroInertiaAt
  rw [signCounts_shiftHermitian_neg H h t]

/-- Positive inertia of `H - x I` equals negative inertia of `(-H) - (-x) I`. -/
theorem posInertiaAt_eq_negInertiaAt_neg {n : Nat} (H : SquareMatrix Canonical n) (h : IsHermitian H)
    (hNeg : IsHermitian (SquareMatrix.Arithmetic.neg H)) (x : Rational) :
    posInertiaAt H h x = negInertiaAt (SquareMatrix.Arithmetic.neg H) hNeg (-x) := by
  have hEq := negInertiaAt_neg H h (-x)
  rw [neg_neg] at hEq
  exact hEq.symm

/-- Positive inertia is antitonic in the rational spectral threshold. -/
theorem posInertiaAt_anti {n : Nat} (H : SquareMatrix Canonical n) (h : IsHermitian H)
    {a b : Rational} (ab : a ≤ b) : posInertiaAt H h b ≤ posInertiaAt H h a := by
  rw [posInertiaAt_eq_negInertiaAt_neg H h (isHermitian_neg h) b,
    posInertiaAt_eq_negInertiaAt_neg H h (isHermitian_neg h) a]
  exact negInertiaAt_mono (SquareMatrix.Arithmetic.neg H) (isHermitian_neg h) (neg_le_neg_direct ab)

/-- Some rational parameter strictly above a given threshold has the same positive inertia,
including when the shifted matrix has a kernel at the threshold. -/
theorem exists_right_same_posInertiaAt {n : Nat} (H : SquareMatrix Canonical n) (h : IsHermitian H) (x : Rational) :
    ∃ t : Rational, x < t ∧ posInertiaAt H h t = posInertiaAt H h x := by
  have hNeg := isHermitian_neg h
  obtain ⟨u, lt, same⟩ := exists_left_same_negInertiaAt (SquareMatrix.Arithmetic.neg H) hNeg (-x)
  refine ⟨-u, ?_, ?_⟩
  · have flipped := neg_lt_neg_direct lt
    rwa [neg_neg] at flipped
  · rw [posInertiaAt_eq_negInertiaAt_neg H h hNeg (-u), posInertiaAt_eq_negInertiaAt_neg H h hNeg x, neg_neg]
    exact same

end Purelib.LinearAlgebra.SpectralFlow.Branches

end
