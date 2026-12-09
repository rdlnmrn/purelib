module

import Purelib.LinearAlgebra.SpectralFlow.Algebraic.Determinant
public import Purelib.LinearAlgebra.Matrix.Hermitian.Principal
public import Purelib.Data.Rat.Sign.Variation
import Purelib.Tactic.QuotientFreeOmega

/-! Negative inertia from the sign variation of successive leading principal minors. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Algebraic

open Purelib.Data
open Rat.Fraction (Rational)
open Rat.Sign.Basic (sign)
open Rat.Sign.Jump (signJump)
open Rat.Sign.Variation (variation2)
open Gaussian.Basic (Canonical)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Matrix.Hermitian
open Matrix.Determinant.Laplace (scalarDeterminant)

/-- The real determinant coordinate of the leading matrix of the displayed size. -/
@[expose] def leadingMinor {n : Nat} (A : SquareMatrix Canonical n) (k : Nat) (b : k ≤ n) : Rational :=
  (scalarDeterminant k (leadingPrincipal A k b)).re

/-- List the successive leading minors strictly after the starting size, in increasing order. -/
@[expose] def followingMinors {n : Nat} (A : SquareMatrix Canonical n) (start : Nat) :
    (len : Nat) → start + len ≤ n → List Rational
  | 0, _ => []
  | len + 1, b => leadingMinor A (start + 1) (by omega0) :: followingMinors A (start + 1) len (by omega0)

private def negCount {n : Nat} {A : SquareMatrix Canonical n} (h : IsHermitian A) (k : Nat) (b : k ≤ n) : Nat :=
  (Diagonalization.build _ (leadingPrincipal_hermitian h b)).signCounts.negative

private theorem negative_congr {n : Nat} {A B : SquareMatrix Canonical n} (eq : A = B)
    (hA : IsHermitian A) (hB : IsHermitian B) :
    (Diagonalization.build A hA).signCounts.negative = (Diagonalization.build B hB).signCounts.negative := by
  cases eq
  rfl

private theorem count_size {n k m : Nat} {A : SquareMatrix Canonical n} (h : IsHermitian A) (eq : k = m)
    (b : k ≤ n) (c : m ≤ n) : negCount h k b = negCount h m c := by
  cases eq
  rfl

private theorem minor_size {n k m : Nat} (A : SquareMatrix Canonical n) (eq : k = m)
    (b : k ≤ n) (c : m ≤ n) : leadingMinor A k b = leadingMinor A m c := by
  cases eq
  rfl

private theorem regular_minor {n k : Nat} {A : SquareMatrix Canonical n} {b : k ≤ n}
    (nz : leadingMinor A k b ≠ 0) : scalarDeterminant k (leadingPrincipal A k b) ≠ 0 :=
  fun z => nz (congrArg Canonical.re z)

private theorem minor_sign {n k : Nat} {A : SquareMatrix Canonical n} (h : IsHermitian A)
    {b : k ≤ n} (nz : leadingMinor A k b ≠ 0) :
    sign (leadingMinor A k b) = (-1 : Int) ^ negCount h k b :=
  sign_determinant_eq_neg_pow_inertia (leadingPrincipal_hermitian h b) _ (regular_minor nz)

private theorem minor_bounds {n k m : Nat} {A : SquareMatrix Canonical n} (h : IsHermitian A)
    (a : k ≤ m) (b : m ≤ n) (nz : leadingMinor A k (a.trans b) ≠ 0) :
    negCount h k (a.trans b) ≤ negCount h m b ∧ negCount h m b + k ≤ negCount h k (a.trans b) + m := by
  have eq := leadingPrincipal_nested A a b
  have reg : scalarDeterminant k (leadingPrincipal (leadingPrincipal A m b) k a) ≠ 0 := by
    rw [eq]
    exact regular_minor nz
  have bounds := leadingPrincipal_negative_bounds (leadingPrincipal_hermitian h b) a reg
    (Diagonalization.build _ (leadingPrincipal_hermitian h b))
    (Diagonalization.build _ (leadingPrincipal_hermitian (leadingPrincipal_hermitian h b) a))
  dsimp only [negCount]
  rwa [negative_congr eq _ (leadingPrincipal_hermitian h (a.trans b))] at bounds

private theorem jump_of_opposite {x y : Rational} (nz : x ≠ 0) (opposite : sign y = -sign x) :
    signJump x y = 2 := by
  rw [signJump, opposite]
  rcases lt_or_gt_of_ne nz with neg | pos
  · rw [Rat.Sign.Basic.sign_of_neg neg]; decide +kernel
  · rw [Rat.Sign.Basic.sign_of_pos pos]; decide +kernel

private theorem regular_step {n k : Nat} {A : SquareMatrix Canonical n} (h : IsHermitian A) (b : k + 1 ≤ n)
    (left : leadingMinor A k (by omega0) ≠ 0) (right : leadingMinor A (k + 1) b ≠ 0) :
    signJump (leadingMinor A k (by omega0)) (leadingMinor A (k + 1) b) + 2 * negCount h k (by omega0) =
      2 * negCount h (k + 1) b := by
  have bounds := minor_bounds h (Nat.le_succ k) b left
  have p := minor_sign h left
  have q := minor_sign h right
  let a := negCount h k (by omega0)
  let z := negCount h (k + 1) b
  change a ≤ z ∧ z + k ≤ a + (k + 1) at bounds
  change _ = (-1 : Int) ^ a at p
  change _ = (-1 : Int) ^ z at q
  change _ + 2 * a = 2 * z
  by_cases eq : z = a
  · rw [eq, ← p] at q
    rw [signJump, q, sub_self, eq]
    exact Nat.zero_add _
  · have inc : z = a + 1 := by omega0
    rw [inc, pow_succ, ← p, mul_neg, mul_one] at q
    rw [jump_of_opposite left q, inc]
    omega0

private theorem singular_step {n k : Nat} {A : SquareMatrix Canonical n} (h : IsHermitian A) (b : k + 2 ≤ n)
    (left : leadingMinor A k (by omega0) ≠ 0)
    (opposite : leadingMinor A k (by omega0) * leadingMinor A (k + 2) b < 0) :
    negCount h (k + 2) b = negCount h k (by omega0) + 1 := by
  have right : leadingMinor A (k + 2) b ≠ 0 := by
    intro z
    rw [z, mul_zero] at opposite
    exact (lt_irrefl _) opposite
  have bounds := minor_bounds h (by omega0 : k ≤ k + 2) b left
  have p := minor_sign h left
  have q := minor_sign h right
  have diff := Rat.Sign.Jump.signJump_eq_two_of_mul_neg opposite
  let a := negCount h k (by omega0)
  let z := negCount h (k + 2) b
  change a ≤ z ∧ z + k ≤ a + (k + 2) at bounds
  change _ = (-1 : Int) ^ a at p
  change _ = (-1 : Int) ^ z at q
  have ne : (-1 : Int) ^ a ≠ (-1 : Int) ^ z := by
    intro eq
    rw [signJump, p, q, eq, sub_self] at diff
    exact (by decide : (0 : Nat) ≠ 2) diff
  change z = a + 1
  by_cases two : z = a + 2
  · apply False.elim
    apply ne
    rw [two, pow_succ, pow_succ, mul_assoc, show (-1 : Int) * -1 = 1 by decide, mul_one]
  · have different : a ≠ z := fun eq => ne (congrArg (fun j => (-1 : Int) ^ j) eq)
    omega0

/-- A zero minor flanked by the current regular minor and its successor reverses the determinant sign. -/
private abbrev CrossesZero {n : Nat} (A : SquareMatrix Canonical n) :=
  ∀ (k : Nat) (b : k + 2 ≤ n), leadingMinor A k (by omega0) ≠ 0 → leadingMinor A (k + 1) (by omega0) = 0 →
    leadingMinor A k (by omega0) * leadingMinor A (k + 2) b < 0

private abbrev IntervalClaim {n : Nat} {A : SquareMatrix Canonical n} (h : IsHermitian A) (len : Nat) :=
  ∀ (k : Nat) (b : k + len ≤ n),
    leadingMinor A k (by omega0) ≠ 0 → leadingMinor A (k + len) b ≠ 0 →
    variation2 (leadingMinor A k (by omega0) :: followingMinors A k len b) + 2 * negCount h k (by omega0) =
      2 * negCount h (k + len) b

private theorem interval_succ {n : Nat} {A : SquareMatrix Canonical n} (h : IsHermitian A)
    (crosses : CrossesZero A) (len : Nat) (previous : IntervalClaim h len)
    (earlier : ∀ r, len = r + 1 → IntervalClaim h r) : IntervalClaim h (len + 1) := by
  intro k b left right
  let value (i : Nat) (bound : i ≤ n) := leadingMinor A i bound
  have nextBound : k + 1 ≤ n := by omega0
  have lo : k ≤ n := by omega0
  by_cases next : value (k + 1) nextBound = 0
  · cases len with
    | zero => exact (right next).elim
    | succ r =>
      have two : k + 2 ≤ n := by omega0
      have flip := crosses k two left next
      have after : value (k + 2) two ≠ 0 := by
        intro zero
        change leadingMinor A (k + 2) two = 0 at zero
        rw [zero, mul_zero] at flip
        exact (lt_irrefl _) flip
      have count := singular_step h two left flip
      have cost := Rat.Sign.Jump.signJump_add_signJump_of_outer_mul_neg
        (y := value (k + 1) nextBound) flip
      have size : k + 2 + r = k + (r + 1 + 1) := by omega0
      have restBound : k + 2 + r ≤ n := by omega0
      have last : leadingMinor A (k + 2 + r) restBound ≠ 0 :=
        fun z => right ((minor_size A size restBound b).symm.trans z)
      have rest := earlier r rfl (k + 2) restBound after last
      rw [count_size h size restBound b] at rest
      change signJump (value k lo) (value (k + 1) nextBound) +
        (signJump (value (k + 1) nextBound) (value (k + 2) two) +
          variation2 (value (k + 2) two :: followingMinors A (k + 2) r restBound)) +
        2 * negCount h k lo = _
      dsimp only [value] at cost ⊢
      omega0
  · have edge := regular_step h nextBound left next
    have size : k + 1 + len = k + (len + 1) := by omega0
    have restBound : k + 1 + len ≤ n := by omega0
    have last : leadingMinor A (k + 1 + len) restBound ≠ 0 :=
      fun z => right ((minor_size A size restBound b).symm.trans z)
    have rest := previous (k + 1) restBound next last
    rw [count_size h size restBound b] at rest
    change signJump (value k lo) (value (k + 1) nextBound) +
      variation2 (value (k + 1) nextBound :: followingMinors A (k + 1) len restBound) +
      2 * negCount h k lo = _
    dsimp only [value] at ⊢
    omega0

private theorem interval_variation {n : Nat} {A : SquareMatrix Canonical n} (h : IsHermitian A)
    (crosses : CrossesZero A) (len : Nat) : IntervalClaim h len := by
  have base : IntervalClaim h 0 := fun _ _ _ _ => Nat.zero_add _
  have both : IntervalClaim h len ∧ IntervalClaim h (len + 1) := by
    induction len with
    | zero => exact ⟨base, interval_succ h crosses 0 base (fun _ eq => False.elim (Nat.noConfusion eq : False))⟩
    | succ r ih =>
      apply And.intro ih.2
      apply interval_succ h crosses (r + 1) ih.2
      intro s eq
      have same := Nat.succ.inj eq
      exact same ▸ ih.1
  exact both.1

/-- The negative inertia of a regular Hermitian matrix is half the doubled sign variation of its leading minors
when, at each zero minor reached from a regular predecessor, the two neighboring minors have opposite signs. -/
theorem leadingMinor_variation_eq_twice_negative {n : Nat} {A : SquareMatrix Canonical n} (h : IsHermitian A)
    (reg : scalarDeterminant n A ≠ 0) (crosses : ∀ (k : Nat) (b : k + 2 ≤ n),
      leadingMinor A k (by omega0) ≠ 0 → leadingMinor A (k + 1) (by omega0) = 0 →
      leadingMinor A k (by omega0) * leadingMinor A (k + 2) b < 0) :
    variation2 (1 :: followingMinors A 0 n (by omega0)) = 2 * (Diagonalization.build A h).signCounts.negative := by
  have terminal : leadingMinor A n (Nat.le_refl _) ≠ 0 := by
    unfold leadingMinor
    rw [leadingPrincipal_self]
    exact fun zero => reg (Canonical.ext zero (hermitian_determinant_im_zero h))
  have ending : leadingMinor A (0 + n) (by omega0) ≠ 0 :=
    fun z => terminal ((minor_size A (Nat.zero_add n) _ _).symm.trans z)
  have origin : leadingMinor A 0 (Nat.zero_le _) ≠ 0 := by change (1 : Rational) ≠ 0; decide
  have eq := interval_variation h crosses n 0 (by omega0) origin ending
  have count : negCount h 0 (Nat.zero_le _) = 0 := by
    have total := (Diagonalization.build _ (leadingPrincipal_hermitian h (Nat.zero_le _))).signCounts_total
    dsimp only [negCount]
    omega0
  rw [count, Nat.mul_zero, Nat.add_zero, count_size h (Nat.zero_add n) _ (Nat.le_refl n)] at eq
  have full := negative_congr (leadingPrincipal_self A) (leadingPrincipal_hermitian h (Nat.le_refl n)) h
  change negCount h n (Nat.le_refl n) = _ at full
  rwa [full] at eq

end Purelib.LinearAlgebra.SpectralFlow.Algebraic
