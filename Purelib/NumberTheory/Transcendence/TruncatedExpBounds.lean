module

public import Purelib.Approximation.Gaussian.Exponential.Taylor.Basic
public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Data.Nat.Factorial.Basic
public import Purelib.Data.Rat.Fraction
public import Purelib.NumberTheory.Transcendence.Hermite
public import Purelib.Polynomial.Ascending.Gaussian.Arithmetic
public import Purelib.Polynomial.Ascending.Gaussian.Basic
public import Purelib.Polynomial.Ascending.Gaussian.Coefficient
public import Purelib.Polynomial.Ascending.Gaussian.Derivative
public import Purelib.Polynomial.Ascending.Gaussian.Evaluation
public import Purelib.Polynomial.Ascending.Gaussian.Integral
import Purelib.Algebra.FiniteSum.Prefix
import Purelib.Algebra.NatCast
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Gaussian.Scale
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Rounding.Floor
import Purelib.NumberTheory.Transcendence.PolynomialIntegralBound
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Global finite bounds for truncated complex exponentials

Proves factorial dominance over arbitrary powers, uniform disk bounds for
`Taylor.Basic.truncatedExp z N`, a global Cauchy-product error bound
`‖T_N(z) T_N(w) - T_N(z + w)‖`, a global Lipschitz bound
`‖T_N(z) - T_N(w)‖ ≤ E(K) ‖z - w‖`, and iterated power agreement
`‖T_N(z)^k - T_N(k z)‖ → 0` using only finite polynomial integration.
-/

namespace Purelib.NumberTheory.Transcendence.TruncatedExpBounds

open Purelib.Algebra
open Purelib.Approximation.Gaussian.Exponential
open Purelib.Approximation.Gaussian.Exponential.Taylor.Basic (truncatedExp taylorTerm)
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.RationalEmbedding (realPoint)
open Purelib.Data.Nat.Factorial.Basic (factorial factorial_zero factorial_succ factorial_pos)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.NumberTheory.Transcendence.Hermite
open Purelib.NumberTheory.Transcendence.PolynomialIntegralBound
open Purelib.Algebra.FiniteSum
open Purelib.Polynomial.Ascending.Gaussian (CoefficientPolynomial)
open Purelib.Polynomial.Ascending.Gaussian

private theorem rat_sq_pow (R : Rational) : ∀ n : Nat, (R ^ 2) ^ n = (R ^ n) ^ 2
  | 0 => by rw [pow_zero, pow_zero]; decide +kernel
  | n + 1 => by
      rw [pow_succ (R ^ 2) n, pow_succ R n, rat_sq_pow R n]
      ring1

private theorem normSq_pow (z : Canonical) : ∀ k : Nat, normSq (z ^ k) = (normSq z) ^ k
  | 0 => by rw [pow_zero, pow_zero, Norm.Basic.normSq_one]
  | k + 1 => by rw [pow_succ, pow_succ, Norm.Basic.normSq_mul, normSq_pow z k]

private theorem natCast_pos {n : Nat} (hn : 0 < n) : (0 : Rational) < (n : Rational) :=
  Fraction.Cast.Order.natCast_pos_direct hn

private theorem natCast_le {a b : Nat} (h : a ≤ b) : (a : Rational) ≤ (b : Rational) :=
  Fraction.Cast.Order.natCast_le_direct h

private theorem rat_inv_inv {a : Rational} (ha : a ≠ 0) : a⁻¹⁻¹ = a := by
  have hinvNe : a⁻¹ ≠ 0 := by
    intro h0
    have h1 := Fraction.Field.mul_inv_cancel a ha
    rw [h0] at h1
    have h2 : a * 0 = 0 := by ring1
    rw [h2] at h1
    exact (show (0 : Rational) ≠ 1 by decide +kernel) h1
  apply Fraction.Field.mul_right_cancel_of_ne hinvNe
  rw [Fraction.Field.inv_mul_cancel a⁻¹ hinvNe, Fraction.Field.mul_inv_cancel a ha]

private theorem normSq_add_le_sq {u v : Canonical} {A B : Rational}
    (hA : 0 < A) (hB : 0 < B)
    (hu : normSq u ≤ A ^ 2) (hv : normSq v ≤ B ^ 2) :
    normSq (u + v) ≤ (A + B) ^ 2 := by
  have hδ : 0 < B / A := Field.div_pos_direct hB hA
  have hw := normSq_add_le_weighted u v hδ
  have h1pos : 0 ≤ 1 + B / A :=
    (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide +kernel) hδ.le).le
  have h2pos : 0 ≤ 1 + 1 / (B / A) :=
    (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide +kernel)
      (Field.div_pos_direct (by decide +kernel) hδ).le).le
  have hsum := Arithmetic.add_le_add_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct hu h1pos)
    (Arithmetic.mul_le_mul_of_nonneg_left_direct hv h2pos)
  have hinv : 1 / (B / A) = A / B := by
    rw [Fraction.Field.div_eq_mul_inv_direct 1, Fraction.Field.div_eq_mul_inv_direct B,
      Fraction.Field.div_eq_mul_inv_direct A, Fraction.Field.one_mul,
      Fraction.Field.inv_mul_direct, rat_inv_inv hA.ne']
    ring1
  have halg : (1 + B / A) * A ^ 2 + (1 + 1 / (B / A)) * B ^ 2 = (A + B) ^ 2 := by
    rw [hinv, Fraction.Field.div_eq_mul_inv_direct B A, Fraction.Field.div_eq_mul_inv_direct A B]
    have hAA : A * A⁻¹ = 1 := Fraction.Field.mul_inv_cancel A hA.ne'
    have hBB : B * B⁻¹ = 1 := Fraction.Field.mul_inv_cancel B hB.ne'
    calc
      (1 + B * A⁻¹) * A ^ 2 + (1 + A * B⁻¹) * B ^ 2
          = A ^ 2 + B * (A * A⁻¹) * A + B ^ 2 + A * (B * B⁻¹) * B := by ring1
      _ = A ^ 2 + B * 1 * A + B ^ 2 + A * 1 * B := by rw [hAA, hBB]
      _ = (A + B) ^ 2 := by ring1
  rw [halg] at hsum
  exact hw.trans hsum

public section

/-- Square-root-free triangle inequality in `normSq`:
if `‖u‖² ≤ A²` and `‖v‖² ≤ B²` with `0 ≤ A, B`, then `‖u + v‖² ≤ (A + B)²`. -/
theorem normSq_add_le_sq_nonneg {u v : Canonical} {A B : Rational}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu : normSq u ≤ A ^ 2) (hv : normSq v ≤ B ^ 2) :
    normSq (u + v) ≤ (A + B) ^ 2 := by
  by_cases hAz : A = 0
  · subst hAz
    have hu0 : normSq u = 0 := by
      have h0 : (0 : Rational) ^ 2 = 0 := by decide +kernel
      rw [h0] at hu
      exact Basic.le_antisymm _ _ hu (Norm.Basic.normSq_nonneg u)
    have huz : u = 0 := Norm.Basic.normSq_eq_zero.mp hu0
    rw [huz, Basic.zero_add]
    have h0B : (0 + B) ^ 2 = B ^ 2 := by ring1
    rw [h0B]
    exact hv
  · by_cases hBz : B = 0
    · subst hBz
      have hv0 : normSq v = 0 := by
        have h0 : (0 : Rational) ^ 2 = 0 := by decide +kernel
        rw [h0] at hv
        exact Basic.le_antisymm _ _ hv (Norm.Basic.normSq_nonneg v)
      have hvz : v = 0 := Norm.Basic.normSq_eq_zero.mp hv0
      rw [hvz, Basic.add_zero]
      have hA0 : (A + 0) ^ 2 = A ^ 2 := by ring1
      rw [hA0]
      exact hu
    · exact normSq_add_le_sq ⟨hA, fun h => hAz (Basic.le_antisymm _ _ h hA)⟩
        ⟨hB, fun h => hBz (Basic.le_antisymm _ _ h hB)⟩ hu hv

/-! ## Factorial dominance over arbitrary powers -/

/-- For every `K` and `m`, `2^m * K^(2*K + m) ≤ K^(2*K) * (2*K + m)!`. -/
theorem two_pow_mul_pow_le_factorial (K : Nat) :
    ∀ m : Nat, 2 ^ m * K ^ (2 * K + m) ≤ K ^ (2 * K) * factorial (2 * K + m)
  | 0 => by
      rw [Nat.pow_zero, Nat.one_mul, Nat.add_zero]
      exact Nat.le_mul_of_pos_right _ (factorial_pos (2 * K))
  | m + 1 => by
      have ih := two_pow_mul_pow_le_factorial K m
      have h2Kle : 2 * K ≤ 2 * K + m + 1 := by omega0
      have hlhs : 2 ^ (m + 1) * K ^ (2 * K + (m + 1)) = (2 * K) * (2 ^ m * K ^ (2 * K + m)) := by
        have hidx : 2 * K + (m + 1) = (2 * K + m) + 1 := by omega0
        rw [hidx, Nat.pow_succ 2 m, Nat.pow_succ K (2 * K + m)]
        have h1 : 2 ^ m * 2 * (K ^ (2 * K + m) * K) = 2 ^ m * (2 * (K ^ (2 * K + m) * K)) :=
          Nat.mul_assoc _ _ _
        have h2 : 2 * (K ^ (2 * K + m) * K) = (2 * K) * K ^ (2 * K + m) := by
          rw [Nat.mul_comm (K ^ (2 * K + m)) K, ← Nat.mul_assoc]
        have h3 : 2 ^ m * ((2 * K) * K ^ (2 * K + m)) = (2 * K) * (2 ^ m * K ^ (2 * K + m)) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ m) (2 * K), Nat.mul_assoc]
        exact h1.trans ((congrArg (2 ^ m * ·) h2).trans h3)
      have hrhs : K ^ (2 * K) * factorial (2 * K + (m + 1)) =
          (2 * K + m + 1) * (K ^ (2 * K) * factorial (2 * K + m)) := by
        have hidx : 2 * K + (m + 1) = (2 * K + m) + 1 := by omega0
        rw [hidx, factorial_succ]
        calc
          K ^ (2 * K) * (factorial (2 * K + m) * (2 * K + m + 1))
              = (K ^ (2 * K) * factorial (2 * K + m)) * (2 * K + m + 1) := (Nat.mul_assoc _ _ _).symm
          _ = (2 * K + m + 1) * (K ^ (2 * K) * factorial (2 * K + m)) := Nat.mul_comm _ _
      rw [hlhs, hrhs]
      exact Nat.le_trans (Nat.mul_le_mul_left (2 * K) ih)
        (Nat.mul_le_mul_right _ h2Kle)

/-- Geometric tail bound: if `0 ≤ R ≤ K`, then `R^(2*K + m) / (2*K + m)! ≤ K^(2*K) / 2^m`. -/
theorem pow_div_factorial_le_inv_two_pow {K : Nat} {R : Rational}
    (hR0 : 0 ≤ R) (hRK : R ≤ (K : Rational)) (m : Nat) :
    R ^ (2 * K + m) / (factorial (2 * K + m) : Rational) ≤
      ((K : Rational) ^ (2 * K)) / ((2 ^ m : Nat) : Rational) := by
  have hfacPos : (0 : Rational) < (factorial (2 * K + m) : Rational) :=
    natCast_pos (factorial_pos (2 * K + m))
  have h2mPos : (0 : Rational) < ((2 ^ m : Nat) : Rational) :=
    natCast_pos (Nat.pow_pos (by decide))
  have hRpow : R ^ (2 * K + m) ≤ (K : Rational) ^ (2 * K + m) :=
    Arithmetic.pow_le_pow_direct hR0 hRK (2 * K + m)
  have hnat := two_pow_mul_pow_le_factorial K m
  have hrat : ((2 ^ m * K ^ (2 * K + m) : Nat) : Rational) ≤
      ((K ^ (2 * K) * factorial (2 * K + m) : Nat) : Rational) := natCast_le hnat
  have hpowCast : ∀ (a n : Nat), ((a ^ n : Nat) : Rational) = (a : Rational) ^ n := by
    intro a n
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.pow_succ, NatCast.mul, ih, pow_succ]
  rw [NatCast.mul, NatCast.mul, hpowCast K (2 * K + m), hpowCast K (2 * K)] at hrat
  have hstep1 : R ^ (2 * K + m) / (factorial (2 * K + m) : Rational) ≤
      (K : Rational) ^ (2 * K + m) / (factorial (2 * K + m) : Rational) := by
    rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
    have hinvPos : (0 : Rational) ≤ ((factorial (2 * K + m) : Rational))⁻¹ := by
      have h := (Field.div_pos_direct (by decide +kernel : (0 : Rational) < 1) hfacPos).le
      rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.one_mul] at h
      exact h
    exact Arithmetic.mul_le_mul_of_nonneg_right_direct hRpow hinvPos
  have hstep2 : (K : Rational) ^ (2 * K + m) / (factorial (2 * K + m) : Rational) ≤
      ((K : Rational) ^ (2 * K)) / ((2 ^ m : Nat) : Rational) := by
    apply (Field.div_le_iff_pos hfacPos).mpr
    have hmul := (Field.le_div_iff_pos h2mPos).mpr (by
      calc
        (K : Rational) ^ (2 * K + m) * ((2 ^ m : Nat) : Rational)
            = ((2 ^ m : Nat) : Rational) * (K : Rational) ^ (2 * K + m) := by ring1
        _ ≤ (K : Rational) ^ (2 * K) * (factorial (2 * K + m) : Rational) := hrat)
    calc
      (K : Rational) ^ (2 * K + m)
          ≤ ((K : Rational) ^ (2 * K) * (factorial (2 * K + m) : Rational)) / ((2 ^ m : Nat) : Rational) :=
            hmul
      _ = ((K : Rational) ^ (2 * K)) / ((2 ^ m : Nat) : Rational) * (factorial (2 * K + m) : Rational) := by
            rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
            ring1
  exact hstep1.trans hstep2

/-- For every `0 ≤ R` and `0 < ε`, there exists `N0` such that `R^N / N! ≤ ε` for all `N ≥ N0`. -/
theorem exists_pow_div_factorial_le (R : Rational) (hR0 : 0 ≤ R) (ε : Rational) (hε : 0 < ε) :
    ∃ N0 : Nat, ∀ N : Nat, N0 ≤ N → R ^ N / (factorial N : Rational) ≤ ε := by
  let K : Nat := Rounding.Floor.ceilNat R + 1
  have hRK : R ≤ (K : Rational) := by
    have h1 := Rounding.Floor.le_natCast_ceilNat_of_nonneg hR0
    have h2 : ((Rounding.Floor.ceilNat R : Nat) : Rational) ≤ (K : Rational) :=
      natCast_le (Nat.le_succ _)
    exact h1.trans h2
  have hKpos : (0 : Rational) < (K : Rational) := natCast_pos (Nat.zero_lt_succ _)
  let top : Rational := (K : Rational) ^ (2 * K)
  have htopNonneg : 0 ≤ top := Arithmetic.pow_nonneg_direct hKpos.le (2 * K)
  let M : Nat := Rounding.Floor.ceilNat (top / ε) + 1
  refine ⟨2 * K + M, ?_⟩
  intro N hN
  let m := N - 2 * K
  have hNm : 2 * K + m = N := Nat.add_sub_of_le (Nat.le_trans (Nat.le_add_right (2 * K) M) hN)
  have hMm : M ≤ m := by omega0
  rw [← hNm]
  have hbound := pow_div_factorial_le_inv_two_pow hR0 hRK m
  have hMle2m : M ≤ 2 ^ m := Nat.le_trans hMm (Nat.le_of_lt (Nat.lt_two_pow_self))
  have htopDivLe : top / ε ≤ ((2 ^ m : Nat) : Rational) := by
    have h1 := Rounding.Floor.le_natCast_ceilNat_of_nonneg (Field.div_nonneg_direct htopNonneg hε.le)
    have h2 : ((Rounding.Floor.ceilNat (top / ε) : Nat) : Rational) ≤ (M : Rational) :=
      natCast_le (Nat.le_succ _)
    have h3 : (M : Rational) ≤ ((2 ^ m : Nat) : Rational) := natCast_le hMle2m
    exact (h1.trans h2).trans h3
  have h2mPos : (0 : Rational) < ((2 ^ m : Nat) : Rational) := natCast_pos (Nat.pow_pos (by decide))
  have htopLe : top ≤ ((2 ^ m : Nat) : Rational) * ε :=
    (Field.div_le_iff_pos hε).mp htopDivLe
  have hfinal : top / ((2 ^ m : Nat) : Rational) ≤ ε := by
    apply (Field.div_le_iff_pos h2mPos).mpr
    calc
      top ≤ ((2 ^ m : Nat) : Rational) * ε := htopLe
      _ = ε * ((2 ^ m : Nat) : Rational) := by ring1
  exact hbound.trans hfinal

/-! ## Uniform disk bound for `truncatedExp z N` -/

/-- Real majorant partial sum `∑_{j=0}^N R^j / j!`. -/
@[expose] def realTruncExp (R : Rational) : Nat → Rational
  | 0 => 1
  | k + 1 => realTruncExp R k + R ^ (k + 1) / (factorial (k + 1) : Rational)

/-- Nonnegativity of `realTruncExp R N` for `0 ≤ R`. -/
theorem realTruncExp_nonneg {R : Rational} (hR0 : 0 ≤ R) : ∀ N : Nat, 0 ≤ realTruncExp R N
  | 0 => by change (0 : Rational) ≤ 1; decide +kernel
  | k + 1 => by
      change 0 ≤ realTruncExp R k + R ^ (k + 1) / (factorial (k + 1) : Rational)
      have hterm : 0 ≤ R ^ (k + 1) / (factorial (k + 1) : Rational) :=
        Field.div_nonneg_direct (Arithmetic.pow_nonneg_direct hR0 (k + 1))
          (natCast_pos (factorial_pos (k + 1))).le
      have h := Arithmetic.add_le_add_direct (realTruncExp_nonneg hR0 k) hterm
      calc
        (0 : Rational) = 0 + 0 := by ring1
        _ ≤ realTruncExp R k + R ^ (k + 1) / (factorial (k + 1) : Rational) := h

/-- Monotonicity of `realTruncExp R N` in `R`. -/
theorem realTruncExp_mono_rad {R1 R2 : Rational} (hR1 : 0 ≤ R1) (h12 : R1 ≤ R2) :
    ∀ N : Nat, realTruncExp R1 N ≤ realTruncExp R2 N
  | 0 => Basic.le_refl 1
  | k + 1 => by
      change realTruncExp R1 k + R1 ^ (k + 1) / (factorial (k + 1) : Rational) ≤
        realTruncExp R2 k + R2 ^ (k + 1) / (factorial (k + 1) : Rational)
      have hfacPos : (0 : Rational) < (factorial (k + 1) : Rational) := natCast_pos (factorial_pos (k + 1))
      have hinvPos : (0 : Rational) ≤ ((factorial (k + 1) : Rational))⁻¹ := by
        have h := (Field.div_pos_direct (by decide +kernel : (0 : Rational) < 1) hfacPos).le
        rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.one_mul] at h
        exact h
      have hterm : R1 ^ (k + 1) / (factorial (k + 1) : Rational) ≤
          R2 ^ (k + 1) / (factorial (k + 1) : Rational) := by
        rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
        exact Arithmetic.mul_le_mul_of_nonneg_right_direct
          (Arithmetic.pow_le_pow_direct hR1 h12 (k + 1)) hinvPos
      exact Arithmetic.add_le_add_direct (realTruncExp_mono_rad hR1 h12 k) hterm

/-- `‖truncatedExp z N‖² ≤ (realTruncExp R N)²` whenever `‖z‖² ≤ R²` and `0 ≤ R`. -/
theorem truncatedExp_normSq_le_realTruncExp {z : Canonical} {R : Rational}
    (hR0 : 0 ≤ R) (hz : normSq z ≤ R ^ 2) :
    ∀ N : Nat, normSq (truncatedExp z N) ≤ (realTruncExp R N) ^ 2
  | 0 => by
      rw [Taylor.Basic.truncatedExp_zero, Norm.Basic.normSq_one]
      change (1 : Rational) ≤ (1 : Rational) ^ 2
      decide +kernel
  | k + 1 => by
      rw [Taylor.Basic.truncatedExp_succ]
      have ih := truncatedExp_normSq_le_realTruncExp hR0 hz k
      have htermNonneg : 0 ≤ R ^ (k + 1) / (factorial (k + 1) : Rational) :=
        Field.div_nonneg_direct (Arithmetic.pow_nonneg_direct hR0 (k + 1))
          (natCast_pos (factorial_pos (k + 1))).le
      have hterm : normSq (taylorTerm z (k + 1)) ≤ (R ^ (k + 1) / (factorial (k + 1) : Rational)) ^ 2 := by
        unfold taylorTerm
        rw [Scale.normSq_scale, normSq_pow]
        have hzpow : (normSq z) ^ (k + 1) ≤ (R ^ 2) ^ (k + 1) :=
          Arithmetic.pow_le_pow_direct (Norm.Basic.normSq_nonneg z) hz (k + 1)
        have hmul := Arithmetic.mul_le_mul_of_nonneg_left_direct hzpow
          (Arithmetic.sq_nonneg_direct (1 / (factorial (k + 1) : Rational)))
        have hrhs : (1 / (factorial (k + 1) : Rational)) ^ 2 * (R ^ 2) ^ (k + 1) =
            (R ^ (k + 1) / (factorial (k + 1) : Rational)) ^ 2 := by
          rw [rat_sq_pow R (k + 1), Fraction.Field.div_eq_mul_inv_direct,
            Fraction.Field.div_eq_mul_inv_direct]
          ring1
        rw [hrhs] at hmul
        exact hmul
      exact normSq_add_le_sq_nonneg (realTruncExp_nonneg hR0 k) htermNonneg ih hterm

/-- Explicit closed-form uniform upper bound for `realTruncExp K N` on disk radius `K : Nat`. -/
@[expose] def expBound (K : Nat) : Rational :=
  ((2 * K + 3 : Nat) : Rational) * (((K + 1 : Nat) : Rational) ^ (2 * K))

/-- `expBound K` is strictly positive for every `K : Nat`. -/
theorem expBound_pos (K : Nat) : (0 : Rational) < expBound K :=
  Arithmetic.mul_pos_direct (natCast_pos (Nat.zero_lt_succ _))
    (Arithmetic.pow_pos_direct (natCast_pos (Nat.zero_lt_succ K)) (2 * K))

private theorem half_pow_eq_inv_two_pow (m : Nat) :
    (1 / 2 : Rational) ^ m = 1 / ((2 ^ m : Nat) : Rational) := by
  induction m with
  | zero => decide +kernel
  | succ m ih =>
      rw [pow_succ, ih, Nat.pow_succ, NatCast.mul]
      rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
        Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.one_mul, Fraction.Field.one_mul,
        Fraction.Field.one_mul, Fraction.Field.inv_mul_direct]
      rfl

private theorem realTruncExp_prefix_le (K : Nat) :
    ∀ j : Nat, j ≤ 2 * K →
      realTruncExp (K : Rational) j ≤ ((j + 1 : Nat) : Rational) * (((K + 1 : Nat) : Rational) ^ (2 * K))
  | 0, _ => by
      change (1 : Rational) ≤ ((1 : Nat) : Rational) * (((K + 1 : Nat) : Rational) ^ (2 * K))
      have h1le : (1 : Rational) ≤ ((K + 1 : Nat) : Rational) := natCast_le (Nat.succ_le_succ (Nat.zero_le K))
      have hpow : (1 : Rational) ≤ ((K + 1 : Nat) : Rational) ^ (2 * K) := by
        have := Arithmetic.pow_le_pow_direct (by decide +kernel : (0 : Rational) ≤ 1) h1le (2 * K)
        have h1 : (1 : Rational) ^ (2 * K) = 1 := by
          induction (2 * K) with
          | zero => rfl
          | succ n ihn => rw [pow_succ, ihn]; ring1
        rw [h1] at this
        exact this
      have h1eq : ((1 : Nat) : Rational) = 1 := by decide +kernel
      rw [h1eq]
      calc
        (1 : Rational) = 1 * 1 := by decide +kernel
        _ ≤ 1 * ((K + 1 : Nat) : Rational) ^ (2 * K) :=
          Arithmetic.mul_le_mul_of_nonneg_left_direct hpow (by decide +kernel)
  | j + 1, hj => by
      have ih := realTruncExp_prefix_le K j (Nat.le_of_succ_le hj)
      have hK1 : (1 : Rational) ≤ ((K + 1 : Nat) : Rational) := natCast_le (Nat.succ_le_succ (Nat.zero_le K))
      have hKle : (K : Rational) ≤ ((K + 1 : Nat) : Rational) := natCast_le (Nat.le_succ K)
      have hpow1 : (K : Rational) ^ (j + 1) ≤ ((K + 1 : Nat) : Rational) ^ (j + 1) :=
        Arithmetic.pow_le_pow_direct (natCast_le (Nat.zero_le K)) hKle (j + 1)
      have hpow2 : ((K + 1 : Nat) : Rational) ^ (j + 1) ≤ ((K + 1 : Nat) : Rational) ^ (2 * K) := by
        let d := 2 * K - (j + 1)
        have hd : (j + 1) + d = 2 * K := Nat.add_sub_of_le hj
        rw [← hd]
        have haddPow : ((K + 1 : Nat) : Rational) ^ ((j + 1) + d) =
            ((K + 1 : Nat) : Rational) ^ (j + 1) * ((K + 1 : Nat) : Rational) ^ d := by
          induction d with
          | zero => rw [Nat.add_zero, pow_zero]; ring1
          | succ n ihn =>
              have hidx : (j + 1) + (n + 1) = ((j + 1) + n) + 1 := by omega0
              rw [hidx, pow_succ, pow_succ, ihn]
              ring1
        rw [haddPow]
        have hdGe1 : (1 : Rational) ≤ ((K + 1 : Nat) : Rational) ^ d := by
          have := Arithmetic.pow_le_pow_direct (by decide +kernel : (0 : Rational) ≤ 1) hK1 d
          have h1 : (1 : Rational) ^ d = 1 := by
            induction d with
            | zero => rfl
            | succ n ihn => rw [pow_succ, ihn]; ring1
          rw [h1] at this
          exact this
        have hmul := Arithmetic.mul_le_mul_of_nonneg_left_direct hdGe1
          (Arithmetic.pow_nonneg_direct (natCast_pos (Nat.zero_lt_succ K)).le (j + 1))
        calc
          ((K + 1 : Nat) : Rational) ^ (j + 1) = ((K + 1 : Nat) : Rational) ^ (j + 1) * 1 := by ring1
          _ ≤ ((K + 1 : Nat) : Rational) ^ (j + 1) * ((K + 1 : Nat) : Rational) ^ d := hmul
      have hfacGe1 : (1 : Rational) ≤ (factorial (j + 1) : Rational) :=
        natCast_le (factorial_pos (j + 1))
      have hterm : (K : Rational) ^ (j + 1) / (factorial (j + 1) : Rational) ≤
          ((K + 1 : Nat) : Rational) ^ (2 * K) :=
        (Field.divide_le_self (Arithmetic.pow_nonneg_direct (natCast_le (Nat.zero_le K)) (j + 1)) hfacGe1).trans
          (hpow1.trans hpow2)
      change realTruncExp (K : Rational) j + (K : Rational) ^ (j + 1) / (factorial (j + 1) : Rational) ≤ _
      have hsum := Arithmetic.add_le_add_direct ih hterm
      have halg : ((j + 1 : Nat) : Rational) * ((K + 1 : Nat) : Rational) ^ (2 * K) +
            ((K + 1 : Nat) : Rational) ^ (2 * K) =
          ((j + 2 : Nat) : Rational) * ((K + 1 : Nat) : Rational) ^ (2 * K) := by
        rw [Nat.cast_succ (j + 1)]
        ring1
      rw [halg] at hsum
      exact hsum

private theorem realTruncExp_tail_le (K : Nat) :
    ∀ d : Nat,
      realTruncExp (K : Rational) (2 * K + d) - realTruncExp (K : Rational) (2 * K) ≤
        (((K + 1 : Nat) : Rational) ^ (2 * K)) * (1 - (1 / 2 : Rational) ^ d)
  | 0 => by
      rw [Nat.add_zero, pow_zero]
      have hl : realTruncExp (K : Rational) (2 * K) - realTruncExp (K : Rational) (2 * K) = 0 := by ring1
      have hr : (((K + 1 : Nat) : Rational) ^ (2 * K)) * (1 - (1 : Rational)) = 0 := by ring1
      rw [hl, hr]
  | d + 1 => by
      have ih := realTruncExp_tail_le K d
      have hstep1 := pow_div_factorial_le_inv_two_pow (natCast_le (Nat.zero_le K))
        (Basic.le_refl (K : Rational)) (d + 1)
      have hKpow : (K : Rational) ^ (2 * K) ≤ ((K + 1 : Nat) : Rational) ^ (2 * K) :=
        Arithmetic.pow_le_pow_direct (natCast_le (Nat.zero_le K)) (natCast_le (Nat.le_succ K)) (2 * K)
      have h2dPos : (0 : Rational) < ((2 ^ (d + 1) : Nat) : Rational) :=
        natCast_pos (Nat.pow_pos (by decide))
      have hinvPos : (0 : Rational) ≤ (((2 ^ (d + 1) : Nat) : Rational))⁻¹ := by
        have h := (Field.div_pos_direct (by decide +kernel : (0 : Rational) < 1) h2dPos).le
        rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.one_mul] at h
        exact h
      have hstep : (K : Rational) ^ (2 * K + (d + 1)) / (factorial (2 * K + (d + 1)) : Rational) ≤
          (((K + 1 : Nat) : Rational) ^ (2 * K)) * (1 / 2 : Rational) ^ (d + 1) := by
        rw [half_pow_eq_inv_two_pow]
        have h2 : (K : Rational) ^ (2 * K) / ((2 ^ (d + 1) : Nat) : Rational) ≤
            ((K + 1 : Nat) : Rational) ^ (2 * K) * (1 / ((2 ^ (d + 1) : Nat) : Rational)) := by
          rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
            Fraction.Field.one_mul]
          exact Arithmetic.mul_le_mul_of_nonneg_right_direct hKpow hinvPos
        exact hstep1.trans h2
      have hsplit : realTruncExp (K : Rational) (2 * K + (d + 1)) - realTruncExp (K : Rational) (2 * K) =
          (realTruncExp (K : Rational) (2 * K + d) - realTruncExp (K : Rational) (2 * K)) +
            (K : Rational) ^ (2 * K + (d + 1)) / (factorial (2 * K + (d + 1)) : Rational) := by
        have hidx : 2 * K + (d + 1) = (2 * K + d) + 1 := by omega0
        rw [hidx]
        change (realTruncExp (K : Rational) (2 * K + d) + _) - _ = _
        ring1
      rw [hsplit]
      have hsum := Arithmetic.add_le_add_direct ih hstep
      have hhalf : (1 : Rational) - (1 / 2 : Rational) = (1 / 2 : Rational) := by decide +kernel
      have halg : ((K + 1 : Nat) : Rational) ^ (2 * K) * (1 - (1 / 2 : Rational) ^ d) +
            ((K + 1 : Nat) : Rational) ^ (2 * K) * (1 / 2 : Rational) ^ (d + 1) =
          ((K + 1 : Nat) : Rational) ^ (2 * K) * (1 - (1 / 2 : Rational) ^ (d + 1)) := by
        rw [pow_succ]
        calc
          ((K + 1 : Nat) : Rational) ^ (2 * K) * (1 - (1 / 2 : Rational) ^ d) +
              ((K + 1 : Nat) : Rational) ^ (2 * K) * ((1 / 2 : Rational) ^ d * (1 / 2 : Rational))
              = ((K + 1 : Nat) : Rational) ^ (2 * K) *
                  (1 - (1 / 2 : Rational) ^ d * (1 - (1 / 2 : Rational))) := by ring1
          _ = ((K + 1 : Nat) : Rational) ^ (2 * K) *
                  (1 - (1 / 2 : Rational) ^ d * (1 / 2 : Rational)) := by rw [hhalf]
      rw [halg] at hsum
      exact hsum

/-- Uniform upper bound `realTruncExp R N ≤ expBound K` whenever `0 ≤ R ≤ K`. -/
theorem realTruncExp_le_expBound {K : Nat} {R : Rational} (hR0 : 0 ≤ R) (hRK : R ≤ (K : Rational))
    (N : Nat) : realTruncExp R N ≤ expBound K := by
  have hmono := realTruncExp_mono_rad hR0 hRK N
  cases Nat.le_total N (2 * K) with
  | inl hle =>
      have hpre := realTruncExp_prefix_le K N hle
      have hNle : ((N + 1 : Nat) : Rational) ≤ ((2 * K + 3 : Nat) : Rational) := natCast_le (by omega0)
      have hmul := Arithmetic.mul_le_mul_of_nonneg_right_direct hNle
        (Arithmetic.pow_nonneg_direct (natCast_pos (Nat.zero_lt_succ K)).le (2 * K))
      exact (hmono.trans hpre).trans hmul
  | inr hge =>
      let d := N - 2 * K
      have hNd : 2 * K + d = N := Nat.add_sub_of_le hge
      rw [← hNd] at hmono ⊢
      have hpre := realTruncExp_prefix_le K (2 * K) (Nat.le_refl _)
      have htail := realTruncExp_tail_le K d
      have hpow0 : (0 : Rational) ≤ (1 / 2 : Rational) ^ d := Arithmetic.pow_nonneg_direct (by decide +kernel) d
      have honeSub : 1 - (1 / 2 : Rational) ^ d ≤ 2 := by
        have h1 := Arithmetic.sub_le_sub_left_direct hpow0 1
        have h2 : (1 : Rational) - 0 ≤ 2 := by decide +kernel
        exact h1.trans h2
      have htail2 : realTruncExp (K : Rational) (2 * K + d) - realTruncExp (K : Rational) (2 * K) ≤
          2 * (((K + 1 : Nat) : Rational) ^ (2 * K)) := by
        have hmul := Arithmetic.mul_le_mul_of_nonneg_left_direct honeSub
          (Arithmetic.pow_nonneg_direct (natCast_pos (Nat.zero_lt_succ K)).le (2 * K))
        calc
          _ ≤ (((K + 1 : Nat) : Rational) ^ (2 * K)) * (1 - (1 / 2 : Rational) ^ d) := htail
          _ ≤ (((K + 1 : Nat) : Rational) ^ (2 * K)) * 2 := hmul
          _ = 2 * (((K + 1 : Nat) : Rational) ^ (2 * K)) := by ring1
      have hsum := Arithmetic.add_le_add_direct hpre htail2
      have hlhs : realTruncExp (K : Rational) (2 * K) +
            (realTruncExp (K : Rational) (2 * K + d) - realTruncExp (K : Rational) (2 * K)) =
          realTruncExp (K : Rational) (2 * K + d) := by ring1
      have hrhs : ((2 * K + 1 : Nat) : Rational) * ((K + 1 : Nat) : Rational) ^ (2 * K) +
            2 * ((K + 1 : Nat) : Rational) ^ (2 * K) = expBound K := by
        unfold expBound
        rw [Nat.cast_succ (2 * K + 2), Nat.cast_succ (2 * K + 1)]
        ring1
      rw [hlhs, hrhs] at hsum
      exact hmono.trans hsum

/-- Uniform disk bound: if `‖z‖² ≤ K²`, then `‖truncatedExp z N‖² ≤ (expBound K)²` for all `N`. -/
theorem truncatedExp_normSq_le_expBound {z : Canonical} {K : Nat}
    (hz : normSq z ≤ (K : Rational) ^ 2) (N : Nat) :
    normSq (truncatedExp z N) ≤ (expBound K) ^ 2 := by
  have h1 := truncatedExp_normSq_le_realTruncExp (natCast_le (Nat.zero_le K)) hz N
  have h2 := realTruncExp_le_expBound (natCast_le (Nat.zero_le K)) (Basic.le_refl (K : Rational)) N
  exact h1.trans (Arithmetic.pow_le_pow_direct (realTruncExp_nonneg (natCast_le (Nat.zero_le K)) N) h2 2)

/-! ## Forward Taylor polynomials and Cauchy/Lipschitz integral bounds -/

/-- Forward Taylor monomial polynomial `t^k / k!`. -/
@[expose] def fwdTaylorTermPoly (k : Nat) : CoefficientPolynomial :=
  Arithmetic.scale (invFactorialG k) (polyPowG ⟨[0, 1]⟩ k)

/-- Forward truncated exponential polynomial `∑_{k=0}^N t^k / k!`. -/
@[expose] def fwdTruncatedExpPoly : Nat → CoefficientPolynomial
  | 0 => ⟨[1]⟩
  | N + 1 => Arithmetic.add (fwdTruncatedExpPoly N) (fwdTaylorTermPoly (N + 1))

/-- Evaluation of `fwdTaylorTermPoly k` at `t` equals `taylorTerm t k`. -/
theorem eval_fwdTaylorTermPoly (k : Nat) (t : Canonical) :
    Evaluation.eval (fwdTaylorTermPoly k) t = taylorTerm t k := by
  unfold fwdTaylorTermPoly taylorTerm invFactorialG
  rw [Evaluation.eval_scale, Hermite.eval_polyPowG]
  have hlin : Evaluation.eval ⟨[0, 1]⟩ t = t := by
    change (0 : Canonical) + t * (1 + t * 0) = t
    ring1
  rw [hlin]
  apply Basic.Canonical.ext
  · change (1 / (factorial k : Rational)) * (t ^ k).re - 0 * (t ^ k).im =
      (1 / (factorial k : Rational)) * (t ^ k).re
    ring1
  · change (1 / (factorial k : Rational)) * (t ^ k).im + 0 * (t ^ k).re =
      (1 / (factorial k : Rational)) * (t ^ k).im
    ring1

/-- Evaluation of `fwdTruncatedExpPoly N` at `t` equals `truncatedExp t N`. -/
theorem eval_fwdTruncatedExpPoly :
    ∀ (N : Nat) (t : Canonical), Evaluation.eval (fwdTruncatedExpPoly N) t = truncatedExp t N
  | 0, t => by
      change (1 : Canonical) + t * 0 = 1
      ring1
  | N + 1, t => by
      change Evaluation.eval (Arithmetic.add (fwdTruncatedExpPoly N) (fwdTaylorTermPoly (N + 1))) t =
        truncatedExp t N + taylorTerm t (N + 1)
      rw [Evaluation.eval_add, eval_fwdTruncatedExpPoly N t, eval_fwdTaylorTermPoly (N + 1) t]

private theorem coefficient_mul_congr {p1 p2 q1 q2 : CoefficientPolynomial}
    (hp : Coefficient.CoefficientwiseEqual p1 p2)
    (hq : Coefficient.CoefficientwiseEqual q1 q2) :
    Coefficient.CoefficientwiseEqual (Arithmetic.mul p1 q1) (Arithmetic.mul p2 q2) := by
  intro d
  rw [Arithmetic.coefficient_mul, Arithmetic.coefficient_mul]
  apply Prefix.prefixSum_congr
  intro i _
  rw [hp i, hq (d - i)]

private theorem prefixSum_scale_left (c : Canonical) :
    ∀ (n : Nat) (f : Nat → Canonical),
      Prefix.prefixSum n (fun i => c * f i) = c * Prefix.prefixSum n f
  | 0, _ => by change (0 : Canonical) = c * 0; ring1
  | n + 1, f => by
      rw [Prefix.prefixSum_succ, Prefix.prefixSum_succ,
        prefixSum_scale_left c n (fun index => f (index + 1))]
      ring1

private theorem prefixSum_eq_zero :
    ∀ (n : Nat) (f : Nat → Canonical), (∀ i, i < n → f i = 0) → Prefix.prefixSum n f = 0
  | 0, _, _ => rfl
  | n + 1, f, hf => by
      rw [Prefix.prefixSum_succ, hf 0 (Nat.zero_lt_succ n),
        prefixSum_eq_zero n (fun i => f (i + 1)) (fun i hi => hf (i + 1) (Nat.succ_lt_succ hi))]
      ring1

private theorem coefficient_mul_one_left (p : CoefficientPolynomial) (i : Nat) :
    Coefficient.coefficient (Arithmetic.mul ⟨[1]⟩ p) i = Coefficient.coefficient p i := by
  rw [Arithmetic.coefficient_mul, Prefix.prefixSum_succ]
  have htail : Prefix.prefixSum i (fun j =>
      Coefficient.coefficient ⟨[1]⟩ (j + 1) * Coefficient.coefficient p (i - (j + 1))) = 0 := by
    apply prefixSum_eq_zero
    intro j _
    change (0 : Canonical) * _ = 0
    ring1
  rw [htail]
  change (1 : Canonical) * Coefficient.coefficient p i + 0 = Coefficient.coefficient p i
  ring1

private theorem derivative_polyPowG_lin :
    ∀ (k : Nat),
      Coefficient.CoefficientwiseEqual
        (Derivative.derivative (polyPowG ⟨[0, 1]⟩ (k + 1)))
        (Arithmetic.scale ((k + 1 : Nat) : Canonical) (polyPowG ⟨[0, 1]⟩ k))
  | 0 => by
      intro d
      change Coefficient.coefficient
        (Derivative.derivative (Arithmetic.mul ⟨[1]⟩ ⟨[0, 1]⟩)) d =
        Coefficient.coefficient (Arithmetic.scale ((1 : Nat) : Canonical) ⟨[1]⟩) d
      rw [Derivative.derivative_mul, Arithmetic.coefficient_add, Arithmetic.coefficient_scale]
      have hd1 : Coefficient.CoefficientwiseEqual (Derivative.derivative ⟨[1]⟩) ⟨[]⟩ := by
        intro j
        rw [Derivative.coefficient_derivative]
        cases j with
        | zero => change ((1 : Nat) : Canonical) * (0 : Canonical) = 0; ring1
        | succ n => change ((n + 2 : Nat) : Canonical) * (0 : Canonical) = 0; ring1
      have hlin : Coefficient.CoefficientwiseEqual (Derivative.derivative ⟨[0, 1]⟩) ⟨[1]⟩ := by
        intro j
        rw [Derivative.coefficient_derivative]
        cases j with
        | zero => change ((1 : Nat) : Canonical) * (1 : Canonical) = 1; ring1
        | succ n => change ((n + 2 : Nat) : Canonical) * (0 : Canonical) = 0; ring1
      have h0 : Coefficient.coefficient (Arithmetic.mul (Derivative.derivative ⟨[1]⟩) ⟨[0, 1]⟩) d = 0 := by
        rw [coefficient_mul_congr hd1 (fun _ => rfl) d]
        rfl
      have h1 : Coefficient.coefficient (Arithmetic.mul ⟨[1]⟩ (Derivative.derivative ⟨[0, 1]⟩)) d =
          Coefficient.coefficient ⟨[1]⟩ d := by
        rw [coefficient_mul_congr (fun _ => rfl) hlin d]
        exact coefficient_mul_one_left ⟨[1]⟩ d
      rw [h0, h1]
      change (0 : Canonical) + Coefficient.coefficient ⟨[1]⟩ d =
        ((1 : Nat) : Canonical) * Coefficient.coefficient ⟨[1]⟩ d
      ring1
  | k + 1 => by
      intro d
      change Coefficient.coefficient
        (Derivative.derivative (Arithmetic.mul (polyPowG ⟨[0, 1]⟩ (k + 1)) ⟨[0, 1]⟩)) d =
        Coefficient.coefficient
          (Arithmetic.scale ((k + 2 : Nat) : Canonical) (polyPowG ⟨[0, 1]⟩ (k + 1))) d
      have ih := derivative_polyPowG_lin k
      have hlin : Coefficient.CoefficientwiseEqual (Derivative.derivative ⟨[0, 1]⟩) ⟨[1]⟩ := by
        intro j
        rw [Derivative.coefficient_derivative]
        cases j with
        | zero => change ((1 : Nat) : Canonical) * (1 : Canonical) = 1; ring1
        | succ n => change ((n + 2 : Nat) : Canonical) * (0 : Canonical) = 0; ring1
      have hmulOne : ∀ p : CoefficientPolynomial,
          Coefficient.CoefficientwiseEqual (Arithmetic.mul p ⟨[1]⟩) p := by
        intro p i
        rw [Arithmetic.coefficient_mul_comm p ⟨[1]⟩ i]
        exact coefficient_mul_one_left p i
      have hscaleMul : ∀ (c : Canonical) (p q : CoefficientPolynomial),
          Coefficient.CoefficientwiseEqual (Arithmetic.mul (Arithmetic.scale c p) q)
            (Arithmetic.scale c (Arithmetic.mul p q)) := by
        intro c p q i
        rw [Arithmetic.coefficient_mul, Arithmetic.coefficient_scale, Arithmetic.coefficient_mul]
        have hstep : Prefix.prefixSum (i + 1)
            (fun j => Coefficient.coefficient (Arithmetic.scale c p) j * Coefficient.coefficient q (i - j)) =
            Prefix.prefixSum (i + 1)
              (fun j => c * (Coefficient.coefficient p j * Coefficient.coefficient q (i - j))) := by
          apply Prefix.prefixSum_congr
          intro j _
          rw [Arithmetic.coefficient_scale]
          ring1
        rw [hstep, prefixSum_scale_left]
      rw [Derivative.derivative_mul, Arithmetic.coefficient_add,
        coefficient_mul_congr ih (fun _ => rfl) d,
        hscaleMul ((k + 1 : Nat) : Canonical) (polyPowG ⟨[0, 1]⟩ k) ⟨[0, 1]⟩ d,
        Arithmetic.coefficient_scale,
        coefficient_mul_congr (fun _ => rfl) hlin d,
        hmulOne (polyPowG ⟨[0, 1]⟩ (k + 1)) d,
        Arithmetic.coefficient_scale]
      change ((k + 1 : Nat) : Canonical) * Coefficient.coefficient (polyPowG ⟨[0, 1]⟩ (k + 1)) d +
          Coefficient.coefficient (polyPowG ⟨[0, 1]⟩ (k + 1)) d =
        ((k + 2 : Nat) : Canonical) * Coefficient.coefficient (polyPowG ⟨[0, 1]⟩ (k + 1)) d
      have hcast : ((k + 2 : Nat) : Canonical) = ((k + 1 : Nat) : Canonical) + 1 := by
        rw [Nat.cast_succ]
      rw [hcast]
      ring1

/-- Exact derivative of `fwdTaylorTermPoly (k + 1)` is `fwdTaylorTermPoly k`. -/
theorem derivative_fwdTaylorTermPoly (k : Nat) :
    Coefficient.CoefficientwiseEqual
      (Derivative.derivative (fwdTaylorTermPoly (k + 1)))
      (fwdTaylorTermPoly k) := by
  intro d
  unfold fwdTaylorTermPoly
  rw [Derivative.derivative_scale, Arithmetic.coefficient_scale,
    derivative_polyPowG_lin k d, Arithmetic.coefficient_scale, Arithmetic.coefficient_scale]
  have hfac : invFactorialG (k + 1) * ((k + 1 : Nat) : Canonical) = invFactorialG k := by
    unfold invFactorialG
    rw [factorial_succ, NatCast.mul]
    have hkNe : ((k + 1 : Nat) : Rational) ≠ 0 := (natCast_pos (Nat.zero_lt_succ k)).ne'
    have hrat : (1 / ((factorial k : Rational) * ((k + 1 : Nat) : Rational))) *
        ((k + 1 : Nat) : Rational) = 1 / (factorial k : Rational) := by
      rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
        Fraction.Field.one_mul, Fraction.Field.one_mul, Fraction.Field.inv_mul_direct]
      calc
        ((factorial k : Rational)⁻¹ * ((k + 1 : Nat) : Rational)⁻¹) * ((k + 1 : Nat) : Rational)
            = (factorial k : Rational)⁻¹ * (((k + 1 : Nat) : Rational)⁻¹ * ((k + 1 : Nat) : Rational)) := by
                ring1
        _ = (factorial k : Rational)⁻¹ * 1 := by rw [Fraction.Field.inv_mul_cancel _ hkNe]
        _ = (factorial k : Rational)⁻¹ := by ring1
    have hcast : ((k + 1 : Nat) : Canonical) = realPoint ((k + 1 : Nat) : Rational) := by
      induction (k + 1) with
      | zero => rfl
      | succ n ihn =>
          rw [Nat.cast_succ, Nat.cast_succ, ihn]
          apply Basic.Canonical.ext
          · rfl
          · change (0 : Rational) + 0 = 0
            ring1
    rw [hcast]
    apply Basic.Canonical.ext
    · change (1 / ((factorial k : Rational) * ((k + 1 : Nat) : Rational))) * ((k + 1 : Nat) : Rational) - 0 * 0 =
        1 / (factorial k : Rational)
      rw [← hrat]
      ring1
    · change _ * 0 + 0 * _ = 0
      ring1
  calc
    invFactorialG (k + 1) *
        (((k + 1 : Nat) : Canonical) * Coefficient.coefficient (polyPowG ⟨[0, 1]⟩ k) d)
        = (invFactorialG (k + 1) * ((k + 1 : Nat) : Canonical)) *
            Coefficient.coefficient (polyPowG ⟨[0, 1]⟩ k) d := by ring1
    _ = invFactorialG k * Coefficient.coefficient (polyPowG ⟨[0, 1]⟩ k) d := by
          rw [hfac]

/-- Exact derivative of `fwdTruncatedExpPoly (N + 1)` is `fwdTruncatedExpPoly N`. -/
theorem derivative_fwdTruncatedExpPoly :
    ∀ N : Nat,
      Coefficient.CoefficientwiseEqual
        (Derivative.derivative (fwdTruncatedExpPoly (N + 1)))
        (fwdTruncatedExpPoly N)
  | 0 => by
      intro d
      change Coefficient.coefficient (Derivative.derivative (Arithmetic.add ⟨[1]⟩ (fwdTaylorTermPoly 1))) d = _
      rw [Derivative.derivative_add, Arithmetic.coefficient_add, derivative_fwdTaylorTermPoly 0 d]
      have hd1 : Coefficient.coefficient (Derivative.derivative ⟨[1]⟩) d = 0 := by
        rw [Derivative.coefficient_derivative]
        cases d with
        | zero => change ((1 : Nat) : Canonical) * (0 : Canonical) = 0; ring1
        | succ n => change ((n + 2 : Nat) : Canonical) * (0 : Canonical) = 0; ring1
      rw [hd1]
      change (0 : Canonical) + Coefficient.coefficient (Arithmetic.scale (invFactorialG 0) ⟨[1]⟩) d =
        Coefficient.coefficient ⟨[1]⟩ d
      rw [Arithmetic.coefficient_scale]
      have h1 : invFactorialG 0 = 1 := by decide +kernel
      rw [h1]
      ring1
  | N + 1 => by
      intro d
      change Coefficient.coefficient
        (Derivative.derivative (Arithmetic.add (fwdTruncatedExpPoly (N + 1)) (fwdTaylorTermPoly (N + 2)))) d =
        Coefficient.coefficient (Arithmetic.add (fwdTruncatedExpPoly N) (fwdTaylorTermPoly (N + 1))) d
      rw [Derivative.derivative_add, Arithmetic.coefficient_add, Arithmetic.coefficient_add,
        derivative_fwdTruncatedExpPoly N d, derivative_fwdTaylorTermPoly (N + 1) d]

private theorem truncatedExp_zero_arg : ∀ N : Nat, truncatedExp 0 N = 1
  | 0 => rfl
  | N + 1 => by
      change truncatedExp 0 N +
        Scale.scale (1 / (factorial (N + 1) : Rational)) ((0 : Canonical) ^ (N + 1)) = 1
      rw [truncatedExp_zero_arg N, pow_succ, Basic.mul_zero]
      apply Basic.Canonical.ext
      · change (1 : Rational) + (1 / (factorial (N + 1) : Rational)) * 0 = 1
        ring1
      · change (0 : Rational) + (1 / (factorial (N + 1) : Rational)) * 0 = 0
        ring1

/-- Exact polynomial Cauchy-product identity:
`T_{N+1}(z) * T_{N+1}(w) - T_{N+1}(z + w)` expressed as a definite integral over `[0, w]`. -/
theorem truncatedExp_mul_sub_add_eq_integral (z w : Canonical) (N : Nat) :
    truncatedExp z (N + 1) * truncatedExp w (N + 1) - truncatedExp (z + w) (N + 1) =
      Integral.definiteIntegral
          (Arithmetic.mul (revTaylorTermPoly (z + w) (N + 1)) (fwdTruncatedExpPoly (N + 1))) 0 w -
        Integral.definiteIntegral
          (Arithmetic.mul (revTruncatedExpPoly (z + w) (N + 1)) (fwdTaylorTermPoly (N + 1))) 0 w := by
  let E := revTruncatedExpPoly (z + w) (N + 1)
  let F := fwdTruncatedExpPoly (N + 1)
  let P := Arithmetic.mul E F
  have hftc := Integral.definiteIntegral_derivative P 0 w
  have hPw : Evaluation.eval P w = truncatedExp z (N + 1) * truncatedExp w (N + 1) := by
    change Evaluation.eval (Arithmetic.mul E F) w = _
    rw [Evaluation.eval_mul, Hermite.eval_revTruncatedExpPoly, eval_fwdTruncatedExpPoly]
    have hsub : (z + w) - w = z := by ring1
    rw [hsub]
  have hP0 : Evaluation.eval P 0 = truncatedExp (z + w) (N + 1) := by
    change Evaluation.eval (Arithmetic.mul E F) 0 = _
    rw [Evaluation.eval_mul, Hermite.eval_revTruncatedExpPoly, eval_fwdTruncatedExpPoly]
    have hsub : (z + w) - 0 = z + w := by ring1
    rw [hsub, truncatedExp_zero_arg]
    ring1
  have hderiv : Coefficient.CoefficientwiseEqual (Derivative.derivative P)
      (Arithmetic.add
        (Arithmetic.mul (revTaylorTermPoly (z + w) (N + 1)) F)
        (Arithmetic.scale (-1) (Arithmetic.mul E (fwdTaylorTermPoly (N + 1))))) := by
    intro d
    change Coefficient.coefficient (Derivative.derivative (Arithmetic.mul E F)) d = _
    rw [Derivative.derivative_mul, Arithmetic.coefficient_add]
    have hE' : Coefficient.coefficient (Arithmetic.mul (Derivative.derivative E) F) d =
        -Coefficient.coefficient (Arithmetic.mul (revTruncatedExpPoly (z + w) N) F) d := by
      rw [Arithmetic.coefficient_mul, Arithmetic.coefficient_mul]
      have hneg := prefixSum_scale_left (-1) (d + 1)
        (fun i => Coefficient.coefficient (revTruncatedExpPoly (z + w) N) i *
          Coefficient.coefficient F (d - i))
      have hgoal :
          Prefix.prefixSum (d + 1) (fun i =>
            Coefficient.coefficient (Derivative.derivative E) i * Coefficient.coefficient F (d - i)) =
          Prefix.prefixSum (d + 1) (fun i =>
            (-1 : Canonical) * (Coefficient.coefficient (revTruncatedExpPoly (z + w) N) i *
              Coefficient.coefficient F (d - i))) := by
        apply Prefix.prefixSum_congr
        intro i _
        rw [Hermite.derivative_revTruncatedExpPoly (z + w) N i, Arithmetic.coefficient_scale]
        ring1
      rw [hgoal, hneg]
      ring1
    have hF' : Coefficient.coefficient (Arithmetic.mul E (Derivative.derivative F)) d =
        Coefficient.coefficient (Arithmetic.mul E (fwdTruncatedExpPoly N)) d :=
      coefficient_mul_congr (fun _ => rfl) (derivative_fwdTruncatedExpPoly N) d
    have hEsplit : Coefficient.coefficient (Arithmetic.mul E F) d =
        Coefficient.coefficient (Arithmetic.mul (revTruncatedExpPoly (z + w) N) F) d +
        Coefficient.coefficient (Arithmetic.mul (revTaylorTermPoly (z + w) (N + 1)) F) d :=
      Arithmetic.coefficient_mul_add_left (revTruncatedExpPoly (z + w) N)
        (revTaylorTermPoly (z + w) (N + 1)) F d
    have hFsplit : Coefficient.coefficient (Arithmetic.mul E F) d =
        Coefficient.coefficient (Arithmetic.mul E (fwdTruncatedExpPoly N)) d +
        Coefficient.coefficient (Arithmetic.mul E (fwdTaylorTermPoly (N + 1))) d :=
      Arithmetic.coefficient_mul_add_right E (fwdTruncatedExpPoly N) (fwdTaylorTermPoly (N + 1)) d
    rw [hE', hF', Arithmetic.coefficient_add, Arithmetic.coefficient_scale]
    have h1 : Coefficient.coefficient (Arithmetic.mul (revTruncatedExpPoly (z + w) N) F) d =
        Coefficient.coefficient (Arithmetic.mul E F) d -
          Coefficient.coefficient (Arithmetic.mul (revTaylorTermPoly (z + w) (N + 1)) F) d := by
      rw [hEsplit]; ring1
    have h2 : Coefficient.coefficient (Arithmetic.mul E (fwdTruncatedExpPoly N)) d =
        Coefficient.coefficient (Arithmetic.mul E F) d -
          Coefficient.coefficient (Arithmetic.mul E (fwdTaylorTermPoly (N + 1))) d := by
      rw [hFsplit]; ring1
    rw [h1, h2]
    ring1
  have hint := Integral.definiteIntegral_eq_of_coefficientwise hderiv 0 w
  rw [hftc, hPw, hP0] at hint
  rw [Integral.definiteIntegral_add, Integral.definiteIntegral_scale] at hint
  calc
    truncatedExp z (N + 1) * truncatedExp w (N + 1) - truncatedExp (z + w) (N + 1)
        = Integral.definiteIntegral (Arithmetic.mul (revTaylorTermPoly (z + w) (N + 1)) F) 0 w +
          (-1) * Integral.definiteIntegral (Arithmetic.mul E (fwdTaylorTermPoly (N + 1))) 0 w := hint
    _ = _ := by ring1

/-- Global quantitative Cauchy-product bound for `truncatedExp`:
if `‖z‖² ≤ Kz²` and `‖w‖² ≤ Kw²`, then `‖T_{N+1}(z) T_{N+1}(w) - T_{N+1}(z + w)‖²` is bounded by
`(Kw * ((Kz + Kw)^(N+1)/(N+1)! * E(Kw) + E(Kz + Kw) * Kw^(N+1)/(N+1)!))²`. -/
theorem truncatedExp_mul_sub_add_normSq_le {z w : Canonical} {Kz Kw : Nat}
    (hz : normSq z ≤ (Kz : Rational) ^ 2) (hw : normSq w ≤ (Kw : Rational) ^ 2) (N : Nat) :
    normSq (truncatedExp z (N + 1) * truncatedExp w (N + 1) - truncatedExp (z + w) (N + 1)) ≤
      ((Kw : Rational) *
        ((((Kz + Kw : Nat) : Rational) ^ (N + 1) / (factorial (N + 1) : Rational)) * expBound Kw +
          expBound (Kz + Kw) * ((Kw : Rational) ^ (N + 1) / (factorial (N + 1) : Rational)))) ^ 2 := by
  rw [truncatedExp_mul_sub_add_eq_integral z w N,
    Hermite.definiteIntegral_zero_eq_mul_unit w,
    Hermite.definiteIntegral_zero_eq_mul_unit w]
  have hfacW :
      w * Integral.definiteIntegral
          (substScale w (Arithmetic.mul (revTaylorTermPoly (z + w) (N + 1)) (fwdTruncatedExpPoly (N + 1)))) 0 1 -
        w * Integral.definiteIntegral
          (substScale w (Arithmetic.mul (revTruncatedExpPoly (z + w) (N + 1)) (fwdTaylorTermPoly (N + 1)))) 0 1 =
      w * (Integral.definiteIntegral
            (substScale w (Arithmetic.mul (revTaylorTermPoly (z + w) (N + 1)) (fwdTruncatedExpPoly (N + 1)))) 0 1 -
          Integral.definiteIntegral
            (substScale w (Arithmetic.mul (revTruncatedExpPoly (z + w) (N + 1)) (fwdTaylorTermPoly (N + 1)))) 0 1) := by
    ring1
  rw [hfacW, Norm.Basic.normSq_mul]
  let B1 : Rational := (((Kz + Kw : Nat) : Rational) ^ (N + 1) / (factorial (N + 1) : Rational)) * expBound Kw
  let B2 : Rational := expBound (Kz + Kw) * ((Kw : Rational) ^ (N + 1) / (factorial (N + 1) : Rational))
  have hB1 : 0 ≤ B1 :=
    Arithmetic.mul_nonneg_direct
      (Field.div_nonneg_direct (Arithmetic.pow_nonneg_direct (natCast_le (Nat.zero_le _)) (N + 1))
        (natCast_pos (factorial_pos (N + 1))).le)
      (expBound_pos Kw).le
  have hB2 : 0 ≤ B2 :=
    Arithmetic.mul_nonneg_direct (expBound_pos (Kz + Kw)).le
      (Field.div_nonneg_direct (Arithmetic.pow_nonneg_direct (natCast_le (Nat.zero_le Kw)) (N + 1))
        (natCast_pos (factorial_pos (N + 1))).le)
  have huBound : ∀ u : Rational, 0 ≤ u → u ≤ 1 →
      normSq (w * realPoint u) ≤ (Kw : Rational) ^ 2 ∧
      normSq ((z + w) - w * realPoint u) ≤ ((Kz + Kw : Nat) : Rational) ^ 2 := by
    intro u hu0 hu1
    have huSq : u ^ 2 ≤ 1 := by
      have h := Arithmetic.pow_le_pow_direct hu0 hu1 2
      have h1 : (1 : Rational) ^ 2 = 1 := by decide +kernel
      rw [h1] at h
      exact h
    have hwu : normSq (w * realPoint u) ≤ (Kw : Rational) ^ 2 := by
      rw [Norm.Basic.normSq_mul, RationalEmbedding.normSq_realPoint]
      have h1 := Arithmetic.mul_le_mul_direct hw huSq (Arithmetic.sq_nonneg_direct u)
        (Arithmetic.sq_nonneg_direct (Kw : Rational))
      calc
        normSq w * u ^ 2 ≤ (Kw : Rational) ^ 2 * 1 := h1
        _ = (Kw : Rational) ^ 2 := by ring1
    have h1sub0 : 0 ≤ 1 - u := Arithmetic.sub_nonneg_direct hu1
    have h1sub1 : 1 - u ≤ 1 := by
      have := Arithmetic.sub_le_sub_left_direct hu0 1
      calc
        1 - u ≤ 1 - 0 := this
        _ = 1 := by ring1
    have h1subSq : (1 - u) ^ 2 ≤ 1 := by
      have h := Arithmetic.pow_le_pow_direct h1sub0 h1sub1 2
      have h1 : (1 : Rational) ^ 2 = 1 := by decide +kernel
      rw [h1] at h
      exact h
    have hrem : normSq ((z + w) - w * realPoint u) ≤ ((Kz + Kw : Nat) : Rational) ^ 2 := by
      have hsplit : (z + w) - w * realPoint u = z + w * realPoint (1 - u) := by
        apply Basic.Canonical.ext
        · change (z.re + w.re) - (w.re * u - w.im * 0) = z.re + (w.re * (1 - u) - w.im * 0)
          ring1
        · change (z.im + w.im) - (w.re * 0 + w.im * u) = z.im + (w.re * 0 + w.im * (1 - u))
          ring1
      rw [hsplit]
      have hw1u : normSq (w * realPoint (1 - u)) ≤ (Kw : Rational) ^ 2 := by
        rw [Norm.Basic.normSq_mul, RationalEmbedding.normSq_realPoint]
        have h1 := Arithmetic.mul_le_mul_direct hw h1subSq (Arithmetic.sq_nonneg_direct (1 - u))
          (Arithmetic.sq_nonneg_direct (Kw : Rational))
        calc
          normSq w * (1 - u) ^ 2 ≤ (Kw : Rational) ^ 2 * 1 := h1
          _ = (Kw : Rational) ^ 2 := by ring1
      have hcomb := normSq_add_le_sq_nonneg (natCast_le (Nat.zero_le Kz)) (natCast_le (Nat.zero_le Kw)) hz hw1u
      rw [← NatCast.add Kz Kw] at hcomb
      exact hcomb
    exact ⟨hwu, hrem⟩
  have hInt1 : normSq (Integral.definiteIntegral
        (substScale w (Arithmetic.mul (revTaylorTermPoly (z + w) (N + 1)) (fwdTruncatedExpPoly (N + 1)))) 0 1) ≤
      B1 * B1 := by
    apply definiteIntegral_normSq_le_of_unit_bound _ B1 hB1
    intro u hu0 hu1
    have hub := huBound u hu0 hu1
    rw [Hermite.eval_substScale, Evaluation.eval_mul, Hermite.eval_revTaylorTermPoly,
      eval_fwdTruncatedExpPoly, Norm.Basic.normSq_mul]
    have hF : normSq (truncatedExp (w * realPoint u) (N + 1)) ≤ (expBound Kw) ^ 2 :=
      truncatedExp_normSq_le_expBound hub.1 (N + 1)
    have hT : normSq (taylorTerm ((z + w) - w * realPoint u) (N + 1)) ≤
        (((Kz + Kw : Nat) : Rational) ^ (N + 1) / (factorial (N + 1) : Rational)) ^ 2 := by
      unfold taylorTerm
      rw [Scale.normSq_scale, normSq_pow]
      have hpow := Arithmetic.pow_le_pow_direct (Norm.Basic.normSq_nonneg _) hub.2 (N + 1)
      have hmul := Arithmetic.mul_le_mul_of_nonneg_left_direct hpow
        (Arithmetic.sq_nonneg_direct (1 / (factorial (N + 1) : Rational)))
      have hrhs : (1 / (factorial (N + 1) : Rational)) ^ 2 * (((Kz + Kw : Nat) : Rational) ^ 2) ^ (N + 1) =
          (((Kz + Kw : Nat) : Rational) ^ (N + 1) / (factorial (N + 1) : Rational)) ^ 2 := by
        rw [rat_sq_pow ((Kz + Kw : Nat) : Rational) (N + 1),
          Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
        ring1
      rw [hrhs] at hmul
      exact hmul
    have hmul := Arithmetic.mul_le_mul_direct hT hF (Norm.Basic.normSq_nonneg _)
      (Arithmetic.sq_nonneg_direct _)
    have hB1sq : (((Kz + Kw : Nat) : Rational) ^ (N + 1) / (factorial (N + 1) : Rational)) ^ 2 *
        (expBound Kw) ^ 2 = B1 * B1 := by
      dsimp only [B1]
      ring1
    rw [hB1sq] at hmul
    exact hmul
  have hInt2 : normSq (Integral.definiteIntegral
        (substScale w (Arithmetic.mul (revTruncatedExpPoly (z + w) (N + 1)) (fwdTaylorTermPoly (N + 1)))) 0 1) ≤
      B2 * B2 := by
    apply definiteIntegral_normSq_le_of_unit_bound _ B2 hB2
    intro u hu0 hu1
    have hub := huBound u hu0 hu1
    rw [Hermite.eval_substScale, Evaluation.eval_mul, Hermite.eval_revTruncatedExpPoly,
      eval_fwdTaylorTermPoly, Norm.Basic.normSq_mul]
    have hE : normSq (truncatedExp ((z + w) - w * realPoint u) (N + 1)) ≤ (expBound (Kz + Kw)) ^ 2 :=
      truncatedExp_normSq_le_expBound hub.2 (N + 1)
    have hT : normSq (taylorTerm (w * realPoint u) (N + 1)) ≤
        ((Kw : Rational) ^ (N + 1) / (factorial (N + 1) : Rational)) ^ 2 := by
      unfold taylorTerm
      rw [Scale.normSq_scale, normSq_pow]
      have hpow := Arithmetic.pow_le_pow_direct (Norm.Basic.normSq_nonneg _) hub.1 (N + 1)
      have hmul := Arithmetic.mul_le_mul_of_nonneg_left_direct hpow
        (Arithmetic.sq_nonneg_direct (1 / (factorial (N + 1) : Rational)))
      have hrhs : (1 / (factorial (N + 1) : Rational)) ^ 2 * ((Kw : Rational) ^ 2) ^ (N + 1) =
          ((Kw : Rational) ^ (N + 1) / (factorial (N + 1) : Rational)) ^ 2 := by
        rw [rat_sq_pow (Kw : Rational) (N + 1),
          Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
        ring1
      rw [hrhs] at hmul
      exact hmul
    have hmul := Arithmetic.mul_le_mul_direct hE hT (Norm.Basic.normSq_nonneg _)
      (Arithmetic.sq_nonneg_direct _)
    have hB2sq : (expBound (Kz + Kw)) ^ 2 *
        ((Kw : Rational) ^ (N + 1) / (factorial (N + 1) : Rational)) ^ 2 = B2 * B2 := by
      dsimp only [B2]
      ring1
    rw [hB2sq] at hmul
    exact hmul
  have hDiff : normSq (Integral.definiteIntegral
          (substScale w (Arithmetic.mul (revTaylorTermPoly (z + w) (N + 1)) (fwdTruncatedExpPoly (N + 1)))) 0 1 -
        Integral.definiteIntegral
          (substScale w (Arithmetic.mul (revTruncatedExpPoly (z + w) (N + 1)) (fwdTaylorTermPoly (N + 1)))) 0 1) ≤
      (B1 + B2) ^ 2 := by
    have hsub : ∀ x y : Canonical, x - y = x + (-y) := fun x y => by ring1
    rw [hsub]
    have hInt1' : normSq (Integral.definiteIntegral
          (substScale w (Arithmetic.mul (revTaylorTermPoly (z + w) (N + 1)) (fwdTruncatedExpPoly (N + 1)))) 0 1) ≤
        B1 ^ 2 := by
      have hsq : B1 * B1 = B1 ^ 2 := by ring1
      rw [← hsq]; exact hInt1
    have hInt2' : normSq (-Integral.definiteIntegral
          (substScale w (Arithmetic.mul (revTruncatedExpPoly (z + w) (N + 1)) (fwdTaylorTermPoly (N + 1)))) 0 1) ≤
        B2 ^ 2 := by
      rw [Norm.Basic.normSq_neg]
      have hsq : B2 * B2 = B2 ^ 2 := by ring1
      rw [← hsq]; exact hInt2
    exact normSq_add_le_sq_nonneg hB1 hB2 hInt1' hInt2'
  have hmul := Arithmetic.mul_le_mul_direct hw hDiff (Norm.Basic.normSq_nonneg _)
    (Arithmetic.sq_nonneg_direct (Kw : Rational))
  have hrhs : (Kw : Rational) ^ 2 * (B1 + B2) ^ 2 = ((Kw : Rational) * (B1 + B2)) ^ 2 := by ring1
  rw [hrhs] at hmul
  exact hmul

private def powDiffQuot (z w : Canonical) : Nat → Canonical
  | 0 => 0
  | k + 1 => z ^ k + w * powDiffQuot z w k

private theorem pow_sub_eq_mul_powDiffQuot (z w : Canonical) :
    ∀ k : Nat, z ^ k - w ^ k = (z - w) * powDiffQuot z w k
  | 0 => by
      change (1 : Canonical) - 1 = (z - w) * 0
      ring1
  | k + 1 => by
      change z ^ (k + 1) - w ^ (k + 1) = (z - w) * (z ^ k + w * powDiffQuot z w k)
      rw [pow_succ, pow_succ]
      have ih := pow_sub_eq_mul_powDiffQuot z w k
      calc
        z ^ k * z - w ^ k * w = (z - w) * z ^ k + w * (z ^ k - w ^ k) := by ring1
        _ = (z - w) * z ^ k + w * ((z - w) * powDiffQuot z w k) := by rw [ih]
        _ = (z - w) * (z ^ k + w * powDiffQuot z w k) := by ring1

private theorem normSq_powDiffQuot_le {z w : Canonical} {K : Nat}
    (hz : normSq z ≤ (K : Rational) ^ 2) (hw : normSq w ≤ (K : Rational) ^ 2) :
    ∀ k : Nat, normSq (powDiffQuot z w (k + 1)) ≤ (((k + 1 : Nat) : Rational) * (K : Rational) ^ k) ^ 2
  | 0 => by
      change normSq ((1 : Canonical) + w * 0) ≤ (((1 : Nat) : Rational) * (K : Rational) ^ 0) ^ 2
      have h1 : (1 : Canonical) + w * 0 = 1 := by ring1
      rw [h1, Norm.Basic.normSq_one, pow_zero]
      decide +kernel
  | k + 1 => by
      change normSq (z ^ (k + 1) + w * powDiffQuot z w (k + 1)) ≤
        (((k + 2 : Nat) : Rational) * (K : Rational) ^ (k + 1)) ^ 2
      have hzk : normSq (z ^ (k + 1)) ≤ ((K : Rational) ^ (k + 1)) ^ 2 := by
        rw [normSq_pow]
        have h1 := Arithmetic.pow_le_pow_direct (Norm.Basic.normSq_nonneg z) hz (k + 1)
        rw [rat_sq_pow (K : Rational) (k + 1)] at h1
        exact h1
      have hwq : normSq (w * powDiffQuot z w (k + 1)) ≤
          (((k + 1 : Nat) : Rational) * (K : Rational) ^ (k + 1)) ^ 2 := by
        rw [Norm.Basic.normSq_mul]
        have ih := normSq_powDiffQuot_le hz hw k
        have hmul := Arithmetic.mul_le_mul_direct hw ih (Norm.Basic.normSq_nonneg _)
          (Arithmetic.sq_nonneg_direct (K : Rational))
        have hrhs : (K : Rational) ^ 2 * (((k + 1 : Nat) : Rational) * (K : Rational) ^ k) ^ 2 =
            (((k + 1 : Nat) : Rational) * (K : Rational) ^ (k + 1)) ^ 2 := by
          rw [pow_succ]
          ring1
        rw [hrhs] at hmul
        exact hmul
      have hcomb := normSq_add_le_sq_nonneg
        (Arithmetic.pow_nonneg_direct (natCast_le (Nat.zero_le K)) (k + 1))
        (Arithmetic.mul_nonneg_direct (natCast_le (Nat.zero_le (k + 1)))
          (Arithmetic.pow_nonneg_direct (natCast_le (Nat.zero_le K)) (k + 1)))
        hzk hwq
      have hsum : (K : Rational) ^ (k + 1) + ((k + 1 : Nat) : Rational) * (K : Rational) ^ (k + 1) =
          ((k + 2 : Nat) : Rational) * (K : Rational) ^ (k + 1) := by
        rw [Nat.cast_succ (k + 1)]
        ring1
      rw [hsum] at hcomb
      exact hcomb

private def truncExpDiffQuot (z w : Canonical) : Nat → Canonical
  | 0 => 0
  | k + 1 =>
      truncExpDiffQuot z w k +
        Scale.scale (1 / (factorial (k + 1) : Rational)) (powDiffQuot z w (k + 1))

private theorem truncatedExp_sub_eq_mul_diffQuot (z w : Canonical) :
    ∀ N : Nat, truncatedExp z N - truncatedExp w N = (z - w) * truncExpDiffQuot z w N
  | 0 => by
      rw [Taylor.Basic.truncatedExp_zero, Taylor.Basic.truncatedExp_zero]
      change (1 : Canonical) - 1 = (z - w) * 0
      ring1
  | k + 1 => by
      rw [Taylor.Basic.truncatedExp_succ, Taylor.Basic.truncatedExp_succ]
      change (truncatedExp z k + taylorTerm z (k + 1)) - (truncatedExp w k + taylorTerm w (k + 1)) =
        (z - w) * (truncExpDiffQuot z w k +
          Scale.scale (1 / (factorial (k + 1) : Rational)) (powDiffQuot z w (k + 1)))
      have ih := truncatedExp_sub_eq_mul_diffQuot z w k
      have hterm : taylorTerm z (k + 1) - taylorTerm w (k + 1) =
          (z - w) * Scale.scale (1 / (factorial (k + 1) : Rational)) (powDiffQuot z w (k + 1)) := by
        unfold taylorTerm
        have hsub : Scale.scale (1 / (factorial (k + 1) : Rational)) (z ^ (k + 1)) -
            Scale.scale (1 / (factorial (k + 1) : Rational)) (w ^ (k + 1)) =
            Scale.scale (1 / (factorial (k + 1) : Rational)) (z ^ (k + 1) - w ^ (k + 1)) := by
          apply Basic.Canonical.ext
          · change _ * _ - _ * _ = _ * (_ - _); ring1
          · change _ * _ - _ * _ = _ * (_ - _); ring1
        rw [hsub, pow_sub_eq_mul_powDiffQuot z w (k + 1)]
        apply Basic.Canonical.ext
        · change _ * ((z.re - w.re) * _ - (z.im - w.im) * _) =
            (z.re - w.re) * (_ * _) - (z.im - w.im) * (_ * _)
          ring1
        · change _ * ((z.re - w.re) * _ + (z.im - w.im) * _) =
            (z.re - w.re) * (_ * _) + (z.im - w.im) * (_ * _)
          ring1
      calc
        (truncatedExp z k + taylorTerm z (k + 1)) - (truncatedExp w k + taylorTerm w (k + 1))
            = (truncatedExp z k - truncatedExp w k) + (taylorTerm z (k + 1) - taylorTerm w (k + 1)) := by ring1
        _ = (z - w) * truncExpDiffQuot z w k +
              (z - w) * Scale.scale (1 / (factorial (k + 1) : Rational)) (powDiffQuot z w (k + 1)) := by
                rw [ih, hterm]
        _ = _ := by ring1

private theorem normSq_truncExpDiffQuot_le {z w : Canonical} {K : Nat}
    (hz : normSq z ≤ (K : Rational) ^ 2) (hw : normSq w ≤ (K : Rational) ^ 2) :
    ∀ N : Nat, normSq (truncExpDiffQuot z w (N + 1)) ≤ (realTruncExp (K : Rational) N) ^ 2
  | 0 => by
      change normSq (0 + Scale.scale (1 / (factorial 1 : Rational)) (powDiffQuot z w 1)) ≤ 1 ^ 2
      rw [Basic.zero_add, Scale.normSq_scale]
      have hq := normSq_powDiffQuot_le hz hw 0
      have h1 : (1 / (factorial 1 : Rational)) ^ 2 = 1 := by decide +kernel
      have hr : (((1 : Nat) : Rational) * (K : Rational) ^ 0) ^ 2 = 1 ^ 2 := by
        rw [pow_zero]
        decide +kernel
      rw [h1, hr] at *
      calc
        1 * normSq (powDiffQuot z w 1) = normSq (powDiffQuot z w 1) := by ring1
        _ ≤ 1 ^ 2 := hq
  | k + 1 => by
      change normSq (truncExpDiffQuot z w (k + 1) +
          Scale.scale (1 / (factorial (k + 2) : Rational)) (powDiffQuot z w (k + 2))) ≤
        (realTruncExp (K : Rational) k + (K : Rational) ^ (k + 1) / (factorial (k + 1) : Rational)) ^ 2
      have ih := normSq_truncExpDiffQuot_le hz hw k
      have hq := normSq_powDiffQuot_le hz hw (k + 1)
      have hterm : normSq (Scale.scale (1 / (factorial (k + 2) : Rational)) (powDiffQuot z w (k + 2))) ≤
          ((K : Rational) ^ (k + 1) / (factorial (k + 1) : Rational)) ^ 2 := by
        rw [Scale.normSq_scale]
        have hmul := Arithmetic.mul_le_mul_of_nonneg_left_direct hq
          (Arithmetic.sq_nonneg_direct (1 / (factorial (k + 2) : Rational)))
        have hsimp : (1 / (factorial (k + 2) : Rational)) ^ 2 *
              (((k + 2 : Nat) : Rational) * (K : Rational) ^ (k + 1)) ^ 2 =
            ((K : Rational) ^ (k + 1) / (factorial (k + 1) : Rational)) ^ 2 := by
          rw [factorial_succ (k + 1), NatCast.mul]
          have hk2Ne : ((k + 2 : Nat) : Rational) ≠ 0 := (natCast_pos (Nat.zero_lt_succ (k + 1))).ne'
          have hinv := Fraction.Field.inv_mul_cancel ((k + 2 : Nat) : Rational) hk2Ne
          rw [Fraction.Field.div_eq_mul_inv_direct 1, Fraction.Field.div_eq_mul_inv_direct ((K : Rational) ^ (k + 1)),
            Fraction.Field.one_mul, Fraction.Field.inv_mul_direct]
          calc
            ((factorial (k + 1) : Rational)⁻¹ * ((k + 2 : Nat) : Rational)⁻¹) ^ 2 *
                (((k + 2 : Nat) : Rational) * (K : Rational) ^ (k + 1)) ^ 2
                = ((factorial (k + 1) : Rational)⁻¹ * (K : Rational) ^ (k + 1)) ^ 2 *
                    (((k + 2 : Nat) : Rational)⁻¹ * ((k + 2 : Nat) : Rational)) ^ 2 := by ring1
            _ = ((factorial (k + 1) : Rational)⁻¹ * (K : Rational) ^ (k + 1)) ^ 2 * 1 ^ 2 := by rw [hinv]
            _ = ((K : Rational) ^ (k + 1) * (factorial (k + 1) : Rational)⁻¹) ^ 2 := by ring1
        rw [hsimp] at hmul
        exact hmul
      exact normSq_add_le_sq_nonneg
        (realTruncExp_nonneg (natCast_le (Nat.zero_le K)) k)
        (Field.div_nonneg_direct (Arithmetic.pow_nonneg_direct (natCast_le (Nat.zero_le K)) (k + 1))
          (natCast_pos (factorial_pos (k + 1))).le)
        ih hterm

/-- Global Lipschitz bound for `truncatedExp`:
if `‖z‖² ≤ K²` and `‖w‖² ≤ K²`, then for every `N`,
`‖truncatedExp z N - truncatedExp w N‖² ≤ (expBound K)² * ‖z - w‖²`. -/
theorem truncatedExp_sub_normSq_le {z w : Canonical} {K : Nat}
    (hz : normSq z ≤ (K : Rational) ^ 2) (hw : normSq w ≤ (K : Rational) ^ 2) (N : Nat) :
    normSq (truncatedExp z N - truncatedExp w N) ≤ (expBound K) ^ 2 * normSq (z - w) := by
  cases N with
  | zero =>
      rw [Taylor.Basic.truncatedExp_zero, Taylor.Basic.truncatedExp_zero]
      have h0 : (1 : Canonical) - 1 = 0 := by ring1
      rw [h0, Norm.Basic.normSq_zero]
      exact Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct _) (Norm.Basic.normSq_nonneg _)
  | succ N =>
      rw [truncatedExp_sub_eq_mul_diffQuot z w (N + 1), Norm.Basic.normSq_mul]
      have hq1 := normSq_truncExpDiffQuot_le hz hw N
      have hq2 := realTruncExp_le_expBound (natCast_le (Nat.zero_le K)) (Basic.le_refl (K : Rational)) N
      have hq : normSq (truncExpDiffQuot z w (N + 1)) ≤ (expBound K) ^ 2 :=
        hq1.trans (Arithmetic.pow_le_pow_direct (realTruncExp_nonneg (natCast_le (Nat.zero_le K)) N) hq2 2)
      have hmul := Arithmetic.mul_le_mul_of_nonneg_left_direct hq (Norm.Basic.normSq_nonneg (z - w))
      calc
        normSq (z - w) * normSq (truncExpDiffQuot z w (N + 1))
            ≤ normSq (z - w) * (expBound K) ^ 2 := hmul
        _ = (expBound K) ^ 2 * normSq (z - w) := by ring1

/-- Global asymptotic Cauchy-product agreement: for any `z, w : Canonical` and `ε > 0`,
there exists `N0` such that `‖T_N(z) * T_N(w) - T_N(z + w)‖² ≤ ε` for all `N ≥ N0`. -/
theorem exists_truncatedExp_mul_close (z w : Canonical) (ε : Rational) (hε : 0 < ε) :
    ∃ N0 : Nat, ∀ N : Nat, N0 ≤ N →
      normSq (truncatedExp z N * truncatedExp w N - truncatedExp (z + w) N) ≤ ε := by
  let Kz : Nat := Rounding.Floor.ceilNat (normSq z) + 1
  let Kw : Nat := Rounding.Floor.ceilNat (normSq w) + 1
  have hz : normSq z ≤ (Kz : Rational) ^ 2 := by
    have h1 := Rounding.Floor.le_natCast_ceilNat_of_nonneg (Norm.Basic.normSq_nonneg z)
    have h2 : ((Rounding.Floor.ceilNat (normSq z) : Nat) : Rational) ≤ (Kz : Rational) := natCast_le (Nat.le_succ _)
    have h3 : (1 : Rational) ≤ (Kz : Rational) := natCast_le (Nat.succ_le_succ (Nat.zero_le _))
    have hsq : (Kz : Rational) ≤ (Kz : Rational) ^ 2 := by
      have hKzPos : (0 : Rational) ≤ (Kz : Rational) :=
        (natCast_pos (Nat.zero_lt_succ (Rounding.Floor.ceilNat (normSq z)))).le
      have hmul := Arithmetic.mul_le_mul_of_nonneg_left_direct h3 hKzPos
      calc
        (Kz : Rational) = (Kz : Rational) * 1 := by ring1
        _ ≤ (Kz : Rational) * (Kz : Rational) := hmul
        _ = (Kz : Rational) ^ 2 := by ring1
    exact (h1.trans h2).trans hsq
  have hw : normSq w ≤ (Kw : Rational) ^ 2 := by
    have h1 := Rounding.Floor.le_natCast_ceilNat_of_nonneg (Norm.Basic.normSq_nonneg w)
    have h2 : ((Rounding.Floor.ceilNat (normSq w) : Nat) : Rational) ≤ (Kw : Rational) := natCast_le (Nat.le_succ _)
    have h3 : (1 : Rational) ≤ (Kw : Rational) := natCast_le (Nat.succ_le_succ (Nat.zero_le _))
    have hsq : (Kw : Rational) ≤ (Kw : Rational) ^ 2 := by
      have hKwPos : (0 : Rational) ≤ (Kw : Rational) :=
        (natCast_pos (Nat.zero_lt_succ (Rounding.Floor.ceilNat (normSq w)))).le
      have hmul := Arithmetic.mul_le_mul_of_nonneg_left_direct h3 hKwPos
      calc
        (Kw : Rational) = (Kw : Rational) * 1 := by ring1
        _ ≤ (Kw : Rational) * (Kw : Rational) := hmul
        _ = (Kw : Rational) ^ 2 := by ring1
    exact (h1.trans h2).trans hsq
  let C : Rational := (Kw : Rational) * (expBound Kw + expBound (Kz + Kw))
  have hCpos : 0 < C :=
    Arithmetic.mul_pos_direct (natCast_pos (Nat.zero_lt_succ _))
      (Arithmetic.add_pos_of_pos_of_nonneg_direct (expBound_pos Kw) (expBound_pos (Kz + Kw)).le)
  let η : Rational := min 1 ε / (C + 1)
  have hminPos : 0 < min (1 : Rational) ε := by
    cases Basic.le_total (1 : Rational) ε with
    | inl h1 =>
        rw [Basic.min_eq_left h1]
        decide +kernel
    | inr h2 =>
        rw [Basic.min_eq_right h2]
        exact hε
  have hC1pos : 0 < C + 1 :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct hCpos (by decide +kernel : (0 : Rational) ≤ 1)
  have hηPos : 0 < η := Field.div_pos_direct hminPos hC1pos
  obtain ⟨N0, hN0⟩ := exists_pow_div_factorial_le ((Kz + Kw : Nat) : Rational)
    (natCast_le (Nat.zero_le _)) η hηPos
  refine ⟨N0 + 1, ?_⟩
  intro N hN
  cases N with
  | zero => omega0
  | succ N =>
      have hge : N0 ≤ N + 1 := Nat.le_trans (Nat.le_succ N0) hN
      have hbound := truncatedExp_mul_sub_add_normSq_le hz hw N
      have hpow1 := hN0 (N + 1) hge
      have hKwLe : (Kw : Rational) ≤ ((Kz + Kw : Nat) : Rational) := natCast_le (Nat.le_add_left Kw Kz)
      have hpow2 : (Kw : Rational) ^ (N + 1) / (factorial (N + 1) : Rational) ≤ η := by
        have hfacPos : (0 : Rational) < (factorial (N + 1) : Rational) := natCast_pos (factorial_pos (N + 1))
        have hinvPos : (0 : Rational) ≤ ((factorial (N + 1) : Rational))⁻¹ := by
          have h := (Field.div_pos_direct (by decide +kernel : (0 : Rational) < 1) hfacPos).le
          rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.one_mul] at h
          exact h
        have h1 : (Kw : Rational) ^ (N + 1) / (factorial (N + 1) : Rational) ≤
            ((Kz + Kw : Nat) : Rational) ^ (N + 1) / (factorial (N + 1) : Rational) := by
          rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
          exact Arithmetic.mul_le_mul_of_nonneg_right_direct
            (Arithmetic.pow_le_pow_direct (natCast_le (Nat.zero_le Kw)) hKwLe (N + 1)) hinvPos
        exact h1.trans hpow1
      have hinner : (Kw : Rational) *
          ((((Kz + Kw : Nat) : Rational) ^ (N + 1) / (factorial (N + 1) : Rational)) * expBound Kw +
            expBound (Kz + Kw) * ((Kw : Rational) ^ (N + 1) / (factorial (N + 1) : Rational))) ≤
          C * η := by
        have h1 := Arithmetic.mul_le_mul_of_nonneg_right_direct hpow1 (expBound_pos Kw).le
        have h2 := Arithmetic.mul_le_mul_of_nonneg_left_direct hpow2 (expBound_pos (Kz + Kw)).le
        have hsum := Arithmetic.add_le_add_direct h1 h2
        have hmul := Arithmetic.mul_le_mul_of_nonneg_left_direct hsum (natCast_le (Nat.zero_le Kw))
        have hrhs : (Kw : Rational) * (η * expBound Kw + expBound (Kz + Kw) * η) = C * η := by
          dsimp only [C]
          ring1
        rw [hrhs] at hmul
        exact hmul
      have hCηLe : C * η ≤ min (1 : Rational) ε := by
        dsimp only [η]
        have hCle : C ≤ C + 1 := by
          have := Arithmetic.add_le_add_direct (Basic.le_refl C) (by decide +kernel : (0 : Rational) ≤ 1)
          calc
            C = C + 0 := by ring1
            _ ≤ C + 1 := this
        have hmul := Arithmetic.mul_le_mul_of_nonneg_right_direct hCle
          (Field.div_pos_direct hminPos hC1pos).le
        have hcancel : (C + 1) * (min (1 : Rational) ε / (C + 1)) = min (1 : Rational) ε := by
          rw [Fraction.Field.div_eq_mul_inv_direct]
          calc
            (C + 1) * (min (1 : Rational) ε * (C + 1)⁻¹)
                = min (1 : Rational) ε * ((C + 1) * (C + 1)⁻¹) := by ring1
            _ = min (1 : Rational) ε * 1 := by rw [Fraction.Field.mul_inv_cancel _ hC1pos.ne']
            _ = min (1 : Rational) ε := by ring1
        rw [hcancel] at hmul
        exact hmul
      have hinnerNonneg : 0 ≤ (Kw : Rational) *
          ((((Kz + Kw : Nat) : Rational) ^ (N + 1) / (factorial (N + 1) : Rational)) * expBound Kw +
            expBound (Kz + Kw) * ((Kw : Rational) ^ (N + 1) / (factorial (N + 1) : Rational))) := by
        have ht1 : 0 ≤ (((Kz + Kw : Nat) : Rational) ^ (N + 1) / (factorial (N + 1) : Rational)) * expBound Kw :=
          Arithmetic.mul_nonneg_direct
            (Field.div_nonneg_direct (Arithmetic.pow_nonneg_direct (natCast_le (Nat.zero_le _)) (N + 1))
              (natCast_pos (factorial_pos (N + 1))).le)
            (expBound_pos Kw).le
        have ht2 : 0 ≤ expBound (Kz + Kw) * ((Kw : Rational) ^ (N + 1) / (factorial (N + 1) : Rational)) :=
          Arithmetic.mul_nonneg_direct (expBound_pos (Kz + Kw)).le
            (Field.div_nonneg_direct (Arithmetic.pow_nonneg_direct (natCast_le (Nat.zero_le Kw)) (N + 1))
              (natCast_pos (factorial_pos (N + 1))).le)
        have hsum : 0 ≤ (((Kz + Kw : Nat) : Rational) ^ (N + 1) / (factorial (N + 1) : Rational)) * expBound Kw +
            expBound (Kz + Kw) * ((Kw : Rational) ^ (N + 1) / (factorial (N + 1) : Rational)) := by
          have := Arithmetic.add_le_add_direct ht1 ht2
          calc
            (0 : Rational) = 0 + 0 := by ring1
            _ ≤ _ := this
        exact Arithmetic.mul_nonneg_direct (natCast_le (Nat.zero_le Kw)) hsum
      have hsq1 : ((Kw : Rational) *
          ((((Kz + Kw : Nat) : Rational) ^ (N + 1) / (factorial (N + 1) : Rational)) * expBound Kw +
            expBound (Kz + Kw) * ((Kw : Rational) ^ (N + 1) / (factorial (N + 1) : Rational)))) ^ 2 ≤
          (min (1 : Rational) ε) ^ 2 :=
        Arithmetic.pow_le_pow_direct hinnerNonneg (hinner.trans hCηLe) 2
      have hminSq : (min (1 : Rational) ε) ^ 2 ≤ ε := by
        have hle1 : min (1 : Rational) ε ≤ 1 := Basic.min_le_left 1 ε
        have hleε : min (1 : Rational) ε ≤ ε := Basic.min_le_right 1 ε
        have hmul := Arithmetic.mul_le_mul_of_nonneg_left_direct hle1 hminPos.le
        calc
          (min (1 : Rational) ε) ^ 2 = min (1 : Rational) ε * min (1 : Rational) ε := by ring1
          _ ≤ min (1 : Rational) ε * 1 := hmul
          _ = min (1 : Rational) ε := by ring1
          _ ≤ ε := hleε
      exact (hbound.trans hsq1).trans hminSq

/-- Iterated power agreement: for any `z : Canonical`, `k : Nat`, and `ε > 0`,
there exists `N0` such that `‖(truncatedExp z N)^k - truncatedExp (k * z) N‖² ≤ ε` for all `N ≥ N0`. -/
theorem exists_truncatedExp_pow_close (z : Canonical) :
    ∀ (k : Nat) (ε : Rational), 0 < ε →
      ∃ N0 : Nat, ∀ N : Nat, N0 ≤ N →
        normSq ((truncatedExp z N) ^ k - truncatedExp ((k : Canonical) * z) N) ≤ ε
  | 0, ε, hε => by
      refine ⟨0, ?_⟩
      intro N _
      have hz0 : ((0 : Nat) : Canonical) * z = 0 := by
        change (0 : Canonical) * z = 0
        ring1
      rw [pow_zero, hz0]
      rw [truncatedExp_zero_arg N]
      have h11 : (1 : Canonical) - 1 = 0 := by ring1
      rw [h11, Norm.Basic.normSq_zero]
      exact hε.le
  | k + 1, ε, hε => by
      let K : Nat := Rounding.Floor.ceilNat (normSq z) + 1
      have hz : normSq z ≤ (K : Rational) ^ 2 := by
        have h1 := Rounding.Floor.le_natCast_ceilNat_of_nonneg (Norm.Basic.normSq_nonneg z)
        have h2 : ((Rounding.Floor.ceilNat (normSq z) : Nat) : Rational) ≤ (K : Rational) :=
          natCast_le (Nat.le_succ _)
        have h3 : (1 : Rational) ≤ (K : Rational) := natCast_le (Nat.succ_le_succ (Nat.zero_le _))
        have hsq : (K : Rational) ≤ (K : Rational) ^ 2 := by
          have hKpos : (0 : Rational) ≤ (K : Rational) :=
            (natCast_pos (Nat.zero_lt_succ (Rounding.Floor.ceilNat (normSq z)))).le
          have hmul := Arithmetic.mul_le_mul_of_nonneg_left_direct h3 hKpos
          calc
            (K : Rational) = (K : Rational) * 1 := by ring1
            _ ≤ (K : Rational) * (K : Rational) := hmul
            _ = (K : Rational) ^ 2 := by ring1
        exact (h1.trans h2).trans hsq
      have hEpos : 0 < (expBound K) ^ 2 := Arithmetic.pow_pos_direct (expBound_pos K) 2
      have hε1 : 0 < ε / (4 * (expBound K) ^ 2) :=
        Field.div_pos_direct hε (Arithmetic.mul_pos_direct (by decide +kernel) hEpos)
      have hε2 : 0 < ε / 4 := Field.div_pos_direct hε (by decide +kernel)
      obtain ⟨N1, hN1⟩ := exists_truncatedExp_pow_close z k (ε / (4 * (expBound K) ^ 2)) hε1
      obtain ⟨N2, hN2⟩ := exists_truncatedExp_mul_close ((k : Canonical) * z) z (ε / 4) hε2
      refine ⟨N1 + N2, ?_⟩
      intro N hN
      have h1 := hN1 N (Nat.le_trans (Nat.le_add_right N1 N2) hN)
      have h2 := hN2 N (Nat.le_trans (Nat.le_add_left N2 N1) hN)
      have haddZ : ((k + 1 : Nat) : Canonical) * z = (k : Canonical) * z + z := by
        rw [Nat.cast_succ]
        ring1
      rw [pow_succ, haddZ]
      have htri := Norm.Bounds.normSq_sub_le_via
        ((truncatedExp z N) ^ k * truncatedExp z N)
        (truncatedExp ((k : Canonical) * z) N * truncatedExp z N)
        (truncatedExp ((k : Canonical) * z + z) N)
      have hfac : (truncatedExp z N) ^ k * truncatedExp z N -
            truncatedExp ((k : Canonical) * z) N * truncatedExp z N =
          ((truncatedExp z N) ^ k - truncatedExp ((k : Canonical) * z) N) * truncatedExp z N := by
        ring1
      rw [hfac, Norm.Basic.normSq_mul] at htri
      have hTz := truncatedExp_normSq_le_expBound hz N
      have hterm1 : normSq ((truncatedExp z N) ^ k - truncatedExp ((k : Canonical) * z) N) *
            normSq (truncatedExp z N) ≤ ε / 4 := by
        have hmul := Arithmetic.mul_le_mul_direct h1 hTz (Norm.Basic.normSq_nonneg _) hε1.le
        have hcancel : (ε / (4 * (expBound K) ^ 2)) * (expBound K) ^ 2 = ε / 4 := by
          rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
            Fraction.Field.inv_mul_direct]
          calc
            ε * ((4 : Rational)⁻¹ * ((expBound K) ^ 2)⁻¹) * (expBound K) ^ 2
                = ε * (4 : Rational)⁻¹ * (((expBound K) ^ 2)⁻¹ * (expBound K) ^ 2) := by ring1
            _ = ε * (4 : Rational)⁻¹ * 1 := by rw [Fraction.Field.inv_mul_cancel _ hEpos.ne']
            _ = ε * (4 : Rational)⁻¹ := by ring1
        rw [hcancel] at hmul
        exact hmul
      have hsum := Arithmetic.add_le_add_direct hterm1 h2
      have hmul2 := Arithmetic.mul_le_mul_of_nonneg_left_direct hsum (by decide +kernel : (0 : Rational) ≤ 2)
      have hhalf : 2 * (ε / 4 + ε / 4) = ε := by
        have hc : (2 : Rational) * ((4 : Rational)⁻¹ + (4 : Rational)⁻¹) = 1 := by decide +kernel
        rw [Fraction.Field.div_eq_mul_inv_direct]
        calc
          2 * (ε * (4 : Rational)⁻¹ + ε * (4 : Rational)⁻¹)
              = (2 * ((4 : Rational)⁻¹ + (4 : Rational)⁻¹)) * ε := by ring1
          _ = 1 * ε := by rw [hc]
          _ = ε := by ring1
      rw [hhalf] at hmul2
      exact htri.trans hmul2

end

end Purelib.NumberTheory.Transcendence.TruncatedExpBounds
