module

public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Data.Gaussian.RationalEmbedding
public import Purelib.Data.Rat.Fraction
public import Purelib.Polynomial.Ascending.Gaussian.Basic
public import Purelib.Polynomial.Ascending.Gaussian.Evaluation
public import Purelib.Polynomial.Ascending.Gaussian.Integral
import Purelib.Algebra.FiniteSum.Prefix
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Gaussian.Norm.Sum.Basic
import Purelib.Data.Gaussian.Scale
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Rounding.Floor
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Polynomial integral squared-norm bounds on `[0, 1]`

Provides the weighted Gaussian squared-norm triangle inequality and proves that
if an ascending Gaussian polynomial `g` satisfies `normSq (eval g (realPoint u)) ≤ B * B`
for all rational `u ∈ [0, 1]`, then `normSq (definiteIntegral g 0 1) ≤ B * B`,
via explicit finite `M`-point Riemann sums.
-/

namespace Purelib.NumberTheory.Transcendence.PolynomialIntegralBound

open Purelib.Algebra.FiniteSum
open Purelib.Data
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.RationalEmbedding (realPoint realPoint_re realPoint_im)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial.Ascending.Gaussian (CoefficientPolynomial)
open Purelib.Polynomial.Ascending

/-! ## Axiom-free rational order helpers -/

private theorem rat_le_of_zero_le_sub {a b : Rational} (h : 0 ≤ b - a) : a ≤ b := by
  have h1 := Arithmetic.add_le_add_right_direct h a
  have hL : (0 : Rational) + a = a := by ring1
  have hR : (b - a) + a = b := by ring1
  rw [hL, hR] at h1
  exact h1

private theorem rat_zero_le_sub_of_le {a b : Rational} (h : a ≤ b) : 0 ≤ b - a := by
  have h1 := Arithmetic.add_le_add_right_direct h (-a)
  have hL : a + -a = 0 := by ring1
  have hR : b + -a = b - a := by ring1
  rw [hL, hR] at h1
  exact h1

private theorem rat_add_nonneg {a b : Rational} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := Arithmetic.add_le_add_direct ha hb
  have h0 : (0 : Rational) + 0 = 0 := by ring1
  rw [h0] at h
  exact h

private theorem rat_lt_of_not_le {a b : Rational} (h : ¬ b ≤ a) : a < b := by
  cases Fraction.Order.Basic.le_total a b with
  | inl hab =>
      refine ⟨hab, h⟩
  | inr hba =>
      exact False.elim (h hba)

private theorem rat_natCast_succ (n : Nat) :
    ((n + 1 : Nat) : Rational) = (n : Rational) + 1 := by
  rw [Nat.cast_succ]

public section

/-- Weighted triangle inequality for Gaussian squared norms:
for any `0 < δ`, `normSq (u + v) ≤ (1 + δ) * normSq u + (1 + 1 / δ) * normSq v`. -/
theorem normSq_add_le_weighted (u v : Canonical) {δ : Rational} (hδ : 0 < δ) :
    Norm.Basic.normSq (u + v) ≤ (1 + δ) * Norm.Basic.normSq u + (1 + 1 / δ) * Norm.Basic.normSq v := by
  have hne : δ ≠ 0 := ne_of_gt hδ
  have hdiff_nonneg : 0 ≤ (1 / δ) * Norm.Basic.normSq (Scale.scale δ u - v) :=
    Arithmetic.mul_nonneg_direct (Field.div_pos_direct (by decide +kernel) hδ).le
      (Norm.Basic.normSq_nonneg _)
  have hident :
      (1 + δ) * Norm.Basic.normSq u + (1 + 1 / δ) * Norm.Basic.normSq v - Norm.Basic.normSq (u + v) =
        (1 / δ) * Norm.Basic.normSq (Scale.scale δ u - v) := by
    have hinv : (1 / δ) * δ = 1 := Fraction.Field.div_mul_cancel_of_ne 1 δ hne
    have hinv2 : (1 / δ) * (δ * δ) = δ := by
      calc
        (1 / δ) * (δ * δ) = ((1 / δ) * δ) * δ := by ring1
        _ = 1 * δ := by rw [hinv]
        _ = δ := by ring1
    rw [Norm.Basic.normSq, Norm.Basic.normSq, Norm.Basic.normSq, Norm.Basic.normSq,
      Data.Gaussian.Basic.add_re, Data.Gaussian.Basic.add_im,
      Data.Gaussian.Basic.sub_re, Data.Gaussian.Basic.sub_im,
      Scale.scale_re, Scale.scale_im]
    calc
      (1 + δ) * (u.re ^ 2 + u.im ^ 2) + (1 + 1 / δ) * (v.re ^ 2 + v.im ^ 2) -
          ((u.re + v.re) ^ 2 + (u.im + v.im) ^ 2)
          = δ * (u.re ^ 2 + u.im ^ 2) + (1 / δ) * (v.re ^ 2 + v.im ^ 2) -
            2 * 1 * (u.re * v.re + u.im * v.im) := by ring1
      _ = ((1 / δ) * (δ * δ)) * (u.re ^ 2 + u.im ^ 2) +
            (1 / δ) * (v.re ^ 2 + v.im ^ 2) -
            2 * ((1 / δ) * δ) * (u.re * v.re + u.im * v.im) := by rw [hinv, hinv2]
      _ = (1 / δ) * ((δ * u.re - v.re) ^ 2 + (δ * u.im - v.im) ^ 2) := by ring1
  exact rat_le_of_zero_le_sub (by rw [hident]; exact hdiff_nonneg)

private theorem riemann_step_monomial_bound (d : Nat) (a b : Rational)
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    0 ≤ (b ^ (d + 1) - a ^ (d + 1)) / ((d + 1 : Nat) : Rational) - (b - a) * a ^ d ∧
    (b ^ (d + 1) - a ^ (d + 1)) / ((d + 1 : Nat) : Rational) - (b - a) * a ^ d ≤
      (b - a) * (b - a) * (d : Rational) := by
  have hposD : (0 : Rational) < ((d + 1 : Nat) : Rational) :=
    Fraction.Cast.Order.natCast_pos_direct (Nat.zero_lt_succ d)
  have hba : 0 ≤ b - a := rat_zero_le_sub_of_le hab
  have ha1 : a ≤ 1 := Fraction.Order.Basic.le_trans a b 1 hab hb1
  have hb0 : 0 ≤ b := Fraction.Order.Basic.le_trans 0 a b ha0 hab
  have hpow_le_one : ∀ (r : Rational) (k : Nat), 0 ≤ r → r ≤ 1 → r ^ k ≤ 1 := by
    intro r k hr0 hr1
    induction k with
    | zero =>
        rewrite [pow_zero]
        exact Fraction.Order.Basic.le_refl 1
    | succ k ih =>
        rw [pow_succ]
        have h := Arithmetic.mul_le_mul_direct ih hr1 hr0 (by decide +kernel : (0 : Rational) ≤ 1)
        have h1 : (1 : Rational) * 1 = 1 := by decide +kernel
        rw [h1] at h
        exact h
  have hpow_sub : ∀ k : Nat,
      0 ≤ b ^ k - a ^ k ∧ b ^ k - a ^ k ≤ (k : Rational) * (b - a) := by
    intro k
    induction k with
    | zero =>
        rw [pow_zero, pow_zero]
        have h0 : (1 : Rational) - 1 = 0 := by decide +kernel
        have h0' : ((0 : Nat) : Rational) * (b - a) = 0 := by
          have hz : ((0 : Nat) : Rational) = 0 := rfl
          rw [hz]; ring1
        rw [h0, h0']
        exact ⟨Fraction.Order.Basic.le_refl 0, Fraction.Order.Basic.le_refl 0⟩
    | succ k ih =>
        have hstep : b ^ (k + 1) - a ^ (k + 1) = (b - a) * b ^ k + a * (b ^ k - a ^ k) := by
          rw [pow_succ, pow_succ]; ring1
        rw [hstep]
        have hbk0 : 0 ≤ b ^ k := Arithmetic.pow_nonneg_direct hb0 k
        have hbk1 : b ^ k ≤ 1 := hpow_le_one b k hb0 hb1
        constructor
        · exact rat_add_nonneg
            (Arithmetic.mul_nonneg_direct hba hbk0)
            (Arithmetic.mul_nonneg_direct ha0 ih.1)
        · have h1 : (b - a) * b ^ k ≤ (b - a) * 1 :=
            Arithmetic.mul_le_mul_of_nonneg_left_direct hbk1 hba
          have h2 : a * (b ^ k - a ^ k) ≤ 1 * ((k : Rational) * (b - a)) :=
            Arithmetic.mul_le_mul_direct ha1 ih.2 ih.1 (by decide +kernel)
          have h3 := Arithmetic.add_le_add_direct h1 h2
          have hEq : (b - a) * 1 + 1 * ((k : Rational) * (b - a)) = ((k + 1 : Nat) : Rational) * (b - a) := by
            rw [rat_natCast_succ]; ring1
          rw [hEq] at h3
          exact h3
  have hsum_id : ∀ n : Nat,
      b ^ (n + 1) - a ^ (n + 1) =
        (b - a) * Prefix.prefixSum (n + 1) (fun j => b ^ j * a ^ (n - j)) := by
    intro n
    induction n with
    | zero =>
        rw [Prefix.prefixSum_succ, Prefix.prefixSum_zero, pow_zero, pow_zero, pow_one, pow_one]
        ring1
    | succ n ih =>
        have hsplit : b ^ (n + 2) - a ^ (n + 2) =
            b * (b ^ (n + 1) - a ^ (n + 1)) + (b - a) * a ^ (n + 1) := by
          rw [pow_succ, pow_succ, pow_succ]; ring1
        rw [hsplit, ih]
        have hpull : ∀ (m : Nat) (f : Nat → Rational),
            b * Prefix.prefixSum m f = Prefix.prefixSum m (fun i => b * f i) := by
          intro m
          induction m with
          | zero => intro _; change b * 0 = 0; ring1
          | succ m ihm =>
              intro f
              rw [Prefix.prefixSum_succ, Prefix.prefixSum_succ, ← ihm (fun i => f (i + 1))]
              ring1
        have hshift :
            b * Prefix.prefixSum (n + 1) (fun j => b ^ j * a ^ (n - j)) =
              Prefix.prefixSum (n + 1) (fun j => b ^ (j + 1) * a ^ (n + 1 - (j + 1))) := by
          rw [hpull]
          apply Prefix.prefixSum_congr
          intro j _
          rw [Nat.succ_sub_succ, pow_succ]
          ring1
        have hrhs : Prefix.prefixSum (n + 2) (fun j => b ^ j * a ^ (n + 1 - j)) =
            a ^ (n + 1) + Prefix.prefixSum (n + 1) (fun j => b ^ (j + 1) * a ^ (n + 1 - (j + 1))) := by
          rw [Prefix.prefixSum_succ, pow_zero, Nat.sub_zero]
          ring1
        rw [hrhs, ← hshift]
        ring1
  have hdiff_id :
      (b ^ (d + 1) - a ^ (d + 1)) - ((d + 1 : Nat) : Rational) * ((b - a) * a ^ d) =
        (b - a) * Prefix.prefixSum (d + 1) (fun j => (b ^ j - a ^ j) * a ^ (d - j)) := by
    rw [hsum_id d]
    have hconst : ∀ (m : Nat) (c : Rational),
        Prefix.prefixSum m (fun _ => c) = (m : Rational) * c := by
      intro m c
      induction m with
      | zero =>
          rw [Prefix.prefixSum_zero]
          have hz : ((0 : Nat) : Rational) = 0 := rfl
          rw [hz]; ring1
      | succ m ihm =>
          rw [Prefix.prefixSum_succ, ihm, rat_natCast_succ]
          ring1
    have hsub :
        Prefix.prefixSum (d + 1) (fun j => b ^ j * a ^ (d - j)) -
          Prefix.prefixSum (d + 1) (fun _ => a ^ d) =
        Prefix.prefixSum (d + 1) (fun j => (b ^ j - a ^ j) * a ^ (d - j)) := by
      have hadd := Prefix.prefixSum_add (d + 1)
        (fun j => (b ^ j - a ^ j) * a ^ (d - j)) (fun _ => a ^ d)
      have hcongr :
          Prefix.prefixSum (d + 1) (fun j => (b ^ j - a ^ j) * a ^ (d - j) + a ^ d) =
            Prefix.prefixSum (d + 1) (fun j => b ^ j * a ^ (d - j)) := by
        apply Prefix.prefixSum_congr
        intro j hj
        have hpow : a ^ j * a ^ (d - j) = a ^ d := by
          rw [← pow_add]
          congr 1
          omega0
        calc
          (b ^ j - a ^ j) * a ^ (d - j) + a ^ d = b ^ j * a ^ (d - j) - a ^ j * a ^ (d - j) + a ^ d := by ring1
          _ = b ^ j * a ^ (d - j) - a ^ d + a ^ d := by rw [hpow]
          _ = b ^ j * a ^ (d - j) := by ring1
      rw [← hcongr, hadd]
      ring1
    rw [← hsub, hconst (d + 1) (a ^ d)]
    ring1
  have hsum_bounds :
      0 ≤ Prefix.prefixSum (d + 1) (fun j => (b ^ j - a ^ j) * a ^ (d - j)) ∧
      Prefix.prefixSum (d + 1) (fun j => (b ^ j - a ^ j) * a ^ (d - j)) ≤
        ((d + 1 : Nat) : Rational) * ((d : Rational) * (b - a)) := by
    have hgen : ∀ (m : Nat) (f : Nat → Rational) (B : Rational),
        (∀ j, j < m → 0 ≤ f j ∧ f j ≤ B) →
        0 ≤ Prefix.prefixSum m f ∧ Prefix.prefixSum m f ≤ (m : Rational) * B := by
      intro m
      induction m with
      | zero =>
          intro _ B _
          rw [Prefix.prefixSum_zero]
          have hz : ((0 : Nat) : Rational) * B = 0 := by
            have h0 : ((0 : Nat) : Rational) = 0 := rfl
            rw [h0]; ring1
          rw [hz]
          exact ⟨Fraction.Order.Basic.le_refl 0, Fraction.Order.Basic.le_refl 0⟩
      | succ m ihm =>
          intro f B hf
          have h0 := hf 0 (Nat.zero_lt_succ m)
          have htail := ihm (fun j => f (j + 1)) B (fun j hj => hf (j + 1) (Nat.succ_lt_succ hj))
          rw [Prefix.prefixSum_succ]
          constructor
          · exact rat_add_nonneg h0.1 htail.1
          · have hadd := Arithmetic.add_le_add_direct h0.2 htail.2
            have hEq : B + (m : Rational) * B = ((m + 1 : Nat) : Rational) * B := by
              rw [rat_natCast_succ]; ring1
            rw [hEq] at hadd
            exact hadd
    apply hgen (d + 1) _ ((d : Rational) * (b - a))
    intro j hj
    have hterm := hpow_sub j
    have haPow0 : 0 ≤ a ^ (d - j) := Arithmetic.pow_nonneg_direct ha0 (d - j)
    have haPow1 : a ^ (d - j) ≤ 1 := hpow_le_one a (d - j) ha0 ha1
    constructor
    · exact Arithmetic.mul_nonneg_direct hterm.1 haPow0
    · have h1 : (b ^ j - a ^ j) * a ^ (d - j) ≤ ((j : Rational) * (b - a)) * 1 :=
        Arithmetic.mul_le_mul_direct hterm.2 haPow1 haPow0
          (Arithmetic.mul_nonneg_direct (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le j)) hba)
      have hjle : (j : Rational) ≤ (d : Rational) :=
        Fraction.Cast.Order.natCast_le_direct (by omega0)
      have h2 : ((j : Rational) * (b - a)) * 1 ≤ (d : Rational) * (b - a) := by
        have h := Arithmetic.mul_le_mul_of_nonneg_right_direct hjle hba
        have hm : ((j : Rational) * (b - a)) * 1 = (j : Rational) * (b - a) := by ring1
        rw [hm]
        exact h
      exact Fraction.Order.Basic.le_trans _ _ _ h1 h2
  have hneD : ((d + 1 : Nat) : Rational) ≠ 0 := ne_of_gt hposD
  have hdiv_eq :
      (b ^ (d + 1) - a ^ (d + 1)) / ((d + 1 : Nat) : Rational) - (b - a) * a ^ d =
        ((b ^ (d + 1) - a ^ (d + 1)) - ((d + 1 : Nat) : Rational) * ((b - a) * a ^ d)) /
          ((d + 1 : Nat) : Rational) := by
    have hmul : (((d + 1 : Nat) : Rational) * ((b - a) * a ^ d)) / ((d + 1 : Nat) : Rational) =
        (b - a) * a ^ d := by
      rw [Fraction.Field.div_eq_mul_inv_direct]
      calc
        (((d + 1 : Nat) : Rational) * ((b - a) * a ^ d)) * (((d + 1 : Nat) : Rational)⁻¹)
            = (((d + 1 : Nat) : Rational) * (((d + 1 : Nat) : Rational)⁻¹)) * ((b - a) * a ^ d) := by ring1
        _ = 1 * ((b - a) * a ^ d) := by rw [Fraction.Field.mul_inv_cancel _ hneD]
        _ = (b - a) * a ^ d := by ring1
    calc
      (b ^ (d + 1) - a ^ (d + 1)) / ((d + 1 : Nat) : Rational) - (b - a) * a ^ d
          = (b ^ (d + 1) - a ^ (d + 1)) / ((d + 1 : Nat) : Rational) -
            (((d + 1 : Nat) : Rational) * ((b - a) * a ^ d)) / ((d + 1 : Nat) : Rational) := by rw [hmul]
      _ = ((b ^ (d + 1) - a ^ (d + 1)) - ((d + 1 : Nat) : Rational) * ((b - a) * a ^ d)) /
            ((d + 1 : Nat) : Rational) := by
          rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
            Fraction.Field.div_eq_mul_inv_direct]
          ring1
  rw [hdiv_eq, hdiff_id]
  constructor
  · exact Field.div_nonneg_direct (Arithmetic.mul_nonneg_direct hba hsum_bounds.1) hposD.le
  · apply (Field.div_le_iff_pos hposD).mpr
    have h1 := Arithmetic.mul_le_mul_of_nonneg_left_direct hsum_bounds.2 hba
    have hEq : (b - a) * (((d + 1 : Nat) : Rational) * ((d : Rational) * (b - a))) =
        (b - a) * (b - a) * (d : Rational) * ((d + 1 : Nat) : Rational) := by ring1
    rw [hEq] at h1
    exact h1

private theorem realPoint_mul (r s : Rational) :
    realPoint (r * s) = realPoint r * realPoint s := by
  apply Data.Gaussian.Basic.ext
  · rw [Data.Gaussian.Basic.mul_re, realPoint_re, realPoint_re, realPoint_re, realPoint_im, realPoint_im]
    ring1
  · rw [Data.Gaussian.Basic.mul_im, realPoint_im, realPoint_re, realPoint_re, realPoint_im, realPoint_im]
    ring1

private theorem realPoint_sub (r s : Rational) :
    realPoint (r - s) = realPoint r - realPoint s := by
  apply Data.Gaussian.Basic.ext
  · rw [Data.Gaussian.Basic.sub_re, realPoint_re, realPoint_re, realPoint_re]
  · rw [Data.Gaussian.Basic.sub_im, realPoint_im, realPoint_im, realPoint_im]
    ring1

private theorem realPoint_add (r s : Rational) :
    realPoint (r + s) = realPoint r + realPoint s := by
  apply Data.Gaussian.Basic.ext
  · rw [Data.Gaussian.Basic.add_re, realPoint_re, realPoint_re, realPoint_re]
  · rw [Data.Gaussian.Basic.add_im, realPoint_im, realPoint_im, realPoint_im]
    ring1

private theorem realPoint_pow (r : Rational) : ∀ n : Nat,
    (realPoint r) ^ n = realPoint (r ^ n)
  | 0 => rfl
  | n + 1 => by
      rw [pow_succ, pow_succ, realPoint_pow r n, ← realPoint_mul]

private theorem scale_eq_realPoint_mul (r : Rational) (z : Canonical) :
    Scale.scale r z = realPoint r * z := by
  apply Data.Gaussian.Basic.ext
  · rw [Scale.scale_re, Data.Gaussian.Basic.mul_re, realPoint_re, realPoint_im]
    ring1
  · rw [Scale.scale_im, Data.Gaussian.Basic.mul_im, realPoint_re, realPoint_im]
    ring1

private theorem natCast_eq_realPoint : ∀ m : Nat,
    (m : Canonical) = realPoint (m : Rational)
  | 0 => rfl
  | m + 1 => by
      rw [Nat.cast_succ, rat_natCast_succ, natCast_eq_realPoint m, realPoint_add]
      rfl

private theorem div_nat_succ_eq_realPoint_mul (c : Canonical) (k : Nat) :
    c / ((k + 1 : Nat) : Canonical) = realPoint (1 / ((k + 1 : Nat) : Rational)) * c := by
  have hposK : (0 : Rational) < ((k + 1 : Nat) : Rational) :=
    Fraction.Cast.Order.natCast_pos_direct (Nat.zero_lt_succ k)
  have hne : ((k + 1 : Nat) : Canonical) ≠ 0 := by
    intro h0
    have hre := congrArg Canonical.re h0
    rw [natCast_eq_realPoint (k + 1), realPoint_re] at hre
    exact ne_of_gt hposK hre
  have hprod : ((k + 1 : Nat) : Canonical) * realPoint (1 / ((k + 1 : Nat) : Rational)) = 1 := by
    rw [natCast_eq_realPoint (k + 1), ← realPoint_mul]
    have hc : ((k + 1 : Nat) : Rational) * (1 / ((k + 1 : Nat) : Rational)) = 1 := by
      rw [Fraction.Field.div_eq_mul_inv_direct]
      calc
        ((k + 1 : Nat) : Rational) * (1 * (((k + 1 : Nat) : Rational)⁻¹))
            = ((k + 1 : Nat) : Rational) * (((k + 1 : Nat) : Rational)⁻¹) := by ring1
        _ = 1 := Fraction.Field.mul_inv_cancel ((k + 1 : Nat) : Rational) (ne_of_gt hposK)
    rw [hc]; rfl
  have hinv : (((k + 1 : Nat) : Canonical))⁻¹ = realPoint (1 / ((k + 1 : Nat) : Rational)) := by
    have := congrArg (fun z => (((k + 1 : Nat) : Canonical)⁻¹) * z) hprod
    rw [← mul_assoc, Canonical.inv_mul_cancel _ hne, one_mul, mul_one] at this
    exact this.symm
  change c * (((k + 1 : Nat) : Canonical)⁻¹) = _
  rw [hinv]
  ring1

private theorem riemann_step_poly_bound (g : CoefficientPolynomial) :
    ∃ C : Rational, 0 ≤ C ∧
      ∀ (a b : Rational), 0 ≤ a → a ≤ b → b ≤ 1 →
        Norm.Basic.normSq
          (Gaussian.Integral.definiteIntegral g (realPoint a) (realPoint b) -
            Scale.scale (b - a) (Gaussian.Evaluation.eval g (realPoint a))) ≤
          C * ((b - a) ^ 4) := by
  suffices hgen : ∀ (k : Nat) (l : List Canonical),
      ∃ C : Rational, 0 ≤ C ∧
        ∀ (a b : Rational), 0 ≤ a → a ≤ b → b ≤ 1 →
          Norm.Basic.normSq
            (Gaussian.Evaluation.evalCoeffs (Gaussian.Antiderivative.antiderivativeCoefficients k l)
                (realPoint b) * (realPoint b) ^ (k + 1) -
              Gaussian.Evaluation.evalCoeffs (Gaussian.Antiderivative.antiderivativeCoefficients k l)
                (realPoint a) * (realPoint a) ^ (k + 1) -
              Scale.scale (b - a)
                (Gaussian.Evaluation.evalCoeffs l (realPoint a) * (realPoint a) ^ k)) ≤
            C * ((b - a) ^ 4) by
    obtain ⟨C, hC0, hC⟩ := hgen 0 g.coefficients
    refine ⟨C, hC0, ?_⟩
    intro a b ha0 hab hb1
    have h := hC a b ha0 hab hb1
    have heq :
        Gaussian.Integral.definiteIntegral g (realPoint a) (realPoint b) -
          Scale.scale (b - a) (Gaussian.Evaluation.eval g (realPoint a)) =
        Gaussian.Evaluation.evalCoeffs (Gaussian.Antiderivative.antiderivativeCoefficients 0 g.coefficients)
            (realPoint b) * (realPoint b) ^ 1 -
          Gaussian.Evaluation.evalCoeffs (Gaussian.Antiderivative.antiderivativeCoefficients 0 g.coefficients)
            (realPoint a) * (realPoint a) ^ 1 -
          Scale.scale (b - a)
            (Gaussian.Evaluation.evalCoeffs g.coefficients (realPoint a) * (realPoint a) ^ 0) := by
      change (0 + realPoint b *
            Gaussian.Evaluation.evalCoeffs (Gaussian.Antiderivative.antiderivativeCoefficients 0 g.coefficients)
              (realPoint b)) -
          (0 + realPoint a *
            Gaussian.Evaluation.evalCoeffs (Gaussian.Antiderivative.antiderivativeCoefficients 0 g.coefficients)
              (realPoint a)) -
          Scale.scale (b - a) (Gaussian.Evaluation.evalCoeffs g.coefficients (realPoint a)) = _
      rw [scale_eq_realPoint_mul, scale_eq_realPoint_mul, pow_one, pow_zero]
      ring1
    rw [heq]
    exact h
  intro k l
  induction l generalizing k with
  | nil =>
      refine ⟨0, Fraction.Order.Basic.le_refl 0, ?_⟩
      intro a b _ _ _
      have h0 :
          (0 : Canonical) * (realPoint b) ^ (k + 1) -
            0 * (realPoint a) ^ (k + 1) -
            Scale.scale (b - a) (0 * (realPoint a) ^ k) = 0 := by
        rw [scale_eq_realPoint_mul]; ring1
      change Norm.Basic.normSq ((0 : Canonical) * _ - 0 * _ - Scale.scale (b - a) (0 * _)) ≤ _
      rw [h0, Norm.Basic.normSq_zero]
      have hz : (0 : Rational) * (b - a) ^ 4 = 0 := by ring1
      rewrite [hz]
      exact Fraction.Order.Basic.le_refl 0
  | cons c rest ih =>
      obtain ⟨Cr, hCr0, hCr⟩ := ih (k + 1)
      let Chead : Rational := Norm.Basic.normSq c * ((k : Rational) * (k : Rational))
      have hChead0 : 0 ≤ Chead :=
        Arithmetic.mul_nonneg_direct (Norm.Basic.normSq_nonneg c)
          (Arithmetic.mul_nonneg_direct (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le k))
            (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le k)))
      refine ⟨2 * (Chead + Cr),
        Arithmetic.mul_nonneg_direct (by decide +kernel) (rat_add_nonneg hChead0 hCr0), ?_⟩
      intro a b ha0 hab hb1
      have hsplit :
          Gaussian.Evaluation.evalCoeffs (Gaussian.Antiderivative.antiderivativeCoefficients k (c :: rest))
              (realPoint b) * (realPoint b) ^ (k + 1) -
            Gaussian.Evaluation.evalCoeffs (Gaussian.Antiderivative.antiderivativeCoefficients k (c :: rest))
              (realPoint a) * (realPoint a) ^ (k + 1) -
            Scale.scale (b - a)
              (Gaussian.Evaluation.evalCoeffs (c :: rest) (realPoint a) * (realPoint a) ^ k) =
          Scale.scale ((b ^ (k + 1) - a ^ (k + 1)) / ((k + 1 : Nat) : Rational) - (b - a) * a ^ k) c +
          (Gaussian.Evaluation.evalCoeffs (Gaussian.Antiderivative.antiderivativeCoefficients (k + 1) rest)
              (realPoint b) * (realPoint b) ^ (k + 2) -
            Gaussian.Evaluation.evalCoeffs (Gaussian.Antiderivative.antiderivativeCoefficients (k + 1) rest)
              (realPoint a) * (realPoint a) ^ (k + 2) -
            Scale.scale (b - a)
              (Gaussian.Evaluation.evalCoeffs rest (realPoint a) * (realPoint a) ^ (k + 1))) := by
        change (c / ((k + 1 : Nat) : Canonical) +
            realPoint b *
              Gaussian.Evaluation.evalCoeffs (Gaussian.Antiderivative.antiderivativeCoefficients (k + 1) rest)
                (realPoint b)) * (realPoint b) ^ (k + 1) -
          (c / ((k + 1 : Nat) : Canonical) +
            realPoint a *
              Gaussian.Evaluation.evalCoeffs (Gaussian.Antiderivative.antiderivativeCoefficients (k + 1) rest)
                (realPoint a)) * (realPoint a) ^ (k + 1) -
          Scale.scale (b - a)
            ((c + realPoint a *
              Gaussian.Evaluation.evalCoeffs rest (realPoint a)) * (realPoint a) ^ k) = _
        have hrealDiv : (b ^ (k + 1) - a ^ (k + 1)) / ((k + 1 : Nat) : Rational) =
            (1 / ((k + 1 : Nat) : Rational)) * (b ^ (k + 1) - a ^ (k + 1)) := by
          rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
          ring1
        have hhead_rp :
            realPoint ((b ^ (k + 1) - a ^ (k + 1)) / ((k + 1 : Nat) : Rational) - (b - a) * a ^ k) =
              realPoint (1 / ((k + 1 : Nat) : Rational)) *
                (realPoint b ^ (k + 1) - realPoint a ^ (k + 1)) -
              (realPoint b - realPoint a) * realPoint a ^ k := by
          rw [hrealDiv, realPoint_sub, realPoint_mul, realPoint_sub, realPoint_mul, realPoint_sub,
            realPoint_pow b (k + 1), realPoint_pow a (k + 1), realPoint_pow a k]
        rw [scale_eq_realPoint_mul, scale_eq_realPoint_mul, scale_eq_realPoint_mul,
          div_nat_succ_eq_realPoint_mul, hhead_rp, realPoint_sub,
          pow_succ (realPoint b) (k + 1), pow_succ (realPoint a) (k + 1), pow_succ (realPoint a) k]
        ring1
      rw [hsplit]
      have htri := Norm.Bounds.normSq_add_le_two
        (Scale.scale ((b ^ (k + 1) - a ^ (k + 1)) / ((k + 1 : Nat) : Rational) - (b - a) * a ^ k) c)
        (Gaussian.Evaluation.evalCoeffs (Gaussian.Antiderivative.antiderivativeCoefficients (k + 1) rest)
            (realPoint b) * (realPoint b) ^ (k + 2) -
          Gaussian.Evaluation.evalCoeffs (Gaussian.Antiderivative.antiderivativeCoefficients (k + 1) rest)
            (realPoint a) * (realPoint a) ^ (k + 2) -
          Scale.scale (b - a)
            (Gaussian.Evaluation.evalCoeffs rest (realPoint a) * (realPoint a) ^ (k + 1)))
      have hhead : Norm.Basic.normSq
          (Scale.scale ((b ^ (k + 1) - a ^ (k + 1)) / ((k + 1 : Nat) : Rational) - (b - a) * a ^ k) c) ≤
          Chead * ((b - a) ^ 4) := by
        rw [Scale.normSq_scale]
        have hmb := riemann_step_monomial_bound k a b ha0 hab hb1
        have hsq : ((b ^ (k + 1) - a ^ (k + 1)) / ((k + 1 : Nat) : Rational) - (b - a) * a ^ k) ^ 2 ≤
            ((b - a) * (b - a) * (k : Rational)) ^ 2 := by
          rw [sq, sq]
          exact Arithmetic.mul_le_mul_direct hmb.2 hmb.2 hmb.1
            (Arithmetic.mul_nonneg_direct
              (Arithmetic.mul_nonneg_direct (rat_zero_le_sub_of_le hab) (rat_zero_le_sub_of_le hab))
              (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le k)))
        have hmul := Arithmetic.mul_le_mul_of_nonneg_right_direct hsq (Norm.Basic.normSq_nonneg c)
        have hEq : ((b - a) * (b - a) * (k : Rational)) ^ 2 * Norm.Basic.normSq c =
            Chead * ((b - a) ^ 4) := by
          dsimp only [Chead]; ring1
        rw [hEq] at hmul
        exact hmul
      have htail := hCr a b ha0 hab hb1
      have hsum := Arithmetic.add_le_add_direct hhead htail
      have h2 := Arithmetic.mul_le_mul_of_nonneg_left_direct hsum (by decide +kernel : (0 : Rational) ≤ 2)
      have hEq : 2 * (Chead * (b - a) ^ 4 + Cr * (b - a) ^ 4) = 2 * (Chead + Cr) * (b - a) ^ 4 := by
        ring1
      rw [hEq] at h2
      exact Fraction.Order.Basic.le_trans _ _ _ htri h2

/-! ## Factored `M`-point Riemann-sum helpers (structural `Nat` recursion, no `List.range`) -/

private def riemannSampleTerm (g : CoefficientPolynomial) (M k : Nat) : Canonical :=
  Scale.scale (1 / (M : Rational))
    (Gaussian.Evaluation.eval g (realPoint ((k : Rational) / (M : Rational))))

private def riemannErrTerm (g : CoefficientPolynomial) (M k : Nat) : Canonical :=
  Gaussian.Integral.definiteIntegral g
    (realPoint ((k : Rational) / (M : Rational)))
    (realPoint (((k + 1 : Nat) : Rational) / (M : Rational))) -
  riemannSampleTerm g M k

private def natListOf (f : Nat → Canonical) : Nat → List Canonical
  | 0 => []
  | n + 1 => f n :: natListOf f n

private theorem natListOf_length (f : Nat → Canonical) : ∀ n : Nat, (natListOf f n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (natListOf_length f n)

private theorem riemann_telescope (g : CoefficientPolynomial) (M : Nat) (hM : 0 < M) :
    Gaussian.Integral.definiteIntegral g 0 1 =
      Norm.Sum.Basic.gaussianSum (natListOf (riemannSampleTerm g M) M) +
      Norm.Sum.Basic.gaussianSum (natListOf (riemannErrTerm g M) M) := by
  have htele : ∀ n : Nat,
      Gaussian.Integral.definiteIntegral g 0 (realPoint ((n : Rational) / (M : Rational))) =
        Norm.Sum.Basic.gaussianSum (natListOf (riemannSampleTerm g M) n) +
        Norm.Sum.Basic.gaussianSum (natListOf (riemannErrTerm g M) n) := by
    intro n
    induction n with
    | zero =>
        have hz : ((0 : Nat) : Rational) / (M : Rational) = 0 :=
          Fraction.Field.zero_div_direct (M : Rational)
        have h0 : realPoint (((0 : Nat) : Rational) / (M : Rational)) = 0 := by rw [hz]; rfl
        rw [h0]
        change Gaussian.Evaluation.eval (Gaussian.Antiderivative.antiderivative g) 0 -
            Gaussian.Evaluation.eval (Gaussian.Antiderivative.antiderivative g) 0 = 0 + 0
        ring1
    | succ n ihn =>
        have hconcat :
            Gaussian.Integral.definiteIntegral g 0 (realPoint (((n + 1 : Nat) : Rational) / (M : Rational))) =
              Gaussian.Integral.definiteIntegral g 0 (realPoint ((n : Rational) / (M : Rational))) +
              Gaussian.Integral.definiteIntegral g
                (realPoint ((n : Rational) / (M : Rational)))
                (realPoint (((n + 1 : Nat) : Rational) / (M : Rational))) := by
          unfold Gaussian.Integral.definiteIntegral
          ring1
        change _ = (riemannSampleTerm g M n + Norm.Sum.Basic.gaussianSum (natListOf (riemannSampleTerm g M) n)) +
          (riemannErrTerm g M n + Norm.Sum.Basic.gaussianSum (natListOf (riemannErrTerm g M) n))
        rw [hconcat, ihn]
        unfold riemannErrTerm
        ring1
  have hMne : (M : Rational) ≠ 0 := ne_of_gt (Fraction.Cast.Order.natCast_pos_direct hM)
  have h1 : realPoint ((M : Rational) / (M : Rational)) = 1 := by
    have : (M : Rational) / (M : Rational) = 1 := by
      rw [Fraction.Field.div_eq_mul_inv_direct]
      exact Fraction.Field.mul_inv_cancel (M : Rational) hMne
    rw [this]; rfl
  have h := htele M
  rw [h1] at h
  exact h

private theorem gaussianNormSqSum_natListOf_le (f : Nat → Canonical) (bound : Rational) :
    ∀ (n : Nat), (∀ k, k < n → Norm.Basic.normSq (f k) ≤ bound) →
      Norm.Sum.Basic.gaussianNormSqSum (natListOf f n) ≤ (n : Rational) * bound
  | 0, _ => by
      change (0 : Rational) ≤ ((0 : Nat) : Rational) * bound
      have h0 : ((0 : Nat) : Rational) = 0 := rfl
      rw [h0]
      have hz : (0 : Rational) * bound = 0 := by ring1
      rewrite [hz]
      exact Fraction.Order.Basic.le_refl 0
  | n + 1, h => by
      have hx := h n (Nat.lt_succ_self n)
      have hxs := gaussianNormSqSum_natListOf_le f bound n (fun k hk => h k (Nat.lt_succ_of_lt hk))
      change (f n).normSq + Norm.Sum.Basic.gaussianNormSqSum (natListOf f n) ≤
        ((n + 1 : Nat) : Rational) * bound
      rw [← Norm.Basic.normSq_eq_canonical]
      have hadd := Arithmetic.add_le_add_direct hx hxs
      have hEq : bound + (n : Rational) * bound = ((n + 1 : Nat) : Rational) * bound := by
        rw [rat_natCast_succ]; ring1
      rw [hEq] at hadd
      exact hadd

private theorem riemann_sample_normSq_le (g : CoefficientPolynomial) (B : Rational)
    (hbound : ∀ u : Rational, 0 ≤ u → u ≤ 1 →
      Norm.Basic.normSq (Gaussian.Evaluation.eval g (realPoint u)) ≤ B * B)
    (M : Nat) (hM : 0 < M) :
    Norm.Basic.normSq (Norm.Sum.Basic.gaussianSum (natListOf (riemannSampleTerm g M) M)) ≤
      B * B := by
  have hMpos : (0 : Rational) < (M : Rational) := Fraction.Cast.Order.natCast_pos_direct hM
  have hMne : (M : Rational) ≠ 0 := ne_of_gt hMpos
  let step : Rational := 1 / (M : Rational)
  have hstepPos : 0 < step := Field.div_pos_direct (by decide +kernel) hMpos
  have hcs := Norm.Sum.Basic.normSq_gaussianSum_le (natListOf (riemannSampleTerm g M) M)
  have hcs' : Norm.Basic.normSq (Norm.Sum.Basic.gaussianSum (natListOf (riemannSampleTerm g M) M)) ≤
      (M : Rational) * Norm.Sum.Basic.gaussianNormSqSum (natListOf (riemannSampleTerm g M) M) := by
    rw [natListOf_length, ← Norm.Basic.normSq_eq_canonical] at hcs
    exact hcs
  have hsum : Norm.Sum.Basic.gaussianNormSqSum (natListOf (riemannSampleTerm g M) M) ≤
      (M : Rational) * (step ^ 2 * (B * B)) := by
    apply gaussianNormSqSum_natListOf_le (riemannSampleTerm g M) (step ^ 2 * (B * B)) M
    intro k hkLt
    have hu0 : (0 : Rational) ≤ (k : Rational) / (M : Rational) :=
      Field.div_nonneg_direct (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le k)) hMpos.le
    have hu1 : (k : Rational) / (M : Rational) ≤ 1 := by
      apply (Field.div_le_iff_pos hMpos).mpr
      have h1 : (1 : Rational) * (M : Rational) = (M : Rational) := by ring1
      rw [h1]
      exact Fraction.Cast.Order.natCast_le_direct (Nat.le_of_lt hkLt)
    unfold riemannSampleTerm
    rw [Scale.normSq_scale]
    exact Arithmetic.mul_le_mul_of_nonneg_left_direct (hbound _ hu0 hu1)
      (Arithmetic.pow_nonneg_direct hstepPos.le 2)
  have h1 := Fraction.Order.Basic.le_trans _ _ _ hcs'
    (Arithmetic.mul_le_mul_of_nonneg_left_direct hsum hMpos.le)
  have hMstep : (M : Rational) * step = 1 := by
    dsimp only [step]
    rw [Fraction.Field.div_eq_mul_inv_direct]
    calc
      (M : Rational) * (1 * ((M : Rational)⁻¹)) = (M : Rational) * ((M : Rational)⁻¹) := by ring1
      _ = 1 := Fraction.Field.mul_inv_cancel (M : Rational) hMne
  have hcancel : (M : Rational) * ((M : Rational) * (step ^ 2 * (B * B))) = B * B := by
    calc
      (M : Rational) * ((M : Rational) * (step ^ 2 * (B * B)))
          = ((M : Rational) * step) * ((M : Rational) * step) * (B * B) := by ring1
      _ = 1 * 1 * (B * B) := by rw [hMstep]
      _ = B * B := by ring1
  rw [hcancel] at h1
  exact h1

private theorem riemann_err_normSq_le (g : CoefficientPolynomial) (C : Rational)
    (hC : ∀ (a b : Rational), 0 ≤ a → a ≤ b → b ≤ 1 →
      Norm.Basic.normSq
        (Gaussian.Integral.definiteIntegral g (realPoint a) (realPoint b) -
          Scale.scale (b - a) (Gaussian.Evaluation.eval g (realPoint a))) ≤
        C * ((b - a) ^ 4))
    (M : Nat) (hM : 0 < M) :
    Norm.Basic.normSq (Norm.Sum.Basic.gaussianSum (natListOf (riemannErrTerm g M) M)) ≤
      C * ((1 / (M : Rational)) ^ 2) := by
  have hMpos : (0 : Rational) < (M : Rational) := Fraction.Cast.Order.natCast_pos_direct hM
  have hMne : (M : Rational) ≠ 0 := ne_of_gt hMpos
  let step : Rational := 1 / (M : Rational)
  have hcs := Norm.Sum.Basic.normSq_gaussianSum_le (natListOf (riemannErrTerm g M) M)
  have hcs' : Norm.Basic.normSq (Norm.Sum.Basic.gaussianSum (natListOf (riemannErrTerm g M) M)) ≤
      (M : Rational) * Norm.Sum.Basic.gaussianNormSqSum (natListOf (riemannErrTerm g M) M) := by
    rw [natListOf_length, ← Norm.Basic.normSq_eq_canonical] at hcs
    exact hcs
  have hsum : Norm.Sum.Basic.gaussianNormSqSum (natListOf (riemannErrTerm g M) M) ≤
      (M : Rational) * (C * step ^ 4) := by
    apply gaussianNormSqSum_natListOf_le (riemannErrTerm g M) (C * step ^ 4) M
    intro k hkLt
    let a : Rational := (k : Rational) / (M : Rational)
    let b : Rational := ((k + 1 : Nat) : Rational) / (M : Rational)
    have hba : b - a = step := by
      dsimp only [a, b, step]
      rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
        Fraction.Field.div_eq_mul_inv_direct, rat_natCast_succ]
      ring1
    have ha0 : 0 ≤ a :=
      Field.div_nonneg_direct (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le k)) hMpos.le
    have hab : a ≤ b := rat_le_of_zero_le_sub (by
      rw [hba]
      exact (Field.div_pos_direct (by decide +kernel) hMpos).le)
    have hb1 : b ≤ 1 := by
      apply (Field.div_le_iff_pos hMpos).mpr
      have h1 : (1 : Rational) * (M : Rational) = (M : Rational) := by ring1
      rw [h1]
      exact Fraction.Cast.Order.natCast_le_direct (Nat.succ_le_of_lt hkLt)
    have hterm := hC a b ha0 hab hb1
    rw [hba] at hterm
    exact hterm
  have h1 := Fraction.Order.Basic.le_trans _ _ _ hcs'
    (Arithmetic.mul_le_mul_of_nonneg_left_direct hsum hMpos.le)
  have hMstep : (M : Rational) * step = 1 := by
    dsimp only [step]
    rw [Fraction.Field.div_eq_mul_inv_direct]
    calc
      (M : Rational) * (1 * ((M : Rational)⁻¹)) = (M : Rational) * ((M : Rational)⁻¹) := by ring1
      _ = 1 := Fraction.Field.mul_inv_cancel (M : Rational) hMne
  have hcancel : (M : Rational) * ((M : Rational) * (C * step ^ 4)) = C * step ^ 2 := by
    calc
      (M : Rational) * ((M : Rational) * (C * step ^ 4))
          = ((M : Rational) * step) * ((M : Rational) * step) * (C * step ^ 2) := by ring1
      _ = 1 * 1 * (C * step ^ 2) := by rw [hMstep]
      _ = C * step ^ 2 := by ring1
  rw [hcancel] at h1
  exact h1

/-- Factored scalar gap contradiction: avoids unfolding `ceilNat` inside `ring1`. -/
private theorem close_unit_integral_gap (I_sq B C : Rational) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hgt : B * B < I_sq)
    (hstep : ∀ (M : Nat), 0 < M → ∀ (δ : Rational), 0 < δ →
      I_sq ≤ (1 + δ) * (B * B) + (1 + 1 / δ) * (C * (1 / (M : Rational)) ^ 2)) :
    False := by
  let gap : Rational := I_sq - B * B
  have hgapPos : 0 < gap := (Fraction.Order.Basic.lt_iff_zero_lt_sub _ _).mp hgt
  let denom : Rational := B * B + 1
  have hBB0 : 0 ≤ B * B := Arithmetic.mul_nonneg_direct hB hB
  have hdenomPos : 0 < denom :=
    lt_of_lt_of_le (by decide +kernel : (0 : Rational) < 1)
      (by
        have h := Arithmetic.add_le_add_right_direct hBB0 1
        have h0 : (0 : Rational) + 1 = 1 := by decide +kernel
        rw [h0] at h
        exact h)
  have hBBle : B * B ≤ denom := by
    have h := Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl (B * B))
      (by decide +kernel : (0 : Rational) ≤ 1)
    have h0 : B * B + 0 = B * B := by ring1
    rw [h0] at h
    exact h
  let δ : Rational := gap / (4 * denom)
  have hδPos : 0 < δ :=
    Field.div_pos_direct hgapPos (Arithmetic.mul_pos_direct (by decide +kernel) hdenomPos)
  have h1dPos : 0 < 1 + 1 / δ :=
    lt_of_lt_of_le (by decide +kernel : (0 : Rational) < 1)
      (by
        have hinvPos : (0 : Rational) < 1 / δ :=
          Field.div_pos_direct (by decide +kernel : (0 : Rational) < 1) hδPos
        have h := Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl 1) hinvPos.le
        have h0 : (1 : Rational) + 0 = 1 := by decide +kernel
        rw [h0] at h
        exact h)
  let targetRatio : Rational := (1 + 1 / δ) * (C + 1) * (4 / gap)
  have htargetNonneg : 0 ≤ targetRatio :=
    Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct h1dPos.le (rat_add_nonneg hC (by decide +kernel)))
      (Field.div_pos_direct (by decide +kernel : (0 : Rational) < 4) hgapPos).le
  have hMexists : ∃ M : Nat, 0 < M ∧ targetRatio ≤ (M : Rational) :=
    ⟨Rounding.Floor.ceilNat targetRatio + 1, Nat.zero_lt_succ _,
      Fraction.Order.Basic.le_trans _ _ _
        (Rounding.Floor.le_natCast_ceilNat_of_nonneg htargetNonneg)
        (Fraction.Cast.Order.natCast_le_direct (Nat.le_succ _))⟩
  obtain ⟨M, hMpos, hMge⟩ := hMexists
  have hMratPos : (0 : Rational) < (M : Rational) := Fraction.Cast.Order.natCast_pos_direct hMpos
  have hMne : (M : Rational) ≠ 0 := ne_of_gt hMratPos
  let s : Rational := 1 / (M : Rational)
  have hsPos : 0 < s := Field.div_pos_direct (by decide +kernel) hMratPos
  have hMs : (M : Rational) * s = 1 := by
    dsimp only [s]
    rw [Fraction.Field.div_eq_mul_inv_direct]
    calc
      (M : Rational) * (1 * ((M : Rational)⁻¹)) = (M : Rational) * ((M : Rational)⁻¹) := by ring1
      _ = 1 := Fraction.Field.mul_inv_cancel (M : Rational) hMne
  have hmain := hstep M hMpos δ hδPos
  have hterm1 : (1 + δ) * (B * B) ≤ B * B + gap / 4 := by
    have hmul := Arithmetic.mul_le_mul_of_nonneg_left_direct hBBle hδPos.le
    have hcancel : δ * denom = gap / 4 := by
      dsimp only [δ]
      have hneD : denom ≠ 0 := ne_of_gt hdenomPos
      rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
        Fraction.Field.inv_mul_direct]
      calc
        gap * ((4 : Rational)⁻¹ * denom⁻¹) * denom
            = gap * (4 : Rational)⁻¹ * (denom⁻¹ * denom) := by ring1
        _ = gap * (4 : Rational)⁻¹ * 1 := by rw [Fraction.Field.inv_mul_cancel _ hneD]
        _ = gap * (4 : Rational)⁻¹ := by ring1
    rw [hcancel] at hmul
    have h3 : (1 + δ) * (B * B) = B * B + δ * (B * B) := by ring1
    rw [h3]
    exact Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl (B * B)) hmul
  have hterm2 : (1 + 1 / δ) * (C * s ^ 2) ≤ gap / 4 := by
    have hs1 : s ≤ 1 := by
      apply (Field.div_le_iff_pos hMratPos).mpr
      have h1 : (1 : Rational) ≤ (M : Rational) :=
        Fraction.Cast.Order.natCast_le_direct (Nat.succ_le_of_lt hMpos)
      have hmul1 : (1 : Rational) * (M : Rational) = (M : Rational) := by ring1
      rw [hmul1]
      exact h1
    have hs2 : s ^ 2 ≤ s := by
      have h := Arithmetic.mul_le_mul_of_nonneg_left_direct hs1 hsPos.le
      have hL : s * s = s ^ 2 := by ring1
      have hR : s * 1 = s := by ring1
      rw [hL, hR] at h
      exact h
    have hC1 : C ≤ C + 1 := by
      have h := Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl C)
        (by decide +kernel : (0 : Rational) ≤ 1)
      have h0 : C + 0 = C := by ring1
      rw [h0] at h
      exact h
    have h1 : (1 + 1 / δ) * (C * s ^ 2) ≤ (1 + 1 / δ) * ((C + 1) * s) :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.mul_le_mul_direct hC1 hs2 (Arithmetic.pow_nonneg_direct hsPos.le 2)
          (rat_add_nonneg hC (by decide +kernel)))
        h1dPos.le
    have h2 : (1 + 1 / δ) * ((C + 1) * s) ≤ gap / 4 := by
      have hmul := Arithmetic.mul_le_mul_of_nonneg_right_direct hMge hsPos.le
      rw [hMs] at hmul
      have hmulGap := Arithmetic.mul_le_mul_of_nonneg_right_direct hmul
        (Field.div_pos_direct hgapPos (by decide +kernel : (0 : Rational) < 4)).le
      have hL : targetRatio * s * (gap / 4) = (1 + 1 / δ) * ((C + 1) * s) := by
        dsimp only [targetRatio]
        have hne4 : (4 : Rational) ≠ 0 := by decide +kernel
        have hneG : gap ≠ 0 := ne_of_gt hgapPos
        rw [Fraction.Field.div_eq_mul_inv_direct 4 gap, Fraction.Field.div_eq_mul_inv_direct gap 4]
        calc
          ((1 + 1 / δ) * (C + 1) * (4 * gap⁻¹)) * s * (gap * (4 : Rational)⁻¹)
              = (1 + 1 / δ) * ((C + 1) * s) * ((4 * (4 : Rational)⁻¹) * (gap⁻¹ * gap)) := by ring1
          _ = (1 + 1 / δ) * ((C + 1) * s) * (1 * 1) := by
                rw [Fraction.Field.mul_inv_cancel 4 hne4, Fraction.Field.inv_mul_cancel gap hneG]
          _ = (1 + 1 / δ) * ((C + 1) * s) := by ring1
      have hR : 1 * (gap / 4) = gap / 4 := by ring1
      rw [hL, hR] at hmulGap
      exact hmulGap
    exact Fraction.Order.Basic.le_trans _ _ _ h1 h2
  have htotal : I_sq ≤ B * B + (gap / 4 + gap / 4) := by
    have h := Fraction.Order.Basic.le_trans _ _ _ hmain (Arithmetic.add_le_add_direct hterm1 hterm2)
    have hEq : B * B + gap / 4 + gap / 4 = B * B + (gap / 4 + gap / 4) := by ring1
    rw [hEq] at h
    exact h
  have hhalf : gap / 4 + gap / 4 < gap := by
    have hc : (1 / 4 : Rational) + (1 / 4 : Rational) < 1 := by decide +kernel
    have hmul := Arithmetic.mul_lt_mul_of_pos_right_direct hc hgapPos
    have hL : ((1 / 4 : Rational) + (1 / 4 : Rational)) * gap = gap / 4 + gap / 4 := by
      rw [Fraction.Field.div_eq_mul_inv_direct 1 4, Fraction.Field.div_eq_mul_inv_direct gap 4]
      ring1
    have hR : 1 * gap = gap := by ring1
    rw [hL, hR] at hmul
    exact hmul
  have hstrict : B * B + (gap / 4 + gap / 4) < I_sq := by
    have h := Arithmetic.add_lt_add_right_direct hhalf (B * B)
    have hL : gap / 4 + gap / 4 + B * B = B * B + (gap / 4 + gap / 4) := by ring1
    have hR : gap + B * B = I_sq := by dsimp only [gap]; ring1
    rw [hL, hR] at h
    exact h
  exact hstrict.2 htotal

/-- **Polynomial Integral Squared-Norm Bound on `[0, 1]`**:
if `normSq (eval g (realPoint u)) ≤ B * B` for all rational `u ∈ [0, 1]`,
then `normSq (definiteIntegral g 0 1) ≤ B * B`. -/
theorem definiteIntegral_normSq_le_of_unit_bound (g : CoefficientPolynomial)
    (B : Rational) (hB : 0 ≤ B)
    (hbound : ∀ u : Rational, 0 ≤ u → u ≤ 1 →
      Norm.Basic.normSq (Gaussian.Evaluation.eval g (realPoint u)) ≤ B * B) :
    Norm.Basic.normSq (Gaussian.Integral.definiteIntegral g 0 1) ≤ B * B := by
  by_cases hle : Norm.Basic.normSq (Gaussian.Integral.definiteIntegral g 0 1) ≤ B * B
  · exact hle
  · exfalso
    obtain ⟨C, hC0, hC⟩ := riemann_step_poly_bound g
    apply close_unit_integral_gap (Norm.Basic.normSq (Gaussian.Integral.definiteIntegral g 0 1)) B C
      hB hC0 (rat_lt_of_not_le hle)
    intro M hM δ hδ
    have htele := riemann_telescope g M hM
    have hSM := riemann_sample_normSq_le g B hbound M hM
    have hEM := riemann_err_normSq_le g C hC M hM
    have hweighted := normSq_add_le_weighted
      (Norm.Sum.Basic.gaussianSum (natListOf (riemannSampleTerm g M) M))
      (Norm.Sum.Basic.gaussianSum (natListOf (riemannErrTerm g M) M))
      hδ
    rw [← htele] at hweighted
    have h1dPos : 0 ≤ 1 + 1 / δ :=
      rat_add_nonneg (by decide +kernel) (Field.div_pos_direct (by decide +kernel) hδ).le
    exact Fraction.Order.Basic.le_trans _ _ _ hweighted
      (Arithmetic.add_le_add_direct
        (Arithmetic.mul_le_mul_of_nonneg_left_direct hSM (rat_add_nonneg (by decide +kernel) hδ.le))
        (Arithmetic.mul_le_mul_of_nonneg_left_direct hEM h1dPos))

end

end Purelib.NumberTheory.Transcendence.PolynomialIntegralBound
