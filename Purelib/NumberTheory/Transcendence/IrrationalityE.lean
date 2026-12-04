module

public import Purelib.Approximation.Gaussian.Division.Prepared.Basic
public import Purelib.Approximation.Gaussian.Exponential.E
public import Purelib.Approximation.Gaussian.Exponential.Progressive.Range.Coherent
public import Purelib.Approximation.Gaussian.Exponential.Taylor.Basic
public import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
public import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Data.Gaussian.RationalEmbedding
public import Purelib.Data.Nat.Factorial.Basic
public import Purelib.Data.Rat.Fraction
import Purelib.Algebra.NatCast
import Purelib.Algebra.Ring.IntCast
import Purelib.Approximation.Gaussian.Division.Prepared.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Law.Arithmetic
import Purelib.Approximation.Gaussian.Sequence.Preparation
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Scale
import Purelib.Data.Int.Arithmetic
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.NumberTheory.Prime.Above
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Quantitative irrationality of e

Proves an explicit positive rational lower bound `1 / ((max b 2 + 1)!)²` on
`‖truncatedExp 1 m - a / b‖²` for every `m ≥ max b 2 + 1` directly on the
repository's executable factorial/Horner/range-reduced `e` channels, and
packages the bound as typed `Division.Prepared` certificates.
-/

namespace Purelib.NumberTheory.Transcendence.IrrationalityE

open Purelib.Algebra
open Purelib.Algebra.Ring
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Exponential
open Purelib.Approximation.Gaussian.Name.Basic
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Sequence
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.RationalEmbedding (realPoint)
open Purelib.Data.Nat.Factorial.Basic (factorial factorial_zero factorial_succ factorial_pos)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

private theorem natCast_rat_pos {n : Nat} (hn : 0 < n) : (0 : Rational) < (n : Rational) :=
  Fraction.Cast.Order.natCast_pos_direct hn

private theorem natCast_rat_ne_zero {n : Nat} (hn : 0 < n) : (n : Rational) ≠ 0 :=
  (natCast_rat_pos hn).ne'

private theorem natCast_rat_le {a b : Nat} (h : a ≤ b) : (a : Rational) ≤ (b : Rational) :=
  Fraction.Cast.Order.natCast_le_direct h

private theorem canonical_one_pow (k : Nat) : (1 : Canonical) ^ k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [pow_succ, ih]
      ring1

private theorem scale_one_eq_realPoint (s : Rational) : Scale.scale s (1 : Canonical) = realPoint s := by
  apply Basic.Canonical.ext
  · change s * 1 = s
    ring1
  · change s * 0 = 0
    ring1

private theorem realPoint_add (x y : Rational) :
    realPoint x + realPoint y = realPoint (x + y) := by
  apply Basic.Canonical.ext
  · rfl
  · change (0 : Rational) + 0 = 0
    ring1

/-- The real coordinate of `Taylor.Basic.truncatedExp 1 m`. -/
@[expose] public def realTruncExp1 : Nat → Rational
  | 0 => 1
  | k + 1 => realTruncExp1 k + 1 / (factorial (k + 1) : Rational)

/-- Every finite Taylor truncation of `exp(1)` is the real embedding of `realTruncExp1`. -/
public theorem truncatedExp_one_eq_realPoint :
    ∀ m : Nat, Taylor.Basic.truncatedExp (1 : Canonical) m = realPoint (realTruncExp1 m)
  | 0 => rfl
  | k + 1 => by
      rw [Taylor.Basic.truncatedExp_succ, truncatedExp_one_eq_realPoint k]
      unfold Taylor.Basic.taylorTerm
      rw [canonical_one_pow, scale_one_eq_realPoint, realPoint_add]
      rfl

private theorem factorial_dvd_factorial {k : Nat} : ∀ {n : Nat}, k ≤ n → factorial k ∣ factorial n
  | 0, hle => by
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hle
      subst hk0
      exact ⟨1, by rw [Nat.mul_one]⟩
  | n + 1, hle => by
      cases Nat.eq_or_lt_of_le hle with
      | inl hEq =>
          subst hEq
          exact ⟨1, by rw [Nat.mul_one]⟩
      | inr hlt =>
          obtain ⟨q, hq⟩ := factorial_dvd_factorial (Nat.le_of_lt_succ hlt)
          refine ⟨q * (n + 1), ?_⟩
          rw [factorial_succ, hq, Nat.mul_assoc]

private theorem scaled_prefix_int (n : Nat) :
    ∀ k : Nat, k ≤ n → ∃ A : Nat, (factorial n : Rational) * realTruncExp1 k = (A : Rational)
  | 0, _ => ⟨factorial n, by change (factorial n : Rational) * 1 = (factorial n : Rational); ring1⟩
  | k + 1, hle => by
      obtain ⟨A, hA⟩ := scaled_prefix_int n k (Nat.le_of_succ_le hle)
      obtain ⟨q, hq⟩ := factorial_dvd_factorial hle
      have hfacNe : (factorial (k + 1) : Rational) ≠ 0 :=
        natCast_rat_ne_zero (factorial_pos (k + 1))
      have hterm : (factorial n : Rational) * (1 / (factorial (k + 1) : Rational)) = (q : Rational) := by
        rw [hq, NatCast.mul, Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.one_mul]
        calc
          ((factorial (k + 1) : Rational) * (q : Rational)) * ((factorial (k + 1) : Rational))⁻¹
              = (q : Rational) * ((factorial (k + 1) : Rational) * ((factorial (k + 1) : Rational))⁻¹) := by
                  ring1
          _ = (q : Rational) * 1 := by
                  rw [Fraction.Field.mul_inv_cancel _ hfacNe]
          _ = (q : Rational) := by ring1
      refine ⟨A + q, ?_⟩
      change (factorial n : Rational) * (realTruncExp1 k + 1 / (factorial (k + 1) : Rational)) = _
      calc
        (factorial n : Rational) * (realTruncExp1 k + 1 / (factorial (k + 1) : Rational))
            = (factorial n : Rational) * realTruncExp1 k +
              (factorial n : Rational) * (1 / (factorial (k + 1) : Rational)) := by ring1
        _ = (A : Rational) + (q : Rational) := by rw [hA, hterm]
        _ = ((A + q : Nat) : Rational) := (NatCast.add A q).symm

private theorem realTruncExp1_mono : ∀ {n m : Nat}, n ≤ m → realTruncExp1 n ≤ realTruncExp1 m
  | n, 0, hle => by
      have hn : n = 0 := Nat.eq_zero_of_le_zero hle
      subst hn
      exact Basic.le_refl _
  | n, m + 1, hle => by
      cases Nat.eq_or_lt_of_le hle with
      | inl hEq =>
          subst hEq
          exact Basic.le_refl _
      | inr hlt =>
          have hprev := realTruncExp1_mono (Nat.le_of_lt_succ hlt)
          have hpos : (0 : Rational) ≤ 1 / (factorial (m + 1) : Rational) :=
            (Field.div_pos_direct (by decide +kernel) (natCast_rat_pos (factorial_pos (m + 1)))).le
          have hstep : realTruncExp1 m ≤ realTruncExp1 m + 1 / (factorial (m + 1) : Rational) := by
            have := Arithmetic.add_le_add_direct (Basic.le_refl (realTruncExp1 m)) hpos
            calc
              realTruncExp1 m = realTruncExp1 m + 0 := by ring1
              _ ≤ realTruncExp1 m + 1 / (factorial (m + 1) : Rational) := this
          exact hprev.trans hstep

private theorem tail_lower_bound (n m : Nat) (hm : n + 1 ≤ m) :
    1 / ((n + 1 : Nat) : Rational) ≤
      (factorial n : Rational) * (realTruncExp1 m - realTruncExp1 n) := by
  have hmono : realTruncExp1 (n + 1) ≤ realTruncExp1 m := realTruncExp1_mono hm
  have hdiff : 1 / (factorial (n + 1) : Rational) ≤ realTruncExp1 m - realTruncExp1 n := by
    have hsub := Arithmetic.sub_le_sub_right_direct hmono (realTruncExp1 n)
    have hstep : realTruncExp1 (n + 1) - realTruncExp1 n = 1 / (factorial (n + 1) : Rational) := by
      change (realTruncExp1 n + 1 / (factorial (n + 1) : Rational)) - realTruncExp1 n = _
      ring1
    rw [hstep] at hsub
    exact hsub
  have hfacPos : (0 : Rational) < (factorial n : Rational) := natCast_rat_pos (factorial_pos n)
  have hmul := Arithmetic.mul_le_mul_of_nonneg_left_direct hdiff hfacPos.le
  have hsimp : (factorial n : Rational) * (1 / (factorial (n + 1) : Rational)) =
      1 / ((n + 1 : Nat) : Rational) := by
    rw [factorial_succ, NatCast.mul]
    have hfn : (factorial n : Rational) ≠ 0 := hfacPos.ne'
    rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.one_mul,
      Fraction.Field.inv_mul_direct]
    calc
      (factorial n : Rational) * (((factorial n : Rational))⁻¹ * (((n + 1 : Nat) : Rational))⁻¹)
          = ((factorial n : Rational) * ((factorial n : Rational))⁻¹) * (((n + 1 : Nat) : Rational))⁻¹ := by
              ring1
      _ = 1 * (((n + 1 : Nat) : Rational))⁻¹ := by rw [Fraction.Field.mul_inv_cancel _ hfn]
      _ = 1 / ((n + 1 : Nat) : Rational) := by
              rw [Fraction.Field.div_eq_mul_inv_direct]
  rw [hsimp] at hmul
  exact hmul

private theorem two_pow_mul_factorial_le (n : Nat) :
    ∀ k : Nat, 2 ^ k * (n + 1) * factorial n ≤ factorial (n + k + 1)
  | 0 => by
      rw [Nat.pow_zero, Nat.one_mul, Nat.add_zero, factorial_succ, Nat.mul_comm]
  | k + 1 => by
      have ih := two_pow_mul_factorial_le n k
      have h2le : 2 ≤ n + (k + 1) + 1 := by omega0
      have hlhs : 2 ^ (k + 1) * (n + 1) * factorial n = 2 * (2 ^ k * (n + 1) * factorial n) := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]
      have hrhs : (n + (k + 1) + 1) * factorial (n + k + 1) = factorial (n + (k + 1) + 1) := by
        have heq : n + (k + 1) + 1 = (n + k + 1) + 1 := by omega0
        rw [heq]
        exact (Nat.mul_comm _ _).trans (factorial_succ (n + k + 1)).symm
      calc
        2 ^ (k + 1) * (n + 1) * factorial n
            = 2 * (2 ^ k * (n + 1) * factorial n) := hlhs
        _ ≤ 2 * factorial (n + k + 1) := Nat.mul_le_mul_left 2 ih
        _ ≤ (n + (k + 1) + 1) * factorial (n + k + 1) := Nat.mul_le_mul_right _ h2le
        _ = factorial (n + (k + 1) + 1) := hrhs

private theorem two_mul_half_rat : (2 : Rational) * (1 / 2 : Rational) = 1 := by decide +kernel

private theorem half_pow_eq_inv_two_pow (k : Nat) :
    (1 / 2 : Rational) ^ k = 1 / ((2 ^ k : Nat) : Rational) := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
      rw [pow_succ, ih, Nat.pow_succ, NatCast.mul]
      rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
        Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.one_mul, Fraction.Field.one_mul,
        Fraction.Field.one_mul, Fraction.Field.inv_mul_direct]
      rfl

private theorem tail_step_upper_bound (n k : Nat) :
    (factorial n : Rational) * (1 / (factorial (n + k + 1) : Rational)) ≤
      (1 / ((n + 1 : Nat) : Rational)) * (1 / 2 : Rational) ^ k := by
  rw [half_pow_eq_inv_two_pow]
  have hnat := two_pow_mul_factorial_le n k
  have hrat : ((2 ^ k * (n + 1) * factorial n : Nat) : Rational) ≤
      (factorial (n + k + 1) : Rational) := natCast_rat_le hnat
  have hn1Pos : (0 : Rational) < ((n + 1 : Nat) : Rational) := natCast_rat_pos (Nat.zero_lt_succ n)
  have h2kPos : (0 : Rational) < ((2 ^ k : Nat) : Rational) :=
    natCast_rat_pos (Nat.pow_pos (by decide))
  have hfkPos : (0 : Rational) < (factorial (n + k + 1) : Rational) :=
    natCast_rat_pos (factorial_pos (n + k + 1))
  have hdenPos : (0 : Rational) < ((n + 1 : Nat) : Rational) * ((2 ^ k : Nat) : Rational) :=
    Arithmetic.mul_pos_direct hn1Pos h2kPos
  have hrhs : (1 / ((n + 1 : Nat) : Rational)) * (1 / ((2 ^ k : Nat) : Rational)) =
      1 / (((n + 1 : Nat) : Rational) * ((2 ^ k : Nat) : Rational)) := by
    rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
      Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.one_mul, Fraction.Field.one_mul,
      Fraction.Field.one_mul, Fraction.Field.inv_mul_direct]
  have hlhs : (factorial n : Rational) * (1 / (factorial (n + k + 1) : Rational)) =
      (factorial n : Rational) / (factorial (n + k + 1) : Rational) := by
    rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
      Fraction.Field.one_mul]
  rw [hrhs, hlhs]
  apply (Field.div_le_iff_pos hfkPos).mpr
  have hmul : (factorial n : Rational) * (((n + 1 : Nat) : Rational) * ((2 ^ k : Nat) : Rational)) ≤
      (factorial (n + k + 1) : Rational) := by
    have hcast : ((2 ^ k * (n + 1) * factorial n : Nat) : Rational) =
        (factorial n : Rational) * (((n + 1 : Nat) : Rational) * ((2 ^ k : Nat) : Rational)) := by
      rw [NatCast.mul, NatCast.mul]
      ring1
    rw [← hcast]
    exact hrat
  have hdiv := (Field.le_div_iff_pos hdenPos).mpr hmul
  calc
    (factorial n : Rational) ≤
        (factorial (n + k + 1) : Rational) / (((n + 1 : Nat) : Rational) * ((2 ^ k : Nat) : Rational)) :=
      hdiv
    _ = 1 / (((n + 1 : Nat) : Rational) * ((2 ^ k : Nat) : Rational)) *
          (factorial (n + k + 1) : Rational) := by
      rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
      ring1

private theorem tail_upper_bound_aux (n : Nat) :
    ∀ k : Nat,
      (factorial n : Rational) * (realTruncExp1 (n + k) - realTruncExp1 n) ≤
        (2 / ((n + 1 : Nat) : Rational)) * (1 - (1 / 2 : Rational) ^ k)
  | 0 => by
      have hlhs : (factorial n : Rational) * (realTruncExp1 (n + 0) - realTruncExp1 n) = 0 := by
        rw [Nat.add_zero]
        ring1
      have hrhs : (2 / ((n + 1 : Nat) : Rational)) * (1 - (1 / 2 : Rational) ^ 0) = 0 := by
        rw [pow_zero]
        ring1
      rw [hlhs, hrhs]
  | k + 1 => by
      have ih := tail_upper_bound_aux n k
      have hstep := tail_step_upper_bound n k
      have hsplit : (factorial n : Rational) * (realTruncExp1 (n + (k + 1)) - realTruncExp1 n) =
          (factorial n : Rational) * (realTruncExp1 (n + k) - realTruncExp1 n) +
            (factorial n : Rational) * (1 / (factorial (n + k + 1) : Rational)) := by
        have hidx : n + (k + 1) = (n + k) + 1 := by omega0
        rw [hidx]
        change (factorial n : Rational) *
            ((realTruncExp1 (n + k) + 1 / (factorial (n + k + 1) : Rational)) - realTruncExp1 n) = _
        ring1
      rw [hsplit]
      have hsum := Arithmetic.add_le_add_direct ih hstep
      have halg : (2 / ((n + 1 : Nat) : Rational)) * (1 - (1 / 2 : Rational) ^ k) +
            (1 / ((n + 1 : Nat) : Rational)) * (1 / 2 : Rational) ^ k =
          (2 / ((n + 1 : Nat) : Rational)) * (1 - (1 / 2 : Rational) ^ (k + 1)) := by
        rw [pow_succ, Fraction.Field.div_eq_mul_inv_direct 2,
          Fraction.Field.div_eq_mul_inv_direct 1]
        calc
          2 * ((n + 1 : Nat) : Rational)⁻¹ * (1 - (1 / 2 : Rational) ^ k) +
              1 * ((n + 1 : Nat) : Rational)⁻¹ * (1 / 2 : Rational) ^ k
              = ((n + 1 : Nat) : Rational)⁻¹ * (2 - (2 * (1 / 2 : Rational)) * (1 / 2 : Rational) ^ k) := by
                  rw [two_mul_half_rat]
                  ring1
          _ = ((n + 1 : Nat) : Rational)⁻¹ * (2 - 2 * ((1 / 2 : Rational) ^ k * (1 / 2 : Rational))) := by
                  ring1
          _ = 2 * ((n + 1 : Nat) : Rational)⁻¹ * (1 - (1 / 2 : Rational) ^ k * (1 / 2 : Rational)) := by
                  ring1
      rw [halg] at hsum
      exact hsum

private theorem tail_upper_bound (n m : Nat) (hm : n ≤ m) :
    (factorial n : Rational) * (realTruncExp1 m - realTruncExp1 n) ≤
      2 / ((n + 1 : Nat) : Rational) := by
  let k := m - n
  have hmk : n + k = m := Nat.add_sub_of_le hm
  rw [← hmk]
  have haux := tail_upper_bound_aux n k
  have hpowNonneg : (0 : Rational) ≤ (1 / 2 : Rational) ^ k :=
    Arithmetic.pow_nonneg_direct (by decide +kernel) k
  have honeSubLe : 1 - (1 / 2 : Rational) ^ k ≤ 1 := by
    have := Arithmetic.sub_le_sub_left_direct hpowNonneg 1
    calc
      1 - (1 / 2 : Rational) ^ k ≤ 1 - 0 := this
      _ = 1 := by ring1
  have hcPos : (0 : Rational) ≤ 2 / ((n + 1 : Nat) : Rational) :=
    (Field.div_pos_direct (by decide +kernel) (natCast_rat_pos (Nat.zero_lt_succ n))).le
  have hmul := Arithmetic.mul_le_mul_of_nonneg_left_direct honeSubLe hcPos
  calc
    (factorial n : Rational) * (realTruncExp1 (n + k) - realTruncExp1 n)
        ≤ (2 / ((n + 1 : Nat) : Rational)) * (1 - (1 / 2 : Rational) ^ k) := haux
    _ ≤ (2 / ((n + 1 : Nat) : Rational)) * 1 := hmul
    _ = 2 / ((n + 1 : Nat) : Rational) := by ring1

private theorem dist_int_sq_ge (n : Nat) (hn : 2 ≤ n) (R : Rational)
    (hlo : 1 / ((n + 1 : Nat) : Rational) ≤ R)
    (hhi : R ≤ 2 / ((n + 1 : Nat) : Rational)) (z : Int) :
    (1 / ((n + 1 : Nat) : Rational)) ^ 2 ≤ (R - (z : Rational)) ^ 2 := by
  have hn1Pos : (0 : Rational) < ((n + 1 : Nat) : Rational) := natCast_rat_pos (Nat.zero_lt_succ n)
  have hunitPos : (0 : Rational) ≤ 1 / ((n + 1 : Nat) : Rational) :=
    (Field.div_pos_direct (by decide +kernel) hn1Pos).le
  cases z with
  | ofNat m =>
      cases m with
      | zero =>
          have hsub : R - ((Int.ofNat 0 : Int) : Rational) = R := by
            change R - (0 : Rational) = R
            ring1
          rw [hsub]
          exact Arithmetic.pow_le_pow_direct hunitPos hlo 2
      | succ m =>
          have h1le : (1 : Rational) ≤ ((m + 1 : Nat) : Rational) :=
            natCast_rat_le (Nat.succ_le_succ (Nat.zero_le m))
          have h3le : (3 : Rational) ≤ ((n + 1 : Nat) : Rational) := by
            have : 3 ≤ n + 1 := by omega0
            exact natCast_rat_le this
          have h3div : 3 / ((n + 1 : Nat) : Rational) ≤ 1 := by
            apply (Field.div_le_iff_pos hn1Pos).mpr
            calc
              (3 : Rational) ≤ ((n + 1 : Nat) : Rational) := h3le
              _ = 1 * ((n + 1 : Nat) : Rational) := by ring1
          have h2le1sub : 2 / ((n + 1 : Nat) : Rational) ≤ 1 - 1 / ((n + 1 : Nat) : Rational) := by
            have hsum : 2 / ((n + 1 : Nat) : Rational) + 1 / ((n + 1 : Nat) : Rational) =
                3 / ((n + 1 : Nat) : Rational) := by
              rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
                Fraction.Field.div_eq_mul_inv_direct]
              ring1
            have hsub := Arithmetic.sub_le_sub_right_direct h3div (1 / ((n + 1 : Nat) : Rational))
            rw [← hsum] at hsub
            calc
              2 / ((n + 1 : Nat) : Rational)
                  = 2 / ((n + 1 : Nat) : Rational) + 1 / ((n + 1 : Nat) : Rational) -
                      1 / ((n + 1 : Nat) : Rational) := by ring1
              _ ≤ 1 - 1 / ((n + 1 : Nat) : Rational) := hsub
          have hRle : R ≤ 1 - 1 / ((n + 1 : Nat) : Rational) := hhi.trans h2le1sub
          have hgap : 1 / ((n + 1 : Nat) : Rational) ≤ ((m + 1 : Nat) : Rational) - R := by
            have h1 := Arithmetic.sub_le_sub_right_direct h1le R
            have h2 := Arithmetic.sub_le_sub_left_direct hRle 1
            have h3 : 1 - (1 - 1 / ((n + 1 : Nat) : Rational)) = 1 / ((n + 1 : Nat) : Rational) := by
              ring1
            rw [h3] at h2
            exact h2.trans h1
          have hsq := Arithmetic.pow_le_pow_direct hunitPos hgap 2
          have heq : (((m + 1 : Nat) : Rational) - R) ^ 2 = (R - ((Int.ofNat (m + 1) : Int) : Rational)) ^ 2 := by
            change (((m + 1 : Nat) : Rational) - R) ^ 2 = (R - ((m + 1 : Nat) : Rational)) ^ 2
            ring1
          rw [heq] at hsq
          exact hsq
  | negSucc m =>
      have hnegLe : (Int.negSucc m : Rational) ≤ 0 := by
        have hpos : (0 : Rational) ≤ ((m + 1 : Nat) : Rational) :=
          (natCast_rat_pos (Nat.zero_lt_succ m)).le
        have hcast : (Int.negSucc m : Rational) = -((m + 1 : Nat) : Rational) := rfl
        rw [hcast]
        have := Arithmetic.neg_le_neg_direct hpos
        simpa only [neg_zero] using this
      have hRle : R ≤ R - (Int.negSucc m : Rational) := by
        have := Arithmetic.sub_le_sub_left_direct hnegLe R
        calc
          R = R - 0 := by ring1
          _ ≤ R - (Int.negSucc m : Rational) := this
      exact Arithmetic.pow_le_pow_direct hunitPos (hlo.trans hRle) 2

private theorem rational_eq_num_div_den (q : Rational) :
    q = (q.num : Rational) / (q.den : Rational) := by
  have hdenNe : (q.den : Rational) ≠ 0 := natCast_rat_ne_zero q.den_pos
  apply Fraction.Field.mul_right_cancel_of_ne hdenNe
  have hraw : q * (q.den : Rational) = (q.num : Rational) := by
    apply Fraction.eq_of_cross
    change Fraction.Equivalent (Fraction.mul q (q.den : Rational)).toRaw ((q.num : Rational)).toRaw
    refine Fraction.equivalent_trans (Fraction.mul_equivalent q (q.den : Rational)) ?_
    rw [Fraction.Cast.natCast_eq_fromInt, Fraction.Cast.intCast_eq_fromInt]
    change q.num * (q.den : Int) * 1 = q.num * ((q.den * 1 : Nat) : Int)
    rw [Nat.mul_one, Purelib.Data.Int.Arithmetic.mul_one]
  rw [hraw, Fraction.Field.div_mul_cancel_of_ne (q.num : Rational) (q.den : Rational) hdenNe]

private def neg_exact_equivalent (point : Canonical) :
    NamedEquivalent
      (CoherentNamed.Coherence.exact (-point)).name
      (CoherentNamed.neg (CoherentNamed.Coherence.exact point)).name := by
  refine ⟨fun leftStart rightStart _target _positive => ?_⟩
  refine ⟨leftStart, rightStart, Nat.le_refl leftStart, Nat.le_refl rightStart, ?_⟩
  intro leftLater rightLater _ _
  change normSq ((-point) - (-point)) < _
  have h0 : (-point) - (-point) = 0 := by ring1
  rw [h0, Norm.Basic.normSq_zero]
  exact _positive

private theorem nat_le_max_left (a b : Nat) : a ≤ max a b := by
  change a ≤ if a ≤ b then b else a
  cases Nat.decLe a b with
  | isTrue h => rw [ite_eq_left h]; exact h
  | isFalse h => rw [ite_eq_right h]

private theorem nat_le_max_right (a b : Nat) : b ≤ max a b := by
  change b ≤ if a ≤ b then b else a
  cases Nat.decLe a b with
  | isTrue h => rw [ite_eq_left h]
  | isFalse h =>
      rw [ite_eq_right h]
      cases Nat.le_total b a with
      | inl hba => exact hba
      | inr hab => exact False.elim (h hab)

public section

/-- The explicit squared rational irrationality margin `1 / ((max b 2 + 1)!)²` for `e - a / b`. -/
@[expose] def irrationalityMarginSq (b : Nat) : Rational :=
  1 / ((factorial (max b 2 + 1) : Rational) ^ 2)

/-- The irrationality margin is strictly positive for every natural denominator `b`. -/
theorem irrationalityMarginSq_pos (b : Nat) : 0 < irrationalityMarginSq b :=
  Field.div_pos_direct (by decide +kernel)
    (Arithmetic.pow_pos_direct (natCast_rat_pos (factorial_pos (max b 2 + 1))) 2)

/-- Quantitative irrationality directly on finite Taylor truncations of `exp(1)`:
for any integer `a`, positive denominator `b`, and truncation depth `m ≥ max b 2 + 1`,
`‖truncatedExp 1 m - a / b‖² ≥ 1 / ((max b 2 + 1)!)²`. -/
theorem truncatedExp_one_sub_ratio_normSq_ge (a : Int) (b : Nat) (hb : 0 < b)
    (m : Nat) (hm : max b 2 + 1 ≤ m) :
    irrationalityMarginSq b ≤
      normSq (Taylor.Basic.truncatedExp (1 : Canonical) m -
        realPoint ((a : Rational) / (b : Rational))) := by
  let n := max b 2
  have hn2 : 2 ≤ n := nat_le_max_right b 2
  have hbn : b ≤ n := nat_le_max_left b 2
  obtain ⟨A, hA⟩ := scaled_prefix_int n n (Nat.le_refl n)
  obtain ⟨c, hc⟩ := NumberTheory.Prime.Above.dvd_factorial hb hbn
  have hbNe : (b : Rational) ≠ 0 := natCast_rat_ne_zero hb
  have hfnPos : (0 : Rational) < (factorial n : Rational) := natCast_rat_pos (factorial_pos n)
  have hfnRatio : (factorial n : Rational) * ((a : Rational) / (b : Rational)) =
      ((c : Int) * a : Int) := by
    have hcRat : (factorial n : Rational) = (b : Rational) * (c : Rational) := by
      rw [hc, NatCast.mul]
    rw [hcRat, Fraction.Field.div_eq_mul_inv_direct]
    calc
      (b : Rational) * (c : Rational) * ((a : Rational) * (b : Rational)⁻¹)
          = (c : Rational) * (a : Rational) * ((b : Rational) * (b : Rational)⁻¹) := by ring1
      _ = (c : Rational) * (a : Rational) * 1 := by rw [Fraction.Field.mul_inv_cancel _ hbNe]
      _ = (c : Rational) * (a : Rational) := by ring1
      _ = (((c : Int) * a : Int) : Rational) := by
              rw [IntCast.intCast_mul]
              rfl
  let R : Rational := (factorial n : Rational) * (realTruncExp1 m - realTruncExp1 n)
  have hRlo : 1 / ((n + 1 : Nat) : Rational) ≤ R := tail_lower_bound n m hm
  have hRhi : R ≤ 2 / ((n + 1 : Nat) : Rational) :=
    tail_upper_bound n m (Nat.le_trans (Nat.le_succ n) hm)
  let Z : Int := (c : Int) * a - (A : Int)
  have hScaled : (factorial n : Rational) * (realTruncExp1 m - (a : Rational) / (b : Rational)) =
      R - (Z : Rational) := by
    have hZ : (Z : Rational) = ((c : Int) * a : Int) - (A : Rational) := by
      change (((c : Int) * a - (A : Int) : Int) : Rational) = _
      rw [IntCast.sub]
      rfl
    rw [hZ, ← hfnRatio, ← hA]
    dsimp only [R]
    ring1
  have hDist := dist_int_sq_ge n hn2 R hRlo hRhi Z
  rw [← hScaled] at hDist
  rw [truncatedExp_one_eq_realPoint m, RationalEmbedding.realPoint_sub,
    RationalEmbedding.normSq_realPoint]
  have hfnSqPos : (0 : Rational) < (factorial n : Rational) ^ 2 :=
    Arithmetic.pow_pos_direct hfnPos 2
  have hmulSq : ((factorial n : Rational) * (realTruncExp1 m - (a : Rational) / (b : Rational))) ^ 2 =
      (factorial n : Rational) ^ 2 * (realTruncExp1 m - (a : Rational) / (b : Rational)) ^ 2 := by
    ring1
  rw [hmulSq] at hDist
  have hdiv := (Field.div_le_iff_pos hfnSqPos).mpr
    (by
      calc
        (1 / ((n + 1 : Nat) : Rational)) ^ 2
            ≤ (factorial n : Rational) ^ 2 * (realTruncExp1 m - (a : Rational) / (b : Rational)) ^ 2 := hDist
        _ = (realTruncExp1 m - (a : Rational) / (b : Rational)) ^ 2 * (factorial n : Rational) ^ 2 := by ring1)
  have hmarginEq : irrationalityMarginSq b =
      (1 / ((n + 1 : Nat) : Rational)) ^ 2 / (factorial n : Rational) ^ 2 := by
    unfold irrationalityMarginSq
    change 1 / ((factorial (n + 1) : Rational) ^ 2) = _
    rw [factorial_succ, NatCast.mul]
    have hsqMul : ((factorial n : Rational) * ((n + 1 : Nat) : Rational)) ^ 2 =
        (factorial n : Rational) ^ 2 * ((n + 1 : Nat) : Rational) ^ 2 := by ring1
    rw [hsqMul, Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.one_mul,
      Fraction.Field.inv_mul_direct,
      Fraction.Field.div_eq_mul_inv_direct ((1 / ((n + 1 : Nat) : Rational)) ^ 2),
      Fraction.Field.div_eq_mul_inv_direct 1 ((n + 1 : Nat) : Rational),
      Fraction.Field.one_mul,
      Fraction.Field.inv_pow_direct, Fraction.Field.inv_pow_direct]
    ring1
  rw [hmarginEq]
  exact hdiv

/-- Quantitative irrationality on finite Taylor truncations of `exp(1)` for any canonical rational `q`. -/
theorem truncatedExp_one_sub_rational_normSq_ge (q : Rational)
    (m : Nat) (hm : max q.den 2 + 1 ≤ m) :
    irrationalityMarginSq q.den ≤
      normSq (Taylor.Basic.truncatedExp (1 : Canonical) m - realPoint q) := by
  have h := truncatedExp_one_sub_ratio_normSq_ge q.num q.den q.den_pos m hm
  rw [← rational_eq_num_div_den q] at h
  exact h

/-- Certified `Division.Prepared` witness for `E.factorial - q` for any canonical rational `q`. -/
def prepared_e_factorial_sub_rational (q : Rational) :
    Division.Prepared (CoherentNamed.sub E.factorial (CoherentNamed.Coherence.exact (realPoint q))) := by
  let shifted : Division.Prepared
      (CoherentNamed.add E.factorial (CoherentNamed.Coherence.exact (-realPoint q))) :=
    ApproximationData.prepareDifference E.factorialApproximation (realPoint q)
      (max q.den 2) (irrationalityMarginSq q.den) (irrationalityMarginSq_pos q.den)
      (fun later hge => by
        change irrationalityMarginSq q.den ≤
          normSq (Taylor.Basic.truncatedExp (1 : Canonical) (later + 1) - realPoint q)
        exact truncatedExp_one_sub_rational_normSq_ge q (later + 1) (Nat.succ_le_succ hge))
  have heq : NamedEquivalent
      (CoherentNamed.add E.factorial (CoherentNamed.Coherence.exact (-realPoint q))).name
      (CoherentNamed.sub E.factorial (CoherentNamed.Coherence.exact (realPoint q))).name :=
    Name.Coherent.Arithmetic.Sum.Congruence.coherentAdd_respects
      E.factorial E.factorial
      (CoherentNamed.Coherence.exact (-realPoint q))
      (CoherentNamed.neg (CoherentNamed.Coherence.exact (realPoint q)))
      (NamedEquivalent.refl E.factorial.name)
      (neg_exact_equivalent (realPoint q))
  exact Division.Prepared.transport shifted heq

/-- Certified `Division.Prepared` witness for `E.horner - q` for any canonical rational `q`. -/
def prepared_e_horner_sub_rational (q : Rational) :
    Division.Prepared (CoherentNamed.sub E.horner (CoherentNamed.Coherence.exact (realPoint q))) :=
  Division.Prepared.transport (prepared_e_factorial_sub_rational q)
    (Name.Coherent.Law.Arithmetic.subtraction_respects
      E.factorial E.horner
      (CoherentNamed.Coherence.exact (realPoint q))
      (CoherentNamed.Coherence.exact (realPoint q))
      E.factorial_equivalent_horner
      (NamedEquivalent.refl _)).equivalent

/-- Certified `Division.Prepared` witness for `exp(1) - q` on the automatic range-reduced exponential channel. -/
def prepared_e_automatic_sub_rational (q : Rational) :
    Division.Prepared
      (CoherentNamed.sub (Progressive.Range.Coherent.exp (Named.exact 1))
        (CoherentNamed.Coherence.exact (realPoint q))) :=
  Division.Prepared.transport (prepared_e_horner_sub_rational q)
    (Name.Coherent.Law.Arithmetic.subtraction_respects
      E.horner (Progressive.Range.Coherent.exp (Named.exact 1))
      (CoherentNamed.Coherence.exact (realPoint q))
      (CoherentNamed.Coherence.exact (realPoint q))
      E.automatic_equivalent_horner.symm
      (NamedEquivalent.refl _)).equivalent

/-- Certified `Division.Prepared` witness for `E.factorial - a / b`. -/
def prepared_e_factorial_sub_ratio (a : Int) (b : Nat) (_hb : 0 < b) :
    Division.Prepared
      (CoherentNamed.sub E.factorial
        (CoherentNamed.Coherence.exact (realPoint ((a : Rational) / (b : Rational))))) :=
  prepared_e_factorial_sub_rational ((a : Rational) / (b : Rational))

/-- Certified `Division.Prepared` witness for `E.horner - a / b`. -/
def prepared_e_horner_sub_ratio (a : Int) (b : Nat) (_hb : 0 < b) :
    Division.Prepared
      (CoherentNamed.sub E.horner
        (CoherentNamed.Coherence.exact (realPoint ((a : Rational) / (b : Rational))))) :=
  prepared_e_horner_sub_rational ((a : Rational) / (b : Rational))

/-- Certified `Division.Prepared` witness for `exp(1) - a / b`. -/
def prepared_e_automatic_sub_ratio (a : Int) (b : Nat) (_hb : 0 < b) :
    Division.Prepared
      (CoherentNamed.sub (Progressive.Range.Coherent.exp (Named.exact 1))
        (CoherentNamed.Coherence.exact (realPoint ((a : Rational) / (b : Rational))))) :=
  prepared_e_automatic_sub_rational ((a : Rational) / (b : Rational))

end

end Purelib.NumberTheory.Transcendence.IrrationalityE
