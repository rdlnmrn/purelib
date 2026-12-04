module

public import Purelib.Approximation.Gaussian.Exponential.Taylor.Basic
public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Rounding.Floor
public import Purelib.NumberTheory.Prime.Above
public import Purelib.NumberTheory.Transcendence.HermiteDivisibility
public import Purelib.NumberTheory.Transcendence.TranscendenceE
public import Purelib.NumberTheory.Transcendence.TruncatedExpBounds
public import Purelib.Polynomial.Ascending.Integer.Basic
public import Purelib.Polynomial.Symmetric.Basic
public import Purelib.Polynomial.Symmetric.OrbitPolynomial
public import Purelib.Polynomial.Symmetric.Vieta
import Purelib.Algebra.NatCast
import Purelib.Algebra.Ring.IntCast
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Gaussian.Scale
import Purelib.Data.Int.Arithmetic
import Purelib.Data.Nat.Factorial.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.NumberTheory.Transcendence.Hermite
import Purelib.NumberTheory.Transcendence.PolynomialIntegralBound
import Purelib.Polynomial.Ascending.Gaussian.Arithmetic
import Purelib.Polynomial.Ascending.Gaussian.Basic
import Purelib.Polynomial.Ascending.Gaussian.Coefficient
import Purelib.Polynomial.Ascending.Gaussian.Evaluation
import Purelib.Polynomial.Ascending.Gaussian.Integral
import Purelib.Polynomial.Symmetric.ApproximateRoots
import Purelib.Polynomial.Symmetric.Reduction
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Shared Hermite weighted-orbit exponential lower bound

Provides the common constructive core for Lindemann's transcendence of `π` and
Lindemann–Weierstrass (`e^α`): Cauchy root radius bounds, universal factorial
dominance, bounded-degree Hermite divisibility, and an explicit computable
positive rational lower bound on weighted orbit exponential sums
`∑_{(v, O)} v · ∑_{w ∈ O} truncatedExp (∑_r w_r α_r) N`.
-/

namespace Purelib.NumberTheory.Transcendence.HermiteOrbitBound

open Purelib.Algebra
open Purelib.Algebra.Ring
open Purelib.Approximation.Gaussian.Exponential.Taylor.Basic (truncatedExp taylorTerm)
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.RationalEmbedding (realPoint)
open Purelib.Data.List
open Purelib.Data.Nat.Factorial.Basic (factorial factorial_zero factorial_succ factorial_pos)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.NumberTheory.Prime.Above
open Purelib.NumberTheory.Transcendence.Hermite
open Purelib.NumberTheory.Transcendence.HermiteDivisibility
open Purelib.NumberTheory.Transcendence.PolynomialIntegralBound
open Purelib.NumberTheory.Transcendence.TranscendenceE (stripLeadingZeros)
open Purelib.NumberTheory.Transcendence.TruncatedExpBounds
open Purelib.Polynomial.Ascending.Gaussian (CoefficientPolynomial)
open Purelib.Polynomial.Ascending
open Purelib.Polynomial.Ascending.Integer.Basic (eval eval_cons)
open Purelib.Polynomial.Symmetric.ApproximateRoots
open Purelib.Polynomial.Symmetric.Basic
open Purelib.Polynomial.Symmetric.OrbitPolynomial
open Purelib.Polynomial.Symmetric.Reduction
open Purelib.Polynomial.Symmetric.Vieta

/-! ## Elementary axiom-free arithmetic and norm helpers -/

private theorem pos_ne_zero {x : Rational} (hx : 0 < x) : x ≠ 0 :=
  fun h => hx.2 (by rw [h])

private theorem rat_add_nonneg {a b : Rational} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := Arithmetic.add_le_add_direct ha hb
  have h0 : (0 : Rational) + 0 = 0 := by ring0
  rw [h0] at h; exact h

private theorem rat_lt_of_lt_of_le {a b c : Rational} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  ⟨h1.1.trans h2, fun hca => h1.2 (h2.trans hca)⟩

private theorem rat_lt_of_le_of_lt {a b c : Rational} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  ⟨h1.trans h2.1, fun hca => h2.2 (hca.trans h1)⟩

private theorem rat_not_lt_of_ge {a b : Rational} (h : b ≤ a) : ¬ (a < b) :=
  fun hlt => hlt.2 h

private theorem natCast_nonneg (n : Nat) : (0 : Rational) ≤ (n : Rational) := by
  induction n with
  | zero => exact Basic.le_refl 0
  | succ n ihn =>
      rw [Nat.cast_succ]
      exact rat_add_nonneg ihn (by decide +kernel)

private theorem natCast_pos {n : Nat} (hn : 0 < n) : (0 : Rational) < (n : Rational) := by
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero _ hn)
  | succ k =>
      rw [Nat.cast_succ]
      have h0 : (0 : Rational) < (0 : Rational) + 1 := by decide +kernel
      exact rat_lt_of_lt_of_le h0 (Arithmetic.add_le_add_right_direct (natCast_nonneg k) 1)

private theorem natCast_le {a b : Nat} (h : a ≤ b) : (a : Rational) ≤ (b : Rational) := by
  have hdiff : b = a + (b - a) := (Nat.add_sub_of_le h).symm
  rw [hdiff, NatCast.add]
  have h1 := Arithmetic.add_le_add_direct (Basic.le_refl (a : Rational)) (natCast_nonneg (b - a))
  have h0 : (a : Rational) + 0 = (a : Rational) := by ring0
  rw [h0] at h1; exact h1

private theorem rat_div_pos {a b : Rational} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Fraction.Field.div_eq_mul_inv_direct]
  exact Arithmetic.mul_pos_direct ha (Fraction.Order.Field.inv_pos_direct hb)

private theorem rat_pow_nonneg {x : Rational} (hx : 0 ≤ x) (n : Nat) : 0 ≤ x ^ n := by
  induction n with
  | zero => rw [pow_zero]; decide +kernel
  | succ n ihn => rw [pow_succ]; exact Arithmetic.mul_nonneg_direct ihn hx

private theorem rat_pow_pos {x : Rational} (hx : 0 < x) (n : Nat) : 0 < x ^ n := by
  induction n with
  | zero => rw [pow_zero]; decide +kernel
  | succ n ihn => rw [pow_succ]; exact Arithmetic.mul_pos_direct ihn hx

private theorem rat_mul_le_mul_left_direct {a b c : Rational} (hab : a ≤ b) (hc : 0 ≤ c) :
    c * a ≤ c * b :=
  Arithmetic.mul_le_mul_of_nonneg_left_direct hab hc

private theorem rat_mul_le_mul_right_direct {a b c : Rational} (hab : a ≤ b) (hc : 0 ≤ c) :
    a * c ≤ b * c :=
  Arithmetic.mul_le_mul_of_nonneg_right_direct hab hc

private theorem min_pos_rat {a b : Rational} (ha : 0 < a) (hb : 0 < b) :
    ∃ c : Rational, 0 < c ∧ c ≤ a ∧ c ≤ b := by
  cases Basic.le_total a b with
  | inl h => exact ⟨a, ha, Basic.le_refl a, h⟩
  | inr h => exact ⟨b, hb, h, Basic.le_refl b⟩

private theorem normSq_sub_le_sq_nonneg {u v : Canonical} {A B : Rational}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hu : normSq u ≤ A ^ 2) (hv : normSq v ≤ B ^ 2) :
    normSq (u - v) ≤ (A + B) ^ 2 := by
  have heq : u - v = u + (-v) := by ring0
  rw [heq]
  exact normSq_add_le_sq_nonneg hA hB hu (by rw [Norm.Basic.normSq_neg]; exact hv)

private theorem normSq_mul_le_sq {u v : Canonical} {A B : Rational}
    (hu : normSq u ≤ A ^ 2) (hv : normSq v ≤ B ^ 2) :
    normSq (u * v) ≤ (A * B) ^ 2 := by
  rw [Norm.Basic.normSq_mul]
  have heq : (A * B) ^ 2 = A ^ 2 * B ^ 2 := by ring0
  rw [heq]
  exact Arithmetic.mul_le_mul_direct hu hv (Norm.Basic.normSq_nonneg v) (Arithmetic.sq_nonneg_direct A)

private theorem normSq_pow_eq (z : Canonical) (n : Nat) : normSq (z ^ n) = (normSq z) ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, Norm.Basic.normSq_one]
  | succ n ihn => rw [pow_succ, pow_succ, Norm.Basic.normSq_mul, ihn]

private theorem normSq_ge_of_sub_close {x y : Canonical} {A B : Rational}
    (_hA : 0 ≤ A) (hB : 0 ≤ B) (hBA : B ≤ A)
    (hx : A ^ 2 ≤ normSq x) (hxy : normSq (x - y) ≤ B ^ 2) :
    (A - B) ^ 2 ≤ normSq y := by
  cases Basic.le_total ((A - B) ^ 2) (normSq y) with
  | inl h => exact h
  | inr hle =>
      -- If `normSq y ≤ (A - B)^2`, then `normSq x = normSq ((x - y) + y) ≤ (B + (A - B))^2 = A^2`.
      -- Wait: equality could hold; prove strict `<` cannot happen, so `normSq y = (A - B)^2`!
      cases decEq (normSq y) ((A - B) ^ 2) with
      | isTrue heq => rw [heq]
      | isFalse hne =>
          exfalso
          -- Actually use `A - B ≥ 0`: if `normSq y < (A - B)^2`, then `normSq x < A^2`!
          have hABnn : 0 ≤ A - B := by
            have := Arithmetic.add_le_add_right_direct hBA (-B)
            have hL : B + -B = 0 := by ring0
            have hR : A + -B = A - B := by ring0
            rw [hL, hR] at this; exact this
          have hlt : normSq y < (A - B) ^ 2 := ⟨hle, fun hge => hne (Basic.le_antisymm _ _ hle hge)⟩
          have hABpos : 0 < A - B := by
            cases decEq (A - B) 0 with
            | isTrue h0 =>
                rw [h0] at hlt
                have h00 : (0 : Rational) ^ 2 = 0 := by ring0
                rw [h00] at hlt
                exact False.elim (rat_not_lt_of_ge (Norm.Basic.normSq_nonneg y) hlt)
            | isFalse h0 =>
                exact ⟨hABnn, fun hle0 => h0 (Basic.le_antisymm _ _ hle0 hABnn)⟩
          -- `normSq x = normSq ((x - y) + y) = normSq (x - y) + normSq y + 2 (Re1 Re2 + Im1 Im2)`
          -- We know `2 (Re1 Re2 + Im1 Im2) ≤ 2 B (A - B)` by `normSq_add_le_sq_nonneg`, wait:
          -- `(B + (A - B))^2 = B^2 + (A - B)^2 + 2 B (A - B)`, so strict `<` on `normSq y`
          -- forces strict `<` on `normSq x`.
          have hcs : 2 * ((x - y).re * y.re + (x - y).im * y.im) ≤ 2 * B * (A - B) := by
            have h1 : normSq ((x - y) + y) ≤ (B + (A - B)) ^ 2 :=
              normSq_add_le_sq_nonneg hB hABnn hxy hle
            -- Wait: `hcs` doesn't follow from `h1` alone, prove Cauchy-Schwarz directly!
            have hsq : ((x - y).re * y.re + (x - y).im * y.im) ^ 2 ≤ (B * (A - B)) ^ 2 := by
              have hdiff : normSq (x - y) * normSq y - ((x - y).re * y.re + (x - y).im * y.im) ^ 2 =
                  ((x - y).re * y.im - (x - y).im * y.re) ^ 2 := by unfold normSq; ring0
              have hnn : 0 ≤ normSq (x - y) * normSq y - ((x - y).re * y.re + (x - y).im * y.im) ^ 2 := by
                rw [hdiff]; exact Arithmetic.sq_nonneg_direct _
              have hle1 : ((x - y).re * y.re + (x - y).im * y.im) ^ 2 ≤ normSq (x - y) * normSq y := by
                have := Arithmetic.add_le_add_right_direct hnn (((x - y).re * y.re + (x - y).im * y.im) ^ 2)
                have hL : (0 : Rational) + ((x - y).re * y.re + (x - y).im * y.im) ^ 2 =
                    ((x - y).re * y.re + (x - y).im * y.im) ^ 2 := by ring0
                have hR : normSq (x - y) * normSq y - ((x - y).re * y.re + (x - y).im * y.im) ^ 2 +
                    ((x - y).re * y.re + (x - y).im * y.im) ^ 2 = normSq (x - y) * normSq y := by ring0
                rw [hL, hR] at this; exact this
              have hle2 : normSq (x - y) * normSq y ≤ B ^ 2 * (A - B) ^ 2 :=
                Arithmetic.mul_le_mul_direct hxy hle (Norm.Basic.normSq_nonneg y) (Arithmetic.sq_nonneg_direct B)
              have heq : B ^ 2 * (A - B) ^ 2 = (B * (A - B)) ^ 2 := by ring0
              rw [← heq]; exact hle1.trans hle2
            cases Basic.le_total ((x - y).re * y.re + (x - y).im * y.im) (B * (A - B)) with
            | inl h =>
                have hmul := rat_mul_le_mul_left_direct h (by decide : (0 : Rational) ≤ 2)
                have hR : 2 * (B * (A - B)) = 2 * B * (A - B) := by ring0
                rw [hR] at hmul; exact hmul
            | inr hge =>
                have hnn : 0 ≤ B * (A - B) := Arithmetic.mul_nonneg_direct hB hABnn
                have hsq2 : (B * (A - B)) ^ 2 ≤ ((x - y).re * y.re + (x - y).im * y.im) ^ 2 :=
                  Arithmetic.pow_le_pow_direct hnn hge 2
                have heqSq : ((x - y).re * y.re + (x - y).im * y.im) ^ 2 = (B * (A - B)) ^ 2 :=
                  Basic.le_antisymm _ _ hsq hsq2
                -- Then `(u - v)(u + v) = 0` with `u ≥ v ≥ 0` so `u = v`!
                have hdiff0 : (((x - y).re * y.re + (x - y).im * y.im) - B * (A - B)) *
                    (((x - y).re * y.re + (x - y).im * y.im) + B * (A - B)) = 0 := by
                  have hfac : (((x - y).re * y.re + (x - y).im * y.im) - B * (A - B)) *
                      (((x - y).re * y.re + (x - y).im * y.im) + B * (A - B)) =
                    ((x - y).re * y.re + (x - y).im * y.im) ^ 2 - (B * (A - B)) ^ 2 := by ring0
                  rw [hfac, heqSq]; ring0
                cases decEq ((x - y).re * y.re + (x - y).im * y.im) (B * (A - B)) with
                | isTrue he =>
                    rw [he]
                    have hR : 2 * (B * (A - B)) = 2 * B * (A - B) := by ring0
                    rw [hR]
                | isFalse hneq =>
                    exfalso
                    have hlt1 : B * (A - B) < (x - y).re * y.re + (x - y).im * y.im :=
                      ⟨hge, fun hle1 => hneq (Basic.le_antisymm _ _ hle1 hge)⟩
                    have hp1 : 0 < ((x - y).re * y.re + (x - y).im * y.im) - B * (A - B) := by
                      have := Arithmetic.add_lt_add_right_direct hlt1 (-(B * (A - B)))
                      have hL : B * (A - B) + -(B * (A - B)) = 0 := by ring0
                      have hR : (x - y).re * y.re + (x - y).im * y.im + -(B * (A - B)) =
                          ((x - y).re * y.re + (x - y).im * y.im) - B * (A - B) := by ring0
                      rw [hL, hR] at this; exact this
                    have hp2 : 0 < ((x - y).re * y.re + (x - y).im * y.im) + B * (A - B) :=
                      rat_lt_of_le_of_lt (rat_add_nonneg hnn hnn)
                        (Arithmetic.add_lt_add_right_direct hlt1 (B * (A - B)))
                    have hpos := Arithmetic.mul_pos_direct hp1 hp2
                    rw [hdiff0] at hpos
                    exact hpos.2 (Basic.le_refl 0)
          have hexp : normSq x = normSq (x - y) + normSq y + 2 * ((x - y).re * y.re + (x - y).im * y.im) := by
            have hxEq : x = (x - y) + y := by ring0
            conv_lhs => rw [hxEq]
            unfold normSq
            change ((x - y).re + y.re) ^ 2 + ((x - y).im + y.im) ^ 2 = _
            ring0
          have hltX : normSq x < A ^ 2 := by
            rw [hexp]
            have h1 : normSq (x - y) + normSq y < B ^ 2 + (A - B) ^ 2 := by
              have hle1 := Arithmetic.add_le_add_right_direct hxy (normSq y)
              have hlt2 := Arithmetic.add_lt_add_left_direct hlt (B ^ 2)
              exact rat_lt_of_le_of_lt hle1 hlt2
            have h2 := Arithmetic.add_le_add_direct (Basic.le_refl (B ^ 2 + (A - B) ^ 2)) hcs
            have h3 := Arithmetic.add_lt_add_right_direct h1 (2 * ((x - y).re * y.re + (x - y).im * y.im))
            have htot := rat_lt_of_lt_of_le h3 h2
            have hAeq : B ^ 2 + (A - B) ^ 2 + 2 * B * (A - B) = A ^ 2 := by ring0
            rw [hAeq] at htot; exact htot
          exact rat_not_lt_of_ge hx hltX

private theorem normSq_intCast_eq (c : Int) :
    normSq (c : Canonical) = ((c.natAbs : Rational)) ^ 2 := by
  have hofNatC : ∀ k : Nat, ((Int.ofNat k : Int) : Canonical) = (k : Canonical) :=
    fun k => AddGroupWithOne.intCast_ofNat k
  have hofNatR : ∀ k : Nat, ((Int.ofNat k : Int) : Rational) = (k : Rational) :=
    fun k => AddGroupWithOne.intCast_ofNat k
  have hre : (c : Canonical).re = (c : Rational) := by
    cases c with
    | ofNat n =>
        rw [hofNatC n, hofNatR n]
        induction n with
        | zero => rfl
        | succ n ihn => rw [Nat.cast_succ, Nat.cast_succ]; exact congrArg (· + 1) ihn
    | negSucc n =>
        change (-(↑(n + 1) : Canonical)).re = -(↑(n + 1) : Rational)
        have h1 : (-(↑(n + 1) : Canonical)).re = -((↑(n + 1) : Canonical).re) := rfl
        rw [h1]; congr 1
        induction n + 1 with
        | zero => rfl
        | succ k ihk => rw [Nat.cast_succ, Nat.cast_succ]; exact congrArg (· + 1) ihk
  have him : (c : Canonical).im = 0 := by
    have h0 : ∀ k : Nat, (k : Canonical).im = 0 := by
      intro k; induction k with
      | zero => rfl
      | succ k ihk => rw [Nat.cast_succ]; change (k : Canonical).im + 0 = 0; rw [ihk]; ring0
    cases c with
    | ofNat n => rw [hofNatC n]; exact h0 n
    | negSucc n => change -((↑(n + 1) : Canonical).im) = 0; rw [h0]; ring0
  unfold normSq; rw [hre, him]
  have hsq : (c : Rational) ^ 2 = ((c.natAbs : Rational)) ^ 2 := by
    cases c with
    | ofNat n => rw [hofNatR n]; rfl
    | negSucc n => change (-(↑(n + 1) : Rational)) ^ 2 = ((n + 1 : Nat) : Rational) ^ 2; ring0
  rw [hsq]; ring0

private theorem int_pow_cast_canonical (a : Int) (n : Nat) :
    ((Int.pow a n : Int) : Canonical) = (a : Canonical) ^ n := by
  induction n with
  | zero =>
      have h0 : Int.pow a 0 = 1 := by cases a <;> rfl
      rw [h0, pow_zero]
      exact (AddGroupWithOne.intCast_ofNat 1).trans
        ((Nat.cast_succ 0).trans (by rw [Nat.cast_zero, zero_add]))
  | succ n ihn =>
      have hsucc : Int.pow a (n + 1) = Int.pow a n * a := by
        cases a with
        | ofNat _ => rfl
        | negSucc t =>
            have hnegOf : ∀ u : Nat, Int.negOfNat u = -((u : Int)) := fun u => by cases u <;> rfl
            have hneg : Int.negSucc t = -(((t + 1 : Nat) : Int)) := rfl
            change (if (n + 1) % 2 = 0 then Int.ofNat ((t + 1) ^ (n + 1))
                else Int.negOfNat ((t + 1) ^ (n + 1))) =
              (if n % 2 = 0 then Int.ofNat ((t + 1) ^ n)
                else Int.negOfNat ((t + 1) ^ n)) * Int.negSucc t
            have hp : (((t + 1) ^ (n + 1) : Nat) : Int) =
                (((t + 1) ^ n : Nat) : Int) * ((t + 1 : Nat) : Int) := rfl
            cases Nat.decEq (n % 2) 0 with
            | isTrue h0 =>
                have h1 : ¬ ((n + 1) % 2 = 0) := by omega0
                rw [ite_eq_right h1, ite_eq_left h0, hnegOf, hneg]
                change -((((t + 1) ^ (n + 1) : Nat) : Int)) =
                  (((t + 1) ^ n : Nat) : Int) * -((t + 1 : Nat) : Int)
                rw [hp]; ring0
            | isFalse h0 =>
                have h1 : (n + 1) % 2 = 0 := by omega0
                rw [ite_eq_left h1, ite_eq_right h0, hnegOf, hneg]
                change (((t + 1) ^ (n + 1) : Nat) : Int) =
                  -((((t + 1) ^ n : Nat) : Int)) * -((t + 1 : Nat) : Int)
                rw [hp]; ring0
      rw [hsucc, IntCast.intCast_mul, ihn, pow_succ]

private theorem int_pow_succ (a : Int) (k : Nat) : Int.pow a (k + 1) = Int.pow a k * a := by
  cases a with
  | ofNat _ => rfl
  | negSucc t =>
      have hnegOf : ∀ u : Nat, Int.negOfNat u = -((u : Int)) := fun u => by cases u <;> rfl
      have hneg : Int.negSucc t = -(((t + 1 : Nat) : Int)) := rfl
      change (if (k + 1) % 2 = 0 then Int.ofNat ((t + 1) ^ (k + 1))
          else Int.negOfNat ((t + 1) ^ (k + 1))) =
        (if k % 2 = 0 then Int.ofNat ((t + 1) ^ k)
          else Int.negOfNat ((t + 1) ^ k)) * Int.negSucc t
      have hp : (((t + 1) ^ (k + 1) : Nat) : Int) =
          (((t + 1) ^ k : Nat) : Int) * ((t + 1 : Nat) : Int) := rfl
      cases Nat.decEq (k % 2) 0 with
      | isTrue h0 =>
          have h1 : ¬ ((k + 1) % 2 = 0) := by omega0
          rw [ite_eq_right h1, ite_eq_left h0, hnegOf, hneg]
          change -((((t + 1) ^ (k + 1) : Nat) : Int)) =
            (((t + 1) ^ k : Nat) : Int) * -((t + 1 : Nat) : Int)
          rw [hp]; ring0
      | isFalse h0 =>
          have h1 : (k + 1) % 2 = 0 := by omega0
          rw [ite_eq_left h1, ite_eq_right h0, hnegOf, hneg]
          change (((t + 1) ^ (k + 1) : Nat) : Int) =
            -((((t + 1) ^ k : Nat) : Int)) * -((t + 1 : Nat) : Int)
          rw [hp]; ring0

private theorem int_pow_add (a : Int) (m n : Nat) :
    Int.pow a (m + n) = Int.pow a m * Int.pow a n := by
  induction n with
  | zero =>
      have h0 : Int.pow a 0 = 1 := by cases a <;> rfl
      rw [Nat.add_zero, h0]; ring0
  | succ n ihn =>
      rw [Nat.add_succ, int_pow_succ, ihn, int_pow_succ]; ring0

private theorem natAbs_int_pow_local (a : Int) (k : Nat) : (Int.pow a k).natAbs = a.natAbs ^ k := by
  cases a with
  | ofNat _ => rfl
  | negSucc n =>
      change (if k % 2 = 0 then Int.ofNat ((n + 1) ^ k) else Int.negOfNat ((n + 1) ^ k)).natAbs =
        (n + 1) ^ k
      cases Nat.decEq (k % 2) 0 with
      | isTrue h => rw [ite_eq_left h]; rfl
      | isFalse h => rw [ite_eq_right h]; exact Int.natAbs_negOfNat ((n + 1) ^ k)

private theorem normSq_finSum_le {n : Nat} (f : Fin n → Canonical) {B : Rational}
    (hB : 0 ≤ B) (hf : ∀ i : Fin n, normSq (f i) ≤ B ^ 2) :
    normSq (finSum f) ≤ ((n : Rational) * B) ^ 2 := by
  induction n with
  | zero =>
      change normSq 0 ≤ ((0 : Rational) * B) ^ 2
      rw [Norm.Basic.normSq_zero]
      have h0 : ((0 : Rational) * B) ^ 2 = 0 := by ring0
      rw [h0]
  | succ n ihn =>
      change normSq (f 0 + finSum (fun j => f j.succ)) ≤ _
      have htail := ihn (fun j => f j.succ) (fun j => hf j.succ)
      have hnB : 0 ≤ (n : Rational) * B := Arithmetic.mul_nonneg_direct (natCast_nonneg n) hB
      have h1 := normSq_add_le_sq_nonneg hB hnB (hf 0) htail
      have hcast : ((n + 1 : Nat) : Rational) * B = B + (n : Rational) * B := by
        rw [Nat.cast_succ]; ring0
      rw [hcast]; exact h1

private theorem finSum_congr {n : Nat} {f g : Fin n → Canonical} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ n ihn =>
      change f 0 + finSum (fun j => f j.succ) = g 0 + finSum (fun j => g j.succ)
      rw [h 0, ihn (fun j => h j.succ)]

private theorem finSum_add {n : Nat} (f g : Fin n → Canonical) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => change (0 : Canonical) = 0 + 0; ring0
  | succ n ihn =>
      change (f 0 + g 0) + finSum (fun j => f j.succ + g j.succ) =
        (f 0 + finSum (fun j => f j.succ)) + (g 0 + finSum (fun j => g j.succ))
      rw [ihn (fun j => f j.succ) (fun j => g j.succ)]; ring0

private theorem finSum_sub {n : Nat} (f g : Fin n → Canonical) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  induction n with
  | zero => change (0 : Canonical) = 0 - 0; ring0
  | succ n ihn =>
      change (f 0 - g 0) + finSum (fun j => f j.succ - g j.succ) =
        (f 0 + finSum (fun j => f j.succ)) - (g 0 + finSum (fun j => g j.succ))
      rw [ihn (fun j => f j.succ) (fun j => g j.succ)]; ring0

private theorem finSum_mul_right {n : Nat} (f : Fin n → Canonical) (c : Canonical) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction n with
  | zero => change (0 : Canonical) = 0 * c; ring0
  | succ n ihn =>
      change f 0 * c + finSum (fun j => f j.succ * c) = (f 0 + finSum (fun j => f j.succ)) * c
      rw [ihn (fun j => f j.succ)]; ring0

/-! ## Coefficient sum, trailing-zero trimming, Cauchy root radius, and universal factorial dominance -/

public section

/-- Sum of absolute values of coefficients of an ascending integer polynomial. -/
@[expose] def coeffSumAbs : List Int → Nat
  | [] => 0
  | c :: rest => c.natAbs + coeffSumAbs rest

/-- Explicit Cauchy root radius `1 + coeffSumAbs Q` (always `≥ 1`). -/
@[expose] def cauchyRadius (Q : List Int) : Nat :=
  1 + coeffSumAbs Q

/-- Trim trailing zero coefficients from an ascending integer polynomial. -/
@[expose] def trimTrailingZeros : List Int → List Int
  | [] => []
  | c :: rest =>
      match trimTrailingZeros rest with
      | [] =>
          match c with
          | Int.ofNat 0 => []
          | _ => [c]
      | t => c :: t

/-- Sum of absolute values of entries of an `IntVec m`. -/
@[expose] def intVecL1 : ∀ {m : Nat}, IntVec m → Nat
  | 0, .nil => 0
  | _ + 1, .cons a rest => a.natAbs + intVecL1 rest

/-- Maximum `L¹` norm of vectors in an orbit list `O`. -/
@[expose] def maxOrbitL1 {m : Nat} : List (IntVec m) → Nat
  | [] => 0
  | w :: rest =>
      let r := maxOrbitL1 rest
      let v := intVecL1 w
      if v ≤ r then r else v

end

public theorem eval_trimTrailingZeros (z : Canonical) :
    ∀ P : List Int, eval (trimTrailingZeros P) z = eval P z
  | [] => rfl
  | c :: rest => by
      have ih := eval_trimTrailingZeros z rest
      change eval (match trimTrailingZeros rest with
        | [] => match c with | Int.ofNat 0 => [] | _ => [c]
        | t => c :: t) z = eval (c :: rest) z
      cases htr : trimTrailingZeros rest with
      | nil =>
          rw [htr] at ih
          have h0 : eval rest z = 0 := ih.symm
          rw [eval_cons, h0]
          cases c with
          | ofNat n =>
              cases n with
              | zero =>
                  change (0 : Canonical) = ((0 : Int) : Canonical) + z * 0
                  rw [IntCast.cast_zero]; ring0
              | succ k =>
                  change eval [Int.ofNat (k + 1)] z = _
                  rw [eval_cons]; change ((Int.ofNat (k + 1) : Int) : Canonical) + z * 0 = _; ring0
          | negSucc n =>
              change eval [Int.negSucc n] z = _
              rw [eval_cons]; change ((Int.negSucc n : Int) : Canonical) + z * 0 = _; ring0
      | cons a as =>
          change (c : Canonical) + z * eval (a :: as) z = (c : Canonical) + z * eval rest z
          rw [← htr, ih]

public theorem coeff_trimTrailingZeros :
    ∀ (P : List Int) (k : Nat), coeff (trimTrailingZeros P) k = coeff P k
  | [], _ => rfl
  | c :: rest, k => by
      have ih := coeff_trimTrailingZeros rest
      change coeff (match trimTrailingZeros rest with
        | [] => match c with | Int.ofNat 0 => [] | _ => [c]
        | t => c :: t) k = coeff (c :: rest) k
      cases htr : trimTrailingZeros rest with
      | nil =>
          cases k with
          | zero =>
              cases c with
              | ofNat n =>
                  cases n with
                  | zero => rfl
                  | succ _ => rfl
              | negSucc _ => rfl
          | succ k' =>
              have h0 : coeff rest k' = 0 := by have := ih k'; rw [htr] at this; exact this.symm
              change _ = coeff rest k'
              rw [h0]
              cases c with
              | ofNat n => cases n <;> rfl
              | negSucc _ => rfl
      | cons a as =>
          cases k with
          | zero => rfl
          | succ k' =>
              change coeff (a :: as) k' = coeff rest k'
              rw [← htr]; exact ih k'

public theorem trimTrailingZeros_lead_ne_zero :
    ∀ P : List Int, trimTrailingZeros P ≠ [] →
      coeff (trimTrailingZeros P) ((trimTrailingZeros P).length - 1) ≠ 0
  | [], h => False.elim (h rfl)
  | c :: rest, hne => by
      have ih := trimTrailingZeros_lead_ne_zero rest
      cases htr : trimTrailingZeros rest with
      | nil =>
          cases c with
          | ofNat n =>
              cases n with
              | zero =>
                  have hdef : trimTrailingZeros (Int.ofNat 0 :: rest) = [] := by
                    change (match trimTrailingZeros rest with | [] => _ | t => _) = []
                    rw [htr]; rfl
                  exact False.elim (hne hdef)
              | succ k =>
                  have hdef : trimTrailingZeros (Int.ofNat (k + 1) :: rest) = [Int.ofNat (k + 1)] := by
                    change (match trimTrailingZeros rest with | [] => _ | t => _) = _
                    rw [htr]; rfl
                  rw [hdef]; intro h0; cases h0
          | negSucc n =>
              have hdef : trimTrailingZeros (Int.negSucc n :: rest) = [Int.negSucc n] := by
                change (match trimTrailingZeros rest with | [] => _ | t => _) = _
                rw [htr]
              rw [hdef]; intro h0; cases h0
      | cons a as =>
          have hdef : trimTrailingZeros (c :: rest) = c :: a :: as := by
            change (match trimTrailingZeros rest with | [] => _ | t => _) = _
            rw [htr]
          rw [hdef]
          have hneRest : trimTrailingZeros rest ≠ [] := by rw [htr]; intro hc; cases hc
          have hih := ih hneRest
          rw [htr] at hih
          exact hih

public theorem trimTrailingZeros_ne_nil_of_exists_ne_zero (P : List Int)
    (h : ∃ k : Nat, coeff P k ≠ 0) : trimTrailingZeros P ≠ [] := by
  intro hnil
  obtain ⟨k, hk⟩ := h
  have hc := coeff_trimTrailingZeros P k
  rw [hnil] at hc
  exact hk hc.symm

/-- Evaluate-bound for an integer polynomial `P` on `normSq z ≤ R^2` (`1 ≤ R`):
`normSq (eval P z) ≤ (coeffSumAbs P * R^P.length)^2`. -/
public theorem normSq_eval_int_le {R : Rational} (hR : 1 ≤ R) :
    ∀ (P : List Int) (z : Canonical), normSq z ≤ R ^ 2 →
      normSq (eval P z) ≤ ((coeffSumAbs P : Rational) * R ^ P.length) ^ 2
  | [], _, _ => by
      change normSq (0 : Canonical) ≤ ((0 : Rational) * R ^ 0) ^ 2
      rw [Norm.Basic.normSq_zero, pow_zero]
      have h0 : ((0 : Rational) * 1) ^ 2 = 0 := by ring0
      rw [h0]
  | c :: rest, z, hz => by
      rw [eval_cons]
      have hRnn : 0 ≤ R := (by decide : (0 : Rational) ≤ 1).trans hR
      have hih := normSq_eval_int_le hR rest z hz
      have hpow1 : (1 : Rational) ≤ R ^ (rest.length + 1) := by
        have h := Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1) hR (rest.length + 1)
        have h1 : ∀ n : Nat, (1 : Rational) ^ n = 1 := by
          intro n; induction n with | zero => rfl | succ n ihn => rw [pow_succ, ihn]; ring0
        rw [h1] at h; exact h
      have hcB : normSq (c : Canonical) ≤ ((c.natAbs : Rational) * R ^ (rest.length + 1)) ^ 2 := by
        rw [normSq_intCast_eq]
        have hle : (c.natAbs : Rational) ≤ (c.natAbs : Rational) * R ^ (rest.length + 1) := by
          have := rat_mul_le_mul_left_direct hpow1 (natCast_nonneg c.natAbs)
          have hL : (c.natAbs : Rational) * 1 = (c.natAbs : Rational) := by ring0
          rw [hL] at this; exact this
        exact Arithmetic.pow_le_pow_direct (natCast_nonneg c.natAbs) hle 2
      have hmul := normSq_mul_le_sq hz hih
      have hmulEq : R * ((coeffSumAbs rest : Rational) * R ^ rest.length) =
          (coeffSumAbs rest : Rational) * R ^ (rest.length + 1) := by
        rw [pow_succ]; generalize R ^ rest.length = Rn; ring0
      rw [hmulEq] at hmul
      have hpowNN := rat_pow_nonneg hRnn (rest.length + 1)
      have hadd := normSq_add_le_sq_nonneg
        (Arithmetic.mul_nonneg_direct (natCast_nonneg c.natAbs) hpowNN)
        (Arithmetic.mul_nonneg_direct (natCast_nonneg (coeffSumAbs rest)) hpowNN) hcB hmul
      have hsumEq : (c.natAbs : Rational) * R ^ (rest.length + 1) +
            (coeffSumAbs rest : Rational) * R ^ (rest.length + 1) =
          ((coeffSumAbs (c :: rest) : Nat) : Rational) * R ^ (c :: rest).length := by
        change (c.natAbs : Rational) * R ^ (rest.length + 1) +
            (coeffSumAbs rest : Rational) * R ^ (rest.length + 1) =
          (((c.natAbs + coeffSumAbs rest : Nat) : Rational)) * R ^ (rest.length + 1)
        rw [NatCast.add]; generalize R ^ (rest.length + 1) = Rn1; ring0
      rw [hsumEq] at hadd; exact hadd

private theorem normSq_add_le_sq_scaled {u v : Canonical} {A B P : Rational}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hP : 0 ≤ P)
    (hu : normSq u ≤ A ^ 2 * P) (hv : normSq v ≤ B ^ 2 * P) :
    normSq (u + v) ≤ (A + B) ^ 2 * P := by
  have hcs : (2 * (u.re * v.re + u.im * v.im)) ^ 2 ≤ (2 * A * B * P) ^ 2 := by
    have hdiff : normSq u * normSq v - (u.re * v.re + u.im * v.im) ^ 2 =
        (u.re * v.im - u.im * v.re) ^ 2 := by unfold normSq; ring0
    have hnn : 0 ≤ normSq u * normSq v - (u.re * v.re + u.im * v.im) ^ 2 := by
      rw [hdiff]; exact Arithmetic.sq_nonneg_direct _
    have hle1 : (u.re * v.re + u.im * v.im) ^ 2 ≤ normSq u * normSq v := by
      have := Arithmetic.add_le_add_right_direct hnn ((u.re * v.re + u.im * v.im) ^ 2)
      have hL : (0 : Rational) + (u.re * v.re + u.im * v.im) ^ 2 =
          (u.re * v.re + u.im * v.im) ^ 2 := by ring0
      have hR : normSq u * normSq v - (u.re * v.re + u.im * v.im) ^ 2 +
          (u.re * v.re + u.im * v.im) ^ 2 = normSq u * normSq v := by ring0
      rw [hL, hR] at this; exact this
    have hle2 : normSq u * normSq v ≤ (A ^ 2 * P) * (B ^ 2 * P) :=
      Arithmetic.mul_le_mul_direct hu hv (Norm.Basic.normSq_nonneg v)
        (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct A) hP)
    have h3 : (u.re * v.re + u.im * v.im) ^ 2 ≤ (A * B * P) ^ 2 := by
      have heq : (A ^ 2 * P) * (B ^ 2 * P) = (A * B * P) ^ 2 := by ring0
      rw [← heq]; exact hle1.trans hle2
    have h4 : (2 * (u.re * v.re + u.im * v.im)) ^ 2 =
        4 * (u.re * v.re + u.im * v.im) ^ 2 := by ring0
    have h5 : (2 * A * B * P) ^ 2 = 4 * (A * B * P) ^ 2 := by ring0
    rw [h4, h5]; exact rat_mul_le_mul_left_direct h3 (by decide : (0 : Rational) ≤ 4)
  have hcross : 2 * (u.re * v.re + u.im * v.im) ≤ 2 * A * B * P := by
    have hRnn : 0 ≤ 2 * A * B * P :=
      Arithmetic.mul_nonneg_direct
        (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide +kernel) hA) hB) hP
    cases Basic.le_total (2 * (u.re * v.re + u.im * v.im)) (2 * A * B * P) with
    | inl h => exact h
    | inr hge1 =>
        cases decEq (2 * (u.re * v.re + u.im * v.im)) (2 * A * B * P) with
        | isTrue he => rw [he]
        | isFalse hne1 =>
            exfalso
            have hlt1 : 2 * A * B * P < 2 * (u.re * v.re + u.im * v.im) :=
              ⟨hge1, fun hle1 => hne1 (Basic.le_antisymm _ _ hle1 hge1)⟩
            have hp1 : 0 < 2 * (u.re * v.re + u.im * v.im) - 2 * A * B * P := by
              have := Arithmetic.add_lt_add_right_direct hlt1 (-(2 * A * B * P))
              have hL : 2 * A * B * P + -(2 * A * B * P) = 0 := by ring0
              have hR : 2 * (u.re * v.re + u.im * v.im) + -(2 * A * B * P) =
                  2 * (u.re * v.re + u.im * v.im) - 2 * A * B * P := by ring0
              rw [hL, hR] at this; exact this
            have hp2 : 0 < 2 * (u.re * v.re + u.im * v.im) + 2 * A * B * P :=
              rat_lt_of_le_of_lt (rat_add_nonneg hRnn hRnn)
                (Arithmetic.add_lt_add_right_direct hlt1 (2 * A * B * P))
            have hp := Arithmetic.mul_pos_direct hp1 hp2
            have hfac : (2 * (u.re * v.re + u.im * v.im) - 2 * A * B * P) *
                (2 * (u.re * v.re + u.im * v.im) + 2 * A * B * P) =
                (2 * (u.re * v.re + u.im * v.im)) ^ 2 - (2 * A * B * P) ^ 2 := by ring0
            rw [hfac] at hp
            have hltSq : (2 * A * B * P) ^ 2 < (2 * (u.re * v.re + u.im * v.im)) ^ 2 := by
              have := Arithmetic.add_lt_add_right_direct hp ((2 * A * B * P) ^ 2)
              have hL : (0 : Rational) + (2 * A * B * P) ^ 2 = (2 * A * B * P) ^ 2 := by ring0
              have hR : (2 * (u.re * v.re + u.im * v.im)) ^ 2 - (2 * A * B * P) ^ 2 +
                  (2 * A * B * P) ^ 2 = (2 * (u.re * v.re + u.im * v.im)) ^ 2 := by ring0
              rw [hL, hR] at this; exact this
            exact rat_not_lt_of_ge hcs hltSq
  have hexp : normSq (u + v) = normSq u + normSq v + 2 * (u.re * v.re + u.im * v.im) := by
    unfold normSq; change (u.re + v.re) ^ 2 + (u.im + v.im) ^ 2 = _; ring0
  have hR : (A + B) ^ 2 * P = A ^ 2 * P + B ^ 2 * P + 2 * A * B * P := by ring0
  rw [hexp, hR]
  exact Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct hu hv) hcross

private theorem poly_split_lead (z : Canonical) :
    ∀ (l : List Int) (n : Nat), l.length = n + 1 →
      ∃ init : List Int, init.length = n ∧ coeffSumAbs init ≤ coeffSumAbs l ∧
        eval l z = eval init z + (coeff l n : Canonical) * z ^ n
  | [], _, h => False.elim (by change 0 = _ + 1 at h; omega0)
  | [a], 0, _ => by
      refine ⟨[], rfl, Nat.zero_le _, ?_⟩
      rw [eval_cons, pow_zero]
      have hring : ∀ x : Canonical, x + z * 0 = 0 + x * 1 := fun x => by ring0
      exact hring (a : Canonical)
  | _ :: _ :: r, 0, hn => False.elim (by change r.length + 2 = 1 at hn; omega0)
  | a :: rest, n' + 1, hn => by
      have hrestLen : rest.length = n' + 1 := by change rest.length + 1 = n' + 2 at hn; omega0
      obtain ⟨init, hlenI, hsumI, hevI⟩ := poly_split_lead z rest n' hrestLen
      refine ⟨a :: init, congrArg Nat.succ hlenI, Nat.add_le_add_left hsumI a.natAbs, ?_⟩
      rw [eval_cons, eval_cons, hevI, pow_succ]
      have hring : ∀ x y w t : Canonical, x + z * (y + w * t) = (x + z * y) + w * (t * z) :=
        fun x y w t => by ring0
      exact hring (a : Canonical) (eval init z) (coeff rest n' : Canonical) (z ^ n')

private theorem poly_eval_init_bound (z : Canonical) (hnsGe1 : (1 : Rational) ≤ normSq z) :
    ∀ (l : List Int), normSq (eval l z) ≤
      ((coeffSumAbs l : Rational) ^ 2) * (normSq z) ^ (l.length - 1)
  | [] => by
      change normSq (0 : Canonical) ≤ (0 : Rational) ^ 2 * (normSq z) ^ (0 - 1)
      rw [Norm.Basic.normSq_zero]
      have h0 : (0 : Rational) ^ 2 * (normSq z) ^ (0 - 1) = 0 := by
        generalize (normSq z) ^ (0 - 1) = p; ring0
      rw [h0]
  | [a] => by
      rw [eval_cons]
      change normSq ((a : Canonical) + z * 0) ≤ _
      have h0 : (a : Canonical) + z * 0 = (a : Canonical) := by ring0
      rw [h0, normSq_intCast_eq]
      change (a.natAbs : Rational) ^ 2 ≤ ((a.natAbs + 0 : Nat) : Rational) ^ 2 * (normSq z) ^ 0
      rw [Nat.add_zero, pow_zero]
      have h1 : (a.natAbs : Rational) ^ 2 * 1 = (a.natAbs : Rational) ^ 2 := by ring0
      rw [h1]
  | a :: b :: rest2 => by
      have ihl := poly_eval_init_bound z hnsGe1 (b :: rest2)
      rw [eval_cons]
      let L := rest2.length + 1
      have hPge1 : (1 : Rational) ≤ (normSq z) ^ L := by
        have h := Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1) hnsGe1 L
        have h1 : ∀ n : Nat, (1 : Rational) ^ n = 1 := by
          intro n; induction n with | zero => rfl | succ n ihn => rw [pow_succ, ihn]; ring0
        rw [h1] at h; exact h
      have haB : normSq (a : Canonical) ≤ (a.natAbs : Rational) ^ 2 * (normSq z) ^ L := by
        rw [normSq_intCast_eq]
        have := rat_mul_le_mul_left_direct hPge1 (Arithmetic.sq_nonneg_direct (a.natAbs : Rational))
        have hL : (a.natAbs : Rational) ^ 2 * 1 = (a.natAbs : Rational) ^ 2 := by ring0
        rw [hL] at this; exact this
      have hrestB : normSq (z * eval (b :: rest2) z) ≤
          (coeffSumAbs (b :: rest2) : Rational) ^ 2 * (normSq z) ^ L := by
        rw [Norm.Basic.normSq_mul]
        have h1 := rat_mul_le_mul_left_direct ihl (Norm.Basic.normSq_nonneg z)
        have heq : normSq z * ((coeffSumAbs (b :: rest2) : Rational) ^ 2 *
              (normSq z) ^ ((b :: rest2).length - 1)) =
            (coeffSumAbs (b :: rest2) : Rational) ^ 2 * (normSq z) ^ L := by
          have hsub : (b :: rest2).length - 1 = rest2.length := rfl
          rw [hsub]
          change normSq z * ((coeffSumAbs (b :: rest2) : Rational) ^ 2 * (normSq z) ^ rest2.length) =
            (coeffSumAbs (b :: rest2) : Rational) ^ 2 * (normSq z) ^ (rest2.length + 1)
          rw [pow_succ (normSq z) rest2.length]
          generalize (normSq z) ^ rest2.length = P; ring0
        rw [heq] at h1; exact h1
      have htot := normSq_add_le_sq_scaled (natCast_nonneg a.natAbs)
        (natCast_nonneg (coeffSumAbs (b :: rest2)))
        ((by decide : (0 : Rational) ≤ 1).trans hPge1) haB hrestB
      have hsumEq : ((a.natAbs : Rational) + (coeffSumAbs (b :: rest2) : Rational)) =
          ((coeffSumAbs (a :: b :: rest2) : Nat) : Rational) := by
        change (a.natAbs : Rational) + (coeffSumAbs (b :: rest2) : Rational) =
          ((a.natAbs + coeffSumAbs (b :: rest2) : Nat) : Rational)
        rw [NatCast.add]
      rw [hsumEq] at htot
      exact htot

/-- **Cauchy root radius theorem:** if `Q` has exact degree `m` (`Q.length = m + 1`, `coeff Q m ≠ 0`)
and `normSq (eval Q z) ≤ (1 / 2)^2`, then `normSq z ≤ (cauchyRadius Q : Rational)^2`. -/
public theorem normSq_le_cauchyRadius_of_eval_small (Q : List Int) (m : Nat)
    (hlen : Q.length = m + 1) (hlead : coeff Q m ≠ 0) (z : Canonical)
    (heval : normSq (eval Q z) ≤ ((1 : Rational) / 2) ^ 2) :
    normSq z ≤ (cauchyRadius Q : Rational) ^ 2 := by
  cases Basic.le_total (normSq z) ((cauchyRadius Q : Rational) ^ 2) with
  | inl h => exact h
  | inr hge =>
      cases decEq (normSq z) ((cauchyRadius Q : Rational) ^ 2) with
      | isTrue he => rw [he]
      | isFalse hne =>
          exfalso
          obtain ⟨init, hinitLen, hinitSum, hevSplit⟩ := poly_split_lead z Q m hlen
          have hCRge1 : (1 : Rational) ≤ (cauchyRadius Q : Rational) :=
            natCast_le (Nat.le_add_right 1 _)
          have hnsGe1 : (1 : Rational) ≤ normSq z := by
            have hsq := Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1) hCRge1 2
            have h1 : (1 : Rational) ^ 2 = 1 := by ring0
            rw [h1] at hsq; exact hsq.trans hge
          cases m with
          | zero =>
              have hinit0 : init = [] := by cases init with | nil => rfl | cons _ _ => cases hinitLen
              rw [hinit0] at hevSplit
              have hevEq : eval Q z = (coeff Q 0 : Canonical) := by
                rw [hevSplit, pow_zero]; change 0 + (coeff Q 0 : Canonical) * 1 = _; ring0
              rw [hevEq, normSq_intCast_eq] at heval
              have hc1 : (1 : Rational) ≤ ((coeff Q 0).natAbs : Rational) :=
                natCast_le (Data.Int.Arithmetic.natAbs_pos_of_ne_zero hlead)
              have hsq1 : (1 : Rational) ^ 2 ≤ ((coeff Q 0).natAbs : Rational) ^ 2 :=
                Arithmetic.pow_le_pow_direct (by decide +kernel) hc1 2
              exact rat_not_lt_of_ge (hsq1.trans heval) (by decide +kernel)
          | succ m' =>
              have hinitB := poly_eval_init_bound z hnsGe1 init
              rw [hinitLen] at hinitB
              have hsubM : (m' + 1) - 1 = m' := Nat.succ_sub_one m'
              rw [hsubM] at hinitB
              have hsumLe : (coeffSumAbs init : Rational) ^ 2 ≤ (coeffSumAbs Q : Rational) ^ 2 :=
                Arithmetic.pow_le_pow_direct (natCast_nonneg _) (natCast_le hinitSum) 2
              have hinitB2 : normSq (eval init z) ≤ (coeffSumAbs Q : Rational) ^ 2 * (normSq z) ^ m' :=
                hinitB.trans (rat_mul_le_mul_right_direct hsumLe (rat_pow_nonneg (Norm.Basic.normSq_nonneg z) m'))
              have hleadGe1 : (1 : Rational) ≤ normSq (coeff Q (m' + 1) : Canonical) := by
                rw [normSq_intCast_eq]
                have hc1 : (1 : Rational) ≤ ((coeff Q (m' + 1)).natAbs : Rational) :=
                  natCast_le (Data.Int.Arithmetic.natAbs_pos_of_ne_zero hlead)
                have hsq1 := Arithmetic.pow_le_pow_direct (by decide +kernel) hc1 2
                have h1 : (1 : Rational) ^ 2 = 1 := by ring0
                rw [h1] at hsq1; exact hsq1
              have hleadTerm : (cauchyRadius Q : Rational) ^ 2 * (normSq z) ^ m' ≤
                  normSq ((coeff Q (m' + 1) : Canonical) * z ^ (m' + 1)) := by
                rw [Norm.Basic.normSq_mul, normSq_pow_eq, pow_succ]
                have h1 : (cauchyRadius Q : Rational) ^ 2 * (normSq z) ^ m' ≤ (normSq z) ^ m' * normSq z := by
                  have hcomm : (cauchyRadius Q : Rational) ^ 2 * (normSq z) ^ m' =
                      (normSq z) ^ m' * (cauchyRadius Q : Rational) ^ 2 := by
                    generalize (normSq z) ^ m' = P; ring0
                  rw [hcomm]
                  exact rat_mul_le_mul_left_direct hge (rat_pow_nonneg (Norm.Basic.normSq_nonneg z) m')
                have h2 : (normSq z) ^ m' * normSq z ≤
                    normSq (coeff Q (m' + 1) : Canonical) * ((normSq z) ^ m' * normSq z) := by
                  have := rat_mul_le_mul_right_direct hleadGe1
                    (Arithmetic.mul_nonneg_direct (rat_pow_nonneg (Norm.Basic.normSq_nonneg z) m')
                      (Norm.Basic.normSq_nonneg z))
                  have hL : (1 : Rational) * ((normSq z) ^ m' * normSq z) = (normSq z) ^ m' * normSq z := by
                    generalize (normSq z) ^ m' = P; ring0
                  rw [hL] at this; exact this
                exact h1.trans h2
              have hPge1 : (1 : Rational) ≤ (normSq z) ^ m' := by
                have h := Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1) hnsGe1 m'
                have h1 : ∀ n : Nat, (1 : Rational) ^ n = 1 := by
                  intro n; induction n with | zero => rfl | succ n ihn => rw [pow_succ, ihn]; ring0
                rw [h1] at h; exact h
              have hPpos : 0 < (normSq z) ^ m' := rat_lt_of_lt_of_le (by decide +kernel) hPge1
              have hevalP : normSq (eval Q z) ≤ ((1 : Rational) / 2) ^ 2 * (normSq z) ^ m' := by
                have := rat_mul_le_mul_left_direct hPge1 (Arithmetic.sq_nonneg_direct ((1 : Rational) / 2))
                have hL : ((1 : Rational) / 2) ^ 2 * 1 = ((1 : Rational) / 2) ^ 2 := by ring0
                rw [hL] at this; exact heval.trans this
              have hleadEq : (coeff Q (m' + 1) : Canonical) * z ^ (m' + 1) = eval Q z + (-eval init z) := by
                rw [hevSplit]; generalize z ^ (m' + 1) = zm; ring0
              have hnegInit : normSq (-eval init z) ≤ (coeffSumAbs Q : Rational) ^ 2 * (normSq z) ^ m' := by
                rw [Norm.Basic.normSq_neg]; exact hinitB2
              have hscaled : normSq (eval Q z + (-eval init z)) ≤
                  (((1 : Rational) / 2) + (coeffSumAbs Q : Rational)) ^ 2 * (normSq z) ^ m' :=
                normSq_add_le_sq_scaled (by decide +kernel) (natCast_nonneg _) hPpos.le hevalP hnegInit
              rw [← hleadEq] at hscaled
              have hcomb := hleadTerm.trans hscaled
              have hltBase : ((1 : Rational) / 2 + (coeffSumAbs Q : Rational)) ^ 2 <
                  (cauchyRadius Q : Rational) ^ 2 := by
                have hcr : (cauchyRadius Q : Rational) = 1 + (coeffSumAbs Q : Rational) := by
                  unfold cauchyRadius; rw [NatCast.add]; rfl
                rw [hcr]
                have hdiff : (1 + (coeffSumAbs Q : Rational)) ^ 2 -
                    ((1 : Rational) / 2 + (coeffSumAbs Q : Rational)) ^ 2 =
                    (3 : Rational) / 4 + (coeffSumAbs Q : Rational) := by
                  have halg : (1 + (coeffSumAbs Q : Rational)) ^ 2 -
                      ((1 : Rational) / 2 + (coeffSumAbs Q : Rational)) ^ 2 =
                      ((1 : Rational) - ((1 : Rational) / 2) ^ 2) +
                      ((2 : Rational) - 2 * ((1 : Rational) / 2)) * (coeffSumAbs Q : Rational) := by ring0
                  have hc1 : (1 : Rational) - ((1 : Rational) / 2) ^ 2 = (3 : Rational) / 4 := by decide +kernel
                  have hc2 : (2 : Rational) - 2 * ((1 : Rational) / 2) = 1 := by decide +kernel
                  rw [halg, hc1, hc2]; ring0
                have hp : 0 < (3 : Rational) / 4 + (coeffSumAbs Q : Rational) :=
                  rat_lt_of_lt_of_le (by decide +kernel : (0 : Rational) < (3 : Rational) / 4) (by
                    have := Arithmetic.add_le_add_direct (Basic.le_refl ((3 : Rational) / 4))
                      (natCast_nonneg (coeffSumAbs Q))
                    have h0 : (3 : Rational) / 4 + 0 = (3 : Rational) / 4 := by decide +kernel
                    rw [h0] at this; exact this)
                rw [← hdiff] at hp
                have := Arithmetic.add_lt_add_right_direct hp (((1 : Rational) / 2 + (coeffSumAbs Q : Rational)) ^ 2)
                have hL : (0 : Rational) + ((1 : Rational) / 2 + (coeffSumAbs Q : Rational)) ^ 2 =
                    ((1 : Rational) / 2 + (coeffSumAbs Q : Rational)) ^ 2 := by ring0
                have hR : (1 + (coeffSumAbs Q : Rational)) ^ 2 -
                    ((1 : Rational) / 2 + (coeffSumAbs Q : Rational)) ^ 2 +
                    ((1 : Rational) / 2 + (coeffSumAbs Q : Rational)) ^ 2 =
                    (1 + (coeffSumAbs Q : Rational)) ^ 2 := by ring0
                rw [hL, hR] at this; exact this
              have hltMul := Arithmetic.mul_lt_mul_of_pos_right_direct hltBase hPpos
              exact rat_not_lt_of_ge hcomb hltMul

/-- **Universal factorial dominance:** for any `A, B : Nat` (`1 ≤ B`) and any `p` above the
explicit polynomial threshold `2 * B + (2 * B + 1) * B + 4 * A + 5`, we have
`4 * A * B ^ p ≤ factorial (p - 1)`. -/
public theorem factorial_pred_ge_mul_pow (A B p : Nat) (hB : 1 ≤ B)
    (hp : 2 * B + (2 * B + 1) * B + 4 * A + 5 ≤ p) :
    4 * A * B ^ p ≤ factorial (p - 1) := by
  have hpowStep : ∀ k : Nat, (2 * B) ^ k ≤ factorial (2 * B + k) := by
    intro k; induction k with
    | zero => rw [Nat.pow_zero, Nat.add_zero]; exact factorial_pos (2 * B)
    | succ k ihk =>
        change (2 * B) ^ (k + 1) ≤ factorial ((2 * B + k) + 1)
        rw [factorial_succ, Nat.pow_succ]
        have h1 : (2 * B) ^ k * (2 * B) ≤ factorial (2 * B + k) * (2 * B) :=
          Nat.mul_le_mul_right (2 * B) ihk
        have h2 : factorial (2 * B + k) * (2 * B) ≤ factorial (2 * B + k) * (2 * B + k + 1) :=
          Nat.mul_le_mul_left _ (by omega0)
        exact Nat.le_trans h1 h2
  have htwoGe : ∀ n : Nat, n ≤ 2 ^ n := by
    intro n; induction n with
    | zero => exact Nat.zero_le 1
    | succ n ihn =>
        rw [Nat.pow_succ]
        have hpos : 1 ≤ 2 ^ n := Nat.pow_pos (by decide : 0 < 2)
        omega0
  let k := (p - 1) - 2 * B
  have hkEq : 2 * B + k = p - 1 := by omega0
  have hkGe : (2 * B + 1) * B + 4 * A + 4 ≤ k := by omega0
  have h1 := hpowStep k
  rw [hkEq] at h1
  have hsplit : (2 * B) ^ k = 2 ^ k * B ^ k := by
    induction k with
    | zero => rfl
    | succ t iht =>
        rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, iht]
        have hre : 2 ^ t * B ^ t * (2 * B) = 2 ^ t * 2 * (B ^ t * B) := by
          generalize 2 ^ t = a; generalize B ^ t = b
          rw [Nat.mul_assoc, ← Nat.mul_assoc b 2 B, Nat.mul_comm b 2, Nat.mul_assoc 2 b B,
            ← Nat.mul_assoc a 2 (b * B)]
        exact hre
  rw [hsplit] at h1
  have h2pow : 4 * A * B ^ (2 * B + 1) ≤ 2 ^ k := by
    have hpowMono : ∀ {x y : Nat}, x ≤ y → 2 ^ x ≤ 2 ^ y := by
      intro x y hxy
      have hdiff : y = x + (y - x) := (Nat.add_sub_of_le hxy).symm
      rw [hdiff, Nat.pow_add]
      have hpos : 1 ≤ 2 ^ (y - x) := Nat.pow_pos (by decide : 0 < 2)
      have hmul := Nat.mul_le_mul_left (2 ^ x) hpos
      rw [Nat.mul_one] at hmul; exact hmul
    have hpowPow : ∀ (a b : Nat), (2 ^ a) ^ b = 2 ^ (a * b) := by
      intro a b; induction b with
      | zero => rw [Nat.pow_zero, Nat.mul_zero, Nat.pow_zero]
      | succ b ihb => rw [Nat.pow_succ, Nat.mul_succ, Nat.pow_add, ihb]
    have hBpow : B ^ (2 * B + 1) ≤ 2 ^ (B * (2 * B + 1)) := by
      rw [← hpowPow B (2 * B + 1)]
      have hmonoBase : ∀ {u v : Nat}, u ≤ v → ∀ n : Nat, u ^ n ≤ v ^ n := by
        intro u v huv n; induction n with
        | zero => exact Nat.le_refl 1
        | succ n ihn => rw [Nat.pow_succ, Nat.pow_succ]; exact Nat.mul_le_mul ihn huv
      exact hmonoBase (htwoGe B) (2 * B + 1)
    have h4A : 4 * A ≤ 2 ^ (4 * A + 4) := Nat.le_trans (by omega0) (htwoGe (4 * A + 4))
    have hmul := Nat.mul_le_mul h4A hBpow
    rw [← Nat.pow_add] at hmul
    have hcomm : B * (2 * B + 1) = (2 * B + 1) * B := Nat.mul_comm B (2 * B + 1)
    have hleExp : 4 * A + 4 + B * (2 * B + 1) ≤ k := by omega0
    exact Nat.le_trans hmul (hpowMono hleExp)
  have hmulB := Nat.mul_le_mul_right (B ^ k) h2pow
  have hcombine : 4 * A * B ^ (2 * B + 1) * B ^ k = 4 * A * B ^ p := by
    rw [Nat.mul_assoc, ← Nat.pow_add]
    have hexp : 2 * B + 1 + k = p := by omega0
    rw [hexp]
  rw [hcombine] at hmulB
  exact Nat.le_trans hmulB h1

/-! ## Bounded-degree Hermite divisibility (`W.length ≤ f.length`) -/

private theorem length_iderivFrom_le (offset : Nat) :
    ∀ p : List Int, (iderivFrom offset p).length ≤ p.length
  | [] => Nat.le_refl 0
  | [_] => Nat.le_refl 1
  | _ :: c :: rest => by
      change (iderivFrom (offset + 1) (c :: rest)).length + 1 ≤ (c :: rest).length + 1
      exact Nat.succ_le_succ (length_iderivFrom_le (offset + 1) (c :: rest))

private theorem length_iterDeriv_le : ∀ (k : Nat) (p : List Int), (iterDeriv k p).length ≤ p.length
  | 0, _ => Nat.le_refl _
  | k + 1, p => by
      change (ideriv (iterDeriv k p)).length ≤ p.length
      have h1 : (ideriv (iterDeriv k p)).length ≤ (iterDeriv k p).length := by
        cases hq : iterDeriv k p with
        | nil => exact Nat.le_refl 0
        | cons _ rest =>
            change (iderivFrom 1 rest).length ≤ rest.length + 1
            exact Nat.le_trans (length_iderivFrom_le 1 rest) (Nat.le_succ rest.length)
      exact Nat.le_trans h1 (length_iterDeriv_le k p)

private theorem length_iadd_le :
    ∀ (p q : List Int), (iadd p q).length ≤ if p.length ≤ q.length then q.length else p.length
  | [], q => by
      change q.length ≤ if 0 ≤ q.length then q.length else 0
      rw [ite_eq_left (Nat.zero_le q.length)]
  | a :: as, [] => by
      change as.length + 1 ≤ if as.length + 1 ≤ 0 then 0 else as.length + 1
      have h : ¬ (as.length + 1 ≤ 0) := by omega0
      rw [ite_eq_right h]
  | _ :: as, _ :: bs => by
      have ih := length_iadd_le as bs
      change (iadd as bs).length + 1 ≤ if as.length + 1 ≤ bs.length + 1 then bs.length + 1 else as.length + 1
      cases Nat.decLe as.length bs.length with
      | isTrue h =>
          rw [ite_eq_left h] at ih
          rw [ite_eq_left (Nat.succ_le_succ h)]
          exact Nat.succ_le_succ ih
      | isFalse h =>
          have h1 : ¬ (as.length + 1 ≤ bs.length + 1) := fun hs => h (Nat.le_of_succ_le_succ hs)
          rw [ite_eq_right h] at ih
          rw [ite_eq_right h1]
          exact Nat.succ_le_succ ih

private theorem length_intHermiteSum_le (f : List Int) : ∀ n : Nat, (intHermiteSum n f).length ≤ f.length
  | 0 => Nat.le_refl f.length
  | n + 1 => by
      have h1 := length_iadd_le (iterDeriv (n + 1) f) (intHermiteSum n f)
      have h2 := length_iterDeriv_le (n + 1) f
      have h3 := length_intHermiteSum_le f n
      cases Nat.decLe (iterDeriv (n + 1) f).length (intHermiteSum n f).length with
      | isTrue h => rw [ite_eq_left h] at h1; exact Nat.le_trans h1 h3
      | isFalse h => rw [ite_eq_right h] at h1; exact Nat.le_trans h1 h2

private theorem fallingFact_succ_succ (n : Nat) :
    ∀ k : Nat, fallingFact (n + 1) (k + 1) = (n + 1) * fallingFact n k
  | 0 => by
      change 1 * (n + 1 - 0) = (n + 1) * 1
      rw [Nat.sub_zero, Nat.one_mul, Nat.mul_one]
  | k + 1 => by
      change fallingFact (n + 1) (k + 1) * (n + 1 - (k + 1)) = (n + 1) * (fallingFact n k * (n - k))
      rw [fallingFact_succ_succ n k, Nat.succ_sub_succ, Nat.mul_assoc]

private def binomNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binomNat n (k + 1) + binomNat n k

private theorem binomNat_gt_zero : ∀ (n k : Nat), n < k → binomNat n k = 0
  | 0, 0, h => False.elim (Nat.lt_irrefl 0 h)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => False.elim (Nat.not_lt_zero _ h)
  | n + 1, k + 1, h => by
      change binomNat n (k + 1) + binomNat n k = 0
      rw [binomNat_gt_zero n (k + 1) (by omega0), binomNat_gt_zero n k (by omega0)]

private theorem binomNat_self : ∀ n : Nat, binomNat n n = 1
  | 0 => rfl
  | n + 1 => by
      change binomNat n (n + 1) + binomNat n n = 1
      rw [binomNat_gt_zero n (n + 1) (Nat.lt_succ_self n), binomNat_self n]

private theorem fallingFact_mul_factorial_sub (m : Nat) :
    ∀ r : Nat, r ≤ m → fallingFact m r * factorial (m - r) = factorial m
  | 0, _ => by change 1 * factorial (m - 0) = factorial m; rw [Nat.sub_zero, Nat.one_mul]
  | r + 1, hle => by
      have hprev := fallingFact_mul_factorial_sub m r (by omega0)
      have hsub : m - r = (m - (r + 1)) + 1 := by omega0
      calc
        fallingFact m (r + 1) * factorial (m - (r + 1))
            = fallingFact m r * (m - r) * factorial (m - (r + 1)) := rfl
        _ = fallingFact m r * (factorial (m - (r + 1)) * (m - r)) := by
              rw [Nat.mul_assoc, Nat.mul_comm (m - r)]
        _ = fallingFact m r * factorial (m - r) := by rw [hsub, factorial_succ]
        _ = factorial m := hprev

private theorem fallingFact_eq_factorial_mul_binom :
    ∀ (k d : Nat), fallingFact (d + k) k = factorial k * binomNat (d + k) k := by
  intro k
  induction k with
  | zero =>
      intro d
      change 1 = 1 * binomNat (d + 0) 0
      rw [Nat.add_zero]; cases d <;> rfl
  | succ k ihk =>
      intro d
      induction d with
      | zero =>
          have h0 : 0 + (k + 1) = k + 1 := Nat.zero_add (k + 1)
          rw [h0, binomNat_self (k + 1), Nat.mul_one]
          have hff := fallingFact_mul_factorial_sub (k + 1) (k + 1) (Nat.le_refl _)
          rw [Nat.sub_self, factorial_zero, Nat.mul_one] at hff
          exact hff
      | succ d ihd =>
          have hidx : (d + 1) + (k + 1) = (d + k + 1) + 1 := by omega0
          rw [hidx, fallingFact_succ_succ (d + k + 1) k]
          have h1 : d + k + 1 + 1 = (d + 1) + (k + 1) := by omega0
          have h2 : d + k + 1 = d + (k + 1) := by omega0
          have h3 : d + k + 1 = (d + 1) + k := by omega0
          have hsplit : (d + k + 1 + 1) * fallingFact (d + k + 1) k =
              fallingFact (d + (k + 1)) (k + 1) + (k + 1) * fallingFact ((d + 1) + k) k := by
            have hstep : fallingFact (d + (k + 1)) (k + 1) = fallingFact (d + k + 1) k * (d + 1) := by
              change fallingFact (d + (k + 1)) k * (d + (k + 1) - k) = _
              have hsub : d + (k + 1) - k = d + 1 := by omega0
              rw [hsub, ← h2]
            rw [hstep, ← h3, h1]
            have hdist : ((d + 1) + (k + 1)) * fallingFact (d + k + 1) k =
                (d + 1) * fallingFact (d + k + 1) k + (k + 1) * fallingFact (d + k + 1) k := by
              induction fallingFact (d + k + 1) k with
              | zero => rfl
              | succ t iht => rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_succ, iht]; omega0
            rw [hdist, Nat.mul_comm (d + 1) (fallingFact (d + k + 1) k)]
          rw [hsplit, ihd, ihk (d + 1)]
          have hfac : (k + 1) * (factorial k * binomNat ((d + 1) + k) k) =
              factorial (k + 1) * binomNat ((d + 1) + k) k := by
            rw [factorial_succ, ← Nat.mul_assoc, Nat.mul_comm (k + 1) (factorial k)]
          rw [hfac, ← Nat.mul_add]
          have hbn : binomNat ((d + k + 1) + 1) (k + 1) =
              binomNat (d + (k + 1)) (k + 1) + binomNat ((d + 1) + k) k := by
            change binomNat (d + k + 1) (k + 1) + binomNat (d + k + 1) k = _
            rw [← h2, ← h3]
          rw [hbn]

private def buildDivDeriv (p k : Nat) (f : List Int) (start : Nat) : Nat → List Int
  | 0 => []
  | len + 1 =>
      (((fallingFact k (k - p) * binomNat (start + k) k : Nat) : Int) * coeff f (start + k)) ::
        buildDivDeriv p k f (start + 1) len

private theorem length_buildDivDeriv (p k : Nat) (f : List Int) :
    ∀ (start len : Nat), (buildDivDeriv p k f start len).length = len
  | _, 0 => rfl
  | start, len + 1 => congrArg Nat.succ (length_buildDivDeriv p k f (start + 1) len)

private theorem coeff_buildDivDeriv (p k : Nat) (f : List Int) :
    ∀ (start len d : Nat),
      coeff (buildDivDeriv p k f start len) d =
        if d < len then
          (((fallingFact k (k - p) * binomNat (start + d + k) k : Nat) : Int) * coeff f (start + d + k))
        else 0
  | _, 0, d => by
      change (0 : Int) = if d < 0 then _ else 0
      rw [ite_eq_right (Nat.not_lt_zero d)]
  | start, len + 1, 0 => by
      change (((fallingFact k (k - p) * binomNat (start + k) k : Nat) : Int) * coeff f (start + k)) =
        if 0 < len + 1 then _ else 0
      rw [ite_eq_left (Nat.zero_lt_succ len), Nat.add_zero]
  | start, len + 1, d + 1 => by
      change coeff (buildDivDeriv p k f (start + 1) len) d = if d + 1 < len + 1 then _ else 0
      rw [coeff_buildDivDeriv p k f (start + 1) len d]
      have hidx : start + 1 + d + k = start + (d + 1) + k := by omega0
      cases Nat.decLt d len with
      | isTrue h =>
          rw [ite_eq_left h, ite_eq_left (Nat.succ_lt_succ h), hidx]
      | isFalse h =>
          have h1 : ¬ (d + 1 < len + 1) := fun hs => h (Nat.lt_of_succ_lt_succ hs)
          rw [ite_eq_right h, ite_eq_right h1]

/-- Bounded-degree Hermite divisibility: for `f = h^p * q`, `intHermiteSum n f` decomposes
coefficientwise as `p! * W + h * U` with `W.length ≤ f.length`. -/
public theorem intHermiteSum_ipow_mul_decomp_bounded (h q : List Int) (p : Nat) :
    let f := imul (ipow h p) q
    ∀ n : Nat, ∃ W U : List Int,
      W.length ≤ f.length ∧
      CoeffEq (intHermiteSum n f) (iadd (iscale (factorial p : Int) W) (imul h U)) := by
  intro f n
  induction n with
  | zero =>
      cases p with
      | zero =>
          refine ⟨f, [], Nat.le_refl f.length, fun d => ?_⟩
          rw [coeff_iadd, coeff_iscale]
          have h0 : coeff (imul h []) d = 0 := by
            have he := imul_comm h [] d
            rw [he]; rfl
          rw [h0]
          change coeff f d = (1 : Int) * coeff f d + 0; ring0
      | succ p' =>
          obtain ⟨r, hr⟩ := (iterDeriv_ipow_mul_decomp h 0 (p' + 1) q).1 (Nat.zero_lt_succ p')
          refine ⟨[], r, Nat.zero_le f.length, fun d => ?_⟩
          rw [coeff_iadd, coeff_iscale]
          change coeff (iterDeriv 0 f) d = (factorial (p' + 1) : Int) * 0 + coeff (imul h r) d
          rw [hr d]; ring0
  | succ n ihn =>
      obtain ⟨Wprev, Uprev, hWlen, hprev⟩ := ihn
      cases Nat.decLt (n + 1) p with
      | isTrue hlt =>
          obtain ⟨r, hr⟩ := (iterDeriv_ipow_mul_decomp h (n + 1) p q).1 hlt
          refine ⟨Wprev, iadd r Uprev, hWlen, fun d => ?_⟩
          change coeff (iadd (iterDeriv (n + 1) f) (intHermiteSum n f)) d = _
          rw [coeff_iadd, hr d, hprev d, coeff_iadd, coeff_iadd, coeff_iscale,
            imul_add_right h r Uprev d, coeff_iadd]
          ring0
      | isFalse hnlt =>
          have hge : p ≤ n + 1 := by omega0
          let fp : Int := (factorial p : Int)
          let w : List Int := buildDivDeriv p (n + 1) f 0 f.length
          have hwLen : w.length ≤ f.length := by
            unfold w; rw [length_buildDivDeriv]
          have hfacSplit : factorial (n + 1) = factorial p * fallingFact (n + 1) ((n + 1) - p) := by
            have h1 := fallingFact_mul_factorial_sub (n + 1) ((n + 1) - p) (Nat.sub_le (n + 1) p)
            have hsub : (n + 1) - ((n + 1) - p) = p := by omega0
            rw [hsub, Nat.mul_comm] at h1
            exact h1.symm
          have hwEq : ∀ d : Nat, coeff (iterDeriv (n + 1) f) d = fp * coeff w d := by
            intro d
            unfold w
            rw [coeff_iterDeriv, coeff_buildDivDeriv]
            cases Nat.decLt d f.length with
            | isTrue hdlt =>
                rw [ite_eq_left hdlt, Nat.zero_add, fallingFact_eq_factorial_mul_binom (n + 1) d, hfacSplit]
                have hassoc : factorial p * fallingFact (n + 1) ((n + 1) - p) * binomNat (d + (n + 1)) (n + 1) =
                    factorial p * (fallingFact (n + 1) ((n + 1) - p) * binomNat (d + (n + 1)) (n + 1)) :=
                  Nat.mul_assoc _ _ _
                rw [hassoc]
                have hcastMul : ∀ a b : Nat, ((a * b : Nat) : Int) = (a : Int) * (b : Int) := fun _ _ => rfl
                rw [hcastMul]; change _ = (factorial p : Int) * _; ring0
            | isFalse hdge =>
                rw [ite_eq_right hdge]
                have hzero : ∀ (l : List Int) (k : Nat), l.length ≤ k → coeff l k = 0 := by
                  intro l; induction l with
                  | nil => intro _ _; rfl
                  | cons _ r ihr =>
                      intro k hk; cases k with | zero => cases hk | succ k' => exact ihr k' (Nat.le_of_succ_le_succ hk)
                rw [hzero f (d + (n + 1)) (by omega0)]; ring0
          refine ⟨iadd w Wprev, Uprev, ?_, fun d => ?_⟩
          · have hlenA := length_iadd_le w Wprev
            cases Nat.decLe w.length Wprev.length with
            | isTrue h => rw [ite_eq_left h] at hlenA; exact Nat.le_trans hlenA hWlen
            | isFalse h => rw [ite_eq_right h] at hlenA; exact Nat.le_trans hlenA hwLen
          · change coeff (iadd (iterDeriv (n + 1) f) (intHermiteSum n f)) d = _
            rw [coeff_iadd, hwEq d, hprev d, coeff_iadd, coeff_iadd, coeff_iscale, coeff_iscale, coeff_iadd]
            ring0

/-! ## Hermite integral error bound for `f(t) = t^{p - 1} · R₀(t)^p` -/

attribute [local irreducible] intHermiteSum in
private theorem hermite_integral_bound_at (R₀ : List Int) (p : Nat) (hp : 1 ≤ p)
    (B : Nat) (hB : 1 ≤ B) (γ : Canonical) (hγ : normSq γ ≤ (B : Rational) ^ 2) :
    let f : List Int := imul (ipow R₀ p) (ishift (p - 1) [1])
    let fG : CoefficientPolynomial := toGaussian f
    let Emain (N : Nat) : Canonical :=
      Gaussian.Integral.definiteIntegral
        (Gaussian.Arithmetic.mul (revTruncatedExpPoly γ (N + 1)) fG) 0 γ
    let Edef (N : Nat) : Canonical :=
      Gaussian.Integral.definiteIntegral
        (Gaussian.Arithmetic.mul (revTaylorTermPoly γ (N + 1)) (hermiteSumForG fG)) 0 γ
    (∀ N : Nat,
      normSq (Emain N) ≤
        ((B : Rational) * expBound B *
          (((B : Rational) * ((coeffSumAbs R₀ : Rational) * ((B : Rational) ^ R₀.length))) ^ p)) ^ 2) ∧
    (∀ δ : Rational, 0 < δ → ∃ N0 : Nat, ∀ N : Nat, N0 ≤ N → normSq (Edef N) ≤ δ ^ 2) := by
  intro f fG Emain Edef
  have hBge1 : (1 : Rational) ≤ (B : Rational) := natCast_le hB
  have hBnn : (0 : Rational) ≤ (B : Rational) := natCast_nonneg B
  have hSRnn : (0 : Rational) ≤ (coeffSumAbs R₀ : Rational) := natCast_nonneg _
  have hBRpNN : (0 : Rational) ≤ (B : Rational) ^ R₀.length := rat_pow_nonneg hBnn R₀.length
  let M_R0 : Rational := (coeffSumAbs R₀ : Rational) * ((B : Rational) ^ R₀.length)
  have hMR0nn : 0 ≤ M_R0 := Arithmetic.mul_nonneg_direct hSRnn hBRpNN
  have hunitEval : ∀ (u : Rational), 0 ≤ u → u ≤ 1 →
      normSq (realPoint u * γ) ≤ (B : Rational) ^ 2 := by
    intro u hu0 hu1
    have huB : normSq (realPoint u) ≤ (1 : Rational) ^ 2 := by
      rw [RationalEmbedding.normSq_realPoint]
      exact Arithmetic.pow_le_pow_direct hu0 hu1 2
    have hmul := normSq_mul_le_sq huB hγ
    have h1 : (1 : Rational) * (B : Rational) = (B : Rational) := by ring0
    rw [h1] at hmul; exact hmul
  constructor
  · intro N
    -- `Emain N = γ * definiteIntegral (substScale γ (mul (revTruncatedExpPoly γ (N+1)) fG)) 0 1`!
    have hsubst := definiteIntegral_zero_eq_mul_unit γ
      (Gaussian.Arithmetic.mul (revTruncatedExpPoly γ (N + 1)) fG)
    change normSq (Gaussian.Integral.definiteIntegral
      (Gaussian.Arithmetic.mul (revTruncatedExpPoly γ (N + 1)) fG) 0 γ) ≤ _
    rw [hsubst]
    let Munit : Rational := expBound B * (((B : Rational) * M_R0) ^ p)
    have hMunitNN : 0 ≤ Munit :=
      Arithmetic.mul_nonneg_direct (expBound_pos B).le
        (rat_pow_nonneg (Arithmetic.mul_nonneg_direct hBnn hMR0nn) p)
    have hboundUnit : ∀ u : Rational, 0 ≤ u → u ≤ 1 →
        normSq (Gaussian.Evaluation.eval
          (substScale γ (Gaussian.Arithmetic.mul (revTruncatedExpPoly γ (N + 1)) fG)) (realPoint u)) ≤
        Munit * Munit := by
      intro u hu0 hu1
      rw [eval_substScale, Gaussian.Evaluation.eval_mul, eval_revTruncatedExpPoly]
      -- Bound `revTruncatedExpPoly γ (N + 1)` at `t = realPoint u * γ`: `γ - u * γ = (1 - u) * γ`!
      have h1u0 : 0 ≤ 1 - u := by
        have := Arithmetic.add_le_add_right_direct hu1 (-u)
        have hL : u + -u = 0 := by ring0
        have hR : (1 : Rational) + -u = 1 - u := by ring0
        rw [hL, hR] at this; exact this
      have h1u1 : 1 - u ≤ 1 := by
        have := Arithmetic.add_le_add_direct (Basic.le_refl (1 : Rational)) (Arithmetic.neg_le_neg_direct hu0)
        have hL : (1 : Rational) + -u = 1 - u := by ring0
        have hR : (1 : Rational) + -(0 : Rational) = 1 := by ring0
        rw [hL, hR] at this; exact this
      have hdiffEq : γ - γ * realPoint u = realPoint (1 - u) * γ := by
        have h1 : realPoint (1 - u) = 1 - realPoint u := by
          apply Basic.Canonical.ext
          · change 1 - u = 1 - u; rfl
          · change (0 : Rational) = 0 - 0; ring0
        rw [h1]; ring0
      have hexpB : normSq (truncatedExp (γ - γ * realPoint u) (N + 1)) ≤ (expBound B) ^ 2 := by
        rw [hdiffEq]
        exact truncatedExp_normSq_le_expBound (hunitEval (1 - u) h1u0 h1u1) (N + 1)
      -- Bound `eval fG (γ * realPoint u) = eval R₀ (u * γ)^p * (u * γ)^(p - 1)`!
      have hfB : normSq (Gaussian.Evaluation.eval fG (γ * realPoint u)) ≤ (((B : Rational) * M_R0) ^ p) ^ 2 := by
        unfold fG f
        rw [eval_toGaussian, eval_imul, eval_ipow, eval_ishift]
        have hev1 : eval [1] (γ * realPoint u) = (1 : Canonical) := by
          rw [eval_cons]; change ((1 : Int) : Canonical) + _ * 0 = 1
          have h1 : ((1 : Int) : Canonical) = 1 :=
            (AddGroupWithOne.intCast_ofNat 1).trans ((Nat.cast_succ 0).trans (by rw [Nat.cast_zero, zero_add]))
          rw [h1]; ring0
        rw [hev1]
        have hcomm : γ * realPoint u = realPoint u * γ := by ring0
        rw [hcomm]
        have hR0ev : normSq (eval R₀ (realPoint u * γ)) ≤ M_R0 ^ 2 :=
          normSq_eval_int_le hBge1 R₀ (realPoint u * γ) (hunitEval u hu0 hu1)
        have hR0pow : normSq ((eval R₀ (realPoint u * γ)) ^ p) ≤ (M_R0 ^ p) ^ 2 := by
          rw [normSq_pow_eq]
          have h1 := Arithmetic.pow_le_pow_direct (Norm.Basic.normSq_nonneg _) hR0ev p
          have hpowSq : ∀ (x : Rational) (n : Nat), (x ^ 2) ^ n = (x ^ n) ^ 2 := by
            intro x n; induction n with
            | zero => rw [pow_zero, pow_zero]; ring0
            | succ n ihn =>
                rw [pow_succ (x ^ 2) n, pow_succ x n, ihn]
                generalize x ^ n = xn; ring0
          rw [hpowSq M_R0 p] at h1; exact h1
        have htpow : normSq ((realPoint u * γ) ^ (p - 1) * 1) ≤ ((B : Rational) ^ p) ^ 2 := by
          have hmul1 : (realPoint u * γ) ^ (p - 1) * 1 = (realPoint u * γ) ^ (p - 1) := by
            generalize (realPoint u * γ) ^ (p - 1) = t; ring0
          rw [hmul1, normSq_pow_eq]
          have h1 := Arithmetic.pow_le_pow_direct (Norm.Basic.normSq_nonneg _) (hunitEval u hu0 hu1) (p - 1)
          have hpowSq : ∀ (x : Rational) (n : Nat), (x ^ 2) ^ n = (x ^ n) ^ 2 := by
            intro x n; induction n with
            | zero => rw [pow_zero, pow_zero]; ring0
            | succ n ihn => rw [pow_succ (x ^ 2) n, pow_succ x n, ihn]; generalize x ^ n = xn; ring0
          rw [hpowSq (B : Rational) (p - 1)] at h1
          have hleBp : (B : Rational) ^ (p - 1) ≤ (B : Rational) ^ p := by
            have hpEq : p = (p - 1) + 1 := by omega0
            conv_rhs => rw [hpEq, pow_succ]
            have := rat_mul_le_mul_left_direct hBge1 (rat_pow_nonneg hBnn (p - 1))
            have hL : (B : Rational) ^ (p - 1) * 1 = (B : Rational) ^ (p - 1) := by
              generalize (B : Rational) ^ (p - 1) = bp; ring0
            rw [hL] at this; exact this
          exact h1.trans (Arithmetic.pow_le_pow_direct (rat_pow_nonneg hBnn (p - 1)) hleBp 2)
        have hmul := normSq_mul_le_sq hR0pow htpow
        have hmulPow : ∀ (x y : Rational) (n : Nat), y ^ n * x ^ n = (x * y) ^ n := by
          intro x y n; induction n with
          | zero => rw [pow_zero, pow_zero, pow_zero]; ring0
          | succ n ihn =>
              rw [pow_succ, pow_succ, pow_succ, ← ihn]
              generalize x ^ n = xn; generalize y ^ n = yn; ring0
        rw [hmulPow (B : Rational) M_R0 p] at hmul; exact hmul
      have hprod := normSq_mul_le_sq hexpB hfB
      have hsq : Munit ^ 2 = Munit * Munit := by generalize (((B : Rational) * M_R0) ^ p) = P; ring0
      rw [← hsq]; exact hprod
    have hint := definiteIntegral_normSq_le_of_unit_bound _ Munit hMunitNN hboundUnit
    have hsq : Munit * Munit = Munit ^ 2 := by generalize (((B : Rational) * M_R0) ^ p) = P; ring0
    rw [hsq] at hint
    have hassoc : (B : Rational) * Munit =
        (B : Rational) * expBound B * (((B : Rational) * M_R0) ^ p) := by
      unfold Munit
      generalize expBound B = EB
      generalize (((B : Rational) * M_R0) ^ p) = P
      ring0
    rw [← hassoc]
    exact normSq_mul_le_sq hγ hint
  · intro δ hδ
    -- Defect integral vanishes because `normSq ((γ - u * γ)^(N+1) / (N+1)!) ≤ (B^(N+1) / (N+1)!)^2 → 0`!
    let Fint := intHermiteSum f.length f
    have hFG : Gaussian.Coefficient.CoefficientwiseEqual (hermiteSumForG fG) (toGaussian Fint) := by
      unfold hermiteSumForG fG Fint
      have hlen : (toGaussian f).coefficients.length = f.length := by
        unfold toGaussian
        have hm : ∀ l : List Int, (l.map (fun c : Int => (c : Canonical))).length = l.length := by
          intro l; induction l with | nil => rfl | cons _ rest ih => exact congrArg Nat.succ ih
        exact hm f
      change Gaussian.Coefficient.CoefficientwiseEqual
        (hermiteSumG (toGaussian f).coefficients.length (toGaussian f)) (toGaussian (intHermiteSum f.length f))
      rw [hlen]
      exact hermiteSumG_toGaussian f f.length
    let MF : Rational := (coeffSumAbs Fint : Rational) * ((B : Rational) ^ Fint.length) + 1
    have hMFpos : 0 < MF := by
      have hnn := Arithmetic.mul_nonneg_direct (natCast_nonneg (coeffSumAbs Fint)) (rat_pow_nonneg hBnn Fint.length)
      have h1 : (0 : Rational) < (0 : Rational) + 1 := by decide +kernel
      exact rat_lt_of_lt_of_le h1 (Arithmetic.add_le_add_right_direct hnn 1)
    have hBpos : 0 < (B : Rational) := natCast_pos hB
    let target : Rational := δ / ((B : Rational) * MF)
    have hBMFpos : 0 < (B : Rational) * MF := Arithmetic.mul_pos_direct hBpos hMFpos
    have htargetPos : 0 < target := rat_div_pos hδ hBMFpos
    obtain ⟨N0, hN0⟩ := exists_pow_div_factorial_le (B : Rational) hBnn target htargetPos
    refine ⟨N0, fun N hN => ?_⟩
    have hsubst := definiteIntegral_zero_eq_mul_unit γ
      (Gaussian.Arithmetic.mul (revTaylorTermPoly γ (N + 1)) (hermiteSumForG fG))
    change normSq (Gaussian.Integral.definiteIntegral
      (Gaussian.Arithmetic.mul (revTaylorTermPoly γ (N + 1)) (hermiteSumForG fG)) 0 γ) ≤ _
    rw [hsubst]
    let Munit : Rational := target * MF
    have hMunitNN : 0 ≤ Munit := Arithmetic.mul_nonneg_direct htargetPos.le hMFpos.le
    have hboundUnit : ∀ u : Rational, 0 ≤ u → u ≤ 1 →
        normSq (Gaussian.Evaluation.eval
          (substScale γ (Gaussian.Arithmetic.mul (revTaylorTermPoly γ (N + 1)) (hermiteSumForG fG)))
          (realPoint u)) ≤ Munit * Munit := by
      intro u hu0 hu1
      rw [eval_substScale, Gaussian.Evaluation.eval_mul, eval_revTaylorTermPoly,
        Gaussian.Evaluation.eval_eq_of_coefficientwise hFG, eval_toGaussian]
      have h1u0 : 0 ≤ 1 - u := by
        have := Arithmetic.add_le_add_right_direct hu1 (-u)
        have hL : u + -u = 0 := by ring0
        have hR : (1 : Rational) + -u = 1 - u := by ring0
        rw [hL, hR] at this; exact this
      have h1u1 : 1 - u ≤ 1 := by
        have := Arithmetic.add_le_add_direct (Basic.le_refl (1 : Rational)) (Arithmetic.neg_le_neg_direct hu0)
        have hL : (1 : Rational) + -u = 1 - u := by ring0
        have hR : (1 : Rational) + -(0 : Rational) = 1 := by ring0
        rw [hL, hR] at this; exact this
      have hcomm : γ * realPoint u = realPoint u * γ := by ring0
      rw [hcomm]
      have hdiffEq : γ - realPoint u * γ = realPoint (1 - u) * γ := by
        have h1 : realPoint (1 - u) = 1 - realPoint u := by
          apply Basic.Canonical.ext
          · change 1 - u = 1 - u; rfl
          · change (0 : Rational) = 0 - 0; ring0
        rw [h1]; ring0
      have htermB : normSq (taylorTerm (γ - realPoint u * γ) (N + 1)) ≤ target ^ 2 := by
        unfold taylorTerm
        rw [hdiffEq]
        have hfacPos : (0 : Rational) < (factorial (N + 1) : Rational) := natCast_pos (factorial_pos (N + 1))
        have hscaleNorm : ∀ (c : Rational) (z : Canonical), normSq (Scale.scale c z) = c ^ 2 * normSq z := by
          intro c z; unfold normSq Scale.scale; ring0
        rw [hscaleNorm, normSq_pow_eq]
        have h1 := Arithmetic.pow_le_pow_direct (Norm.Basic.normSq_nonneg _)
          (hunitEval (1 - u) h1u0 h1u1) (N + 1)
        have hpowSq : ∀ (x : Rational) (n : Nat), (x ^ 2) ^ n = (x ^ n) ^ 2 := by
          intro x n; induction n with
          | zero => rw [pow_zero, pow_zero]; ring0
          | succ n ihn => rw [pow_succ (x ^ 2) n, pow_succ x n, ihn]; generalize x ^ n = xn; ring0
        rw [hpowSq (B : Rational) (N + 1)] at h1
        have hmul1 : (1 / (factorial (N + 1) : Rational)) ^ 2 * normSq (realPoint (1 - u) * γ) ^ (N + 1) ≤
            (1 / (factorial (N + 1) : Rational)) ^ 2 * ((B : Rational) ^ (N + 1)) ^ 2 :=
          rat_mul_le_mul_left_direct h1 (Arithmetic.sq_nonneg_direct _)
        have hcombSq : (1 / (factorial (N + 1) : Rational)) ^ 2 * ((B : Rational) ^ (N + 1)) ^ 2 =
            ((B : Rational) ^ (N + 1) / (factorial (N + 1) : Rational)) ^ 2 := by
          rw [Fraction.Field.div_eq_mul_inv_direct 1, Fraction.Field.div_eq_mul_inv_direct]
          generalize (B : Rational) ^ (N + 1) = BP
          generalize ((factorial (N + 1) : Rational))⁻¹ = FI
          ring0
        rw [hcombSq] at hmul1
        have htail := hN0 (N + 1) (Nat.le_trans hN (Nat.le_succ N))
        have htailNN : 0 ≤ (B : Rational) ^ (N + 1) / (factorial (N + 1) : Rational) := by
          rw [Fraction.Field.div_eq_mul_inv_direct]
          exact Arithmetic.mul_nonneg_direct (rat_pow_nonneg hBnn (N + 1))
            (Fraction.Order.Field.inv_pos_direct hfacPos).le
        exact hmul1.trans (Arithmetic.pow_le_pow_direct htailNN htail 2)
      have hFev := normSq_eval_int_le hBge1 Fint (realPoint u * γ) (hunitEval u hu0 hu1)
      have hFle : (coeffSumAbs Fint : Rational) * (B : Rational) ^ Fint.length ≤ MF := by
        unfold MF
        have := Arithmetic.add_le_add_direct
          (Basic.le_refl ((coeffSumAbs Fint : Rational) * (B : Rational) ^ Fint.length))
          (by decide : (0 : Rational) ≤ 1)
        have h0 : (coeffSumAbs Fint : Rational) * (B : Rational) ^ Fint.length + 0 =
            (coeffSumAbs Fint : Rational) * (B : Rational) ^ Fint.length := by
          generalize (B : Rational) ^ Fint.length = bf; ring0
        rw [h0] at this; exact this
      have hFev2 := hFev.trans (Arithmetic.pow_le_pow_direct
        (Arithmetic.mul_nonneg_direct (natCast_nonneg _) (rat_pow_nonneg hBnn Fint.length)) hFle 2)
      have hmul := normSq_mul_le_sq htermB hFev2
      have hsq : Munit ^ 2 = Munit * Munit := by generalize Munit = MU; ring0
      rw [← hsq]; exact hmul
    have hint := definiteIntegral_normSq_le_of_unit_bound _ Munit hMunitNN hboundUnit
    have hsq : Munit * Munit = Munit ^ 2 := by generalize Munit = MU; ring0
    rw [hsq] at hint
    have hmul := normSq_mul_le_sq hγ hint
    have hcancel : (B : Rational) * Munit = δ := by
      unfold Munit target
      rw [Fraction.Field.div_eq_mul_inv_direct]
      have hre : ∀ a b c : Rational, a * (c * (a * b)⁻¹ * b) = c * ((a * b) * (a * b)⁻¹) :=
        fun a b c => by ring0
      rw [hre (B : Rational) MF δ, Fraction.Field.mul_inv_cancel _ (pos_ne_zero hBMFpos)]
      have h1 : ∀ c : Rational, c * 1 = c := fun c => by ring0
      exact h1 δ
    rw [hcancel] at hmul; exact hmul

/-! ## Weighted orbit blocks, computable prime & margin, and main lower bound -/

public section

/-- Weighted sum of `truncatedExp (∑_r w_r α_r) N` across all orbit blocks. -/
@[expose] def weightedOrbitExpSum {m : Nat} (blocks : List (Int × List (IntVec m)))
    (α : Fin m → Canonical) (N : Nat) : Canonical :=
  match blocks with
  | [] => 0
  | (v, O) :: rest =>
      (v : Canonical) * finSum (fun i : Fin O.length =>
        truncatedExp (finSum (fun r : Fin m => ((listGetFin O i).get r : Canonical) * α r)) N) +
      weightedOrbitExpSum rest α N

/-- Exact product `R₀ = ∏_{(v, O) ∈ blocks} (stripLeadingZeros (orbitIntPoly Q m O)).2`. -/
@[expose] def blocksR0 (Q : List Int) (m : Nat) : List (Int × List (IntVec m)) → List Int
  | [] => [1]
  | (_, O) :: rest =>
      imul (stripLeadingZeros (orbitIntPoly Q m O)).2 (blocksR0 Q m rest)

/-- Exact weighted zero-multiplicity sum `K_tot = ∑_{(v, O) ∈ blocks} v * K_O`. -/
@[expose] def blocksKtot (Q : List Int) (m : Nat) : List (Int × List (IntVec m)) → Int
  | [] => 0
  | (v, O) :: rest =>
      v * ((stripLeadingZeros (orbitIntPoly Q m O)).1 : Int) + blocksKtot Q m rest

/-- Maximum orbit size `L_max = max_{(v, O) ∈ blocks} O.length`. -/
@[expose] def blocksMaxLen {m : Nat} : List (Int × List (IntVec m)) → Nat
  | [] => 0
  | (_, O) :: rest =>
      let r := blocksMaxLen rest
      if O.length ≤ r then r else O.length

/-- Sum of `|v| * O.length` over all blocks. -/
@[expose] def blocksWeightSize {m : Nat} : List (Int × List (IntVec m)) → Nat
  | [] => 0
  | (v, O) :: rest => v.natAbs * O.length + blocksWeightSize rest

/-- Maximum `L¹` norm of any weight vector across all blocks. -/
@[expose] def blocksMaxL1 {m : Nat} : List (Int × List (IntVec m)) → Nat
  | [] => 0
  | (_, O) :: rest =>
      let r := blocksMaxL1 rest
      let cur := maxOrbitL1 O
      if cur ≤ r then r else cur

/-- Explicit orbit-point radius bound `B_γ = max 1 (blocksMaxL1 blocks * cauchyRadius Q)`. -/
@[expose] def orbitRadiusBound (Q : List Int) {m : Nat} (blocks : List (Int × List (IntVec m))) : Nat :=
  let raw := blocksMaxL1 blocks * cauchyRadius Q
  if raw ≤ 1 then 1 else raw

/-- Explicit computable prime threshold for the weighted-orbit Hermite proof. -/
@[expose] def orbitPrimeThreshold (Q : List Int) (m : Nat)
    (blocks : List (Int × List (IntVec m))) : Nat :=
  let R₀ := blocksR0 Q m blocks
  let Ktot := blocksKtot Q m blocks
  let aQ := (coeff Q m).natAbs
  let c0 := (coeff R₀ 0).natAbs
  let Lmax := blocksMaxLen blocks
  let B := orbitRadiusBound Q blocks
  let SR0 := coeffSumAbs R₀
  let degR0 := R₀.length
  let expB := Rounding.Floor.ceilNat (expBound B) + 1
  let A_err := blocksWeightSize blocks * B * expB + 1
  let B_err := (aQ + 1) ^ (Lmax * (degR0 + 2)) * (B * (SR0 + 1) * (B ^ degR0)) + 1
  let thFac := 2 * B_err + (2 * B_err + 1) * B_err + 4 * A_err + 5
  let thDiv := Ktot.natAbs + aQ + c0 + 2
  thFac + thDiv

/-- Chosen prime `p` strictly above `orbitPrimeThreshold Q m blocks`. -/
@[expose] def orbitPrime (Q : List Int) (m : Nat) (blocks : List (Int × List (IntVec m))) : Nat :=
  (primeAbove (orbitPrimeThreshold Q m blocks)).value

/-- Explicit computable positive rational lower bound on `|weightedOrbitExpSum blocks α N|`. -/
@[expose] def orbitExpMargin (Q : List Int) (m : Nat)
    (blocks : List (Int × List (IntVec m))) : Rational :=
  let R₀ := blocksR0 Q m blocks
  let p := orbitPrime Q m blocks
  let fLen := (imul (ipow R₀ p) (ishift (p - 1) [1])).length
  let Lmax := blocksMaxLen blocks
  let aQ := (coeff Q m).natAbs + 1
  let F0 := (coeff (intHermiteSum fLen (imul (ipow R₀ p) (ishift (p - 1) [1]))) 0).natAbs + 1
  let denom : Nat := 4 * (aQ ^ (Lmax * fLen)) * F0
  (factorial (p - 1) : Rational) / (denom : Rational)

theorem orbitExpMargin_pos (Q : List Int) (m : Nat) (blocks : List (Int × List (IntVec m))) :
    0 < orbitExpMargin Q m blocks := by
  unfold orbitExpMargin
  apply rat_div_pos
  · exact natCast_pos (factorial_pos _)
  · apply natCast_pos
    exact Nat.mul_pos (Nat.mul_pos (by decide : 0 < 4) (Nat.pow_pos (Nat.zero_lt_succ _))) (Nat.zero_lt_succ _)

end

/-! ## Structural properties of `stripLeadingZeros` and `blocksR0` -/

/-- Structural decomposition of `stripLeadingZeros`: leading zero count, vanishing prefix, and shifted coefficients. -/
public theorem stripLeadingZeros_spec :
    ∀ R : List Int,
      let res := stripLeadingZeros R
      res.1 + res.2.length = R.length ∧
      (∀ j : Nat, j < res.1 → coeff R j = 0) ∧
      (∀ j : Nat, coeff R (res.1 + j) = coeff res.2 j)
  | [] => ⟨rfl, fun _ h => False.elim (Nat.not_lt_zero _ h), fun _ => rfl⟩
  | Int.ofNat 0 :: rest => by
      have ih := stripLeadingZeros_spec rest
      have hsplit : ∀ res : Nat × List Int, stripLeadingZeros rest = res →
          let res' := (res.1 + 1, res.2)
          res'.1 + res'.2.length = (Int.ofNat 0 :: rest).length ∧
          (∀ j : Nat, j < res'.1 → coeff (Int.ofNat 0 :: rest) j = 0) ∧
          (∀ j : Nat, coeff (Int.ofNat 0 :: rest) (res'.1 + j) = coeff res'.2 j) := by
        intro res hres
        rcases res with ⟨K, R0⟩
        rw [hres] at ih
        rcases ih with ⟨hlen, hpre, hsh⟩
        dsimp only at hlen hpre hsh
        refine ⟨by change K + 1 + R0.length = rest.length + 1; omega0, ?_, ?_⟩
        · intro j hj
          cases j with
          | zero => rfl
          | succ j' => exact hpre j' (Nat.lt_of_succ_lt_succ hj)
        · intro j
          have hidx : K + 1 + j = (K + j) + 1 := by omega0
          change coeff (Int.ofNat 0 :: rest) (K + 1 + j) = coeff R0 j
          rw [hidx]; exact hsh j
      exact hsplit (stripLeadingZeros rest) rfl
  | Int.ofNat (n + 1) :: rest =>
      ⟨Nat.zero_add _, fun _ h => False.elim (Nat.not_lt_zero _ h), fun j => by
        change coeff (Int.ofNat (n + 1) :: rest) (0 + j) = coeff (Int.ofNat (n + 1) :: rest) j
        rw [Nat.zero_add]⟩
  | Int.negSucc n :: rest =>
      ⟨Nat.zero_add _, fun _ h => False.elim (Nat.not_lt_zero _ h), fun j => by
        change coeff (Int.negSucc n :: rest) (0 + j) = coeff (Int.negSucc n :: rest) j
        rw [Nat.zero_add]⟩

/-- The combined stripped block polynomial `blocksR0` has nonzero constant term whenever `coeff Q m ≠ 0`. -/
public theorem blocksR0_const_ne_zero (Q : List Int) (m : Nat) (hleadQ : coeff Q m ≠ 0) :
    ∀ blocks : List (Int × List (IntVec m)), coeff (blocksR0 Q m blocks) 0 ≠ 0
  | [] => by intro h; cases h
  | (_, O) :: rest => by
      change coeff (imul (stripLeadingZeros (orbitIntPoly Q m O)).2 (blocksR0 Q m rest)) 0 ≠ 0
      rw [coeff_imul]
      change coeff (stripLeadingZeros (orbitIntPoly Q m O)).2 0 * coeff (blocksR0 Q m rest) 0 + 0 ≠ 0
      have h1 : coeff (stripLeadingZeros (orbitIntPoly Q m O)).2 0 ≠ 0 := by
        apply TranscendenceE.stripLeadingZeros_const_ne_zero
        refine ⟨O.length, ?_⟩
        rw [lead_orbitIntPoly]
        intro h0
        have hna := congrArg Int.natAbs h0
        rw [natAbs_int_pow_local] at hna
        have hpos : 0 < (coeff Q m).natAbs ^ O.length :=
          Nat.pow_pos (Data.Int.Arithmetic.natAbs_pos_of_ne_zero hleadQ)
        change (coeff Q m).natAbs ^ O.length = 0 at hna
        omega0
      have h2 := blocksR0_const_ne_zero Q m hleadQ rest
      intro hmul0
      have hmul : coeff (stripLeadingZeros (orbitIntPoly Q m O)).2 0 * coeff (blocksR0 Q m rest) 0 = 0 := by
        have hadd : coeff (stripLeadingZeros (orbitIntPoly Q m O)).2 0 * coeff (blocksR0 Q m rest) 0 + 0 =
            coeff (stripLeadingZeros (orbitIntPoly Q m O)).2 0 * coeff (blocksR0 Q m rest) 0 := by ring0
        rw [hadd] at hmul0; exact hmul0
      have hna := congrArg Int.natAbs hmul
      rw [Data.Int.Arithmetic.natAbs_mul] at hna
      have hpos := Nat.mul_pos (Data.Int.Arithmetic.natAbs_pos_of_ne_zero h1)
        (Data.Int.Arithmetic.natAbs_pos_of_ne_zero h2)
      change _ = 0 at hna; omega0

/-- Each block's stripped orbit polynomial divides `blocksR0 Q m blocks` coefficientwise. -/
public theorem blocksR0_divides_mem (Q : List Int) (m : Nat) :
    ∀ (blocks : List (Int × List (IntVec m))) (v : Int) (O : List (IntVec m)),
      (v, O) ∈ blocks →
      ∃ cofactor : List Int,
        CoeffEq (blocksR0 Q m blocks) (imul (stripLeadingZeros (orbitIntPoly Q m O)).2 cofactor)
  | [], _, _, h => by cases h
  | (v', O') :: rest, v, O, hmem => by
      cases hmem with
      | head =>
          exact ⟨blocksR0 Q m rest, fun _ => rfl⟩
      | tail _ htail =>
          obtain ⟨cof, hcof⟩ := blocksR0_divides_mem Q m rest v O htail
          refine ⟨imul (stripLeadingZeros (orbitIntPoly Q m O')).2 cof, fun d => ?_⟩
          change coeff (imul (stripLeadingZeros (orbitIntPoly Q m O')).2 (blocksR0 Q m rest)) d = _
          have h1 := imul_congr
            (fun _ => rfl : CoeffEq (stripLeadingZeros (orbitIntPoly Q m O')).2 _) hcof d
          have h2 := imul_assoc (stripLeadingZeros (orbitIntPoly Q m O')).2
            (stripLeadingZeros (orbitIntPoly Q m O)).2 cof d
          have h3 := imul_congr (imul_comm (stripLeadingZeros (orbitIntPoly Q m O')).2
            (stripLeadingZeros (orbitIntPoly Q m O)).2) (fun _ => rfl : CoeffEq cof cof) d
          have h4 := imul_assoc (stripLeadingZeros (orbitIntPoly Q m O)).2
            (stripLeadingZeros (orbitIntPoly Q m O')).2 cof d
          rw [h1, ← h2, h3, h4]

private theorem normSq_linear_orbit_le {m : Nat} {R : Rational} (hR : 0 ≤ R)
    (α : Fin m → Canonical) (hα : ∀ r : Fin m, normSq (α r) ≤ R ^ 2) :
    ∀ (w : IntVec m),
      normSq (finSum (fun r : Fin m => (w.get r : Canonical) * α r)) ≤
        ((intVecL1 w : Rational) * R) ^ 2 := by
  induction m with
  | zero =>
      intro w; cases w with
      | nil =>
          change normSq (0 : Canonical) ≤ ((0 : Rational) * R) ^ 2
          rw [Norm.Basic.normSq_zero]
          have h0 : ((0 : Rational) * R) ^ 2 = 0 := by ring0
          rw [h0]
  | succ m ihm =>
      intro w; cases w with
      | cons a tail =>
          change normSq ((a : Canonical) * α 0 + finSum (fun j : Fin m => (tail.get j : Canonical) * α j.succ)) ≤ _
          have haB : normSq ((a : Canonical) * α 0) ≤ ((a.natAbs : Rational) * R) ^ 2 :=
            normSq_mul_le_sq (by rw [normSq_intCast_eq]) (hα 0)
          have htB := ihm (fun j => α j.succ) (fun j => hα j.succ) tail
          have hadd := normSq_add_le_sq_nonneg
            (Arithmetic.mul_nonneg_direct (natCast_nonneg a.natAbs) hR)
            (Arithmetic.mul_nonneg_direct (natCast_nonneg (intVecL1 tail)) hR) haB htB
          have heq : (a.natAbs : Rational) * R + (intVecL1 tail : Rational) * R =
              ((intVecL1 (IntVec.cons a tail) : Nat) : Rational) * R := by
            change (a.natAbs : Rational) * R + (intVecL1 tail : Rational) * R =
              (((a.natAbs + intVecL1 tail : Nat) : Rational)) * R
            rw [NatCast.add]; ring0
          rw [heq] at hadd; exact hadd

/-- Every vector in `O` has `L¹` norm bounded by `maxOrbitL1 O`. -/
public theorem intVecL1_le_maxOrbitL1 {m : Nat} :
    ∀ (O : List (IntVec m)) (w : IntVec m), w ∈ O → intVecL1 w ≤ maxOrbitL1 O
  | [], _, h => by cases h
  | a :: rest, w, hmem => by
      change intVecL1 w ≤ if intVecL1 a ≤ maxOrbitL1 rest then maxOrbitL1 rest else intVecL1 a
      cases hmem with
      | head =>
          cases Nat.decLe (intVecL1 a) (maxOrbitL1 rest) with
          | isTrue h => rw [ite_eq_left h]; exact h
          | isFalse h => rw [ite_eq_right h]
      | tail _ htail =>
          have ih := intVecL1_le_maxOrbitL1 rest w htail
          cases Nat.decLe (intVecL1 a) (maxOrbitL1 rest) with
          | isTrue h => rw [ite_eq_left h]; exact ih
          | isFalse h => rw [ite_eq_right h]; omega0

private theorem listGetFin_mem_local {α : Type} : ∀ (l : List α) (i : Fin l.length), listGetFin l i ∈ l
  | [], i => Fin.elim0 i
  | a :: rest, i => Fin.cases (List.mem_cons_self ..)
      (fun j => List.mem_cons_of_mem a (listGetFin_mem_local rest j)) i

private theorem length_imul_le : ∀ (p q : List Int), (imul p q).length ≤ p.length + q.length
  | [], _ => Nat.zero_le _
  | a :: rest, q => by
      have ih := length_imul_le rest q
      have hsc : ∀ (c : Int) (l : List Int), (iscale c l).length = l.length := by
        intro c l; induction l with | nil => rfl | cons _ r ihr => exact congrArg Nat.succ ihr
      have hadd := length_iadd_le (iscale a q) (0 :: imul rest q)
      rw [hsc] at hadd
      change (imul (a :: rest) q).length ≤
        if q.length ≤ (imul rest q).length + 1 then (imul rest q).length + 1 else q.length at hadd
      change (imul (a :: rest) q).length ≤ rest.length + 1 + q.length
      cases Nat.decLe q.length ((imul rest q).length + 1) with
      | isTrue h => rw [ite_eq_left h] at hadd; omega0
      | isFalse h => rw [ite_eq_right h] at hadd; omega0

private theorem length_ipow_le (R₀ : List Int) : ∀ p : Nat, (ipow R₀ p).length ≤ p * R₀.length + 1
  | 0 => by change 1 ≤ 0 * R₀.length + 1; omega0
  | p + 1 => by
      have ih := length_ipow_le R₀ p
      have hm := length_imul_le (ipow R₀ p) R₀
      change (imul (ipow R₀ p) R₀).length ≤ (p + 1) * R₀.length + 1
      have hsucc : (p + 1) * R₀.length + 1 = R₀.length + (p * R₀.length + 1) := by
        rw [Nat.succ_mul]; omega0
      omega0

private theorem length_ishift_one : ∀ n : Nat, (ishift n [1]).length = n + 1
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (length_ishift_one n)

private theorem coeff_ipow_zero (R₀ : List Int) :
    ∀ p : Nat, coeff (ipow R₀ p) 0 = Int.pow (coeff R₀ 0) p
  | 0 => by cases coeff R₀ 0 <;> rfl
  | p + 1 => by
      change coeff (imul (ipow R₀ p) R₀) 0 = Int.pow (coeff R₀ 0) (p + 1)
      rw [coeff_imul]
      change coeff (ipow R₀ p) 0 * coeff R₀ 0 + 0 = Int.pow (coeff R₀ 0) (p + 1)
      rw [coeff_ipow_zero R₀ p, int_pow_succ]
      have hz : ∀ x : Int, x + 0 = x := fun x => by ring0
      exact hz _

private theorem imul_ishift_one_coeffEq (g : List Int) (n : Nat) :
    CoeffEq (imul g (ishift n [1])) (ishift n g) := by
  intro d
  have hcomm := imul_comm g (ishift n [1]) d
  rw [hcomm]
  have hsh : ∀ (k : Nat) (idx : Nat), coeff (imul (ishift k [1]) g) idx = coeff (ishift k g) idx := by
    intro k; induction k with
    | zero =>
        intro idx
        change coeff (iadd (iscale 1 g) [0]) idx = coeff g idx
        rw [coeff_iadd, coeff_iscale]
        cases idx with
        | zero => change 1 * coeff g 0 + 0 = coeff g 0; ring0
        | succ idx' => change 1 * coeff g (idx' + 1) + 0 = coeff g (idx' + 1); ring0
    | succ k ihk =>
        intro idx
        change coeff (iadd (iscale 0 g) (0 :: imul (ishift k [1]) g)) idx =
          coeff (0 :: ishift k g) idx
        rw [coeff_iadd, coeff_iscale]
        cases idx with
        | zero => change 0 * coeff g 0 + 0 = 0; ring0
        | succ idx' =>
            change 0 * coeff g (idx' + 1) + coeff (imul (ishift k [1]) g) idx' = coeff (ishift k g) idx'
            rw [ihk idx']; ring0
  exact hsh n d

private theorem intHermiteSum_congr (n : Nat) {f₁ f₂ : List Int} (h : CoeffEq f₁ f₂) :
    CoeffEq (intHermiteSum n f₁) (intHermiteSum n f₂) := by
  induction n with
  | zero => exact h
  | succ n ihn =>
      intro d
      change coeff (iadd (iterDeriv (n + 1) f₁) (intHermiteSum n f₁)) d =
        coeff (iadd (iterDeriv (n + 1) f₂) (intHermiteSum n f₂)) d
      rw [coeff_iadd, coeff_iadd, coeff_iterDeriv, coeff_iterDeriv, h (d + (n + 1)), ihn d]

private theorem blocksMaxLen_ge {m : Nat} :
    ∀ {blocks : List (Int × List (IntVec m))} {v : Int} {O : List (IntVec m)},
      (v, O) ∈ blocks → O.length ≤ blocksMaxLen blocks
  | [], _, _, h => by cases h
  | (_, O') :: rest, v, O, hmem => by
      change O.length ≤ if O'.length ≤ blocksMaxLen rest then blocksMaxLen rest else O'.length
      cases hmem with
      | head =>
          cases Nat.decLe O'.length (blocksMaxLen rest) with
          | isTrue h => rw [ite_eq_left h]; exact h
          | isFalse h => rw [ite_eq_right h]
      | tail _ htail =>
          have ih := blocksMaxLen_ge htail
          cases Nat.decLe O'.length (blocksMaxLen rest) with
          | isTrue h => rw [ite_eq_left h]; exact ih
          | isFalse h => rw [ite_eq_right h]; omega0

private theorem blocksMaxL1_ge {m : Nat} :
    ∀ {blocks : List (Int × List (IntVec m))} {v : Int} {O : List (IntVec m)},
      (v, O) ∈ blocks → maxOrbitL1 O ≤ blocksMaxL1 blocks
  | [], _, _, h => by cases h
  | (_, O') :: rest, v, O, hmem => by
      change maxOrbitL1 O ≤ if maxOrbitL1 O' ≤ blocksMaxL1 rest then blocksMaxL1 rest else maxOrbitL1 O'
      cases hmem with
      | head =>
          cases Nat.decLe (maxOrbitL1 O') (blocksMaxL1 rest) with
          | isTrue h => rw [ite_eq_left h]; exact h
          | isFalse h => rw [ite_eq_right h]
      | tail _ htail =>
          have ih := blocksMaxL1_ge htail
          cases Nat.decLe (maxOrbitL1 O') (blocksMaxL1 rest) with
          | isTrue h => rw [ite_eq_left h]; exact ih
          | isFalse h => rw [ite_eq_right h]; omega0

private theorem orbitRadiusBound_ge_one (Q : List Int) {m : Nat}
    (blocks : List (Int × List (IntVec m))) : 1 ≤ orbitRadiusBound Q blocks := by
  unfold orbitRadiusBound
  cases Nat.decLe (blocksMaxL1 blocks * cauchyRadius Q) 1 with
  | isTrue h => rw [ite_eq_left h]
  | isFalse h => rw [ite_eq_right h]; omega0

private theorem orbitRadiusBound_ge_mul (Q : List Int) {m : Nat}
    (blocks : List (Int × List (IntVec m))) :
    blocksMaxL1 blocks * cauchyRadius Q ≤ orbitRadiusBound Q blocks := by
  unfold orbitRadiusBound
  cases Nat.decLe (blocksMaxL1 blocks * cauchyRadius Q) 1 with
  | isTrue h => rw [ite_eq_left h]; exact h
  | isFalse h => rw [ite_eq_right h]

/-- Weighted integer symmetric sum across all blocks:
`∑_{(v, O) ∈ blocks} v * aQ^((Lmax - |O|) * D) * vietaSymInt (orbitIntPoly Q m O) |O| D (sumEvalPoly |O| F)`. -/
private def blocksVietaIntSum (Q : List Int) (m Lmax D : Nat) (F : List Int) :
    List (Int × List (IntVec m)) → Int
  | [] => 0
  | (v, O) :: rest =>
      v * Int.pow (coeff Q m) ((Lmax - O.length) * D) *
          vietaSymInt (orbitIntPoly Q m O) O.length D (sumEvalPoly O.length F) +
        blocksVietaIntSum Q m Lmax D F rest

/-- Weighted sum of `eval F (γ_w)` across all blocks. -/
private def blocksEvalSum {m : Nat} (F : List Int) (α : Fin m → Canonical) :
    List (Int × List (IntVec m)) → Canonical
  | [] => 0
  | (v, O) :: rest =>
      (v : Canonical) * finSum (fun i : Fin O.length =>
        eval F (finSum (fun r : Fin m => ((listGetFin O i).get r : Canonical) * α r))) +
      blocksEvalSum F α rest

/-- Weighted sum of a per-point function `g : Canonical → Canonical` across all blocks. -/
private def blocksPointSum {m : Nat} (g : Canonical → Canonical) (α : Fin m → Canonical) :
    List (Int × List (IntVec m)) → Canonical
  | [] => 0
  | (v, O) :: rest =>
      (v : Canonical) * finSum (fun i : Fin O.length =>
        g (finSum (fun r : Fin m => ((listGetFin O i).get r : Canonical) * α r))) +
      blocksPointSum g α rest

private theorem normSq_blocksPointSum_le {m : Nat} (g : Canonical → Canonical)
    (α : Fin m → Canonical) {B : Rational} (hB : 0 ≤ B) :
    ∀ blocks : List (Int × List (IntVec m)),
      (∀ pair ∈ blocks, ∀ w ∈ pair.2, normSq (g (finSum (fun r : Fin m => (w.get r : Canonical) * α r))) ≤ B ^ 2) →
      normSq (blocksPointSum g α blocks) ≤ ((blocksWeightSize blocks : Rational) * B) ^ 2
  | [], _ => by
      change normSq (0 : Canonical) ≤ ((0 : Rational) * B) ^ 2
      rw [Norm.Basic.normSq_zero]
      have h0 : ((0 : Rational) * B) ^ 2 = 0 := by ring0
      rw [h0]
  | (v, O) :: rest, hg => by
      change normSq ((v : Canonical) * finSum (fun i : Fin O.length =>
            g (finSum (fun r : Fin m => ((listGetFin O i).get r : Canonical) * α r))) +
          blocksPointSum g α rest) ≤ _
      have hO : normSq (finSum (fun i : Fin O.length =>
          g (finSum (fun r : Fin m => ((listGetFin O i).get r : Canonical) * α r)))) ≤
          ((O.length : Rational) * B) ^ 2 :=
        normSq_finSum_le _ hB (fun i =>
          hg (v, O) (List.mem_cons_self ..) (listGetFin O i) (listGetFin_mem_local O i))
      have hvO : normSq ((v : Canonical) * finSum (fun i : Fin O.length =>
          g (finSum (fun r : Fin m => ((listGetFin O i).get r : Canonical) * α r)))) ≤
          ((v.natAbs : Rational) * ((O.length : Rational) * B)) ^ 2 :=
        normSq_mul_le_sq (by rw [normSq_intCast_eq]) hO
      have hrest := normSq_blocksPointSum_le g α hB rest
        (fun pair hp => hg pair (List.mem_cons_of_mem (v, O) hp))
      have hadd := normSq_add_le_sq_nonneg
        (Arithmetic.mul_nonneg_direct (natCast_nonneg v.natAbs)
          (Arithmetic.mul_nonneg_direct (natCast_nonneg O.length) hB))
        (Arithmetic.mul_nonneg_direct (natCast_nonneg (blocksWeightSize rest)) hB)
        hvO hrest
      have heq : (v.natAbs : Rational) * ((O.length : Rational) * B) +
            (blocksWeightSize rest : Rational) * B =
          ((blocksWeightSize ((v, O) :: rest) : Nat) : Rational) * B := by
        change (v.natAbs : Rational) * ((O.length : Rational) * B) + (blocksWeightSize rest : Rational) * B =
          (((v.natAbs * O.length + blocksWeightSize rest : Nat) : Rational)) * B
        rw [NatCast.add, NatCast.mul]; ring0
      rw [heq] at hadd; exact hadd

private theorem blocksPointSum_sub {m : Nat} (g₁ g₂ : Canonical → Canonical) (α : Fin m → Canonical) :
    ∀ blocks : List (Int × List (IntVec m)),
      blocksPointSum (fun x => g₁ x - g₂ x) α blocks =
        blocksPointSum g₁ α blocks - blocksPointSum g₂ α blocks
  | [] => by change (0 : Canonical) = 0 - 0; ring0
  | (v, O) :: rest => by
      change (v : Canonical) * finSum (fun i : Fin O.length =>
            g₁ (finSum (fun r : Fin m => ((listGetFin O i).get r : Canonical) * α r)) -
            g₂ (finSum (fun r : Fin m => ((listGetFin O i).get r : Canonical) * α r))) +
          blocksPointSum (fun x => g₁ x - g₂ x) α rest = _
      rw [finSum_sub, blocksPointSum_sub g₁ g₂ α rest]
      change (v : Canonical) * (finSum _ - finSum _) + (blocksPointSum g₁ α rest - blocksPointSum g₂ α rest) =
        ((v : Canonical) * finSum _ + blocksPointSum g₁ α rest) -
          ((v : Canonical) * finSum _ + blocksPointSum g₂ α rest)
      ring0

private theorem hermite_identity_blocks {m : Nat} (f : List Int) (α : Fin m → Canonical) (N : Nat) :
    let F := intHermiteSum f.length f
    let fG := toGaussian f
    let Emain (γ : Canonical) : Canonical :=
      Gaussian.Integral.definiteIntegral
        (Gaussian.Arithmetic.mul (revTruncatedExpPoly γ (N + 1)) fG) 0 γ
    let Edef (γ : Canonical) : Canonical :=
      Gaussian.Integral.definiteIntegral
        (Gaussian.Arithmetic.mul (revTaylorTermPoly γ (N + 1)) (hermiteSumForG fG)) 0 γ
    ∀ blocks : List (Int × List (IntVec m)),
      weightedOrbitExpSum blocks α (N + 1) * (coeff F 0 : Canonical) - blocksEvalSum F α blocks =
        blocksPointSum Emain α blocks - blocksPointSum Edef α blocks := by
  intro F fG Emain Edef blocks
  have hFG : Gaussian.Coefficient.CoefficientwiseEqual (hermiteSumForG fG) (toGaussian F) := by
    unfold hermiteSumForG fG F
    have hlen : (toGaussian f).coefficients.length = f.length := by
      unfold toGaussian
      have hm : ∀ l : List Int, (l.map (fun c : Int => (c : Canonical))).length = l.length := by
        intro l; induction l with | nil => rfl | cons _ r ihr => exact congrArg Nat.succ ihr
      exact hm f
    change Gaussian.Coefficient.CoefficientwiseEqual
      (hermiteSumG (toGaussian f).coefficients.length (toGaussian f)) (toGaussian (intHermiteSum f.length f))
    rw [hlen]; exact hermiteSumG_toGaussian f f.length
  have hF0 : Gaussian.Evaluation.eval (hermiteSumForG fG) 0 = (coeff F 0 : Canonical) := by
    rw [Gaussian.Evaluation.eval_eq_of_coefficientwise hFG 0, eval_toGaussian]
    cases F with
    | nil => exact (IntCast.cast_zero (R := Canonical)).symm
    | cons a rest => rw [eval_cons]; change (a : Canonical) + 0 * _ = (a : Canonical); ring0
  have hpt : ∀ γ : Canonical,
      truncatedExp γ (N + 1) * (coeff F 0 : Canonical) - eval F γ = Emain γ - Edef γ := by
    intro γ
    have hid := hermite_truncated_identity fG γ N
    rw [hF0, Gaussian.Evaluation.eval_eq_of_coefficientwise hFG γ, eval_toGaussian] at hid
    exact hid
  rw [← blocksPointSum_sub]
  induction blocks with
  | nil => change (0 : Canonical) * (coeff F 0 : Canonical) - 0 = 0; ring0
  | cons pair rest ih =>
      rcases pair with ⟨v, O⟩
      change ((v : Canonical) * finSum _ + weightedOrbitExpSum rest α (N + 1)) * (coeff F 0 : Canonical) -
          ((v : Canonical) * finSum _ + blocksEvalSum F α rest) =
        (v : Canonical) * finSum _ + blocksPointSum (fun x => Emain x - Edef x) α rest
      have hhead : (v : Canonical) * finSum (fun i : Fin O.length =>
            truncatedExp (finSum (fun r : Fin m => ((listGetFin O i).get r : Canonical) * α r)) (N + 1)) *
            (coeff F 0 : Canonical) -
          (v : Canonical) * finSum (fun i : Fin O.length =>
            eval F (finSum (fun r : Fin m => ((listGetFin O i).get r : Canonical) * α r))) =
          (v : Canonical) * finSum (fun i : Fin O.length =>
            Emain (finSum (fun r : Fin m => ((listGetFin O i).get r : Canonical) * α r)) -
            Edef (finSum (fun r : Fin m => ((listGetFin O i).get r : Canonical) * α r))) := by
        have h1 : (v : Canonical) * finSum (fun i : Fin O.length =>
              truncatedExp (finSum (fun r : Fin m => ((listGetFin O i).get r : Canonical) * α r)) (N + 1)) *
              (coeff F 0 : Canonical) =
            (v : Canonical) * finSum (fun i : Fin O.length =>
              truncatedExp (finSum (fun r : Fin m => ((listGetFin O i).get r : Canonical) * α r)) (N + 1) *
              (coeff F 0 : Canonical)) := by
          rw [finSum_mul_right]; ring0
        rw [h1]
        have h2 : ∀ a b c : Canonical, a * b - a * c = a * (b - c) := fun a b c => by ring0
        rw [h2, ← finSum_sub]
        congr 1
        exact finSum_congr (fun i => hpt _)
      have hsplit : ((v : Canonical) * finSum (fun i : Fin O.length =>
              truncatedExp (finSum (fun r : Fin m => ((listGetFin O i).get r : Canonical) * α r)) (N + 1)) +
            weightedOrbitExpSum rest α (N + 1)) * (coeff F 0 : Canonical) -
          ((v : Canonical) * finSum (fun i : Fin O.length =>
              eval F (finSum (fun r : Fin m => ((listGetFin O i).get r : Canonical) * α r))) +
            blocksEvalSum F α rest) =
          ((v : Canonical) * finSum (fun i : Fin O.length =>
              truncatedExp (finSum (fun r : Fin m => ((listGetFin O i).get r : Canonical) * α r)) (N + 1)) *
              (coeff F 0 : Canonical) -
            (v : Canonical) * finSum (fun i : Fin O.length =>
              eval F (finSum (fun r : Fin m => ((listGetFin O i).get r : Canonical) * α r)))) +
          (weightedOrbitExpSum rest α (N + 1) * (coeff F 0 : Canonical) - blocksEvalSum F α rest) := by ring0
      rw [hsplit, hhead, ih]

private theorem orbitPrimeThreshold_ge_dom (Q : List Int) (m : Nat)
    (blocks : List (Int × List (IntVec m))) :
    let R₀ := blocksR0 Q m blocks
    let aQ := (coeff Q m).natAbs
    let Lmax := blocksMaxLen blocks
    let B := orbitRadiusBound Q blocks
    let expB := Rounding.Floor.ceilNat (expBound B) + 1
    let A_err := blocksWeightSize blocks * B * expB + 1
    let B_err := (aQ + 1) ^ (Lmax * (R₀.length + 2)) * (B * (coeffSumAbs R₀ + 1) * (B ^ R₀.length)) + 1
    2 * B_err + (2 * B_err + 1) * B_err + 4 * A_err + 5 ≤ orbitPrimeThreshold Q m blocks :=
  Nat.le_add_right _ _

private theorem orbitPrimeThreshold_ge_div (Q : List Int) (m : Nat)
    (blocks : List (Int × List (IntVec m))) :
    (blocksKtot Q m blocks).natAbs + (coeff Q m).natAbs + (coeff (blocksR0 Q m blocks) 0).natAbs + 2 ≤
      orbitPrimeThreshold Q m blocks :=
  Nat.le_add_left _ _

attribute [local irreducible] vietaSymInt orbitIntPoly orbitPrimeThreshold in
private theorem hermite_orbit_vieta_decomp (Q : List Int) (m : Nat)
    (hlead : coeff Q m ≠ 0) (blocks : List (Int × List (IntVec m)))
    (p : Nat) (W U : List Int) :
    let R₀ := blocksR0 Q m blocks
    let f := imul (ipow R₀ p) (ishift (p - 1) [1])
    let fLen := f.length
    let F := intHermiteSum fLen f
    let Lmax := blocksMaxLen blocks
    W.length ≤ fLen →
    CoeffEq F (iadd (iscale (factorial p : Int) W) (imul R₀ U)) →
    ∀ (sub : List (Int × List (IntVec m))),
      (∀ pair ∈ sub, pair ∈ blocks) →
      (∀ pair ∈ sub, pair.2.length ≤ Lmax) →
      ∃ Wsum : Int,
        blocksVietaIntSum Q m Lmax fLen F sub =
          Int.pow (coeff Q m) (Lmax * fLen) * (blocksKtot Q m sub * coeff F 0) +
            (factorial p : Int) * Wsum := by
  intro R₀ f fLen F Lmax hWlen hFdecomp sub
  let aQ := coeff Q m
  have hFlen : F.length ≤ fLen := length_intHermiteSum_le f fLen
  induction sub with
  | nil =>
      intro _ _
      refine ⟨0, ?_⟩
      change (0 : Int) = Int.pow aQ (Lmax * fLen) * (0 * coeff F 0) + (factorial p : Int) * 0
      generalize Int.pow aQ (Lmax * fLen) = P; ring0
  | cons pair rest ih =>
      intro hsubMem hsubLen
      rcases pair with ⟨v, O⟩
      obtain ⟨Wrest, hWrest⟩ := ih
        (fun x hx => hsubMem x (List.mem_cons_of_mem (v, O) hx))
        (fun x hx => hsubLen x (List.mem_cons_of_mem (v, O) hx))
      have hOlen : O.length ≤ Lmax := hsubLen (v, O) (List.mem_cons_self ..)
      let R := orbitIntPoly Q m O
      let K_O := (stripLeadingZeros R).1
      let R_O0 := (stripLeadingZeros R).2
      have hRspec := stripLeadingZeros_spec R
      have hRlen : R.length = O.length + 1 := length_orbitIntPoly Q m O
      have hRlead : coeff R O.length = Int.pow aQ O.length := lead_orbitIntPoly Q m O
      have hRleadNe : coeff R O.length ≠ 0 := by
        rw [hRlead]
        intro h0
        have hna := congrArg Int.natAbs h0
        rw [natAbs_int_pow_local] at hna
        have hpos : 0 < aQ.natAbs ^ O.length :=
          Nat.pow_pos (Data.Int.Arithmetic.natAbs_pos_of_ne_zero hlead)
        change aQ.natAbs ^ O.length = 0 at hna; omega0
      have hR0const : coeff R_O0 0 ≠ 0 :=
        TranscendenceE.stripLeadingZeros_const_ne_zero R ⟨O.length, hRleadNe⟩
      have hKle : K_O ≤ O.length := by
        have h1 : K_O + R_O0.length = O.length + 1 := by rw [← hRlen]; exact hRspec.1
        have hR0pos : 1 ≤ R_O0.length := by
          cases hR0 : R_O0 with
          | nil => rw [hR0] at hR0const; exact False.elim (hR0const rfl)
          | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)
        omega0
      let M_O := O.length - K_O
      have hKM : K_O + M_O = O.length := by omega0
      have hR0len : R_O0.length = M_O + 1 := by
        have h1 : K_O + R_O0.length = O.length + 1 := by rw [← hRlen]; exact hRspec.1
        omega0
      have hleadEq : coeff R_O0 M_O = coeff R O.length := by
        have hsh := hRspec.2.2 M_O
        rw [hKM] at hsh; exact hsh.symm
      obtain ⟨cof, hcof⟩ := blocksR0_divides_mem Q m blocks v O (hsubMem (v, O) (List.mem_cons_self ..))
      have hFdecompO : ∀ z : Canonical,
          eval F z = ((factorial p : Int) : Canonical) * eval W z + eval R_O0 z * eval (imul cof U) z := by
        intro z
        have h1 := eval_eq_of_coeffEq F hFdecomp z
        rw [eval_iadd, eval_iscale, eval_imul] at h1
        have h2 := eval_eq_of_coeffEq R₀ hcof z
        rw [eval_imul] at h2
        rw [h1, h2, eval_imul]; ring0
      have hstrip := vieta_strip_decomp_int R R_O0 F W (imul cof U) K_O M_O O.length fLen (factorial p : Int)
        hKM hRlen hR0len hRleadNe hleadEq hRspec.2.1 hRspec.2.2 hFlen hWlen hFdecompO
      have hpowMul : Int.pow aQ ((Lmax - O.length) * fLen) * Int.pow (coeff R O.length) fLen =
          Int.pow aQ (Lmax * fLen) := by
        rw [hRlead]
        have hpowPow : ∀ (x : Int) (a b : Nat), Int.pow (Int.pow x a) b = Int.pow x (a * b) := by
          intro x a b; induction b with
          | zero =>
              have h01 : Int.pow (Int.pow x a) 0 = 1 := by cases Int.pow x a <;> rfl
              have h02 : Int.pow x 0 = 1 := by cases x <;> rfl
              rw [Nat.mul_zero, h01, h02]
          | succ b ihb =>
              rw [int_pow_succ, ihb, ← int_pow_add, Nat.mul_succ]
        rw [hpowPow aQ O.length fLen, ← int_pow_add]
        have hexp : (Lmax - O.length) * fLen + O.length * fLen = Lmax * fLen := by
          have h1 : ∀ k : Nat, (Lmax - O.length + O.length) * k = (Lmax - O.length) * k + O.length * k := by
            intro k; induction k with
            | zero => rfl
            | succ t iht => rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_succ, iht]; omega0
          rw [← h1 fLen, Nat.sub_add_cancel hOlen]
        rw [hexp]
      refine ⟨v * Int.pow aQ ((Lmax - O.length) * fLen) *
          vietaSymInt R_O0 M_O fLen (sumEvalPoly M_O W) + Wrest, ?_⟩
      change v * Int.pow aQ ((Lmax - O.length) * fLen) *
          vietaSymInt R O.length fLen (sumEvalPoly O.length F) +
          blocksVietaIntSum Q m Lmax fLen F rest = _
      rw [hstrip, hWrest]
      change _ = Int.pow aQ (Lmax * fLen) * ((v * (K_O : Int) + blocksKtot Q m rest) * coeff F 0) + _
      have hdist : v * Int.pow aQ ((Lmax - O.length) * fLen) *
          (Int.pow (coeff R O.length) fLen * ((K_O : Int) * coeff F 0) +
            (factorial p : Int) * vietaSymInt R_O0 M_O fLen (sumEvalPoly M_O W)) =
          (Int.pow aQ ((Lmax - O.length) * fLen) * Int.pow (coeff R O.length) fLen) *
            ((v * (K_O : Int)) * coeff F 0) +
          (factorial p : Int) * (v * Int.pow aQ ((Lmax - O.length) * fLen) *
            vietaSymInt R_O0 M_O fLen (sumEvalPoly M_O W)) := by
        generalize Int.pow aQ ((Lmax - O.length) * fLen) = P1
        generalize Int.pow (coeff R O.length) fLen = P2
        ring0
      rw [hdist, hpowMul]
      generalize Int.pow aQ (Lmax * fLen) = P1
      generalize Int.pow aQ ((Lmax - O.length) * fLen) = P2
      ring0

private theorem hermite_orbit_flen_ge (R₀ : List Int) (p : Nat) (hR0c0 : coeff R₀ 0 ≠ 0) :
    p - 1 ≤ (imul (ipow R₀ p) (ishift (p - 1) [1])).length := by
  let f := imul (ipow R₀ p) (ishift (p - 1) [1])
  have hcoeffP1 : coeff f (p - 1) ≠ 0 := by
    have hce := imul_ishift_one_coeffEq (ipow R₀ p) (p - 1) (p - 1)
    rw [hce, coeff_ishift]
    have hnl : ¬ (p - 1 < p - 1) := by omega0
    have hsub0 : (p - 1) - (p - 1) = 0 := by omega0
    rw [ite_eq_right hnl, hsub0, coeff_ipow_zero]
    intro h0
    have hna := congrArg Int.natAbs h0
    rw [natAbs_int_pow_local] at hna
    have hpos : 0 < (coeff R₀ 0).natAbs ^ p :=
      Nat.pow_pos (Data.Int.Arithmetic.natAbs_pos_of_ne_zero hR0c0)
    change (coeff R₀ 0).natAbs ^ p = 0 at hna; omega0
  cases Nat.decLe (p - 1) f.length with
  | isTrue h => exact h
  | isFalse hlt =>
      exfalso; apply hcoeffP1
      have hzero : ∀ (l : List Int) (k : Nat), l.length ≤ k → coeff l k = 0 := by
        intro l; induction l with
        | nil => intro _ _; rfl
        | cons _ rest ih =>
            intro k hk
            cases k with
            | zero => exact False.elim (by change rest.length + 1 ≤ 0 at hk; omega0)
            | succ k' => exact ih k' (Nat.le_of_succ_le_succ hk)
      exact hzero f (p - 1) (by omega0)

private theorem hermite_orbit_z_not_dvd (p : Nat) (hpPrime : NumberTheory.Prime p)
    (aQ Ktot c0 restF0 Wsum : Int) (e : Nat)
    (haQne : aQ ≠ 0) (hKne : Ktot ≠ 0) (hc0ne : c0 ≠ 0)
    (haQlt : aQ.natAbs < p) (hKlt : Ktot.natAbs < p) (hc0lt : c0.natAbs < p) :
    ¬ (p : Int) ∣ (Int.pow aQ e * (Ktot * Int.pow c0 p) +
      (p : Int) * (Int.pow aQ e * (Ktot * restF0) + Wsum)) := by
  intro hdvd
  have hndvdLead : ¬ (p : Int) ∣ Int.pow aQ e * (Ktot * Int.pow c0 p) := by
    have h1 : ¬ (p : Int) ∣ Int.pow aQ e :=
      prime_not_dvd_int_pow hpPrime (prime_not_dvd_int_of_natAbs_lt hpPrime haQne haQlt) e
    have h2 : ¬ (p : Int) ∣ Ktot := prime_not_dvd_int_of_natAbs_lt hpPrime hKne hKlt
    have h3 : ¬ (p : Int) ∣ Int.pow c0 p :=
      prime_not_dvd_int_pow hpPrime (prime_not_dvd_int_of_natAbs_lt hpPrime hc0ne hc0lt) p
    exact prime_not_dvd_int_mul hpPrime h1 (prime_not_dvd_int_mul hpPrime h2 h3)
  apply hndvdLead
  obtain ⟨qZ, hqZ⟩ := hdvd
  refine ⟨qZ - (Int.pow aQ e * (Ktot * restF0) + Wsum), ?_⟩
  have hsub : Int.pow aQ e * (Ktot * Int.pow c0 p) =
      (Int.pow aQ e * (Ktot * Int.pow c0 p) +
        (p : Int) * (Int.pow aQ e * (Ktot * restF0) + Wsum)) -
      (p : Int) * (Int.pow aQ e * (Ktot * restF0) + Wsum) := by
    have hring : ∀ a b : Int, a = (a + b) - b := fun a b => by ring0
    exact hring _ _
  rw [hsub, hqZ]
  have hring : ∀ pI q u : Int, pI * q - pI * u = pI * (q - u) := fun pI q u => by ring0
  exact hring (p : Int) qZ _

attribute [local irreducible] vietaSymInt orbitIntPoly orbitPrimeThreshold in
private theorem hermite_orbit_sint_norm (Q : List Int) (m : Nat)
    (hlead : coeff Q m ≠ 0) (blocks : List (Int × List (IntVec m)))
    (hK : blocksKtot Q m blocks ≠ 0) :
    let R₀ := blocksR0 Q m blocks
    let p := (primeAbove (orbitPrimeThreshold Q m blocks)).value
    let f := imul (ipow R₀ p) (ishift (p - 1) [1])
    let fLen := f.length
    let F := intHermiteSum fLen f
    let Lmax := blocksMaxLen blocks
    ((factorial (p - 1) : Rational)) ^ 2 ≤
      normSq (blocksVietaIntSum Q m Lmax fLen F blocks : Canonical) := by
  intro R₀ p f fLen F Lmax
  let Ktot := blocksKtot Q m blocks
  let aQ := coeff Q m
  let pCert := primeAbove (orbitPrimeThreshold Q m blocks)
  have hpPrime : NumberTheory.Prime p := pCert.prime
  have hpAbove : orbitPrimeThreshold Q m blocks < p := pCert.above
  have hp1 : 1 ≤ p := hpPrime.pos
  have hR0c0 : coeff R₀ 0 ≠ 0 := blocksR0_const_ne_zero Q m hlead blocks
  obtain ⟨W, U, hWlen, hFdecomp⟩ := intHermiteSum_ipow_mul_decomp_bounded R₀ (ishift (p - 1) [1]) p fLen
  obtain ⟨Wsum, hSintEq⟩ := hermite_orbit_vieta_decomp Q m hlead blocks p W U hWlen hFdecomp
    blocks (fun _ h => h) (fun pair hp => blocksMaxLen_ge hp)
  have hfLenGe : p - 1 ≤ fLen := hermite_orbit_flen_ge R₀ p hR0c0
  obtain ⟨restF0, hF0decomp⟩ := intHermiteSum_ishift_zero_decomp p hp1 (ipow R₀ p) fLen hfLenGe
  have hF0eq : coeff F 0 = (factorial (p - 1) : Int) * (Int.pow (coeff R₀ 0) p + (p : Int) * restF0) := by
    have hce := intHermiteSum_congr fLen (imul_ishift_one_coeffEq (ipow R₀ p) (p - 1)) 0
    change coeff (intHermiteSum fLen f) 0 = _
    rw [hce, hF0decomp, coeff_ipow_zero]
  have hfacSplit : (factorial p : Int) = (factorial (p - 1) : Int) * (p : Int) := by
    have hpEq : (p - 1) + 1 = p := by omega0
    have hnat : factorial p = factorial (p - 1) * p := by
      have h1 := factorial_succ (p - 1)
      rw [hpEq] at h1; exact h1
    rw [hnat]; rfl
  let S_int : Int := blocksVietaIntSum Q m Lmax fLen F blocks
  let Z : Int := Int.pow aQ (Lmax * fLen) * (Ktot * Int.pow (coeff R₀ 0) p) +
    (p : Int) * (Int.pow aQ (Lmax * fLen) * (Ktot * restF0) + Wsum)
  have hSintFac : S_int = (factorial (p - 1) : Int) * Z := by
    unfold S_int Z
    rw [hSintEq, hF0eq, hfacSplit]
    have hring : ∀ P1 P2 fp pI k r w : Int,
        P1 * (k * (fp * (P2 + pI * r))) + (fp * pI) * w =
          fp * (P1 * (k * P2) + pI * (P1 * (k * r) + w)) :=
      fun P1 P2 fp pI k r w => by ring0
    exact hring (Int.pow aQ (Lmax * fLen)) (Int.pow (coeff R₀ 0) p)
      (factorial (p - 1) : Int) (p : Int) Ktot restF0 Wsum
  have hZnotDvd : ¬ (p : Int) ∣ Z := by
    have hltOfSum : ∀ a b c d e : Nat, a + b + c + 2 ≤ d → d < e → a < e ∧ b < e ∧ c < e :=
      fun a b c d e h1 h2 => ⟨by omega0, by omega0, by omega0⟩
    have ⟨hKlt, haQlt, hc0lt⟩ := hltOfSum
      (blocksKtot Q m blocks).natAbs (coeff Q m).natAbs (coeff (blocksR0 Q m blocks) 0).natAbs
      (orbitPrimeThreshold Q m blocks) p (orbitPrimeThreshold_ge_div Q m blocks) hpAbove
    exact hermite_orbit_z_not_dvd p hpPrime aQ Ktot (coeff R₀ 0) restF0 Wsum (Lmax * fLen)
      hlead hK hR0c0 haQlt hKlt hc0lt
  have hZge1 : 1 ≤ Z.natAbs := one_le_natAbs_of_not_dvd hZnotDvd
  change ((factorial (p - 1) : Rational)) ^ 2 ≤ normSq (S_int : Canonical)
  rw [hSintFac, normSq_intCast_eq, Data.Int.Arithmetic.natAbs_mul]
  have hle : factorial (p - 1) ≤ (factorial (p - 1) : Int).natAbs * Z.natAbs := by
    change factorial (p - 1) ≤ factorial (p - 1) * Z.natAbs
    have := Nat.mul_le_mul_left (factorial (p - 1)) hZge1
    rw [Nat.mul_one] at this; exact this
  exact Arithmetic.pow_le_pow_direct (natCast_nonneg _) (natCast_le hle) 2

attribute [local irreducible] vietaSymInt orbitIntPoly orbitPrimeThreshold in
private theorem hermite_orbit_main_err_le (Q : List Int) (m : Nat)
    (blocks : List (Int × List (IntVec m))) :
    let R₀ := blocksR0 Q m blocks
    let aQ := coeff Q m
    let p := (primeAbove (orbitPrimeThreshold Q m blocks)).value
    let fLen := (imul (ipow R₀ p) (ishift (p - 1) [1])).length
    let Lmax := blocksMaxLen blocks
    let B := orbitRadiusBound Q blocks
    ((aQ.natAbs : Rational) ^ (Lmax * fLen)) *
      ((blocksWeightSize blocks : Rational) *
        ((B : Rational) * expBound B *
          (((B : Rational) * ((coeffSumAbs R₀ : Rational) * ((B : Rational) ^ R₀.length))) ^ p))) ≤
      (factorial (p - 1) : Rational) / 4 := by
  intro R₀ aQ p fLen Lmax B
  let pCert := primeAbove (orbitPrimeThreshold Q m blocks)
  have hpAbove : orbitPrimeThreshold Q m blocks < p := pCert.above
  have hp1 : 1 ≤ p := pCert.prime.pos
  have hfLenBound : fLen ≤ p * (R₀.length + 2) := by
    unfold fLen
    have h1 := length_imul_le (ipow R₀ p) (ishift (p - 1) [1])
    have h2 := length_ipow_le R₀ p
    have h3 := length_ishift_one (p - 1)
    have hdist : p * (R₀.length + 2) = p * R₀.length + p * 2 := by
      induction p with
      | zero => rfl
      | succ t iht => rw [Nat.succ_mul, Nat.succ_mul, Nat.succ_mul, iht]; omega0
    omega0
  let expB : Nat := Rounding.Floor.ceilNat (expBound B) + 1
  let A_err : Nat := blocksWeightSize blocks * B * expB + 1
  let B_err : Nat := (aQ.natAbs + 1) ^ (Lmax * (R₀.length + 2)) * (B * (coeffSumAbs R₀ + 1) * (B ^ R₀.length)) + 1
  have hBerr1 : 1 ≤ B_err := Nat.le_add_left 1 _
  have hpGeDom : 2 * B_err + (2 * B_err + 1) * B_err + 4 * A_err + 5 ≤ p :=
    Nat.le_trans (orbitPrimeThreshold_ge_dom Q m blocks) (Nat.le_of_lt hpAbove)
  have hdomNat : 4 * A_err * B_err ^ p ≤ factorial (p - 1) :=
    factorial_pred_ge_mul_pow A_err B_err p hBerr1 hpGeDom
  have hdomRat : (4 : Rational) * ((A_err : Rational) * ((B_err : Rational) ^ p)) ≤
      (factorial (p - 1) : Rational) := by
    have h1 := natCast_le hdomNat
    have hpowCast : ∀ (u n : Nat), ((u ^ n : Nat) : Rational) = (u : Rational) ^ n := by
      intro u n; induction n with
      | zero => rw [Nat.pow_zero, pow_zero]; rfl
      | succ n ihn => rw [Nat.pow_succ, pow_succ, NatCast.mul, ihn]
    rw [NatCast.mul, NatCast.mul, hpowCast] at h1
    have hre : (4 : Rational) * ((A_err : Rational) * (B_err : Rational) ^ p) =
        (4 : Rational) * (A_err : Rational) * (B_err : Rational) ^ p := by
      generalize (B_err : Rational) ^ p = bp; ring0
    rw [hre]; exact h1
  have hexpBle : expBound B ≤ (expB : Rational) :=
    (Rounding.Floor.le_natCast_ceilNat_of_nonneg (expBound_pos B).le).trans (natCast_le (Nat.le_succ _))
  have hAbound : (blocksWeightSize blocks : Rational) * ((B : Rational) * expBound B) ≤ (A_err : Rational) := by
    have h1 := rat_mul_le_mul_left_direct hexpBle (natCast_nonneg B)
    have h2 := rat_mul_le_mul_left_direct h1 (natCast_nonneg (blocksWeightSize blocks))
    have h3 : (blocksWeightSize blocks : Rational) * ((B : Rational) * (expB : Rational)) =
        ((blocksWeightSize blocks * B * expB : Nat) : Rational) := by
      rw [NatCast.mul, NatCast.mul]; ring0
    rw [h3] at h2
    exact h2.trans (natCast_le (Nat.le_succ _))
  have haQpow : (aQ.natAbs : Rational) ^ (Lmax * fLen) ≤
      (((aQ.natAbs + 1 : Nat) : Rational) ^ (Lmax * (R₀.length + 2))) ^ p := by
    have hbase : (aQ.natAbs : Rational) ≤ ((aQ.natAbs + 1 : Nat) : Rational) := natCast_le (Nat.le_succ _)
    have h1 := Arithmetic.pow_le_pow_direct (natCast_nonneg _) hbase (Lmax * fLen)
    have hge1 : (1 : Rational) ≤ ((aQ.natAbs + 1 : Nat) : Rational) := natCast_le (Nat.succ_le_succ (Nat.zero_le _))
    have hexpLe : Lmax * fLen ≤ Lmax * (R₀.length + 2) * p := by
      have hcomm : Lmax * (R₀.length + 2) * p = Lmax * (p * (R₀.length + 2)) := by
        rw [Nat.mul_assoc, Nat.mul_comm (R₀.length + 2) p]
      rw [hcomm]
      exact Nat.mul_le_mul_left Lmax hfLenBound
    have hpowMono : ∀ {x : Rational}, 1 ≤ x → ∀ {u v : Nat}, u ≤ v → x ^ u ≤ x ^ v := by
      intro x hx u v huv
      have hd : v = u + (v - u) := (Nat.add_sub_of_le huv).symm
      have hpa : ∀ a b : Nat, x ^ (a + b) = x ^ a * x ^ b := by
        intro a b; induction b with
        | zero => rw [Nat.add_zero, pow_zero]; generalize x ^ a = xa; ring0
        | succ b ihb =>
            rw [Nat.add_succ, pow_succ, pow_succ, ihb]
            generalize x ^ a = xa; generalize x ^ b = xb; ring0
      have hge : 1 ≤ x ^ (v - u) := by
        have h := Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1) hx (v - u)
        have h1p : ∀ n : Nat, (1 : Rational) ^ n = 1 := by
          intro n; induction n with | zero => rfl | succ n ihn => rw [pow_succ, ihn]; ring0
        rw [h1p] at h; exact h
      rw [hd, hpa]
      have := rat_mul_le_mul_left_direct hge (rat_pow_nonneg ((by decide : (0 : Rational) ≤ 1).trans hx) u)
      have hL : x ^ u * 1 = x ^ u := by generalize x ^ u = xu; ring0
      rw [hL] at this; exact this
    have hpowPow : ∀ (x : Rational) (u v : Nat), x ^ (u * v) = (x ^ u) ^ v := by
      intro x u v; induction v with
      | zero => rw [Nat.mul_zero, pow_zero, pow_zero]
      | succ v ihv =>
          rw [Nat.mul_succ, pow_succ, ← ihv]
          have hpa : ∀ a b : Nat, x ^ (a + b) = x ^ a * x ^ b := by
            intro a b; induction b with
            | zero => rw [Nat.add_zero, pow_zero]; generalize x ^ a = xa; ring0
            | succ b ihb =>
            rw [Nat.add_succ, pow_succ, pow_succ, ihb]
            generalize x ^ a = xa; generalize x ^ b = xb; ring0
          exact hpa (u * v) u
    exact (h1.trans (hpowMono hge1 hexpLe)).trans (by rw [hpowPow])
  have hBbase : (((aQ.natAbs + 1 : Nat) : Rational) ^ (Lmax * (R₀.length + 2))) *
        ((B : Rational) * ((coeffSumAbs R₀ : Rational) * (B : Rational) ^ R₀.length)) ≤ (B_err : Rational) := by
    have hpowCast : ∀ (u n : Nat), ((u ^ n : Nat) : Rational) = (u : Rational) ^ n := by
      intro u n; induction n with
      | zero => rw [Nat.pow_zero, pow_zero]; rfl
      | succ n ihn => rw [Nat.pow_succ, pow_succ, NatCast.mul, ihn]
    have hsr : (coeffSumAbs R₀ : Rational) ≤ ((coeffSumAbs R₀ + 1 : Nat) : Rational) := natCast_le (Nat.le_succ _)
    have h1 := rat_mul_le_mul_right_direct hsr (rat_pow_nonneg (natCast_nonneg B) R₀.length)
    have h2 := rat_mul_le_mul_left_direct h1 (natCast_nonneg B)
    have h3 := rat_mul_le_mul_left_direct h2
      (rat_pow_nonneg (natCast_nonneg (aQ.natAbs + 1)) (Lmax * (R₀.length + 2)))
    have hcastEq : (((aQ.natAbs + 1 : Nat) : Rational) ^ (Lmax * (R₀.length + 2))) *
          ((B : Rational) * (((coeffSumAbs R₀ + 1 : Nat) : Rational) * (B : Rational) ^ R₀.length)) =
        (((aQ.natAbs + 1) ^ (Lmax * (R₀.length + 2)) *
            (B * (coeffSumAbs R₀ + 1) * (B ^ R₀.length)) : Nat) : Rational) := by
      rw [NatCast.mul, NatCast.mul, NatCast.mul, hpowCast, hpowCast]
      generalize ((aQ.natAbs + 1 : Nat) : Rational) ^ (Lmax * (R₀.length + 2)) = P1
      generalize (B : Rational) ^ R₀.length = P2; ring0
    rw [hcastEq] at h3
    exact h3.trans (natCast_le (Nat.le_succ _))
  have hBpow : (((aQ.natAbs + 1 : Nat) : Rational) ^ (Lmax * (R₀.length + 2))) ^ p *
        (((B : Rational) * ((coeffSumAbs R₀ : Rational) * (B : Rational) ^ R₀.length)) ^ p) ≤
      (B_err : Rational) ^ p := by
    have hmulPow : ∀ (x y : Rational) (n : Nat), x ^ n * y ^ n = (x * y) ^ n := by
      intro x y n; induction n with
      | zero => rw [pow_zero, pow_zero, pow_zero]; ring0
      | succ n ihn =>
          rw [pow_succ, pow_succ, pow_succ, ← ihn]
          generalize x ^ n = xn; generalize y ^ n = yn; ring0
    rw [hmulPow]
    exact Arithmetic.pow_le_pow_direct
      (Arithmetic.mul_nonneg_direct (rat_pow_nonneg (natCast_nonneg _) _)
        (Arithmetic.mul_nonneg_direct (natCast_nonneg B)
          (Arithmetic.mul_nonneg_direct (natCast_nonneg _) (rat_pow_nonneg (natCast_nonneg B) R₀.length))))
      hBbase p
  have hLHSle : ((aQ.natAbs : Rational) ^ (Lmax * fLen)) *
        ((blocksWeightSize blocks : Rational) *
          ((B : Rational) * expBound B *
            (((B : Rational) * ((coeffSumAbs R₀ : Rational) * ((B : Rational) ^ R₀.length))) ^ p))) ≤
      (A_err : Rational) * (B_err : Rational) ^ p := by
    have hre : ((aQ.natAbs : Rational) ^ (Lmax * fLen)) *
          ((blocksWeightSize blocks : Rational) *
            ((B : Rational) * expBound B *
              (((B : Rational) * ((coeffSumAbs R₀ : Rational) * ((B : Rational) ^ R₀.length))) ^ p))) =
        ((blocksWeightSize blocks : Rational) * ((B : Rational) * expBound B)) *
          (((aQ.natAbs : Rational) ^ (Lmax * fLen)) *
            (((B : Rational) * ((coeffSumAbs R₀ : Rational) * ((B : Rational) ^ R₀.length))) ^ p)) := by
      generalize (aQ.natAbs : Rational) ^ (Lmax * fLen) = P1
      generalize (((B : Rational) * ((coeffSumAbs R₀ : Rational) * ((B : Rational) ^ R₀.length))) ^ p) = P2
      ring0
    rw [hre]
    have h2 := (rat_mul_le_mul_right_direct haQpow (rat_pow_nonneg
      (Arithmetic.mul_nonneg_direct (natCast_nonneg B)
        (Arithmetic.mul_nonneg_direct (natCast_nonneg _)
          (rat_pow_nonneg (natCast_nonneg B) R₀.length))) p)).trans hBpow
    exact Arithmetic.mul_le_mul_direct hAbound h2
      (Arithmetic.mul_nonneg_direct (rat_pow_nonneg (natCast_nonneg _) _)
        (rat_pow_nonneg (Arithmetic.mul_nonneg_direct (natCast_nonneg B)
          (Arithmetic.mul_nonneg_direct (natCast_nonneg _) (rat_pow_nonneg (natCast_nonneg B) R₀.length))) p))
      (natCast_nonneg A_err)
  have hmul4 : (4 : Rational) * (((aQ.natAbs : Rational) ^ (Lmax * fLen)) *
        ((blocksWeightSize blocks : Rational) *
          ((B : Rational) * expBound B *
            (((B : Rational) * ((coeffSumAbs R₀ : Rational) * ((B : Rational) ^ R₀.length))) ^ p)))) ≤
      (factorial (p - 1) : Rational) :=
    (rat_mul_le_mul_left_direct hLHSle (by decide : (0 : Rational) ≤ 4)).trans hdomRat
  have hinv4 := rat_mul_le_mul_right_direct hmul4 (by decide : (0 : Rational) ≤ (4 : Rational)⁻¹)
  rw [Fraction.Field.div_eq_mul_inv_direct]
  have hcancel : ∀ x : Rational, 4 * x * (4 : Rational)⁻¹ = x := fun x => by
    have hre : 4 * x * (4 : Rational)⁻¹ = x * (4 * (4 : Rational)⁻¹) := by ring0
    rw [hre, Fraction.Field.mul_inv_cancel _ (by decide +kernel)]; ring0
  rw [hcancel] at hinv4; exact hinv4

attribute [local irreducible] vietaSymInt orbitIntPoly in
private theorem hermite_orbit_vieta_tol (Q : List Int) (m Lmax fLen : Nat) (F : List Int)
    (hFlen : F.length ≤ fLen) :
    ∀ (sub : List (Int × List (IntVec m))),
      (∀ pair ∈ sub, OrbitClosed pair.2) →
      (∀ pair ∈ sub, pair.2.length ≤ Lmax) →
      ∀ δ : Rational, 0 < δ →
      ∃ ε : Rational, 0 < ε ∧ ∀ α : Fin m → Canonical,
        (∀ k : Fin m,
          normSq ((coeff Q m : Canonical) * evalCast (elemSym m (k.val + 1)) α -
            (vietaSign Q m k : Canonical)) ≤ ε ^ 2) →
        normSq ((coeff Q m : Canonical) ^ (Lmax * fLen) * blocksEvalSum F α sub -
          (blocksVietaIntSum Q m Lmax fLen F sub : Canonical)) ≤ δ ^ 2 := by
  let aQ := coeff Q m
  intro sub
  induction sub with
  | nil =>
      intro _ _ δ _
      refine ⟨1, by decide +kernel, fun _ _ => ?_⟩
      change normSq ((aQ : Canonical) ^ (Lmax * fLen) * 0 - ((0 : Int) : Canonical)) ≤ δ ^ 2
      rw [IntCast.cast_zero]
      have h0 : (aQ : Canonical) ^ (Lmax * fLen) * 0 - 0 = 0 := by
        generalize (aQ : Canonical) ^ (Lmax * fLen) = P; ring0
      rw [h0, Norm.Basic.normSq_zero]; exact Arithmetic.sq_nonneg_direct δ
  | cons pair rest ih =>
      intro hclSub hlenSub δ hδ
      rcases pair with ⟨v, O⟩
      have hδ2Pos : 0 < δ / 2 := rat_div_pos hδ (by decide +kernel)
      obtain ⟨εRest, hεRestPos, hRest⟩ := ih
        (fun x hx => hclSub x (List.mem_cons_of_mem (v, O) hx))
        (fun x hx => hlenSub x (List.mem_cons_of_mem (v, O) hx))
        (δ / 2) hδ2Pos
      have hOlen : O.length ≤ Lmax := hlenSub (v, O) (List.mem_cons_self ..)
      let scaleInt : Int := v * Int.pow aQ ((Lmax - O.length) * fLen)
      let scaleBound : Rational := (scaleInt.natAbs : Rational) + 1
      have hscPos : 0 < scaleBound :=
        rat_lt_of_lt_of_le (by decide : (0 : Rational) < (0 : Rational) + 1)
          (Arithmetic.add_le_add_right_direct (natCast_nonneg _) 1)
      let δO : Rational := (δ / 2) / scaleBound
      have hδOpos : 0 < δO := rat_div_pos hδ2Pos hscPos
      obtain ⟨δOrb, hδOrbPos, hOrbClose⟩ := exists_approx_vieta_close (orbitIntPoly Q m O) O.length fLen
        (sumEvalPoly O.length F) (isSymmetric_sumEvalPoly O.length F)
        ((maxTotalDegree_sumEvalPoly_le O.length F).trans hFlen) hδOpos
      obtain ⟨εO, hεOpos, hOrbVieta⟩ := exists_orbit_approx_vieta Q m O
        (hclSub (v, O) (List.mem_cons_self ..)) hδOrbPos
      obtain ⟨ε, hεPos, hεLeRest, hεLeO⟩ := min_pos_rat hεRestPos hεOpos
      refine ⟨ε, hεPos, fun α hα => ?_⟩
      have hclO := hOrbClose
        (fun i : Fin O.length => finSum (fun r : Fin m => ((listGetFin O i).get r : Canonical) * α r))
        (hOrbVieta α (fun k => (hα k).trans (Arithmetic.pow_le_pow_direct hεPos.le hεLeO 2)))
      rw [evalCast_sumEvalPoly] at hclO
      have hclR := hRest α (fun k => (hα k).trans (Arithmetic.pow_le_pow_direct hεPos.le hεLeRest 2))
      have hleadO : (coeff (orbitIntPoly Q m O) O.length : Canonical) ^ fLen =
          (aQ : Canonical) ^ (O.length * fLen) := by
        rw [lead_orbitIntPoly, int_pow_cast_canonical]
        have hpp : ∀ (x : Canonical) (a b : Nat), (x ^ a) ^ b = x ^ (a * b) := by
          intro x a b; induction b with
          | zero => rw [Nat.mul_zero, pow_zero, pow_zero]
          | succ b ihb =>
              rw [Nat.mul_succ, pow_succ, ihb]
              have hpa : ∀ u v : Nat, x ^ (u + v) = x ^ u * x ^ v := by
                intro u v; induction v with
                | zero => rw [Nat.add_zero, pow_zero]; generalize x ^ u = xu; ring0
                | succ v ihv =>
                    have hstep : u + (v + 1) = (u + v) + 1 := by omega0
                    rw [hstep, pow_succ, pow_succ, ihv]
                    generalize x ^ u = xu; generalize x ^ v = xv; ring0
              exact (hpa (a * b) a).symm
        exact hpp (aQ : Canonical) O.length fLen
      rw [hleadO] at hclO
      have hscaleMul : normSq ((scaleInt : Canonical) * ((aQ : Canonical) ^ (O.length * fLen) *
            finSum (fun i : Fin O.length =>
              eval F (finSum (fun r : Fin m => ((listGetFin O i).get r : Canonical) * α r))) -
            (vietaSymInt (orbitIntPoly Q m O) O.length fLen (sumEvalPoly O.length F) : Canonical))) ≤
          (δ / 2) ^ 2 := by
        have hscB : normSq (scaleInt : Canonical) ≤ scaleBound ^ 2 := by
          rw [normSq_intCast_eq]
          have hle : (scaleInt.natAbs : Rational) ≤ scaleBound := by
            unfold scaleBound
            have := Arithmetic.add_le_add_direct (Basic.le_refl (scaleInt.natAbs : Rational))
              (by decide : (0 : Rational) ≤ 1)
            have h0 : (scaleInt.natAbs : Rational) + 0 = (scaleInt.natAbs : Rational) := by ring0
            rw [h0] at this; exact this
          exact Arithmetic.pow_le_pow_direct (natCast_nonneg _) hle 2
        have hm := normSq_mul_le_sq hscB hclO
        have hcan : scaleBound * δO = δ / 2 := by
          unfold δO; rw [Fraction.Field.div_eq_mul_inv_direct]
          have hre : ∀ a b : Rational, a * (b * a⁻¹) = b * (a * a⁻¹) := fun a b => by ring0
          rw [hre scaleBound (δ / 2), Fraction.Field.mul_inv_cancel _ (pos_ne_zero hscPos)]
          have h1 : ∀ b : Rational, b * 1 = b := fun b => by ring0
          exact h1 (δ / 2)
        rw [hcan] at hm; exact hm
      have hsplitDiff : (aQ : Canonical) ^ (Lmax * fLen) * blocksEvalSum F α ((v, O) :: rest) -
            (blocksVietaIntSum Q m Lmax fLen F ((v, O) :: rest) : Canonical) =
          (scaleInt : Canonical) * ((aQ : Canonical) ^ (O.length * fLen) *
              finSum (fun i : Fin O.length =>
                eval F (finSum (fun r : Fin m => ((listGetFin O i).get r : Canonical) * α r))) -
              (vietaSymInt (orbitIntPoly Q m O) O.length fLen (sumEvalPoly O.length F) : Canonical)) +
          ((aQ : Canonical) ^ (Lmax * fLen) * blocksEvalSum F α rest -
            (blocksVietaIntSum Q m Lmax fLen F rest : Canonical)) := by
        change (aQ : Canonical) ^ (Lmax * fLen) * ((v : Canonical) * finSum _ + blocksEvalSum F α rest) -
            ((scaleInt * vietaSymInt (orbitIntPoly Q m O) O.length fLen (sumEvalPoly O.length F) +
              blocksVietaIntSum Q m Lmax fLen F rest : Int) : Canonical) = _
        rw [IntCast.add, IntCast.intCast_mul]
        have hscPow : (scaleInt : Canonical) * (aQ : Canonical) ^ (O.length * fLen) =
            (v : Canonical) * (aQ : Canonical) ^ (Lmax * fLen) := by
          unfold scaleInt
          rw [IntCast.intCast_mul, int_pow_cast_canonical]
          have hpa : ∀ u v : Nat, (aQ : Canonical) ^ u * (aQ : Canonical) ^ v = (aQ : Canonical) ^ (u + v) := by
            intro u v; induction v with
            | zero => rw [Nat.add_zero, pow_zero]; generalize (aQ : Canonical) ^ u = xu; ring0
            | succ v ihv =>
                have hstep : u + (v + 1) = (u + v) + 1 := by omega0
                rw [hstep, pow_succ, pow_succ, ← ihv]
                generalize (aQ : Canonical) ^ u = xu; generalize (aQ : Canonical) ^ v = xv; ring0
          have hassoc : (v : Canonical) * (aQ : Canonical) ^ ((Lmax - O.length) * fLen) *
              (aQ : Canonical) ^ (O.length * fLen) =
            (v : Canonical) * ((aQ : Canonical) ^ ((Lmax - O.length) * fLen) *
              (aQ : Canonical) ^ (O.length * fLen)) := by
            generalize (aQ : Canonical) ^ ((Lmax - O.length) * fLen) = P1
            generalize (aQ : Canonical) ^ (O.length * fLen) = P2; ring0
          rw [hassoc, hpa]
          have hexp : (Lmax - O.length) * fLen + O.length * fLen = Lmax * fLen := by
            have h1 : ∀ k : Nat, (Lmax - O.length + O.length) * k = (Lmax - O.length) * k + O.length * k := by
              intro k; induction k with
              | zero => rfl
              | succ t iht => rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_succ, iht]; omega0
            rw [← h1 fLen, Nat.sub_add_cancel hOlen]
          rw [hexp]
        have hre : (scaleInt : Canonical) * ((aQ : Canonical) ^ (O.length * fLen) *
              finSum (fun i : Fin O.length =>
                eval F (finSum (fun r : Fin m => ((listGetFin O i).get r : Canonical) * α r))) -
              (vietaSymInt (orbitIntPoly Q m O) O.length fLen (sumEvalPoly O.length F) : Canonical)) =
            ((scaleInt : Canonical) * (aQ : Canonical) ^ (O.length * fLen)) *
              finSum (fun i : Fin O.length =>
                eval F (finSum (fun r : Fin m => ((listGetFin O i).get r : Canonical) * α r))) -
            (scaleInt : Canonical) *
              (vietaSymInt (orbitIntPoly Q m O) O.length fLen (sumEvalPoly O.length F) : Canonical) := by
          generalize (aQ : Canonical) ^ (O.length * fLen) = P; ring0
        rw [hre, hscPow]
        generalize (aQ : Canonical) ^ (Lmax * fLen) = P; ring0
      rw [hsplitDiff]
      have hadd := normSq_add_le_sq_nonneg hδ2Pos.le hδ2Pos.le hscaleMul hclR
      have hhalf : δ / 2 + δ / 2 = δ := by
        rw [Fraction.Field.div_eq_mul_inv_direct]
        have h1 : δ * (2 : Rational)⁻¹ + δ * (2 : Rational)⁻¹ = δ * (2 * (2 : Rational)⁻¹) := by ring0
        rw [h1, Fraction.Field.mul_inv_cancel _ (by decide +kernel)]; ring0
      rw [hhalf] at hadd; exact hadd

attribute [local irreducible] vietaSymInt orbitIntPoly orbitPrimeThreshold in
/-- **Main Shared Theorem (`hermite_weighted_orbit_exp_lower`):**
for any `Q : List Int` of exact degree `m ≥ 1` (`Q.length = m + 1`, `coeff Q m ≠ 0`),
any finite list of `OrbitClosed` weighted blocks with `blocksKtot Q m blocks ≠ 0`,
there exists `ε₀ > 0` such that for EVERY `α : Fin m → Canonical` satisfying `ε₀`-approximate
Vieta and `ε₀`-small evaluations of `Q`, eventually for all `N ≥ N₀`:
`(orbitExpMargin Q m blocks)^2 ≤ normSq (weightedOrbitExpSum blocks α N)`. -/
public theorem hermite_weighted_orbit_exp_lower (Q : List Int) (m : Nat)
    (hlen : Q.length = m + 1) (_hm : 1 ≤ m) (hlead : coeff Q m ≠ 0)
    (blocks : List (Int × List (IntVec m)))
    (hclosed : ∀ pair ∈ blocks, OrbitClosed pair.2)
    (hK : blocksKtot Q m blocks ≠ 0) :
    ∃ ε₀ : Rational, 0 < ε₀ ∧ ∀ α : Fin m → Canonical,
      (∀ k : Fin m,
        normSq ((coeff Q m : Canonical) * evalCast (elemSym m (k.val + 1)) α -
          (vietaSign Q m k : Canonical)) ≤ ε₀ ^ 2) →
      (∀ i : Fin m, normSq (eval Q (α i)) ≤ ε₀ ^ 2) →
      ∃ N₀ : Nat, ∀ N : Nat, N₀ ≤ N →
        (orbitExpMargin Q m blocks) ^ 2 ≤ normSq (weightedOrbitExpSum blocks α N) := by
  let R₀ := blocksR0 Q m blocks
  let aQ := coeff Q m
  let pCert := primeAbove (orbitPrimeThreshold Q m blocks)
  let p := pCert.value
  have hp1 : 1 ≤ p := pCert.prime.pos
  let f := imul (ipow R₀ p) (ishift (p - 1) [1])
  let fLen := f.length
  let F := intHermiteSum fLen f
  let Lmax := blocksMaxLen blocks
  let B := orbitRadiusBound Q blocks
  have hB1 : 1 ≤ B := orbitRadiusBound_ge_one Q blocks
  let S_int : Int := blocksVietaIntSum Q m Lmax fLen F blocks
  have hSintNorm : ((factorial (p - 1) : Rational)) ^ 2 ≤ normSq (S_int : Canonical) :=
    hermite_orbit_sint_norm Q m hlead blocks hK
  have hfacPos : (0 : Rational) < (factorial (p - 1) : Rational) := natCast_pos (factorial_pos (p - 1))
  have hqtrPos : (0 : Rational) < (factorial (p - 1) : Rational) / 4 := rat_div_pos hfacPos (by decide +kernel)
  have hMainErrLe := hermite_orbit_main_err_le Q m blocks
  obtain ⟨εV, hεVpos, hVclose⟩ := hermite_orbit_vieta_tol Q m Lmax fLen F (length_intHermiteSum_le f fLen)
    blocks hclosed (fun pair hp => blocksMaxLen_ge hp)
    ((factorial (p - 1) : Rational) / 4) hqtrPos
  obtain ⟨ε₀, hε₀Pos, hε₀LeV, hε₀LeHalf⟩ := min_pos_rat hεVpos (by decide : (0 : Rational) < (1 : Rational) / 2)
  refine ⟨ε₀, hε₀Pos, fun α hαV hαE => ?_⟩
  -- Every `α i` lies in the Cauchy radius, hence every orbit point `γ_w` lies in radius `B`!
  have hαRad : ∀ i : Fin m, normSq (α i) ≤ (cauchyRadius Q : Rational) ^ 2 := fun i =>
    normSq_le_cauchyRadius_of_eval_small Q m hlen hlead (α i)
      ((hαE i).trans (Arithmetic.pow_le_pow_direct hε₀Pos.le hε₀LeHalf 2))
  have hγRad : ∀ pair ∈ blocks, ∀ w ∈ pair.2,
      normSq (finSum (fun r : Fin m => (w.get r : Canonical) * α r)) ≤ (B : Rational) ^ 2 := by
    intro pair hp w hw
    have h1 := normSq_linear_orbit_le (natCast_nonneg (cauchyRadius Q)) α hαRad w
    have hleL1 : intVecL1 w * cauchyRadius Q ≤ B :=
      Nat.le_trans (Nat.mul_le_mul_right (cauchyRadius Q)
        (Nat.le_trans (intVecL1_le_maxOrbitL1 pair.2 w hw) (blocksMaxL1_ge hp)))
        (orbitRadiusBound_ge_mul Q blocks)
    have hleRat : (intVecL1 w : Rational) * (cauchyRadius Q : Rational) ≤ (B : Rational) := by
      rw [← NatCast.mul]; exact natCast_le hleL1
    exact h1.trans (Arithmetic.pow_le_pow_direct
      (Arithmetic.mul_nonneg_direct (natCast_nonneg _) (natCast_nonneg _)) hleRat 2)
  -- Step 4: Find `N_def` making `‖aQ^{Lmax * fLen} * blocksPointSum Edef α blocks‖ ≤ (p - 1)! / 4`!
  let aQpowB : Rational := (aQ.natAbs : Rational) ^ (Lmax * fLen) + 1
  have haQpowBpos : 0 < aQpowB :=
    rat_lt_of_lt_of_le (by decide : (0 : Rational) < (0 : Rational) + 1)
      (Arithmetic.add_le_add_right_direct (rat_pow_nonneg (natCast_nonneg _) _) 1)
  let wsB : Rational := (blocksWeightSize blocks : Rational) + 1
  have hwsBpos : 0 < wsB :=
    rat_lt_of_lt_of_le (by decide : (0 : Rational) < (0 : Rational) + 1)
      (Arithmetic.add_le_add_right_direct (natCast_nonneg _) 1)
  let δdef : Rational := ((factorial (p - 1) : Rational) / 4) / (aQpowB * wsB)
  have hδdefPos : 0 < δdef := rat_div_pos hqtrPos (Arithmetic.mul_pos_direct haQpowBpos hwsBpos)
  have hexNdef : ∀ sub : List (Int × List (IntVec m)),
      (∀ pair ∈ sub, ∀ w ∈ pair.2,
        normSq (finSum (fun r : Fin m => (w.get r : Canonical) * α r)) ≤ (B : Rational) ^ 2) →
      ∃ N0 : Nat, ∀ N : Nat, N0 ≤ N →
        ∀ pair ∈ sub, ∀ w ∈ pair.2,
          let γ := finSum (fun r : Fin m => (w.get r : Canonical) * α r)
          normSq (Gaussian.Integral.definiteIntegral
            (Gaussian.Arithmetic.mul (revTaylorTermPoly γ (N + 1)) (hermiteSumForG (toGaussian f))) 0 γ) ≤
          δdef ^ 2 := by
    intro sub
    induction sub with
    | nil => intro _; exact ⟨0, fun _ _ _ h => by cases h⟩
    | cons pair rest ih =>
        intro hradSub
        obtain ⟨Nrest, hNrest⟩ := ih (fun x hx => hradSub x (List.mem_cons_of_mem pair hx))
        rcases pair with ⟨v, O⟩
        have hexO : ∀ l : List (IntVec m),
            (∀ w ∈ l, normSq (finSum (fun r : Fin m => (w.get r : Canonical) * α r)) ≤ (B : Rational) ^ 2) →
            ∃ NO : Nat, ∀ N : Nat, NO ≤ N → ∀ w ∈ l,
              let γ := finSum (fun r : Fin m => (w.get r : Canonical) * α r)
              normSq (Gaussian.Integral.definiteIntegral
                (Gaussian.Arithmetic.mul (revTaylorTermPoly γ (N + 1)) (hermiteSumForG (toGaussian f))) 0 γ) ≤
              δdef ^ 2 := by
          intro l; induction l with
          | nil => intro _; exact ⟨0, fun _ _ _ h => by cases h⟩
          | cons w ws ihw =>
              intro hradL
              obtain ⟨Nws, hNws⟩ := ihw (fun x hx => hradL x (List.mem_cons_of_mem w hx))
              let γw := finSum (fun r : Fin m => (w.get r : Canonical) * α r)
              obtain ⟨Nw, hNw⟩ := (hermite_integral_bound_at R₀ p hp1 B hB1 γw
                (hradL w (List.mem_cons_self ..))).2 δdef hδdefPos
              refine ⟨Nw + Nws, fun N hN x hx => ?_⟩
              cases hx with
              | head => exact hNw N (by omega0)
              | tail _ ht => exact hNws N (by omega0) x ht
        obtain ⟨NO, hNO⟩ := hexO O (hradSub (v, O) (List.mem_cons_self ..))
        refine ⟨NO + Nrest, fun N hN x hx => ?_⟩
        cases hx with
        | head => exact hNO N (by omega0)
        | tail _ ht => exact hNrest N (by omega0) x ht
  obtain ⟨Ndef, hNdef⟩ := hexNdef blocks hγRad
  -- Step 5: Assemble the lower bound for all `N ≥ Ndef + 1`!
  refine ⟨Ndef + 1, fun N hN => ?_⟩
  cases N with
  | zero => exact False.elim (by omega0)
  | succ N' =>
      have hN'ge : Ndef ≤ N' := Nat.le_of_succ_le_succ hN
      have hV := hVclose α (fun k => (hαV k).trans (Arithmetic.pow_le_pow_direct hε₀Pos.le hε₀LeV 2))
      have haQnorm : normSq ((aQ : Canonical) ^ (Lmax * fLen)) = ((aQ.natAbs : Rational) ^ (Lmax * fLen)) ^ 2 := by
        rw [normSq_pow_eq, normSq_intCast_eq]
        have hpowSq : ∀ (x : Rational) (n : Nat), (x ^ 2) ^ n = (x ^ n) ^ 2 := by
          intro x n; induction n with
          | zero => rw [pow_zero, pow_zero]; ring0
          | succ n ihn => rw [pow_succ (x ^ 2) n, pow_succ x n, ihn]; generalize x ^ n = xn; ring0
        exact hpowSq (aQ.natAbs : Rational) (Lmax * fLen)
      have haQle : normSq ((aQ : Canonical) ^ (Lmax * fLen)) ≤ aQpowB ^ 2 := by
        rw [haQnorm]
        have hle : (aQ.natAbs : Rational) ^ (Lmax * fLen) ≤ aQpowB := by
          unfold aQpowB
          have := Arithmetic.add_le_add_direct
            (Basic.le_refl ((aQ.natAbs : Rational) ^ (Lmax * fLen))) (by decide : (0 : Rational) ≤ 1)
          have h0 : (aQ.natAbs : Rational) ^ (Lmax * fLen) + 0 = (aQ.natAbs : Rational) ^ (Lmax * fLen) := by
            generalize (aQ.natAbs : Rational) ^ (Lmax * fLen) = P; ring0
          rw [h0] at this; exact this
        exact Arithmetic.pow_le_pow_direct (rat_pow_nonneg (natCast_nonneg _) _) hle 2
      let Emain (γ : Canonical) : Canonical :=
        Gaussian.Integral.definiteIntegral
          (Gaussian.Arithmetic.mul (revTruncatedExpPoly γ (N' + 1)) (toGaussian f)) 0 γ
      let Edef (γ : Canonical) : Canonical :=
        Gaussian.Integral.definiteIntegral
          (Gaussian.Arithmetic.mul (revTaylorTermPoly γ (N' + 1)) (hermiteSumForG (toGaussian f))) 0 γ
      have hMainB : normSq ((aQ : Canonical) ^ (Lmax * fLen) * blocksPointSum Emain α blocks) ≤
          ((factorial (p - 1) : Rational) / 4) ^ 2 := by
        let Mpt : Rational := (B : Rational) * expBound B *
          (((B : Rational) * ((coeffSumAbs R₀ : Rational) * ((B : Rational) ^ R₀.length))) ^ p)
        have hMptNN : 0 ≤ Mpt :=
          Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (natCast_nonneg B) (expBound_pos B).le)
            (rat_pow_nonneg (Arithmetic.mul_nonneg_direct (natCast_nonneg B)
              (Arithmetic.mul_nonneg_direct (natCast_nonneg _) (rat_pow_nonneg (natCast_nonneg B) R₀.length))) p)
        have hsumM := normSq_blocksPointSum_le Emain α hMptNN blocks (fun pair hp w hw =>
          (hermite_integral_bound_at R₀ p hp1 B hB1 _ (hγRad pair hp w hw)).1 N')
        have hmul := normSq_mul_le_sq (by rw [haQnorm]) hsumM
        exact hmul.trans (Arithmetic.pow_le_pow_direct
          (Arithmetic.mul_nonneg_direct (rat_pow_nonneg (natCast_nonneg _) _)
            (Arithmetic.mul_nonneg_direct (natCast_nonneg _) hMptNN)) hMainErrLe 2)
      have hDefB : normSq ((aQ : Canonical) ^ (Lmax * fLen) * blocksPointSum Edef α blocks) ≤
          ((factorial (p - 1) : Rational) / 4) ^ 2 := by
        have hsumD := normSq_blocksPointSum_le Edef α hδdefPos.le blocks (fun pair hp w hw =>
          hNdef N' hN'ge pair hp w hw)
        have hwsLe : (blocksWeightSize blocks : Rational) * δdef ≤ wsB * δdef := by
          have h1 : (blocksWeightSize blocks : Rational) ≤ wsB := by
            unfold wsB
            have := Arithmetic.add_le_add_direct (Basic.le_refl (blocksWeightSize blocks : Rational))
              (by decide : (0 : Rational) ≤ 1)
            have h0 : (blocksWeightSize blocks : Rational) + 0 = (blocksWeightSize blocks : Rational) := by ring0
            rw [h0] at this; exact this
          exact rat_mul_le_mul_right_direct h1 hδdefPos.le
        have hsumD2 := hsumD.trans (Arithmetic.pow_le_pow_direct
          (Arithmetic.mul_nonneg_direct (natCast_nonneg _) hδdefPos.le) hwsLe 2)
        have hmul := normSq_mul_le_sq haQle hsumD2
        have hcan : aQpowB * (wsB * δdef) = (factorial (p - 1) : Rational) / 4 := by
          unfold δdef; rw [Fraction.Field.div_eq_mul_inv_direct]
          have hre : ∀ a b c : Rational, a * (b * (c * (a * b)⁻¹)) = c * ((a * b) * (a * b)⁻¹) :=
            fun a b c => by ring0
          rw [hre aQpowB wsB ((factorial (p - 1) : Rational) / 4),
            Fraction.Field.mul_inv_cancel _ (pos_ne_zero (Arithmetic.mul_pos_direct haQpowBpos hwsBpos))]
          have h1 : ∀ c : Rational, c * 1 = c := fun c => by ring0
          exact h1 ((factorial (p - 1) : Rational) / 4)
        rw [hcan] at hmul; exact hmul
      -- Combine the Vieta approximation error and Hermite integral errors.
      have hHerm := hermite_identity_blocks f α N' blocks
      have htotDiff : (S_int : Canonical) -
            (aQ : Canonical) ^ (Lmax * fLen) * (coeff F 0 : Canonical) * weightedOrbitExpSum blocks α (N' + 1) =
          -((aQ : Canonical) ^ (Lmax * fLen) * blocksEvalSum F α blocks - (S_int : Canonical)) -
            ((aQ : Canonical) ^ (Lmax * fLen) * blocksPointSum Emain α blocks -
              (aQ : Canonical) ^ (Lmax * fLen) * blocksPointSum Edef α blocks) := by
        have hmulH := congrArg ((aQ : Canonical) ^ (Lmax * fLen) * ·) hHerm
        have hreL : (aQ : Canonical) ^ (Lmax * fLen) *
              (weightedOrbitExpSum blocks α (N' + 1) * (coeff F 0 : Canonical) - blocksEvalSum F α blocks) =
            (aQ : Canonical) ^ (Lmax * fLen) * (coeff F 0 : Canonical) * weightedOrbitExpSum blocks α (N' + 1) -
              (aQ : Canonical) ^ (Lmax * fLen) * blocksEvalSum F α blocks := by
          generalize (aQ : Canonical) ^ (Lmax * fLen) = P; ring0
        have hreR : (aQ : Canonical) ^ (Lmax * fLen) *
              (blocksPointSum Emain α blocks - blocksPointSum Edef α blocks) =
            (aQ : Canonical) ^ (Lmax * fLen) * blocksPointSum Emain α blocks -
              (aQ : Canonical) ^ (Lmax * fLen) * blocksPointSum Edef α blocks := by
          generalize (aQ : Canonical) ^ (Lmax * fLen) = P; ring0
        rw [hreL, hreR] at hmulH
        rw [← hmulH]
        generalize (aQ : Canonical) ^ (Lmax * fLen) = P; ring0
      have hEsub := normSq_sub_le_sq_nonneg hqtrPos.le hqtrPos.le hMainB hDefB
      have hVneg : normSq (-((aQ : Canonical) ^ (Lmax * fLen) * blocksEvalSum F α blocks - (S_int : Canonical))) ≤
          ((factorial (p - 1) : Rational) / 4) ^ 2 := by
        rw [Norm.Basic.normSq_neg]; exact hV
      have hErr3 := normSq_sub_le_sq_nonneg hqtrPos.le (rat_add_nonneg hqtrPos.le hqtrPos.le) hVneg hEsub
      rw [← htotDiff] at hErr3
      have h3qtr : (factorial (p - 1) : Rational) / 4 +
            ((factorial (p - 1) : Rational) / 4 + (factorial (p - 1) : Rational) / 4) =
          3 * ((factorial (p - 1) : Rational) / 4) := by ring0
      rw [h3qtr] at hErr3
      have h3le1 : 3 * ((factorial (p - 1) : Rational) / 4) ≤ (factorial (p - 1) : Rational) := by
        rw [Fraction.Field.div_eq_mul_inv_direct]
        have h1 : (3 : Rational) * ((factorial (p - 1) : Rational) * (4 : Rational)⁻¹) =
            (factorial (p - 1) : Rational) * (3 * (4 : Rational)⁻¹) := by ring0
        rw [h1]
        have hle1 : (3 : Rational) * (4 : Rational)⁻¹ ≤ 1 := by decide +kernel
        have := rat_mul_le_mul_left_direct hle1 hfacPos.le
        have hR : (factorial (p - 1) : Rational) * 1 = (factorial (p - 1) : Rational) := by ring0
        rw [hR] at this; exact this
      have hProdGe := normSq_ge_of_sub_close hfacPos.le
        (Arithmetic.mul_nonneg_direct (by decide +kernel) hqtrPos.le) h3le1 hSintNorm hErr3
      have hrem14 : (factorial (p - 1) : Rational) - 3 * ((factorial (p - 1) : Rational) / 4) =
          (factorial (p - 1) : Rational) / 4 := by
        rw [Fraction.Field.div_eq_mul_inv_direct]
        have hre : ∀ x : Rational, x - 3 * (x * (4 : Rational)⁻¹) = x * (1 - 3 * (4 : Rational)⁻¹) :=
          fun x => by ring0
        have hc : (1 : Rational) - 3 * (4 : Rational)⁻¹ = (4 : Rational)⁻¹ := by decide +kernel
        rw [hre, hc]
      rw [hrem14] at hProdGe
      -- Now divide `normSq ((aQ^{Lmax*fLen} * F(0)) * weightedOrbitExpSum)` by `denom/4`!
      let aQ1 : Nat := aQ.natAbs + 1
      let F01 : Nat := (coeff F 0).natAbs + 1
      let scaleDen : Nat := aQ1 ^ (Lmax * fLen) * F01
      have hscaleDenPos : 0 < scaleDen :=
        Nat.mul_pos (Nat.pow_pos (Nat.zero_lt_succ _)) (Nat.zero_lt_succ _)
      have hscaleUpper : normSq ((aQ : Canonical) ^ (Lmax * fLen) * (coeff F 0 : Canonical)) ≤
          (scaleDen : Rational) ^ 2 := by
        rw [Norm.Basic.normSq_mul, haQnorm, normSq_intCast_eq]
        have h1 : (aQ.natAbs : Rational) ^ (Lmax * fLen) ≤ (aQ1 : Rational) ^ (Lmax * fLen) :=
          Arithmetic.pow_le_pow_direct (natCast_nonneg _) (natCast_le (Nat.le_succ _)) (Lmax * fLen)
        have h2 : ((coeff F 0).natAbs : Rational) ≤ (F01 : Rational) := natCast_le (Nat.le_succ _)
        have hpowCast : ∀ (u n : Nat), ((u ^ n : Nat) : Rational) = (u : Rational) ^ n := by
          intro u n; induction n with
          | zero => rw [Nat.pow_zero, pow_zero]; rfl
          | succ n ihn => rw [Nat.pow_succ, pow_succ, NatCast.mul, ihn]
        have hprod : ((aQ.natAbs : Rational) ^ (Lmax * fLen)) * ((coeff F 0).natAbs : Rational) ≤
            (scaleDen : Rational) := by
          unfold scaleDen; rw [NatCast.mul, hpowCast]
          exact Arithmetic.mul_le_mul_direct h1 h2 (natCast_nonneg _) (rat_pow_nonneg (natCast_nonneg _) _)
        have hsq := Arithmetic.pow_le_pow_direct
          (Arithmetic.mul_nonneg_direct (rat_pow_nonneg (natCast_nonneg _) _) (natCast_nonneg _)) hprod 2
        have hre : (((aQ.natAbs : Rational) ^ (Lmax * fLen)) * ((coeff F 0).natAbs : Rational)) ^ 2 =
            ((aQ.natAbs : Rational) ^ (Lmax * fLen)) ^ 2 * ((coeff F 0).natAbs : Rational) ^ 2 := by
          generalize (aQ.natAbs : Rational) ^ (Lmax * fLen) = P; ring0
        rw [hre] at hsq; exact hsq
      rw [Norm.Basic.normSq_mul] at hProdGe
      have hstep : ((factorial (p - 1) : Rational) / 4) ^ 2 ≤
          (scaleDen : Rational) ^ 2 * normSq (weightedOrbitExpSum blocks α (N' + 1)) :=
        hProdGe.trans (rat_mul_le_mul_right_direct hscaleUpper (Norm.Basic.normSq_nonneg _))
      have hsdPos : (0 : Rational) < (scaleDen : Rational) := natCast_pos hscaleDenPos
      have hsd2Pos : 0 < (scaleDen : Rational) ^ 2 := by
        have hsq : (scaleDen : Rational) ^ 2 = (scaleDen : Rational) * (scaleDen : Rational) := by ring0
        rw [hsq]; exact Arithmetic.mul_pos_direct hsdPos hsdPos
      have hdiv := rat_mul_le_mul_left_direct hstep (Fraction.Order.Field.inv_pos_direct hsd2Pos).le
      have hRcancel : ((scaleDen : Rational) ^ 2)⁻¹ *
            ((scaleDen : Rational) ^ 2 * normSq (weightedOrbitExpSum blocks α (N' + 1))) =
          normSq (weightedOrbitExpSum blocks α (N' + 1)) := by
        have hre : ∀ a b : Rational, a⁻¹ * (a * b) = (a⁻¹ * a) * b := fun a b => by ring0
        rw [hre, Fraction.Field.inv_mul_cancel _ (pos_ne_zero hsd2Pos)]
        have h1 : ∀ b : Rational, 1 * b = b := fun b => by ring0
        exact h1 _
      rw [hRcancel] at hdiv
      have hmarginEq : (orbitExpMargin Q m blocks) ^ 2 =
          ((scaleDen : Rational) ^ 2)⁻¹ * ((factorial (p - 1) : Rational) / 4) ^ 2 := by
        unfold orbitExpMargin
        change ((factorial (p - 1) : Rational) / (((4 * (aQ1 ^ (Lmax * fLen)) * F01 : Nat) : Rational))) ^ 2 = _
        have hdenEq : ((4 * aQ1 ^ (Lmax * fLen) * F01 : Nat) : Rational) = (4 : Rational) * (scaleDen : Rational) := by
          unfold scaleDen
          have hnat : 4 * aQ1 ^ (Lmax * fLen) * F01 = 4 * (aQ1 ^ (Lmax * fLen) * F01) := Nat.mul_assoc _ _ _
          rw [hnat, NatCast.mul]; rfl
        rw [hdenEq, Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
        have hinvMul : ((4 : Rational) * (scaleDen : Rational))⁻¹ = (4 : Rational)⁻¹ * (scaleDen : Rational)⁻¹ := by
          have h4sPos : 0 < (4 : Rational) * (scaleDen : Rational) :=
            Arithmetic.mul_pos_direct (by decide +kernel) hsdPos
          have h1 : ((4 : Rational) * (scaleDen : Rational)) * ((4 : Rational)⁻¹ * (scaleDen : Rational)⁻¹) = 1 := by
            have hre : ∀ a b : Rational, (a * b) * (a⁻¹ * b⁻¹) = (a * a⁻¹) * (b * b⁻¹) := fun a b => by ring0
            rw [hre, Fraction.Field.mul_inv_cancel _ (by decide +kernel),
              Fraction.Field.mul_inv_cancel _ (pos_ne_zero hsdPos)]; ring0
          have h2 := congrArg (((4 : Rational) * (scaleDen : Rational))⁻¹ * ·) h1
          have hL : ∀ u v : Rational, u⁻¹ * (u * v) = (u⁻¹ * u) * v := fun u v => by ring0
          rw [hL, Fraction.Field.inv_mul_cancel _ (pos_ne_zero h4sPos)] at h2
          have hL2 : ∀ v : Rational, 1 * v = v := fun v => by ring0
          have hR2 : ∀ u : Rational, u * 1 = u := fun u => by ring0
          rw [hL2, hR2] at h2; exact h2.symm
        have hinvSq : ((scaleDen : Rational) ^ 2)⁻¹ = ((scaleDen : Rational)⁻¹) ^ 2 := by
          have h1 : (scaleDen : Rational) ^ 2 * ((scaleDen : Rational)⁻¹) ^ 2 = 1 := by
            have hre : ∀ a : Rational, a ^ 2 * (a⁻¹) ^ 2 = (a * a⁻¹) * (a * a⁻¹) := fun a => by ring0
            rw [hre, Fraction.Field.mul_inv_cancel _ (pos_ne_zero hsdPos)]; ring0
          have h2 := congrArg (((scaleDen : Rational) ^ 2)⁻¹ * ·) h1
          have hL : ∀ u v : Rational, u⁻¹ * (u * v) = (u⁻¹ * u) * v := fun u v => by ring0
          rw [hL, Fraction.Field.inv_mul_cancel _ (pos_ne_zero hsd2Pos)] at h2
          have hL2 : ∀ v : Rational, 1 * v = v := fun v => by ring0
          have hR2 : ∀ u : Rational, u * 1 = u := fun u => by ring0
          rw [hL2, hR2] at h2; exact h2.symm
        rw [hinvMul, hinvSq]
        generalize (factorial (p - 1) : Rational) = FP
        generalize (scaleDen : Rational)⁻¹ = SI
        ring0
      rw [hmarginEq]; exact hdiv

end Purelib.NumberTheory.Transcendence.HermiteOrbitBound
