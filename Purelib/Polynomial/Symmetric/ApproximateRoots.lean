module

public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Data.Rat.Fraction
public import Purelib.NumberTheory.Transcendence.HermiteDivisibility
public import Purelib.Polynomial.Ascending.Integer.Basic
public import Purelib.Polynomial.Symmetric.Basic
public import Purelib.Polynomial.Symmetric.OrbitPolynomial
public import Purelib.Polynomial.Symmetric.Reduction
public import Purelib.Polynomial.Symmetric.Vieta
import Purelib.Algebra.Ring.IntCast
import Purelib.Data.Gaussian.Field
import Purelib.Data.List.DropWhile.Basic
import Purelib.Data.List.Reverse
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Geometry.Rational.Box.Separation
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box
import Purelib.Polynomial.Dense.Gaussian.Roots.Certificate
import Purelib.Polynomial.Dense.Gaussian.Squarefree.Decomposition.Basic
import Purelib.Polynomial.Dense.Gaussian.Squarefree.Decomposition.Compute
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.RootIsolation.Exact.Basic
import Purelib.RootIsolation.FTA.Positive.Basic
import Purelib.RootIsolation.FTA.Positive.Build
import Purelib.RootIsolation.FTA.Squarefree.Basic
import Purelib.RootIsolation.Track.Basic
import Purelib.RootIsolation.Track.Residual
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Constructive FTA approximate roots, Lagrange coefficient stability, and exact integer stripping

Bridges the repository's choice-free box-only FTA (`Squarefree.Decomposition.Compute.preprocess`
+ `FTA.Positive.Build.provePositive` + `Track.Residual.refined_anchor_residual_le`) via exact
constructive Lagrange interpolation over `Canonical` to arbitrary-precision approximate roots
satisfying Vieta relations, lower root radii for nonzero constant terms, and exact integer
zero-stripping identities for symmetric polynomial sums.
-/

namespace Purelib.Polynomial.Symmetric.ApproximateRoots

open Purelib.Algebra
open Purelib.Algebra.Ring
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.NumberTheory.Transcendence.HermiteDivisibility (coeff)
open Purelib.Polynomial.Ascending.Integer.Basic (eval eval_cons)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Squarefree.Decomposition
open Purelib.Polynomial.Multivariate
open Purelib.Polynomial.Symmetric.Basic
open Purelib.Polynomial.Symmetric.OrbitPolynomial
open Purelib.Polynomial.Symmetric.Reduction
open Purelib.Polynomial.Symmetric.Vieta
open Purelib.RootIsolation

/-! ## Elementary axiom-free scalar and norm helpers -/

private theorem pos_ne_zero {x : Rational} (hx : 0 < x) : x ≠ 0 :=
  fun h => hx.2 (by rw [h])

private theorem rat_add_nonneg {a b : Rational} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := Arithmetic.add_le_add_direct ha hb
  have h0 : (0 : Rational) + 0 = 0 := by ring0
  rw [h0] at h; exact h

private theorem rat_add_le_add_left {a b : Rational} (h : a ≤ b) (c : Rational) : c + a ≤ c + b :=
  Arithmetic.add_le_add_direct (Basic.le_refl c) h

private theorem rat_lt_of_lt_of_le {a b c : Rational} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  ⟨h1.1.trans h2, fun hca => h1.2 (h2.trans hca)⟩

private theorem rat_lt_of_le_of_lt {a b c : Rational} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  ⟨h1.trans h2.1, fun hca => h2.2 (hca.trans h1)⟩

private theorem rat_lt_or_eq_of_le {a b : Rational} (h : a ≤ b) : a < b ∨ a = b := by
  cases decEq a b with
  | isTrue heq => exact Or.inr heq
  | isFalse hne =>
      exact Or.inl ⟨h, fun hba => hne (Basic.le_antisymm a b h hba)⟩

private theorem rat_not_lt_of_ge {a b : Rational} (h : b ≤ a) : ¬ (a < b) :=
  fun hlt => hlt.2 h

private theorem min_pos_rat {a b : Rational} (ha : 0 < a) (hb : 0 < b) :
    ∃ c : Rational, 0 < c ∧ c ≤ a ∧ c ≤ b := by
  cases Basic.le_total a b with
  | inl h => exact ⟨a, ha, Basic.le_refl a, h⟩
  | inr h => exact ⟨b, hb, h, Basic.le_refl b⟩

private theorem rat_div_pos {a b : Rational} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Fraction.Field.div_eq_mul_inv_direct]
  exact Arithmetic.mul_pos_direct ha (Fraction.Order.Field.inv_pos_direct hb)

private theorem rat_sq_eq_mul (x : Rational) : x ^ 2 = x * x := by ring0

private theorem rat_add_one_pos {a : Rational} (ha : 0 ≤ a) : 0 < a + 1 := by
  have h1 : (0 : Rational) < (0 : Rational) + 1 := by decide +kernel
  exact rat_lt_of_lt_of_le h1 (Arithmetic.add_le_add_right_direct ha 1)

private theorem rat_div_add_one_le {a b : Rational} (ha : 0 ≤ a) (hb : 0 < b) : b / (a + 1) ≤ b := by
  have h1 : (1 : Rational) ≤ a + 1 := by
    have := Arithmetic.add_le_add_right_direct ha (1 : Rational)
    have h0 : (0 : Rational) + 1 = 1 := by ring0
    rw [h0] at this; exact this
  have hinv : (a + 1)⁻¹ ≤ 1 := by
    have h := Fraction.Order.Field.inv_le_inv_of_pos_direct (by decide : (0 : Rational) < 1) h1
    have h1i : (1 : Rational)⁻¹ = 1 := by decide +kernel
    rw [h1i] at h; exact h
  rw [Fraction.Field.div_eq_mul_inv_direct]
  have := Arithmetic.mul_le_mul_of_nonneg_left_direct hinv hb.le
  have hR1 : b * 1 = b := by ring0
  rw [hR1] at this; exact this

private theorem rat_mul_div_add_one_le {a b : Rational} (ha : 0 ≤ a) (hb : 0 < b) :
    a * (b / (a + 1)) ≤ b := by
  have ha1Pos : 0 < a + 1 := rat_add_one_pos ha
  have hle1 : a ≤ a + 1 := by
    have := rat_add_le_add_left (by decide : (0 : Rational) ≤ 1) a
    have h0 : a + 0 = a := by ring0
    rw [h0] at this; exact this
  have hmul := Arithmetic.mul_le_mul_of_nonneg_left_direct hle1 (rat_div_pos hb ha1Pos).le
  have hL : (b / (a + 1)) * a = a * (b / (a + 1)) := by ring0
  have hR : (b / (a + 1)) * (a + 1) = b := by
    rw [Fraction.Field.div_eq_mul_inv_direct]
    have hre : b * (a + 1)⁻¹ * (a + 1) = b * ((a + 1)⁻¹ * (a + 1)) := by ring0
    rw [hre, Fraction.Field.inv_mul_cancel _ (pos_ne_zero ha1Pos)]; ring0
  rw [hL, hR] at hmul; exact hmul

private theorem rat_mul_add_div_add_one_eq {a b : Rational} (ha : 0 ≤ a) :
    (b / (a + 1)) * a + (b / (a + 1)) = b := by
  have ha1Pos : 0 < a + 1 := rat_add_one_pos ha
  rw [Fraction.Field.div_eq_mul_inv_direct]
  have hre : b * (a + 1)⁻¹ * a + b * (a + 1)⁻¹ = b * ((a + 1)⁻¹ * (a + 1)) := by ring0
  rw [hre, Fraction.Field.inv_mul_cancel _ (pos_ne_zero ha1Pos)]; ring0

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

private theorem rat_pow_nonneg {x : Rational} (hx : 0 ≤ x) (n : Nat) : 0 ≤ x ^ n := by
  induction n with
  | zero => rw [pow_zero]; decide +kernel
  | succ n ihn => rw [pow_succ]; exact Arithmetic.mul_nonneg_direct ihn hx

private theorem rat_pow_pos {x : Rational} (hx : 0 < x) (n : Nat) : 0 < x ^ n := by
  induction n with
  | zero => rw [pow_zero]; decide +kernel
  | succ n ihn => rw [pow_succ]; exact Arithmetic.mul_pos_direct ihn hx

private theorem normSq_add_le_sq {a b : Canonical} {u v : Rational}
    (ha : normSq a ≤ u ^ 2) (hb : normSq b ≤ v ^ 2) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    normSq (a + b) ≤ (u + v) ^ 2 := by
  have hcs : (2 * (a.re * b.re + a.im * b.im)) ^ 2 ≤ (2 * u * v) ^ 2 := by
    have h1 : (a.re * b.re + a.im * b.im) ^ 2 ≤ normSq a * normSq b := by
      have hdiff : normSq a * normSq b - (a.re * b.re + a.im * b.im) ^ 2 =
          (a.re * b.im - a.im * b.re) ^ 2 := by
        unfold normSq; ring0
      have hnn : 0 ≤ normSq a * normSq b - (a.re * b.re + a.im * b.im) ^ 2 := by
        rw [hdiff]; exact Arithmetic.sq_nonneg_direct _
      have := Arithmetic.add_le_add_right_direct hnn ((a.re * b.re + a.im * b.im) ^ 2)
      have hL : (0 : Rational) + (a.re * b.re + a.im * b.im) ^ 2 = (a.re * b.re + a.im * b.im) ^ 2 := by ring0
      have hR : normSq a * normSq b - (a.re * b.re + a.im * b.im) ^ 2 + (a.re * b.re + a.im * b.im) ^ 2 =
          normSq a * normSq b := by ring0
      rw [hL, hR] at this
      exact this
    have h2 : normSq a * normSq b ≤ u ^ 2 * v ^ 2 :=
      Arithmetic.mul_le_mul_direct ha hb (Norm.Basic.normSq_nonneg b) (Arithmetic.sq_nonneg_direct u)
    have h3 : (a.re * b.re + a.im * b.im) ^ 2 ≤ (u * v) ^ 2 := by
      have heq : u ^ 2 * v ^ 2 = (u * v) ^ 2 := by ring0
      rw [← heq]; exact h1.trans h2
    have h4 : (2 * (a.re * b.re + a.im * b.im)) ^ 2 = 4 * (a.re * b.re + a.im * b.im) ^ 2 := by ring0
    have h5 : (2 * u * v) ^ 2 = 4 * (u * v) ^ 2 := by ring0
    rw [h4, h5]
    exact Arithmetic.mul_le_mul_of_nonneg_left_direct h3 (by decide +kernel)
  have hcross : 2 * (a.re * b.re + a.im * b.im) ≤ 2 * u * v := by
    have huv : 0 ≤ 2 * u * v :=
      Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide +kernel) hu) hv
    cases Basic.le_total (2 * (a.re * b.re + a.im * b.im)) (2 * u * v) with
    | inl h => exact h
    | inr hgt =>
        cases rat_lt_or_eq_of_le hgt with
        | inr heq => rw [heq]
        | inl hlt =>
            have hsq : (2 * u * v) ^ 2 < (2 * (a.re * b.re + a.im * b.im)) ^ 2 := by
              have hdiff : (2 * (a.re * b.re + a.im * b.im)) ^ 2 - (2 * u * v) ^ 2 =
                  (2 * (a.re * b.re + a.im * b.im) - 2 * u * v) *
                    (2 * (a.re * b.re + a.im * b.im) + 2 * u * v) := by ring0
              have hp1 : 0 < 2 * (a.re * b.re + a.im * b.im) - 2 * u * v := by
                have := Arithmetic.add_lt_add_right_direct hlt (-(2 * u * v))
                have hL : 2 * u * v + -(2 * u * v) = 0 := by ring0
                have hR : 2 * (a.re * b.re + a.im * b.im) + -(2 * u * v) =
                    2 * (a.re * b.re + a.im * b.im) - 2 * u * v := by ring0
                rw [hL, hR] at this; exact this
              have hp2 : 0 < 2 * (a.re * b.re + a.im * b.im) + 2 * u * v := by
                have := Arithmetic.add_lt_add_right_direct hlt (2 * u * v)
                have hL : (0 : Rational) ≤ 2 * u * v + 2 * u * v := rat_add_nonneg huv huv
                exact rat_lt_of_le_of_lt hL this
              have hp := Arithmetic.mul_pos_direct hp1 hp2
              rw [← hdiff] at hp
              have := Arithmetic.add_lt_add_right_direct hp ((2 * u * v) ^ 2)
              have hL : (0 : Rational) + (2 * u * v) ^ 2 = (2 * u * v) ^ 2 := by ring0
              have hR : (2 * (a.re * b.re + a.im * b.im)) ^ 2 - (2 * u * v) ^ 2 + (2 * u * v) ^ 2 =
                  (2 * (a.re * b.re + a.im * b.im)) ^ 2 := by ring0
              rw [hL, hR] at this; exact this
            exact False.elim (rat_not_lt_of_ge hcs hsq)
  have hexp : normSq (a + b) = normSq a + normSq b + 2 * (a.re * b.re + a.im * b.im) := by
    unfold normSq
    change (a.re + b.re) ^ 2 + (a.im + b.im) ^ 2 = _
    ring0
  have hrhs : (u + v) ^ 2 = u ^ 2 + v ^ 2 + 2 * u * v := by ring0
  rw [hexp, hrhs]
  exact Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct ha hb) hcross

private theorem normSq_sub_le_sq {a b : Canonical} {u v : Rational}
    (ha : normSq a ≤ u ^ 2) (hb : normSq b ≤ v ^ 2) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    normSq (a - b) ≤ (u + v) ^ 2 := by
  have hneg : normSq (-b) = normSq b := Norm.Basic.normSq_neg b
  have heq : a - b = a + (-b) := by ring0
  rw [heq]
  exact normSq_add_le_sq ha (by rw [hneg]; exact hb) hu hv

private theorem normSq_mul_le_sq {a b : Canonical} {u v : Rational}
    (ha : normSq a ≤ u ^ 2) (hb : normSq b ≤ v ^ 2) :
    normSq (a * b) ≤ (u * v) ^ 2 := by
  rw [Norm.Basic.normSq_mul]
  have heq : (u * v) ^ 2 = u ^ 2 * v ^ 2 := by ring0
  rw [heq]
  exact Arithmetic.mul_le_mul_direct ha hb (Norm.Basic.normSq_nonneg b) (Arithmetic.sq_nonneg_direct u)

private theorem normSq_inv_le_sq {a : Canonical} {g : Rational} (hg : 0 < g)
    (ha : g ^ 2 ≤ normSq a) : normSq a⁻¹ ≤ g⁻¹ ^ 2 := by
  have haPos : 0 < normSq a := rat_lt_of_lt_of_le (Arithmetic.mul_pos_direct hg hg) (by
    have heq : g ^ 2 = g * g := by ring0
    rw [heq] at ha; exact ha)
  have hne : a ≠ 0 := by
    intro h0; rw [h0, Norm.Basic.normSq_zero] at haPos; exact haPos.2 (Basic.le_refl 0)
  have hmul : normSq a * normSq a⁻¹ = 1 := by
    rw [← Norm.Basic.normSq_mul, Canonical.mul_inv_cancel a hne, Norm.Basic.normSq_one]
  have hinvEq : normSq a⁻¹ = (normSq a)⁻¹ := by
    have h1 := congrArg ((normSq a)⁻¹ * ·) hmul
    have hL : (normSq a)⁻¹ * (normSq a * normSq a⁻¹) = normSq a⁻¹ := by
      have hassoc : (normSq a)⁻¹ * (normSq a * normSq a⁻¹) = ((normSq a)⁻¹ * normSq a) * normSq a⁻¹ := by ring0
      rw [hassoc, Fraction.Field.inv_mul_cancel _ (pos_ne_zero haPos)]
      ring0
    have hR : (normSq a)⁻¹ * 1 = (normSq a)⁻¹ := by ring0
    rw [hL, hR] at h1; exact h1
  have hinvSq : g⁻¹ ^ 2 = (g ^ 2)⁻¹ := by
    have hneG : g ^ 2 ≠ 0 := pos_ne_zero (by
      have heq : g ^ 2 = g * g := by ring0
      rw [heq]; exact Arithmetic.mul_pos_direct hg hg)
    have h1 : g ^ 2 * g⁻¹ ^ 2 = 1 := by
      have heq : g ^ 2 * g⁻¹ ^ 2 = (g * g⁻¹) * (g * g⁻¹) := by ring0
      rw [heq, Fraction.Field.mul_inv_cancel _ (pos_ne_zero hg)]; ring0
    have h2 := congrArg ((g ^ 2)⁻¹ * ·) h1
    have hL : (g ^ 2)⁻¹ * (g ^ 2 * g⁻¹ ^ 2) = g⁻¹ ^ 2 := by
      have hassoc : (g ^ 2)⁻¹ * (g ^ 2 * g⁻¹ ^ 2) = ((g ^ 2)⁻¹ * g ^ 2) * g⁻¹ ^ 2 := by ring0
      rw [hassoc, Fraction.Field.inv_mul_cancel _ hneG]; ring0
    have hR : (g ^ 2)⁻¹ * 1 = (g ^ 2)⁻¹ := by ring0
    rw [hL, hR] at h2; exact h2
  rw [hinvEq, hinvSq]
  have hg2pos : 0 < g ^ 2 := by
    have heq : g ^ 2 = g * g := by ring0
    rw [heq]; exact Arithmetic.mul_pos_direct hg hg
  exact Fraction.Order.Field.inv_le_inv_of_pos_direct hg2pos ha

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
      have h1 := normSq_add_le_sq (hf 0) htail hB hnB
      have hcast : ((n + 1 : Nat) : Rational) * B = B + (n : Rational) * B := by
        rw [Nat.cast_succ]; ring0
      rw [hcast]
      exact h1

private theorem normSq_le_add_one_sq_local (z : Canonical) : normSq z ≤ (normSq z + 1) ^ 2 := by
  have hnn : 0 ≤ normSq z := Norm.Basic.normSq_nonneg z
  have hdiff : (normSq z + 1) ^ 2 - normSq z = normSq z * normSq z + normSq z + 1 := by ring0
  have hpos : 0 ≤ (normSq z + 1) ^ 2 - normSq z := by
    rw [hdiff]
    exact rat_add_nonneg
      (rat_add_nonneg (Arithmetic.mul_nonneg_direct hnn hnn) hnn) (by decide +kernel)
  have := Arithmetic.add_le_add_right_direct hpos (normSq z)
  have hL : (0 : Rational) + normSq z = normSq z := by ring0
  have hR : (normSq z + 1) ^ 2 - normSq z + normSq z = (normSq z + 1) ^ 2 := by ring0
  rw [hL, hR] at this; exact this

private theorem rat_le_add_one_sq {x : Rational} (hx : 0 ≤ x) : x ≤ (x + 1) ^ 2 := by
  have hdiff : (x + 1) ^ 2 - x = x * x + x + 1 := by ring0
  have hpos : 0 ≤ (x + 1) ^ 2 - x := by
    rw [hdiff]
    exact rat_add_nonneg
      (rat_add_nonneg (Arithmetic.mul_nonneg_direct hx hx) hx) (by decide +kernel)
  have := Arithmetic.add_le_add_right_direct hpos x
  have hL : (0 : Rational) + x = x := by ring0
  have hR : (x + 1) ^ 2 - x + x = (x + 1) ^ 2 := by ring0
  rw [hL, hR] at this; exact this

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
        rw [h1]
        congr 1
        induction n + 1 with
        | zero => rfl
        | succ k ihk => rw [Nat.cast_succ, Nat.cast_succ]; exact congrArg (· + 1) ihk
  have him : (c : Canonical).im = 0 := by
    have h0 : ∀ k : Nat, (k : Canonical).im = 0 := by
      intro k; induction k with
      | zero => rfl
      | succ k ihk => rw [Nat.cast_succ]; change (k : Canonical).im + 0 = 0; rw [ihk]; ring0
    cases c with
    | ofNat n =>
        rw [hofNatC n]; exact h0 n
    | negSucc n =>
        change -((↑(n + 1) : Canonical).im) = 0
        rw [h0]; ring0
  unfold normSq
  rw [hre, him]
  have hsq : (c : Rational) ^ 2 = ((c.natAbs : Rational)) ^ 2 := by
    cases c with
    | ofNat n => rw [hofNatR n]; rfl
    | negSucc n =>
        change (-(↑(n + 1) : Rational)) ^ 2 = ((n + 1 : Nat) : Rational) ^ 2
        ring0
  rw [hsq]; ring0

private theorem int_eq_of_normSq_cast_lt_one {a b : Int}
    (h : normSq ((a : Canonical) - (b : Canonical)) < 1) : a = b := by
  have hsub : (a : Canonical) - (b : Canonical) = ((a - b : Int) : Canonical) := by
    have h1 : ((a - b : Int) : Canonical) = (a : Canonical) + ((-b : Int) : Canonical) :=
      IntCast.add a (-b)
    have h2 : ((-b : Int) : Canonical) = -(b : Canonical) := IntCast.neg b
    rw [h1, h2]; ring0
  rw [hsub, normSq_intCast_eq] at h
  have hnat : (a - b).natAbs = 0 := by
    cases hna : (a - b).natAbs with
    | zero => rfl
    | succ k =>
        rw [hna] at h
        have hge1 : (1 : Rational) ≤ ((k + 1 : Nat) : Rational) := by
          rw [Nat.cast_succ]
          have := Arithmetic.add_le_add_right_direct (natCast_nonneg k) (1 : Rational)
          have h0 : (0 : Rational) + 1 = 1 := by ring0
          rw [h0] at this; exact this
        have hsq1 : (1 : Rational) ≤ ((k + 1 : Nat) : Rational) ^ 2 := by
          have := Arithmetic.pow_le_pow_direct (by decide +kernel) hge1 2
          have h1 : (1 : Rational) ^ 2 = 1 := by ring0
          rw [h1] at this; exact this
        exact False.elim (rat_not_lt_of_ge hsq1 h)
  have hzero : a - b = 0 := by
    cases hd : a - b with
    | ofNat n =>
        rw [hd] at hnat; change n = 0 at hnat; rw [hnat]; rfl
    | negSucc n =>
        rw [hd] at hnat; change n + 1 = 0 at hnat; omega0
  omega0

private theorem intCast_ne_zero_of_ne_zero {a : Int} (ha : a ≠ 0) : (a : Canonical) ≠ 0 := by
  intro h0
  have hns : normSq ((a : Canonical) - (0 : Canonical)) < 1 := by
    have heq : (a : Canonical) - (0 : Canonical) = 0 := by rw [h0]; ring0
    rw [heq, Norm.Basic.normSq_zero]; decide +kernel
  have heq0 : a = 0 := int_eq_of_normSq_cast_lt_one (by
    have hz : ((0 : Int) : Canonical) = 0 := AddGroupWithOne.intCast_ofNat 0
    rw [hz]; exact hns)
  exact ha heq0

private theorem natCast_canonical_ne {i j : Nat} (hij : i ≠ j) :
    (i : Canonical) ≠ (j : Canonical) := by
  intro heq
  have hi : ((i : Int) : Canonical) = (i : Canonical) := AddGroupWithOne.intCast_ofNat i
  have hj : ((j : Int) : Canonical) = (j : Canonical) := AddGroupWithOne.intCast_ofNat j
  have hns : normSq (((i : Int) : Canonical) - ((j : Int) : Canonical)) < 1 := by
    rw [hi, hj, heq]
    have h0 : (j : Canonical) - (j : Canonical) = 0 := by ring0
    rw [h0, Norm.Basic.normSq_zero]; decide +kernel
  have hEqInt : (i : Int) = (j : Int) := int_eq_of_normSq_cast_lt_one hns
  exact hij (Int.ofNat.inj hEqInt)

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

private theorem canonical_mul_eq_zero {a b : Canonical} (h : a * b = 0) (ha : a ≠ 0) : b = 0 := by
  have h1 := congrArg (a⁻¹ * ·) h
  have hL : a⁻¹ * (a * b) = b := by
    have hassoc : a⁻¹ * (a * b) = (a⁻¹ * a) * b := by ring0
    rw [hassoc, Canonical.inv_mul_cancel a ha]; ring0
  have hR : a⁻¹ * 0 = 0 := by ring0
  rw [hL, hR] at h1; exact h1

private theorem length_map_exact {α β : Type} (f : α → β) :
    ∀ l : List α, (l.map f).length = l.length
  | [] => rfl
  | _ :: rest => congrArg Nat.succ (length_map_exact f rest)

private theorem length_append_exact {α : Type} :
    ∀ u v : List α, (u ++ v).length = u.length + v.length
  | [], v => by change v.length = 0 + v.length; omega0
  | _ :: rest, v => by
      change (rest ++ v).length + 1 = rest.length + 1 + v.length
      rw [length_append_exact rest v]; omega0

private theorem mem_cons_iff {α : Type} {x a : α} {l : List α} :
    x ∈ a :: l ↔ x = a ∨ x ∈ l :=
  ⟨fun h => by cases h with | head => exact Or.inl rfl | tail _ ht => exact Or.inr ht,
   fun h => by
     cases h with
     | inl he => rw [he]; exact List.mem_cons_self ..
     | inr ht => exact List.mem_cons_of_mem a ht⟩

private theorem mem_append_iff {α : Type} {x : α} :
    ∀ {u v : List α}, x ∈ u ++ v ↔ x ∈ u ∨ x ∈ v
  | [], _ => ⟨fun h => Or.inr h, fun h => by cases h with | inl hl => cases hl | inr hr => exact hr⟩
  | a :: rest, v => by
      constructor
      · intro h
        cases mem_cons_iff.mp h with
        | inl he => exact Or.inl (by rw [he]; exact List.mem_cons_self ..)
        | inr hr =>
            cases (mem_append_iff (u := rest) (v := v)).mp hr with
            | inl h1 => exact Or.inl (List.mem_cons_of_mem a h1)
            | inr h2 => exact Or.inr h2
      · intro h
        cases h with
        | inl hu =>
            cases mem_cons_iff.mp hu with
            | inl he => rw [he]; exact List.mem_cons_self ..
            | inr hr => exact List.mem_cons_of_mem a ((mem_append_iff (u := rest) (v := v)).mpr (Or.inl hr))
        | inr hv =>
            exact List.mem_cons_of_mem a ((mem_append_iff (u := rest) (v := v)).mpr (Or.inr hv))

private theorem listGetFin_mem {α : Type} : ∀ (l : List α) (i : Fin l.length), listGetFin l i ∈ l
  | [], i => Fin.elim0 i
  | a :: rest, i =>
      Fin.cases (List.mem_cons_self ..)
        (fun j => List.mem_cons_of_mem a (listGetFin_mem rest j)) i

private def list_ofFn {α : Type} : ∀ {n : Nat}, (Fin n → α) → List α
  | 0, _ => []
  | _ + 1, f => f 0 :: list_ofFn (fun j => f j.succ)

private theorem length_list_ofFn {α : Type} : ∀ {n : Nat} (f : Fin n → α), (list_ofFn f).length = n
  | 0, _ => rfl
  | _ + 1, f => congrArg Nat.succ (length_list_ofFn (fun j => f j.succ))

private theorem listGetFin_ofFn {α : Type} :
    ∀ {n : Nat} (f : Fin n → α) (i : Fin (list_ofFn f).length),
      listGetFin (list_ofFn f) i = f (Fin.cast (length_list_ofFn f) i)
  | 0, _, i => Fin.elim0 i
  | _ + 1, f, i =>
      Fin.cases rfl (fun j => listGetFin_ofFn (fun k => f k.succ) j) i

private theorem finSum_congr {n : Nat} {f g : Fin n → Canonical} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ n ihn =>
      change f 0 + finSum (fun j => f j.succ) = g 0 + finSum (fun j => g j.succ)
      rw [h 0, ihn (fun j => h j.succ)]

private theorem finProd_congr {n : Nat} {f g : Fin n → Canonical} (h : ∀ i, f i = g i) :
    finProd f = finProd g := by
  induction n with
  | zero => rfl
  | succ n ihn =>
      change f 0 * finProd (fun j => f j.succ) = g 0 * finProd (fun j => g j.succ)
      rw [h 0, ihn (fun j => h j.succ)]

private theorem finProd_zero_of_exists {n : Nat} (f : Fin n → Canonical) (i : Fin n) (hi : f i = 0) :
    finProd f = 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ihn =>
      refine Fin.cases ?_ ?_ i hi
      · intro h0
        change f 0 * finProd (fun j => f j.succ) = 0
        rw [h0]; ring0
      · intro j hj
        change f 0 * finProd (fun k => f k.succ) = 0
        rw [ihn (fun k => f k.succ) j hj]; ring0

/-! ## Ascending `List Canonical` polynomial arithmetic and exact synthetic division -/

private def ascCoeff : List Canonical → Nat → Canonical
  | [], _ => 0
  | c :: _, 0 => c
  | _ :: rest, k + 1 => ascCoeff rest k

private def ascEval : List Canonical → Canonical → Canonical
  | [], _ => 0
  | c :: rest, z => c + z * ascEval rest z

private def ascAdd : List Canonical → List Canonical → List Canonical
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: ascAdd as bs

private def ascScale (s : Canonical) : List Canonical → List Canonical
  | [] => []
  | a :: as => (s * a) :: ascScale s as

private def ascSub (p q : List Canonical) : List Canonical :=
  ascAdd p (ascScale (-1) q)

private def ascMul : List Canonical → List Canonical → List Canonical
  | [], _ => []
  | a :: as, q => ascAdd (ascScale a q) (0 :: ascMul as q)

private def ascMulLinear (r : Canonical) (p : List Canonical) : List Canonical :=
  ascAdd (0 :: p) (ascScale (-r) p)

private def monicFromRoots : List Canonical → List Canonical
  | [] => [1]
  | r :: rest => ascMulLinear r (monicFromRoots rest)

private theorem ascCoeff_of_ge : ∀ (p : List Canonical) (k : Nat), p.length ≤ k → ascCoeff p k = 0
  | [], _, _ => rfl
  | _ :: _, 0, h => False.elim (by cases h)
  | _ :: rest, k + 1, h => ascCoeff_of_ge rest k (Nat.le_of_succ_le_succ h)

private theorem ascCoeff_add : ∀ (p q : List Canonical) (k : Nat),
    ascCoeff (ascAdd p q) k = ascCoeff p k + ascCoeff q k
  | [], q, k => by change ascCoeff q k = 0 + ascCoeff q k; ring0
  | a :: as, [], k => by change ascCoeff (a :: as) k = ascCoeff (a :: as) k + 0; ring0
  | _ :: _, _ :: _, 0 => rfl
  | _ :: as, _ :: bs, k + 1 => ascCoeff_add as bs k

private theorem ascCoeff_scale (s : Canonical) : ∀ (p : List Canonical) (k : Nat),
    ascCoeff (ascScale s p) k = s * ascCoeff p k
  | [], _ => by change (0 : Canonical) = s * 0; ring0
  | _ :: _, 0 => rfl
  | _ :: as, k + 1 => ascCoeff_scale s as k

private theorem ascCoeff_sub (p q : List Canonical) (k : Nat) :
    ascCoeff (ascSub p q) k = ascCoeff p k - ascCoeff q k := by
  unfold ascSub
  rw [ascCoeff_add, ascCoeff_scale]
  ring0

private theorem ascEval_add : ∀ (p q : List Canonical) (z : Canonical),
    ascEval (ascAdd p q) z = ascEval p z + ascEval q z
  | [], q, z => by change ascEval q z = 0 + ascEval q z; ring0
  | a :: as, [], z => by change ascEval (a :: as) z = ascEval (a :: as) z + 0; ring0
  | a :: as, b :: bs, z => by
      change (a + b) + z * ascEval (ascAdd as bs) z = (a + z * ascEval as z) + (b + z * ascEval bs z)
      rw [ascEval_add as bs z]; ring0

private theorem ascEval_scale (s : Canonical) : ∀ (p : List Canonical) (z : Canonical),
    ascEval (ascScale s p) z = s * ascEval p z
  | [], _ => by change (0 : Canonical) = s * 0; ring0
  | a :: as, z => by
      change s * a + z * ascEval (ascScale s as) z = s * (a + z * ascEval as z)
      rw [ascEval_scale s as z]; ring0

private theorem ascEval_sub (p q : List Canonical) (z : Canonical) :
    ascEval (ascSub p q) z = ascEval p z - ascEval q z := by
  unfold ascSub
  rw [ascEval_add, ascEval_scale]
  ring0

private theorem ascEval_mul : ∀ (p q : List Canonical) (z : Canonical),
    ascEval (ascMul p q) z = ascEval p z * ascEval q z
  | [], _, _ => by change (0 : Canonical) = 0 * _; ring0
  | a :: as, q, z => by
      change ascEval (ascAdd (ascScale a q) (0 :: ascMul as q)) z = (a + z * ascEval as z) * ascEval q z
      rw [ascEval_add, ascEval_scale]
      change a * ascEval q z + (0 + z * ascEval (ascMul as q) z) = _
      rw [ascEval_mul as q z]; ring0

private theorem ascEval_mulLinear (r : Canonical) (p : List Canonical) (z : Canonical) :
    ascEval (ascMulLinear r p) z = (z - r) * ascEval p z := by
  unfold ascMulLinear
  rw [ascEval_add, ascEval_scale]
  change (0 + z * ascEval p z) + (-r) * ascEval p z = (z - r) * ascEval p z
  ring0

private def natMax (a b : Nat) : Nat :=
  if a ≤ b then b else a

private theorem natMax_le_left (a b : Nat) : a ≤ natMax a b := by
  unfold natMax
  cases Nat.decLe a b with
  | isTrue h => rw [ite_eq_left h]; exact h
  | isFalse h => rw [ite_eq_right h]

private theorem natMax_le_right (a b : Nat) : b ≤ natMax a b := by
  unfold natMax
  cases Nat.decLe a b with
  | isTrue h => rw [ite_eq_left h]
  | isFalse h => rw [ite_eq_right h]; omega0

private theorem natMax_le_iff {a b c : Nat} (ha : a ≤ c) (hb : b ≤ c) : natMax a b ≤ c := by
  unfold natMax
  cases Nat.decLe a b with
  | isTrue h => rw [ite_eq_left h]; exact hb
  | isFalse h => rw [ite_eq_right h]; exact ha

private def natRange : Nat → List Nat
  | 0 => []
  | n + 1 => natRange n ++ [n]

private theorem length_natRange : ∀ n : Nat, (natRange n).length = n
  | 0 => rfl
  | n + 1 => by
      change (natRange n ++ [n]).length = n + 1
      rw [length_append_exact, length_natRange n]; rfl

private theorem length_ascAdd_le : ∀ (p q : List Canonical),
    (ascAdd p q).length ≤ natMax p.length q.length
  | [], q => natMax_le_right 0 q.length
  | a :: as, [] => natMax_le_left (a :: as).length 0
  | _ :: as, _ :: bs => by
      have ih := length_ascAdd_le as bs
      have h1 : natMax as.length bs.length + 1 ≤ natMax (as.length + 1) (bs.length + 1) := by
        unfold natMax
        cases Nat.decLe as.length bs.length with
        | isTrue h =>
            have h1 : as.length + 1 ≤ bs.length + 1 := Nat.succ_le_succ h
            rw [ite_eq_left h, ite_eq_left h1]
        | isFalse h =>
            have h1 : ¬ (as.length + 1 ≤ bs.length + 1) := fun hs => h (Nat.le_of_succ_le_succ hs)
            rw [ite_eq_right h, ite_eq_right h1]
      change (ascAdd as bs).length + 1 ≤ natMax (as.length + 1) (bs.length + 1)
      exact Nat.le_trans (Nat.succ_le_succ ih) h1

private theorem length_ascScale (s : Canonical) : ∀ p : List Canonical, (ascScale s p).length = p.length
  | [] => rfl
  | _ :: rest => congrArg Nat.succ (length_ascScale s rest)

private theorem length_ascSub_le (p q : List Canonical) :
    (ascSub p q).length ≤ natMax p.length q.length := by
  unfold ascSub
  have h := length_ascAdd_le p (ascScale (-1) q)
  rw [length_ascScale] at h
  exact h

private theorem length_ascMul_le : ∀ (p q : List Canonical),
    (ascMul p q).length ≤ p.length + q.length
  | [], _ => Nat.zero_le _
  | a :: as, q => by
      have ih := length_ascMul_le as q
      have h1 := length_ascAdd_le (ascScale a q) (0 :: ascMul as q)
      rw [length_ascScale] at h1
      have h2 : natMax q.length ((ascMul as q).length + 1) ≤ as.length + 1 + q.length :=
        natMax_le_iff (by omega0) (by omega0)
      exact Nat.le_trans h1 h2

private theorem length_ascMulLinear (r : Canonical) (p : List Canonical) :
    (ascMulLinear r p).length = p.length + 1 := by
  have hlen : ∀ (u v : List Canonical), u.length = v.length + 1 → (ascAdd u v).length = u.length := by
    intro u
    induction u with
    | nil => intro _ h; cases h
    | cons a as ih =>
        intro v hv
        cases v with
        | nil => rfl
        | cons b bs =>
            cases as with
            | nil =>
                cases bs with
                | nil => rfl
                | cons _ _ => cases hv
            | cons a2 as2 =>
                exact congrArg Nat.succ (ih bs (Nat.succ.inj hv))
  unfold ascMulLinear
  exact hlen (0 :: p) (ascScale (-r) p) (by rw [length_ascScale]; rfl)

private theorem length_monicFromRoots : ∀ rs : List Canonical, (monicFromRoots rs).length = rs.length + 1
  | [] => rfl
  | r :: rest => by
      change (ascMulLinear r (monicFromRoots rest)).length = rest.length + 1 + 1
      rw [length_ascMulLinear, length_monicFromRoots rest]

private theorem ascCoeff_mulLinear_zero (r : Canonical) (p : List Canonical) :
    ascCoeff (ascMulLinear r p) 0 = (-r) * ascCoeff p 0 := by
  unfold ascMulLinear
  rw [ascCoeff_add, ascCoeff_scale]
  change 0 + (-r) * ascCoeff p 0 = (-r) * ascCoeff p 0
  ring0

private theorem ascCoeff_mulLinear_succ (r : Canonical) (p : List Canonical) (k : Nat) :
    ascCoeff (ascMulLinear r p) (k + 1) = ascCoeff p k + (-r) * ascCoeff p (k + 1) := by
  unfold ascMulLinear
  rw [ascCoeff_add, ascCoeff_scale]
  rfl

private theorem lead_monicFromRoots : ∀ rs : List Canonical, ascCoeff (monicFromRoots rs) rs.length = 1
  | [] => rfl
  | r :: rest => by
      change ascCoeff (ascMulLinear r (monicFromRoots rest)) (rest.length + 1) = 1
      rw [ascCoeff_mulLinear_succ, lead_monicFromRoots rest]
      have h0 : ascCoeff (monicFromRoots rest) (rest.length + 1) = 0 :=
        ascCoeff_of_ge _ _ (by rw [length_monicFromRoots])
      rw [h0]; ring0

private theorem ascEval_monicFromRoots : ∀ (rs : List Canonical) (z : Canonical),
    ascEval (monicFromRoots rs) z = finProd (fun i : Fin rs.length => z - listGetFin rs i)
  | [], _ => by change 1 + _ * 0 = 1; ring0
  | r :: rest, z => by
      change ascEval (ascMulLinear r (monicFromRoots rest)) z =
        (z - r) * finProd (fun j : Fin rest.length => z - listGetFin rest j)
      rw [ascEval_mulLinear, ascEval_monicFromRoots rest z]

private theorem ascCoeff_monicFromRoots_eq_elemSym :
    ∀ (rs : List Canonical) (k : Nat) (_hk : k ≤ rs.length),
      signedTerm k (evalCast (elemSym rs.length k) (listGetFin rs)) =
        ascCoeff (monicFromRoots rs) (rs.length - k)
  | [], k, hk => by
      have hk0 : k = 0 := by change k ≤ 0 at hk; omega0
      subst hk0
      unfold signedTerm
      rw [ite_eq_left rfl]
      change evalCast (Sparse.constant 1) (listGetFin []) = 1
      rw [evalCast_constant]
      exact (AddGroupWithOne.intCast_ofNat 1).trans
        ((Nat.cast_succ 0).trans (by rw [Nat.cast_zero, zero_add]))
  | r :: rest, k, hk => by
      cases k with
      | zero =>
          unfold signedTerm
          rw [ite_eq_left rfl, Nat.sub_zero, lead_monicFromRoots]
          change evalCast (Sparse.constant 1) (listGetFin (r :: rest)) = 1
          rw [evalCast_constant]
          exact (AddGroupWithOne.intCast_ofNat 1).trans
            ((Nat.cast_succ 0).trans (by rw [Nat.cast_zero, zero_add]))
      | succ j =>
          have hrec : evalCast (elemSym (rest.length + 1) (j + 1)) (listGetFin (r :: rest)) =
              evalCast (elemSym rest.length (j + 1)) (listGetFin rest) +
                r * evalCast (elemSym rest.length j) (listGetFin rest) := by
            change evalCast (Sparse.add (liftTail (elemSym rest.length (j + 1)))
                (Sparse.mul (Sparse.atom 0) (liftTail (elemSym rest.length j)))) _ = _
            rw [evalCast_add, evalCast_liftTail, evalCast_mul, evalCast_atom, evalCast_liftTail]
            rfl
          have hstEq : signedTerm (j + 1) (evalCast (elemSym (r :: rest).length (j + 1)) (listGetFin (r :: rest))) =
              signedTerm (j + 1) (evalCast (elemSym rest.length (j + 1)) (listGetFin rest) +
                r * evalCast (elemSym rest.length j) (listGetFin rest)) :=
            congrArg (signedTerm (j + 1)) hrec
          rw [hstEq]
          have hsignAdd : ∀ a b : Canonical, signedTerm (j + 1) (a + r * b) =
              signedTerm (j + 1) a + (-r) * signedTerm j b := by
            intro a b
            unfold signedTerm
            cases Nat.decEq (j % 2) 0 with
            | isTrue h0 =>
                have h1 : ¬ ((j + 1) % 2 = 0) := by omega0
                rw [ite_eq_right h1, ite_eq_right h1, ite_eq_left h0]; ring0
            | isFalse h0 =>
                have h1 : (j + 1) % 2 = 0 := by omega0
                rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right h0]; ring0
          rw [hsignAdd]
          have hsub1 : (r :: rest).length - (j + 1) = rest.length - j := Nat.succ_sub_succ rest.length j
          rw [hsub1]
          cases Nat.decEq (rest.length - j) 0 with
          | isTrue h0 =>
              have hjEq : j = rest.length := by change j + 1 ≤ rest.length + 1 at hk; omega0
              subst hjEq
              rw [h0]
              have hgt : elemSym rest.length (rest.length + 1) = Sparse.zero := by
                apply Sparse.ext
                intro mon
                rw [coefficient_elemSym]
                change (if isZeroOne mon && decide (totalDegree mon = rest.length + 1) then (1 : Int) else 0) = 0
                cases hzo : isZeroOne mon with
                | false => rfl
                | true =>
                    have hle : totalDegree mon ≤ rest.length := by
                      have haux : ∀ {n : Nat} (u : Monomial n), isZeroOne u = true → totalDegree u ≤ n := by
                        intro n u; induction u with
                        | nil => intro _; exact Nat.le_refl 0
                        | cons a tail ihu =>
                            intro h1
                            have ha : a ≤ 1 := (isZeroOne_iff (.cons a tail)).mp h1 0
                            have ht := (isZeroOne_iff tail).mpr
                              (fun idx => (isZeroOne_iff (.cons a tail)).mp h1 idx.succ)
                            have iht := ihu ht
                            change a + totalDegree tail ≤ _ + 1
                            omega0
                      exact haux mon hzo
                    have hne : totalDegree mon ≠ rest.length + 1 := by omega0
                    rw [decide_eq_false hne]; rfl
              rw [hgt, evalCast_zero]
              have hst0 : signedTerm (rest.length + 1) (0 : Canonical) = 0 := by
                unfold signedTerm
                cases Nat.decEq ((rest.length + 1) % 2) 0 with
                | isTrue h => rw [ite_eq_left h]
                | isFalse h => rw [ite_eq_right h]; ring0
              rw [hst0, ascCoeff_monicFromRoots_eq_elemSym rest rest.length (Nat.le_refl _), Nat.sub_self]
              change 0 + (-r) * ascCoeff (monicFromRoots rest) 0 =
                ascCoeff (ascMulLinear r (monicFromRoots rest)) 0
              rw [ascCoeff_mulLinear_zero]; ring0
          | isFalse hnz =>
              have hjLt : j + 1 ≤ rest.length := by omega0
              have hpos : rest.length - j = (rest.length - (j + 1)) + 1 := by omega0
              rw [ascCoeff_monicFromRoots_eq_elemSym rest (j + 1) hjLt,
                ascCoeff_monicFromRoots_eq_elemSym rest j (Nat.le_trans (Nat.le_succ j) hjLt), hpos]
              change ascCoeff (monicFromRoots rest) (rest.length - (j + 1)) +
                  (-r) * ascCoeff (monicFromRoots rest) ((rest.length - (j + 1)) + 1) =
                ascCoeff (ascMulLinear r (monicFromRoots rest)) ((rest.length - (j + 1)) + 1)
              rw [ascCoeff_mulLinear_succ]

/-- Exact synthetic division by `(X - r)`: returns `(quotient, remainder)` with
`p(X) = [remainder] + (X - r) * quotient(X)` and `quotient.length = p.length - 1`. -/
private def ascDivLinear (r : Canonical) : List Canonical → List Canonical × Canonical
  | [] => ([], 0)
  | [a] => ([], a)
  | a :: b :: rest =>
      let (q, rem) := ascDivLinear r (b :: rest)
      (rem :: q, a + r * rem)

private theorem ascDivLinear_spec (r : Canonical) : ∀ p : List Canonical,
    let res := ascDivLinear r p
    res.2 = ascEval p r ∧
    (∀ k : Nat, ascCoeff p k = (if k = 0 then res.2 else 0) + ascCoeff (ascMulLinear r res.1) k) ∧
    (∀ z : Canonical, ascEval p z = res.2 + (z - r) * ascEval res.1 z) ∧
    res.1.length ≤ p.length - 1
  | [] => ⟨rfl, fun k => by
        cases k with
        | zero => change (0 : Canonical) = 0 + 0; ring0
        | succ _ => change (0 : Canonical) = 0 + 0; ring0,
      fun z => by change (0 : Canonical) = 0 + (z - r) * 0; ring0, Nat.le_refl 0⟩
  | [a] => ⟨by change a = a + r * 0; ring0,
      fun k => by
        cases k with
        | zero =>
            change a = a + ascCoeff (ascMulLinear r []) 0
            rw [ascCoeff_mulLinear_zero]; change a = a + (-r) * 0; ring0
        | succ k =>
            change (0 : Canonical) = 0 + ascCoeff (ascMulLinear r []) (k + 1)
            rw [ascCoeff_mulLinear_succ]; change (0 : Canonical) = 0 + (0 + (-r) * 0); ring0,
      fun z => by change a + z * 0 = a + (z - r) * 0; ring0, Nat.le_refl 0⟩
  | a :: b :: rest => by
      have ih := ascDivLinear_spec r (b :: rest)
      have hsplit : ∀ res : List Canonical × Canonical, ascDivLinear r (b :: rest) = res →
          let res' := (res.2 :: res.1, a + r * res.2)
          res'.2 = ascEval (a :: b :: rest) r ∧
          (∀ k : Nat, ascCoeff (a :: b :: rest) k =
            (if k = 0 then res'.2 else 0) + ascCoeff (ascMulLinear r res'.1) k) ∧
          (∀ z : Canonical, ascEval (a :: b :: rest) z = res'.2 + (z - r) * ascEval res'.1 z) ∧
          res'.1.length ≤ (a :: b :: rest).length - 1 := by
        intro res hres
        rcases res with ⟨q, rem⟩
        rw [hres] at ih
        rcases ih with ⟨hrem, hcoeff, heval, hlen⟩
        dsimp only at hrem hcoeff heval hlen
        refine ⟨?_, ?_, ?_, ?_⟩
        · change a + r * rem = a + r * ascEval (b :: rest) r
          rw [hrem]
        · intro k
          cases k with
          | zero =>
              change a = (a + r * rem) + ascCoeff (ascMulLinear r (rem :: q)) 0
              rw [ascCoeff_mulLinear_zero]
              change a = (a + r * rem) + (-r) * rem
              ring0
          | succ k =>
              change ascCoeff (b :: rest) k = 0 + ascCoeff (ascMulLinear r (rem :: q)) (k + 1)
              rw [ascCoeff_mulLinear_succ]
              have hk := hcoeff k
              cases k with
              | zero =>
                  change ascCoeff (b :: rest) 0 = rem + ascCoeff (ascMulLinear r q) 0 at hk
                  rw [ascCoeff_mulLinear_zero] at hk
                  change ascCoeff (b :: rest) 0 = 0 + (rem + (-r) * ascCoeff q 0)
                  rw [hk]; ring0
              | succ k' =>
                  change ascCoeff (b :: rest) (k' + 1) = 0 + ascCoeff (ascMulLinear r q) (k' + 1) at hk
                  rw [ascCoeff_mulLinear_succ] at hk
                  change ascCoeff (b :: rest) (k' + 1) = 0 + (ascCoeff q k' + (-r) * ascCoeff q (k' + 1))
                  rw [hk]
        · intro z
          change a + z * ascEval (b :: rest) z = (a + r * rem) + (z - r) * (rem + z * ascEval q z)
          rw [heval z]; ring0
        · change q.length + 1 ≤ rest.length + 1
          change q.length ≤ rest.length at hlen
          omega0
      exact hsplit (ascDivLinear r (b :: rest)) rfl

/-- If an ascending polynomial of length `≤ d` vanishes at `d` pairwise-distinct points,
all of its coefficients are zero. -/
private theorem asc_zero_of_roots :
    ∀ {d : Nat} (p : List Canonical) (pts : Fin d → Canonical),
      (∀ k : Nat, d ≤ k → ascCoeff p k = 0) →
      (∀ i j : Fin d, i ≠ j → pts i ≠ pts j) →
      (∀ i : Fin d, ascEval p (pts i) = 0) →
      ∀ k : Nat, ascCoeff p k = 0
  | 0, p, _, hdeg, _, _, k => hdeg k (Nat.zero_le k)
  | d + 1, p, pts, hdeg, hdist, hval, k => by
      -- Truncate `p` to length `d + 1` so `ascDivLinear` lowers the degree cleanly!
      let pTrim : List Canonical := (natRange (d + 1)).map (fun j => ascCoeff p j)
      have hcoeffTrim : ∀ j : Nat, ascCoeff pTrim j = ascCoeff p j := by
        intro j
        have hget : ∀ (n : Nat) (f : Nat → Canonical) (idx : Nat),
            ascCoeff ((natRange n).map f) idx = if idx < n then f idx else 0 := by
          intro n f
          induction n with
          | zero => intro idx; rfl
          | succ n ihn =>
              intro idx
              have hr : natRange (n + 1) = natRange n ++ [n] := rfl
              have hmapApp : ∀ (u v : List Nat), (u ++ v).map f = u.map f ++ v.map f := by
                intro u v; induction u with
                | nil => rfl
                | cons x xs ihu => exact congrArg (f x :: ·) ihu
              have hcoeffApp : ∀ (u v : List Canonical) (idx : Nat),
                  ascCoeff (u ++ v) idx = if idx < u.length then ascCoeff u idx else ascCoeff v (idx - u.length) := by
                intro u; induction u with
                | nil =>
                    intro v idx
                    change ascCoeff v idx = if idx < 0 then _ else ascCoeff v (idx - 0)
                    rw [Nat.sub_zero]; rfl
                | cons a as ihu =>
                    intro v idx
                    cases idx with
                    | zero => rfl
                    | succ idx =>
                        change ascCoeff (as ++ v) idx =
                          if idx + 1 < as.length + 1 then ascCoeff as idx else ascCoeff v (idx + 1 - (as.length + 1))
                        rw [ihu v idx, Nat.succ_sub_succ]
                        cases Nat.decLt idx as.length with
                        | isTrue hlt =>
                            have hlt' : idx + 1 < as.length + 1 := Nat.succ_lt_succ hlt
                            rw [ite_eq_left hlt, ite_eq_left hlt']
                        | isFalse hnlt =>
                            have hnlt' : ¬ (idx + 1 < as.length + 1) := fun h => hnlt (Nat.lt_of_succ_lt_succ h)
                            rw [ite_eq_right hnlt, ite_eq_right hnlt']
              rw [hr, hmapApp, hcoeffApp, length_map_exact, length_natRange]
              cases Nat.decLt idx n with
              | isTrue hlt =>
                  have hlt1 : idx < n + 1 := Nat.lt_trans hlt (Nat.lt_succ_self n)
                  rw [ite_eq_left hlt, ite_eq_left hlt1, ihn idx, ite_eq_left hlt]
              | isFalse hnlt =>
                  rw [ite_eq_right hnlt]
                  cases Nat.decEq idx n with
                  | isTrue heq =>
                      subst heq
                      rw [Nat.sub_self, ite_eq_left (Nat.lt_succ_self _)]
                      rfl
                  | isFalse hne =>
                      have hge : ¬ (idx < n + 1) := by omega0
                      have hpos : idx - n = (idx - n - 1) + 1 := by omega0
                      rw [ite_eq_right hge, hpos]
                      rfl
        rw [hget (d + 1) (ascCoeff p) j]
        cases Nat.decLt j (d + 1) with
        | isTrue hlt => rw [ite_eq_left hlt]
        | isFalse hnlt => rw [ite_eq_right hnlt]; exact (hdeg j (by omega0)).symm
      have hevalTrim : ∀ z : Canonical, ascEval pTrim z = ascEval p z := by
        have haux : ∀ (u v : List Canonical), (∀ j, ascCoeff u j = ascCoeff v j) → ∀ z, ascEval u z = ascEval v z := by
          intro u; induction u with
          | nil =>
              intro v hv z
              induction v with
              | nil => rfl
              | cons b bs ihv =>
                  have hb0 : b = 0 := (hv 0).symm
                  have htail : (0 : Canonical) = ascEval bs z := ihv (fun j => hv (j + 1))
                  change 0 = b + z * ascEval bs z
                  rw [hb0, ← htail]; ring0
          | cons a as ihu =>
              intro v hv z
              cases v with
              | nil =>
                  have ha0 : a = 0 := hv 0
                  have htail : ascEval as z = 0 := ihu [] (fun j => hv (j + 1)) z
                  change a + z * ascEval as z = 0
                  rw [ha0, htail]; ring0
              | cons b bs =>
                  have hab : a = b := hv 0
                  have htail := ihu bs (fun j => hv (j + 1)) z
                  change a + z * ascEval as z = b + z * ascEval bs z
                  rw [hab, htail]
        exact haux pTrim p hcoeffTrim
      have hlenTrim : pTrim.length = d + 1 := by
        unfold pTrim; rw [length_map_exact, length_natRange]
      have hdiv := ascDivLinear_spec (pts 0) pTrim
      let q := (ascDivLinear (pts 0) pTrim).1
      let rem := (ascDivLinear (pts 0) pTrim).2
      have hrem0 : rem = 0 := by
        have h1 : rem = ascEval pTrim (pts 0) := hdiv.1
        rw [h1, hevalTrim (pts 0), hval 0]
      have hqDeg : ∀ j : Nat, d ≤ j → ascCoeff q j = 0 := by
        intro j hj
        apply ascCoeff_of_ge
        have hlen := hdiv.2.2.2
        rw [hlenTrim] at hlen
        change q.length ≤ d at hlen
        omega0
      have hqRoots : ∀ j : Fin d, ascEval q (pts j.succ) = 0 := by
        intro j
        have hev : ascEval pTrim (pts j.succ) = rem + (pts j.succ - pts 0) * ascEval q (pts j.succ) :=
          hdiv.2.2.1 (pts j.succ)
        rw [hevalTrim (pts j.succ), hval j.succ, hrem0] at hev
        have hmul0 : (pts j.succ - pts 0) * ascEval q (pts j.succ) = 0 := by
          have h1 : (0 : Canonical) + (pts j.succ - pts 0) * ascEval q (pts j.succ) =
              (pts j.succ - pts 0) * ascEval q (pts j.succ) := by ring0
          rw [h1] at hev; exact hev.symm
        have hne : pts j.succ - pts 0 ≠ 0 := by
          intro hsub0
          apply hdist j.succ 0 (fun h => by have hv := congrArg Fin.val h; change j.val + 1 = 0 at hv; omega0)
          have h1 := congrArg (· + pts 0) hsub0
          have hL : pts j.succ - pts 0 + pts 0 = pts j.succ := by ring0
          have hR : (0 : Canonical) + pts 0 = pts 0 := by ring0
          rw [hL, hR] at h1; exact h1
        exact canonical_mul_eq_zero hmul0 hne
      have hqZero : ∀ j : Nat, ascCoeff q j = 0 :=
        asc_zero_of_roots q (fun j => pts j.succ) hqDeg
          (fun i j hij => hdist i.succ j.succ (fun h => hij (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))))
          hqRoots
      have hcoeffK : ascCoeff pTrim k = (if k = 0 then rem else 0) + ascCoeff (ascMulLinear (pts 0) q) k :=
        hdiv.2.1 k
      rw [← hcoeffTrim k, hcoeffK, hrem0]
      cases k with
      | zero =>
          rw [ite_eq_left rfl, ascCoeff_mulLinear_zero, hqZero 0]; ring0
      | succ k' =>
          have hne : ¬ (k' + 1 = 0) := by omega0
          rw [ite_eq_right hne, ascCoeff_mulLinear_succ, hqZero k', hqZero (k' + 1)]; ring0

/-- Uniqueness of ascending coefficients from pointwise equality on `Canonical`. -/
private theorem ascCoeff_eq_of_eval_eq (p q : List Canonical)
    (heval : ∀ z : Canonical, ascEval p z = ascEval q z) (k : Nat) :
    ascCoeff p k = ascCoeff q k := by
  let D := natMax p.length q.length
  let diff := ascSub p q
  have hdeg : ∀ j : Nat, D ≤ j → ascCoeff diff j = 0 := by
    intro j hj
    apply ascCoeff_of_ge
    exact (length_ascSub_le p q).trans hj
  have hdist : ∀ i j : Fin D, i ≠ j → (i.val : Canonical) ≠ (j.val : Canonical) :=
    fun i j hij => natCast_canonical_ne (fun h => hij (Fin.ext h))
  have hzero : ∀ i : Fin D, ascEval diff (i.val : Canonical) = 0 := by
    intro i
    unfold diff
    rw [ascEval_sub, heval]
    ring0
  have hd0 := asc_zero_of_roots diff (fun i : Fin D => (i.val : Canonical)) hdeg hdist hzero k
  unfold diff at hd0
  rw [ascCoeff_sub] at hd0
  have h1 := congrArg (· + ascCoeff q k) hd0
  have hL : ascCoeff p k - ascCoeff q k + ascCoeff q k = ascCoeff p k := by ring0
  have hR : (0 : Canonical) + ascCoeff q k = ascCoeff q k := by ring0
  rw [hL, hR] at h1; exact h1

/-! ## Exact constructive Lagrange interpolation and coefficient bounds -/

/-- The list of points `pts j` for `j ≠ i`. -/
private def otherPts {d : Nat} (pts : Fin d → Canonical) (i : Fin d) : List Canonical :=
  ((natRange d).filter (fun j => !(decide (j = i.val)))).map (fun j =>
    if h : j < d then pts ⟨j, h⟩ else 0)

/-- Denominator `∏_{r ∈ otherPts pts i} (pts i - r)` of the `i`-th Lagrange basis polynomial. -/
private def lagrangeDenom {d : Nat} (pts : Fin d → Canonical) (i : Fin d) : Canonical :=
  ascEval (monicFromRoots (otherPts pts i)) (pts i)

/-- The `i`-th Lagrange basis polynomial `∏_{j ≠ i} (X - pts j) / (pts i - pts j)` in ascending form. -/
private def lagrangeBasis {d : Nat} (pts : Fin d → Canonical) (i : Fin d) : List Canonical :=
  ascScale (lagrangeDenom pts i)⁻¹ (monicFromRoots (otherPts pts i))

/-- Sum of ascending polynomials indexed by `Fin n`. -/
private def ascFinSum : ∀ {n : Nat}, (Fin n → List Canonical) → List Canonical
  | 0, _ => []
  | _ + 1, f => ascAdd (f 0) (ascFinSum (fun j => f j.succ))

private theorem ascCoeff_finSum : ∀ {n : Nat} (f : Fin n → List Canonical) (k : Nat),
    ascCoeff (ascFinSum f) k = finSum (fun i => ascCoeff (f i) k)
  | 0, _, _ => rfl
  | _ + 1, f, k => by
      change ascCoeff (ascAdd (f 0) (ascFinSum (fun j => f j.succ))) k =
        ascCoeff (f 0) k + finSum (fun j => ascCoeff (f j.succ) k)
      rw [ascCoeff_add, ascCoeff_finSum (fun j => f j.succ) k]

private theorem ascEval_finSum : ∀ {n : Nat} (f : Fin n → List Canonical) (z : Canonical),
    ascEval (ascFinSum f) z = finSum (fun i => ascEval (f i) z)
  | 0, _, _ => rfl
  | _ + 1, f, z => by
      change ascEval (ascAdd (f 0) (ascFinSum (fun j => f j.succ))) z =
        ascEval (f 0) z + finSum (fun j => ascEval (f j.succ) z)
      rw [ascEval_add, ascEval_finSum (fun j => f j.succ) z]

private theorem length_otherPts {d : Nat} (pts : Fin d → Canonical) (i : Fin d) :
    (otherPts pts i).length = d - 1 := by
  unfold otherPts
  rw [length_map_exact]
  have haux : ∀ (n target : Nat),
      ((natRange n).filter (fun j => !(decide (j = target)))).length =
        if target < n then n - 1 else n := by
    intro n target
    induction n with
    | zero => rfl
    | succ n ihn =>
        have hr : natRange (n + 1) = natRange n ++ [n] := rfl
        have hfiltApp : ∀ (p : Nat → Bool) (u v : List Nat),
            (u ++ v).filter p = u.filter p ++ v.filter p := by
          intro p u v; induction u with
          | nil => rfl
          | cons x xs ihu =>
              change (match p x with | true => x :: (xs ++ v).filter p | false => (xs ++ v).filter p) =
                (match p x with | true => x :: xs.filter p | false => xs.filter p) ++ v.filter p
              rw [ihu]
              cases p x <;> rfl
        rw [hr, hfiltApp, length_append_exact, ihn]
        cases Nat.decEq n target with
        | isTrue heq =>
            subst heq
            have hlt : n < n + 1 := Nat.lt_succ_self n
            have hnlt : ¬ (n < n) := Nat.lt_irrefl n
            rw [ite_eq_right hnlt, ite_eq_left hlt]
            have hf : ([n].filter (fun j => !(decide (j = n)))).length = 0 := by
              change (match !(decide (n = n)) with | true => [n] | false => []).length = 0
              rw [decide_eq_true rfl]; rfl
            rw [hf]; omega0
        | isFalse hne =>
            have hf : ([n].filter (fun j => !(decide (j = target)))).length = 1 := by
              change (match !(decide (n = target)) with | true => [n] | false => []).length = 1
              rw [decide_eq_false hne]; rfl
            rw [hf]
            cases Nat.decLt target n with
            | isTrue hlt =>
                have hlt1 : target < n + 1 := Nat.lt_trans hlt (Nat.lt_succ_self n)
                rw [ite_eq_left hlt, ite_eq_left hlt1]; omega0
            | isFalse hnlt =>
                have hnlt1 : ¬ (target < n + 1) := by omega0
                rw [ite_eq_right hnlt, ite_eq_right hnlt1]
  rw [haux d i.val, ite_eq_left i.isLt]

private theorem mem_otherPts_iff {d : Nat} (pts : Fin d → Canonical) (i : Fin d) (w : Canonical) :
    w ∈ otherPts pts i ↔ ∃ j : Fin d, j ≠ i ∧ pts j = w := by
  unfold otherPts
  have hmemMap : ∀ {α β : Type} (f : α → β) (l : List α) (y : β),
      y ∈ l.map f ↔ ∃ x, x ∈ l ∧ f x = y := by
    intro _ _ f l y
    induction l with
    | nil => exact ⟨fun h => (by cases h), fun ⟨_, hx, _⟩ => (by cases hx)⟩
    | cons a rest ih =>
        constructor
        · intro h
          cases mem_cons_iff.mp h with
          | inl he => exact ⟨a, List.mem_cons_self .., he.symm⟩
          | inr hr =>
              obtain ⟨x, hx, hfx⟩ := ih.mp hr
              exact ⟨x, List.mem_cons_of_mem a hx, hfx⟩
        · rintro ⟨x, hx, hfx⟩
          cases mem_cons_iff.mp hx with
          | inl he => rw [he] at hfx; rw [← hfx]; exact List.mem_cons_self ..
          | inr hr => exact List.mem_cons_of_mem (f a) (ih.mpr ⟨x, hr, hfx⟩)
  have hmemFilt : ∀ (p : Nat → Bool) (l : List Nat) (x : Nat),
      x ∈ l.filter p ↔ x ∈ l ∧ p x = true := by
    intro p l x
    induction l with
    | nil => exact ⟨fun h => (by cases h), fun ⟨h, _⟩ => (by cases h)⟩
    | cons a rest ih =>
        change x ∈ (match p a with | true => a :: rest.filter p | false => rest.filter p) ↔ _
        cases hpa : p a with
        | true =>
            constructor
            · intro h
              cases mem_cons_iff.mp h with
              | inl he => subst he; exact ⟨List.mem_cons_self .., hpa⟩
              | inr hr =>
                  obtain ⟨hx, hpx⟩ := ih.mp hr
                  exact ⟨List.mem_cons_of_mem a hx, hpx⟩
            · rintro ⟨hx, hpx⟩
              cases mem_cons_iff.mp hx with
              | inl he => rw [he]; exact List.mem_cons_self ..
              | inr hr => exact List.mem_cons_of_mem a (ih.mpr ⟨hr, hpx⟩)
        | false =>
            constructor
            · intro h
              obtain ⟨hx, hpx⟩ := ih.mp h
              exact ⟨List.mem_cons_of_mem a hx, hpx⟩
            · rintro ⟨hx, hpx⟩
              cases mem_cons_iff.mp hx with
              | inl he => subst he; rw [hpa] at hpx; cases hpx
              | inr hr => exact ih.mpr ⟨hr, hpx⟩
  have hmemRange : ∀ (n x : Nat), x ∈ natRange n ↔ x < n := by
    intro n x
    induction n with
    | zero => exact ⟨fun h => (by cases h), fun h => False.elim (Nat.not_lt_zero _ h)⟩
    | succ n ihn =>
        have hr : natRange (n + 1) = natRange n ++ [n] := rfl
        constructor
        · intro h
          rw [hr] at h
          cases mem_append_iff.mp h with
          | inl hl => exact Nat.lt_trans (ihn.mp hl) (Nat.lt_succ_self n)
          | inr hr1 =>
              cases mem_cons_iff.mp hr1 with
              | inl he => rw [he]; exact Nat.lt_succ_self n
              | inr h0 => cases h0
        · intro hlt
          rw [hr]
          apply mem_append_iff.mpr
          cases Nat.decLt x n with
          | isTrue h => exact Or.inl (ihn.mpr h)
          | isFalse h =>
              have heq : x = n := by omega0
              rw [heq]; exact Or.inr (List.mem_cons_self ..)
  constructor
  · intro hw
    obtain ⟨j, hjMem, hjVal⟩ := (hmemMap _ _ _).mp hw
    obtain ⟨hjR, hjF⟩ := (hmemFilt _ _ _).mp hjMem
    have hjLt : j < d := (hmemRange d j).mp hjR
    have hjNe : j ≠ i.val := by
      intro heq
      rw [heq, decide_eq_true rfl] at hjF
      cases hjF
    rw [dite_eq_left hjLt] at hjVal
    exact ⟨⟨j, hjLt⟩, fun h => hjNe (congrArg Fin.val h), hjVal⟩
  · rintro ⟨j, hjNe, hjVal⟩
    apply (hmemMap _ _ _).mpr
    refine ⟨j.val, (hmemFilt _ _ _).mpr ⟨(hmemRange d j.val).mpr j.isLt, ?_⟩, ?_⟩
    · have hnv : j.val ≠ i.val := fun h => hjNe (Fin.ext h)
      rw [decide_eq_false hnv]; rfl
    · rw [dite_eq_left j.isLt]; exact hjVal

private theorem lagrangeDenom_ne_zero {d : Nat} (pts : Fin d → Canonical) (i : Fin d)
    (hdist : ∀ a b : Fin d, a ≠ b → pts a ≠ pts b) : lagrangeDenom pts i ≠ 0 := by
  unfold lagrangeDenom
  rw [ascEval_monicFromRoots]
  have haux : ∀ (n : Nat) (f : Fin n → Canonical), (∀ k, f k ≠ 0) → finProd f ≠ 0 := by
    intro n; induction n with
    | zero =>
        intro _ _ h0
        have h1 : (1 : Canonical) ≠ 0 := by
          intro h; have hr := congrArg Canonical.re h; exact (by decide : (1 : Rational) ≠ 0) hr
        exact h1 h0
    | succ n ihn =>
        intro f hf h0
        change f 0 * finProd (fun k => f k.succ) = 0 at h0
        exact ihn (fun k => f k.succ) (fun k => hf k.succ) (canonical_mul_eq_zero h0 (hf 0))
  apply haux
  intro idx hsub0
  have hmem := listGetFin_mem (otherPts pts i) idx
  obtain ⟨j, hji, hjEq⟩ := (mem_otherPts_iff pts i _).mp hmem
  rw [← hjEq] at hsub0
  apply hdist i j (fun h => hji h.symm)
  have h1 := congrArg (· + pts j) hsub0
  have hL : pts i - pts j + pts j = pts i := by ring0
  have hR : (0 : Canonical) + pts j = pts j := by ring0
  rw [hL, hR] at h1; exact h1

private theorem ascEval_lagrangeBasis_self {d : Nat} (pts : Fin d → Canonical) (i : Fin d)
    (hdist : ∀ a b : Fin d, a ≠ b → pts a ≠ pts b) :
    ascEval (lagrangeBasis pts i) (pts i) = 1 := by
  unfold lagrangeBasis
  rw [ascEval_scale]
  exact Canonical.inv_mul_cancel (lagrangeDenom pts i) (lagrangeDenom_ne_zero pts i hdist)

private theorem ascEval_lagrangeBasis_other {d : Nat} (pts : Fin d → Canonical) (i j : Fin d)
    (hji : j ≠ i) : ascEval (lagrangeBasis pts i) (pts j) = 0 := by
  unfold lagrangeBasis
  rw [ascEval_scale, ascEval_monicFromRoots]
  have hmem : pts j ∈ otherPts pts i := (mem_otherPts_iff pts i (pts j)).mpr ⟨j, hji, rfl⟩
  have hexIdx : ∀ (l : List Canonical) (x : Canonical), x ∈ l → ∃ idx : Fin l.length, listGetFin l idx = x := by
    intro l x; induction l with
    | nil => intro h; cases h
    | cons a rest ih =>
        intro h
        cases mem_cons_iff.mp h with
        | inl he => exact ⟨0, he.symm⟩
        | inr hr =>
            obtain ⟨idx, hidx⟩ := ih hr
            exact ⟨idx.succ, hidx⟩
  obtain ⟨idx, hidx⟩ := hexIdx (otherPts pts i) (pts j) hmem
  have hprod0 : finProd (fun k : Fin (otherPts pts i).length =>
      pts j - listGetFin (otherPts pts i) k) = 0 :=
    finProd_zero_of_exists _ idx (by rw [hidx]; ring0)
  rw [hprod0]; ring0

/-- **Exact constructive Lagrange interpolation identity:** every ascending polynomial of degree `< d`
has each coefficient determined linearly by its evaluations at `d` pairwise-distinct points. -/
private theorem lagrange_coeff_eq {d : Nat} (p : List Canonical) (pts : Fin d → Canonical)
    (hdeg : ∀ k : Nat, d ≤ k → ascCoeff p k = 0)
    (hdist : ∀ a b : Fin d, a ≠ b → pts a ≠ pts b) (k : Nat) :
    ascCoeff p k = finSum (fun i : Fin d => ascEval p (pts i) * ascCoeff (lagrangeBasis pts i) k) := by
  let interp : List Canonical := ascFinSum (fun i : Fin d => ascScale (ascEval p (pts i)) (lagrangeBasis pts i))
  let diff := ascSub p interp
  have hlenInterp : ∀ k : Nat, d ≤ k → ascCoeff interp k = 0 := by
    intro j hj
    unfold interp
    rw [ascCoeff_finSum]
    have h0 : ∀ {n : Nat} (f : Fin n → Canonical), (∀ i, f i = 0) → finSum f = 0 := by
      intro n; induction n with
      | zero => intro _ _; rfl
      | succ n ihn =>
          intro f hf; change f 0 + finSum (fun t => f t.succ) = 0
          rw [hf 0, ihn (fun t => f t.succ) (fun t => hf t.succ)]; ring0
    apply h0
    intro i
    rw [ascCoeff_scale]
    have hlenB : (lagrangeBasis pts i).length = d := by
      unfold lagrangeBasis
      rw [length_ascScale, length_monicFromRoots, length_otherPts]
      have hdpos : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
      omega0
    rw [ascCoeff_of_ge (lagrangeBasis pts i) j (by rw [hlenB]; exact hj)]; ring0
  have hdiffDeg : ∀ j : Nat, d ≤ j → ascCoeff diff j = 0 := by
    intro j hj
    unfold diff
    rw [ascCoeff_sub, hdeg j hj, hlenInterp j hj]; ring0
  have hdiffVal : ∀ i : Fin d, ascEval diff (pts i) = 0 := by
    intro i
    unfold diff interp
    rw [ascEval_sub, ascEval_finSum]
    have hsum : finSum (fun j : Fin d => ascEval (ascScale (ascEval p (pts j)) (lagrangeBasis pts j)) (pts i)) =
        ascEval p (pts i) := by
      have hpoint : ∀ {n : Nat} (g : Fin n → Canonical) (target : Fin n),
          (∀ j : Fin n, j ≠ target → g j = 0) → finSum g = g target := by
        intro n; induction n with
        | zero => intro _ t; exact Fin.elim0 t
        | succ n ihn =>
            intro g target hzero
            refine Fin.cases ?_ ?_ target hzero
            · intro hz
              change g 0 + finSum (fun j => g j.succ) = g 0
              have ht : finSum (fun j => g j.succ) = 0 := by
                have h0 : ∀ {m : Nat} (f : Fin m → Canonical), (∀ k, f k = 0) → finSum f = 0 := by
                  intro m; induction m with
                  | zero => intro _ _; rfl
                  | succ m ihm =>
                      intro f hf; change f 0 + finSum (fun u => f u.succ) = 0
                      rw [hf 0, ihm (fun u => f u.succ) (fun u => hf u.succ)]; ring0
                exact h0 _ (fun j => hz j.succ (fun h => by
                  have hv := congrArg Fin.val h; change j.val + 1 = 0 at hv; omega0))
              rw [ht]; ring0
            · intro t' hz
              change g 0 + finSum (fun j => g j.succ) = g t'.succ
              have h0 : g 0 = 0 := hz 0 (fun h => by have hv := congrArg Fin.val h; change 0 = t'.val + 1 at hv; omega0)
              have ht := ihn (fun j => g j.succ) t' (fun j hj =>
                hz j.succ (fun h => hj (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))))
              rw [h0, ht]; ring0
      rw [hpoint _ i (fun j hji => by
        rw [ascEval_scale, ascEval_lagrangeBasis_other pts j i (fun h => hji h.symm)]; ring0)]
      rw [ascEval_scale, ascEval_lagrangeBasis_self pts i hdist]; ring0
    rw [hsum]; ring0
  have hd0 := asc_zero_of_roots diff pts hdiffDeg hdist hdiffVal k
  unfold diff interp at hd0
  rw [ascCoeff_sub, ascCoeff_finSum] at hd0
  let rhsSum := finSum (fun i : Fin d => ascCoeff (ascScale (ascEval p (pts i)) (lagrangeBasis pts i)) k)
  have h1 := congrArg (· + rhsSum) hd0
  have hL : ascCoeff p k - rhsSum + rhsSum = ascCoeff p k := by ring0
  have hR : (0 : Canonical) + rhsSum = rhsSum := by ring0
  rw [hL, hR] at h1
  rw [h1]
  exact finSum_congr (fun i => ascCoeff_scale (ascEval p (pts i)) (lagrangeBasis pts i) k)

/-- Uniform coefficient norm bound on `monicFromRoots rs`: if every `r ∈ rs` has `normSq r ≤ R^2`,
then every coefficient has `normSq ≤ ((1 + R) ^ rs.length)^2`. -/
private theorem normSq_ascCoeff_monicFromRoots_le {R : Rational} (hR : 0 ≤ R) :
    ∀ (rs : List Canonical), (∀ r ∈ rs, normSq r ≤ R ^ 2) →
      ∀ k : Nat, normSq (ascCoeff (monicFromRoots rs) k) ≤ ((1 + R) ^ rs.length) ^ 2
  | [], _, k => by
      change normSq (ascCoeff (monicFromRoots []) k) ≤ ((1 + R) ^ 0) ^ 2
      rw [pow_zero]
      cases k with
      | zero =>
          change normSq (1 : Canonical) ≤ (1 : Rational) ^ 2
          rw [Norm.Basic.normSq_one]
          have h1 : (1 : Rational) ^ 2 = 1 := by ring0
          rw [h1]
      | succ _ =>
          change normSq (0 : Canonical) ≤ (1 : Rational) ^ 2
          rw [Norm.Basic.normSq_zero]
          decide +kernel
  | r :: rest, hmem, k => by
      have hr : normSq r ≤ R ^ 2 := hmem r (List.mem_cons_self ..)
      have hih := normSq_ascCoeff_monicFromRoots_le hR rest
        (fun x hx => hmem x (List.mem_cons_of_mem r hx))
      have hpowNN : 0 ≤ (1 + R) ^ rest.length :=
        rat_pow_nonneg (rat_add_nonneg (by decide +kernel) hR) rest.length
      cases k with
      | zero =>
          change normSq (ascCoeff (ascMulLinear r (monicFromRoots rest)) 0) ≤ ((1 + R) ^ (rest.length + 1)) ^ 2
          rw [ascCoeff_mulLinear_zero]
          have hneg : normSq (-r) ≤ R ^ 2 := by rw [Norm.Basic.normSq_neg]; exact hr
          have hmul := normSq_mul_le_sq hneg (hih 0)
          have hle : R * (1 + R) ^ rest.length ≤ (1 + R) ^ (rest.length + 1) := by
            rw [pow_succ]
            have h1 : R ≤ 1 + R := by
              have := Arithmetic.add_le_add_right_direct (by decide : (0 : Rational) ≤ 1) R
              have hL : (0 : Rational) + R = R := by ring0
              rw [hL] at this; exact this
            have hcomm : R * (1 + R) ^ rest.length = (1 + R) ^ rest.length * R := by
              generalize (1 + R) ^ rest.length = P; ring0
            rw [hcomm]
            exact Arithmetic.mul_le_mul_of_nonneg_left_direct h1 hpowNN
          exact hmul.trans (Arithmetic.pow_le_pow_direct
            (Arithmetic.mul_nonneg_direct hR hpowNN) hle 2)
      | succ k' =>
          change normSq (ascCoeff (ascMulLinear r (monicFromRoots rest)) (k' + 1)) ≤
            ((1 + R) ^ (rest.length + 1)) ^ 2
          rw [ascCoeff_mulLinear_succ]
          have hneg : normSq (-r) ≤ R ^ 2 := by rw [Norm.Basic.normSq_neg]; exact hr
          have hmul := normSq_mul_le_sq hneg (hih (k' + 1))
          have hadd := normSq_add_le_sq (hih k') hmul hpowNN (Arithmetic.mul_nonneg_direct hR hpowNN)
          have heq : (1 + R) ^ rest.length + R * (1 + R) ^ rest.length = (1 + R) ^ (rest.length + 1) := by
            rw [pow_succ]; generalize (1 + R) ^ rest.length = P; ring0
          rw [heq] at hadd
          exact hadd

/-- Uniform coefficient bound for Lagrange basis polynomials on separated points. -/
private theorem normSq_ascCoeff_lagrangeBasis_le {d : Nat} (pts : Fin d → Canonical)
    {R gap : Rational} (hR : 0 ≤ R) (hgap : 0 < gap)
    (hbound : ∀ i : Fin d, normSq (pts i) ≤ R ^ 2)
    (hsep : ∀ i j : Fin d, i ≠ j → gap ^ 2 ≤ normSq (pts i - pts j))
    (i : Fin d) (k : Nat) :
    normSq (ascCoeff (lagrangeBasis pts i) k) ≤ (((1 + R) * gap⁻¹) ^ (d - 1)) ^ 2 := by
  unfold lagrangeBasis
  rw [ascCoeff_scale]
  have hnum : normSq (ascCoeff (monicFromRoots (otherPts pts i)) k) ≤ ((1 + R) ^ (d - 1)) ^ 2 := by
    have h1 := normSq_ascCoeff_monicFromRoots_le hR (otherPts pts i) (fun w hw => by
      obtain ⟨j, _, hjEq⟩ := (mem_otherPts_iff pts i w).mp hw
      rw [← hjEq]; exact hbound j) k
    rw [length_otherPts] at h1
    exact h1
  have hden : (gap ^ (d - 1)) ^ 2 ≤ normSq (lagrangeDenom pts i) := by
    unfold lagrangeDenom
    rw [ascEval_monicFromRoots]
    have hprod : ∀ {n : Nat} (f : Fin n → Canonical), (∀ t, gap ^ 2 ≤ normSq (f t)) →
        (gap ^ n) ^ 2 ≤ normSq (finProd f) := by
      intro n; induction n with
      | zero =>
          intro _ _
          change (gap ^ 0) ^ 2 ≤ normSq (1 : Canonical)
          rw [pow_zero, Norm.Basic.normSq_one]
          have h1 : (1 : Rational) ^ 2 = 1 := by ring0
          rw [h1]
      | succ n ihn =>
          intro f hf
          change (gap ^ (n + 1)) ^ 2 ≤ normSq (f 0 * finProd (fun t => f t.succ))
          have hpow : gap ^ (n + 1) = gap ^ n * gap := pow_succ gap n
          have heq : (gap ^ (n + 1)) ^ 2 = gap ^ 2 * (gap ^ n) ^ 2 := by
            rw [hpow]; generalize gap ^ n = gn; ring0
          rw [Norm.Basic.normSq_mul, heq]
          exact Arithmetic.mul_le_mul_direct (hf 0) (ihn (fun t => f t.succ) (fun t => hf t.succ))
            (Arithmetic.sq_nonneg_direct (gap ^ n)) (Norm.Basic.normSq_nonneg (f 0))
    have h2 := hprod (fun idx => pts i - listGetFin (otherPts pts i) idx) (fun idx => by
      have hmem := listGetFin_mem (otherPts pts i) idx
      obtain ⟨j, hji, hjEq⟩ := (mem_otherPts_iff pts i _).mp hmem
      rw [← hjEq]
      exact hsep i j (fun h => hji h.symm))
    have hlenO : (otherPts pts i).length = d - 1 := length_otherPts pts i
    rw [← hlenO]
    exact h2
  have hinv := normSq_inv_le_sq (rat_pow_pos hgap (d - 1)) hden
  have hmul := normSq_mul_le_sq hinv hnum
  have hpowEq : (gap ^ (d - 1))⁻¹ * (1 + R) ^ (d - 1) = ((1 + R) * gap⁻¹) ^ (d - 1) := by
    have haux : ∀ n : Nat, (gap ^ n)⁻¹ * (1 + R) ^ n = ((1 + R) * gap⁻¹) ^ n := by
      intro n; induction n with
      | zero =>
          rw [pow_zero, pow_zero, pow_zero]
          have h1 : (1 : Rational)⁻¹ = 1 := by decide +kernel
          rw [h1]; ring0
      | succ n ihn =>
          have hinvMul : (gap ^ (n + 1))⁻¹ = (gap ^ n)⁻¹ * gap⁻¹ := by
            have hne1 : gap ^ (n + 1) ≠ 0 := pos_ne_zero (rat_pow_pos hgap (n + 1))
            have h1 : gap ^ (n + 1) * ((gap ^ n)⁻¹ * gap⁻¹) = 1 := by
              rw [pow_succ]
              have hre : (gap ^ n * gap) * ((gap ^ n)⁻¹ * gap⁻¹) =
                  (gap ^ n * (gap ^ n)⁻¹) * (gap * gap⁻¹) := by
                generalize gap ^ n = gn; generalize (gap ^ n)⁻¹ = gni; ring0
              rw [hre, Fraction.Field.mul_inv_cancel _ (pos_ne_zero (rat_pow_pos hgap n)),
                Fraction.Field.mul_inv_cancel _ (pos_ne_zero hgap)]
              ring0
            have h2 := congrArg ((gap ^ (n + 1))⁻¹ * ·) h1
            have hL : (gap ^ (n + 1))⁻¹ * (gap ^ (n + 1) * ((gap ^ n)⁻¹ * gap⁻¹)) =
                ((gap ^ (n + 1))⁻¹ * gap ^ (n + 1)) * ((gap ^ n)⁻¹ * gap⁻¹) := by
              generalize gap ^ (n + 1) = g1; generalize (gap ^ (n + 1))⁻¹ = g1i
              generalize (gap ^ n)⁻¹ = gni; ring0
            rw [hL, Fraction.Field.inv_mul_cancel _ hne1] at h2
            have hL2 : (1 : Rational) * ((gap ^ n)⁻¹ * gap⁻¹) = (gap ^ n)⁻¹ * gap⁻¹ := by
              generalize (gap ^ n)⁻¹ = gni; ring0
            have hR2 : (gap ^ (n + 1))⁻¹ * 1 = (gap ^ (n + 1))⁻¹ := by
              generalize (gap ^ (n + 1))⁻¹ = g1i; ring0
            rw [hL2, hR2] at h2
            exact h2.symm
          rw [hinvMul, pow_succ, pow_succ]
          have hre : ((gap ^ n)⁻¹ * gap⁻¹) * ((1 + R) ^ n * (1 + R)) =
              ((gap ^ n)⁻¹ * (1 + R) ^ n) * ((1 + R) * gap⁻¹) := by
            generalize (gap ^ n)⁻¹ = gni; generalize (1 + R) ^ n = rn; ring0
          rw [hre, ihn]
    exact haux (d - 1)
  rw [hpowEq] at hmul
  exact hmul

/-! ## Box-separation gaps and single-factor FTA approximate roots -/

private theorem box_separated_gap {B₁ B₂ : Box} (hsep : B₁.Separated B₂) :
    ∃ gap : Rational, 0 < gap ∧ ∀ z w : Canonical,
      B₁.Contains z → B₂.Contains w → gap ^ 2 ≤ normSq (z - w) := by
  rcases hsep with hL | hR | hB | hT
  · refine ⟨B₂.xLower - B₁.xUpper, ?_, fun z w hz hw => ?_⟩
    · have := Arithmetic.add_lt_add_right_direct hL (-B₁.xUpper)
      have h1 : B₁.xUpper + -B₁.xUpper = 0 := by ring0
      have h2 : B₂.xLower + -B₁.xUpper = B₂.xLower - B₁.xUpper := by ring0
      rw [h1, h2] at this; exact this
    · have hgapNN : 0 ≤ B₂.xLower - B₁.xUpper := by
        have := Arithmetic.add_le_add_right_direct hL.le (-B₁.xUpper)
        have h1 : B₁.xUpper + -B₁.xUpper = 0 := by ring0
        have h2 : B₂.xLower + -B₁.xUpper = B₂.xLower - B₁.xUpper := by ring0
        rw [h1, h2] at this; exact this
      have hdiff : B₂.xLower - B₁.xUpper ≤ w.re - z.re := by
        have h1 := Arithmetic.add_le_add_direct hw.1 (Arithmetic.neg_le_neg_direct hz.2.1)
        have hL1 : B₂.xLower + -B₁.xUpper = B₂.xLower - B₁.xUpper := by ring0
        have hR1 : w.re + -z.re = w.re - z.re := by ring0
        rw [hL1, hR1] at h1; exact h1
      have hsq := Arithmetic.pow_le_pow_direct hgapNN hdiff 2
      have hneg : (w.re - z.re) ^ 2 = (z.re - w.re) ^ 2 := by ring0
      rw [hneg] at hsq
      unfold normSq
      change (B₂.xLower - B₁.xUpper) ^ 2 ≤ (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2
      have hadd := Arithmetic.add_le_add_direct hsq (Arithmetic.sq_nonneg_direct (z.im - w.im))
      have h0 : (B₂.xLower - B₁.xUpper) ^ 2 + 0 = (B₂.xLower - B₁.xUpper) ^ 2 := by ring0
      rw [h0] at hadd; exact hadd
  · refine ⟨B₁.xLower - B₂.xUpper, ?_, fun z w hz hw => ?_⟩
    · have := Arithmetic.add_lt_add_right_direct hR (-B₂.xUpper)
      have h1 : B₂.xUpper + -B₂.xUpper = 0 := by ring0
      have h2 : B₁.xLower + -B₂.xUpper = B₁.xLower - B₂.xUpper := by ring0
      rw [h1, h2] at this; exact this
    · have hgapNN : 0 ≤ B₁.xLower - B₂.xUpper := by
        have := Arithmetic.add_le_add_right_direct hR.le (-B₂.xUpper)
        have h1 : B₂.xUpper + -B₂.xUpper = 0 := by ring0
        have h2 : B₁.xLower + -B₂.xUpper = B₁.xLower - B₂.xUpper := by ring0
        rw [h1, h2] at this; exact this
      have hdiff : B₁.xLower - B₂.xUpper ≤ z.re - w.re := by
        have h1 := Arithmetic.add_le_add_direct hz.1 (Arithmetic.neg_le_neg_direct hw.2.1)
        have hL1 : B₁.xLower + -B₂.xUpper = B₁.xLower - B₂.xUpper := by ring0
        have hR1 : z.re + -w.re = z.re - w.re := by ring0
        rw [hL1, hR1] at h1; exact h1
      have hsq := Arithmetic.pow_le_pow_direct hgapNN hdiff 2
      unfold normSq
      change (B₁.xLower - B₂.xUpper) ^ 2 ≤ (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2
      have hadd := Arithmetic.add_le_add_direct hsq (Arithmetic.sq_nonneg_direct (z.im - w.im))
      have h0 : (B₁.xLower - B₂.xUpper) ^ 2 + 0 = (B₁.xLower - B₂.xUpper) ^ 2 := by ring0
      rw [h0] at hadd; exact hadd
  · refine ⟨B₂.yLower - B₁.yUpper, ?_, fun z w hz hw => ?_⟩
    · have := Arithmetic.add_lt_add_right_direct hB (-B₁.yUpper)
      have h1 : B₁.yUpper + -B₁.yUpper = 0 := by ring0
      have h2 : B₂.yLower + -B₁.yUpper = B₂.yLower - B₁.yUpper := by ring0
      rw [h1, h2] at this; exact this
    · have hgapNN : 0 ≤ B₂.yLower - B₁.yUpper := by
        have := Arithmetic.add_le_add_right_direct hB.le (-B₁.yUpper)
        have h1 : B₁.yUpper + -B₁.yUpper = 0 := by ring0
        have h2 : B₂.yLower + -B₁.yUpper = B₂.yLower - B₁.yUpper := by ring0
        rw [h1, h2] at this; exact this
      have hdiff : B₂.yLower - B₁.yUpper ≤ w.im - z.im := by
        have h1 := Arithmetic.add_le_add_direct hw.2.2.1 (Arithmetic.neg_le_neg_direct hz.2.2.2)
        have hL1 : B₂.yLower + -B₁.yUpper = B₂.yLower - B₁.yUpper := by ring0
        have hR1 : w.im + -z.im = w.im - z.im := by ring0
        rw [hL1, hR1] at h1; exact h1
      have hsq := Arithmetic.pow_le_pow_direct hgapNN hdiff 2
      have hneg : (w.im - z.im) ^ 2 = (z.im - w.im) ^ 2 := by ring0
      rw [hneg] at hsq
      unfold normSq
      change (B₂.yLower - B₁.yUpper) ^ 2 ≤ (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2
      have hadd := Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct (z.re - w.re)) hsq
      have h0 : (0 : Rational) + (B₂.yLower - B₁.yUpper) ^ 2 = (B₂.yLower - B₁.yUpper) ^ 2 := by ring0
      rw [h0] at hadd; exact hadd
  · refine ⟨B₁.yLower - B₂.yUpper, ?_, fun z w hz hw => ?_⟩
    · have := Arithmetic.add_lt_add_right_direct hT (-B₂.yUpper)
      have h1 : B₂.yUpper + -B₂.yUpper = 0 := by ring0
      have h2 : B₁.yLower + -B₂.yUpper = B₁.yLower - B₂.yUpper := by ring0
      rw [h1, h2] at this; exact this
    · have hgapNN : 0 ≤ B₁.yLower - B₂.yUpper := by
        have := Arithmetic.add_le_add_right_direct hT.le (-B₂.yUpper)
        have h1 : B₂.yUpper + -B₂.yUpper = 0 := by ring0
        have h2 : B₁.yLower + -B₂.yUpper = B₁.yLower - B₂.yUpper := by ring0
        rw [h1, h2] at this; exact this
      have hdiff : B₁.yLower - B₂.yUpper ≤ z.im - w.im := by
        have h1 := Arithmetic.add_le_add_direct hz.2.2.1 (Arithmetic.neg_le_neg_direct hw.2.2.2)
        have hL1 : B₁.yLower + -B₂.yUpper = B₁.yLower - B₂.yUpper := by ring0
        have hR1 : z.im + -w.im = z.im - w.im := by ring0
        rw [hL1, hR1] at h1; exact h1
      have hsq := Arithmetic.pow_le_pow_direct hgapNN hdiff 2
      unfold normSq
      change (B₁.yLower - B₂.yUpper) ^ 2 ≤ (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2
      have hadd := Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct (z.re - w.re)) hsq
      have h0 : (0 : Rational) + (B₁.yLower - B₂.yUpper) ^ 2 = (B₁.yLower - B₂.yUpper) ^ 2 := by ring0
      rw [h0] at hadd; exact hadd

private theorem exists_box_family_bounds {d : Nat} (boxes : Fin d → Box)
    (hsep : ∀ i j : Fin d, i ≠ j → (boxes i).Separated (boxes j)) :
    ∃ R gap : Rational, 1 ≤ R ∧ 0 < gap ∧
      (∀ i : Fin d, (boxes i).normSqBound ≤ R ^ 2) ∧
      (∀ i j : Fin d, i ≠ j → ∀ z w : Canonical,
        (boxes i).Contains z → (boxes j).Contains w → gap ^ 2 ≤ normSq (z - w)) := by
  have hR : ∀ (n : Nat) (hn : n ≤ d),
      ∃ R : Rational, 1 ≤ R ∧ ∀ i : Fin d, i.val < n → (boxes i).normSqBound ≤ R ^ 2 := by
    intro n; induction n with
    | zero => intro _; exact ⟨1, Basic.le_refl 1, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
    | succ n ihn =>
        intro hn
        obtain ⟨R0, hR0, hPrev⟩ := ihn (Nat.le_trans (Nat.le_succ n) hn)
        let B := (boxes ⟨n, hn⟩).normSqBound + 1
        have hB : 1 ≤ B := by
          have := Arithmetic.add_le_add_right_direct (boxes ⟨n, hn⟩).normSqBound_nonneg (1 : Rational)
          have h0 : (0 : Rational) + 1 = 1 := by ring0
          rw [h0] at this; exact this
        let R := max R0 B
        have hR1 : 1 ≤ R := hR0.trans (Basic.le_max_left R0 B)
        refine ⟨R, hR1, fun i hi => ?_⟩
        cases Nat.decLt i.val n with
        | isTrue hlt =>
            exact (hPrev i hlt).trans (Arithmetic.pow_le_pow_direct
              ((by decide : (0 : Rational) ≤ 1).trans hR0) (Basic.le_max_left R0 B) 2)
        | isFalse hnlt =>
            have hiEq : i = ⟨n, hn⟩ := Fin.ext (by dsimp only; omega0)
            subst hiEq
            exact (rat_le_add_one_sq (boxes ⟨n, hn⟩).normSqBound_nonneg).trans
              (Arithmetic.pow_le_pow_direct ((by decide : (0 : Rational) ≤ 1).trans hB)
                (Basic.le_max_right R0 B) 2)
  obtain ⟨R, hR1, hRbound⟩ := hR d (Nat.le_refl d)
  have hG : ∀ (n : Nat) (hn : n ≤ d),
      ∃ gap : Rational, 0 < gap ∧ ∀ i j : Fin d, i.val < n → i ≠ j →
        ∀ z w : Canonical, (boxes i).Contains z → (boxes j).Contains w → gap ^ 2 ≤ normSq (z - w) := by
    intro n; induction n with
    | zero => intro _; exact ⟨1, by decide +kernel, fun _ _ h => False.elim (Nat.not_lt_zero _ h)⟩
    | succ n ihn =>
        intro hn
        obtain ⟨gPrev, hgPrevPos, hgPrev⟩ := ihn (Nat.le_trans (Nat.le_succ n) hn)
        have hrow : ∀ (m : Nat) (hm : m ≤ d),
            ∃ g : Rational, 0 < g ∧ ∀ j : Fin d, j.val < m → (⟨n, hn⟩ : Fin d) ≠ j →
              ∀ z w : Canonical, (boxes ⟨n, hn⟩).Contains z → (boxes j).Contains w →
                g ^ 2 ≤ normSq (z - w) := by
          intro m; induction m with
          | zero => intro _; exact ⟨1, by decide +kernel, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
          | succ m ihm =>
              intro hm
              obtain ⟨g0, hg0Pos, hg0⟩ := ihm (Nat.le_trans (Nat.le_succ m) hm)
              cases decEq (⟨n, hn⟩ : Fin d) ⟨m, hm⟩ with
              | isTrue heq =>
                  refine ⟨g0, hg0Pos, fun j hj hne => ?_⟩
                  cases Nat.decLt j.val m with
                  | isTrue hlt => exact hg0 j hlt hne
                  | isFalse hnlt =>
                      have hjEq : j = ⟨m, hm⟩ := Fin.ext (by dsimp only; omega0)
                      rw [hjEq] at hne; exact False.elim (hne heq)
              | isFalse hne0 =>
                  obtain ⟨g1, hg1Pos, hg1⟩ := box_separated_gap (hsep ⟨n, hn⟩ ⟨m, hm⟩ hne0)
                  obtain ⟨g, hgPos, hgLe0, hgLe1⟩ := min_pos_rat hg0Pos hg1Pos
                  refine ⟨g, hgPos, fun j hj hne z w hz hw => ?_⟩
                  cases Nat.decLt j.val m with
                  | isTrue hlt =>
                      exact (Arithmetic.pow_le_pow_direct hgPos.le hgLe0 2).trans (hg0 j hlt hne z w hz hw)
                  | isFalse hnlt =>
                      have hjEq : j = ⟨m, hm⟩ := Fin.ext (by dsimp only; omega0)
                      subst hjEq
                      exact (Arithmetic.pow_le_pow_direct hgPos.le hgLe1 2).trans (hg1 z w hz hw)
        obtain ⟨gRow, hgRowPos, hgRow⟩ := hrow d (Nat.le_refl d)
        obtain ⟨g, hgPos, hgLe1, hgLe2⟩ := min_pos_rat hgPrevPos hgRowPos
        refine ⟨g, hgPos, fun i j hi hij z w hz hw => ?_⟩
        cases Nat.decLt i.val n with
        | isTrue hlt =>
            exact (Arithmetic.pow_le_pow_direct hgPos.le hgLe1 2).trans (hgPrev i j hlt hij z w hz hw)
        | isFalse hnlt =>
            have hiEq : i = ⟨n, hn⟩ := Fin.ext (by dsimp only; omega0)
            subst hiEq
            exact (Arithmetic.pow_le_pow_direct hgPos.le hgLe2 2).trans (hgRow j j.isLt hij z w hz hw)
  obtain ⟨gap, hgapPos, hgapBound⟩ := hG d (Nat.le_refl d)
  exact ⟨R, gap, hR1, hgapPos, fun i => hRbound i i.isLt, fun i j hij => hgapBound i j i.isLt hij⟩

/-- Reverse of descending dense coefficients evaluates identically to `DensePolynomial.eval`. -/
private theorem ascEval_reverse_eq_eval (p : CoefficientPolynomial) (z : Canonical) :
    ascEval p.coeffs.reverse z = p.eval z := by
  have haux : ∀ (cs : List Canonical) (acc : Canonical),
      cs.foldl (fun a c => a * z + c) acc = acc * z ^ cs.length + ascEval cs.reverse z := by
    intro cs
    induction cs with
    | nil => intro acc; change acc = acc * 1 + 0; ring0
    | cons a rest ih =>
        intro acc
        change rest.foldl (fun v c => v * z + c) (acc * z + a) = _
        rw [ih (acc * z + a)]
        have hrev : (a :: rest).reverse = rest.reverse ++ [a] := Reverse.reverse_cons a rest
        have happ : ∀ (u : List Canonical) (c : Canonical),
            ascEval (u ++ [c]) z = ascEval u z + c * z ^ u.length := by
          intro u c; induction u with
          | nil => change c + z * 0 = 0 + c * 1; ring0
          | cons x xs ihu =>
              change x + z * ascEval (xs ++ [c]) z = (x + z * ascEval xs z) + c * z ^ (xs.length + 1)
              rw [ihu, pow_succ]; generalize z ^ xs.length = zn; ring0
        rw [hrev, happ, Reverse.length_reverse]
        change (acc * z + a) * z ^ rest.length + ascEval rest.reverse z =
          acc * z ^ (rest.length + 1) + (ascEval rest.reverse z + a * z ^ rest.length)
        rw [pow_succ]; generalize z ^ rest.length = zn; ring0
  change ascEval p.coeffs.reverse z = p.coeffs.foldl (fun a c => a * z + c) 0
  rw [haux p.coeffs 0]
  generalize z ^ p.coeffs.length = zn; ring0

private theorem ascCoeff_reverse_lead (p : CoefficientPolynomial)
    (hnorm : p.normalize = p) (hnz : p.isZero = false) :
    p.coeffs.reverse.length = p.natDegree + 1 ∧
    ascCoeff p.coeffs.reverse p.natDegree = p.leadingCoeff := by
  have hlen : p.coeffs.length = p.natDegree + 1 := by
    have hdeg := DensePolynomial.natDegree_add_one_eq_degreeCount hnz
    have hdc : p.degreeCount = p.normalize.coeffs.length := rfl
    rw [hnorm] at hdc
    omega0
  have hrevLen : p.coeffs.reverse.length = p.natDegree + 1 := by
    rw [Reverse.length_reverse]; exact hlen
  have hlead : ascCoeff p.coeffs.reverse p.natDegree = p.leadingCoeff := by
    cases hcs : p.coeffs with
    | nil =>
        rw [hcs] at hlen; cases hlen
    | cons a rest =>
        have hlenRest : rest.length = p.natDegree := by
          rw [hcs] at hlen; exact Nat.succ.inj hlen
        have hlc : p.leadingCoeff = a := by
          unfold DensePolynomial.leadingCoeff
          rw [hnorm, hcs]; rfl
        rw [hlc]
        have hrev : (a :: rest).reverse = rest.reverse ++ [a] := Reverse.reverse_cons a rest
        rw [hrev]
        have hlast : ∀ (u : List Canonical) (x : Canonical), ascCoeff (u ++ [x]) u.length = x := by
          intro u x; induction u with
          | nil => rfl
          | cons _ xs ihu => exact ihu
        have hlr : rest.reverse.length = p.natDegree := by
          rw [Reverse.length_reverse]; exact hlenRest
        rw [← hlr]; exact hlast rest.reverse a
  exact ⟨hrevLen, hlead⟩

/-- **Single squarefree factor FTA + Lagrange approximate roots theorem.** -/
private theorem exists_factor_approx_roots (f : Basic.Factor) :
    ∃ R : Rational, 1 ≤ R ∧ ∀ δ : Rational, 0 < δ →
      ∃ rs : List Canonical,
        rs.length = f.polynomial.natDegree ∧
        (∀ r ∈ rs, normSq r ≤ R ^ 2) ∧
        (∀ k : Nat, normSq (ascCoeff f.polynomial.coeffs.reverse k -
          f.polynomial.leadingCoeff * ascCoeff (monicFromRoots rs) k) ≤ δ ^ 2) ∧
        (∀ r ∈ rs, normSq (f.polynomial.eval r) ≤ δ ^ 2) := by
  have hrevSpec := ascCoeff_reverse_lead f.polynomial f.normalized f.nonzero
  let d := f.polynomial.natDegree
  cases hpos : FTA.Positive.Build.provePositive
      { squarefree := f.squarefree, degreePositive := f.degreePositive } with
  | linear exactRoot hdeg1 =>
      let r := exactRoot.point
      let R := normSq r + 1
      have hR1 : 1 ≤ R := by
        have := Arithmetic.add_le_add_right_direct (Norm.Basic.normSq_nonneg r) (1 : Rational)
        have h0 : (0 : Rational) + 1 = 1 := by ring0
        rw [h0] at this; exact this
      refine ⟨R, hR1, fun δ hδ => ⟨[r], by change 1 = d; exact hdeg1.symm, ?_, ?_, ?_⟩⟩
      · intro x hx
        cases mem_cons_iff.mp hx with
        | inl he => rw [he]; exact normSq_le_add_one_sq_local r
        | inr h0 => cases h0
      · intro k
        -- `f` has degree 1 and `f.eval r = 0`, so `f(X) = lead(f) * (X - r)` identically!
        have heq : ascCoeff f.polynomial.coeffs.reverse k =
            f.polynomial.leadingCoeff * ascCoeff (monicFromRoots [r]) k := by
          let diff := ascSub f.polynomial.coeffs.reverse (ascScale f.polynomial.leadingCoeff (monicFromRoots [r]))
          have hdeg0 : ∀ j : Nat, 1 ≤ j → ascCoeff diff j = 0 := by
            intro j hj
            unfold diff
            rw [ascCoeff_sub, ascCoeff_scale]
            cases Nat.decEq j 1 with
            | isTrue hj1 =>
                subst hj1
                have h1 : d = 1 := hdeg1
                rw [← h1, hrevSpec.2]
                have hm1 : ascCoeff (monicFromRoots [r]) 1 = 1 := lead_monicFromRoots [r]
                rw [h1, hm1]; ring0
            | isFalse hne =>
                have hge2 : 2 ≤ j := by omega0
                rw [ascCoeff_of_ge _ j (by rw [hrevSpec.1, hdeg1]; exact hge2),
                  ascCoeff_of_ge _ j (by rw [length_monicFromRoots]; change 2 ≤ j; exact hge2)]
                ring0
          have hval0 : ascEval diff r = 0 := by
            unfold diff
            rw [ascEval_sub, ascEval_reverse_eq_eval, exactRoot.root, ascEval_scale, ascEval_monicFromRoots]
            change 0 - f.polynomial.leadingCoeff * ((r - r) * 1) = 0
            ring0
          have hd0 := asc_zero_of_roots diff (fun _ : Fin 1 => r) hdeg0
            (fun a b hab => False.elim (hab (Fin.ext (by omega0)))) (fun _ => hval0) k
          unfold diff at hd0
          rw [ascCoeff_sub, ascCoeff_scale] at hd0
          have h1 := congrArg (· + f.polynomial.leadingCoeff * ascCoeff (monicFromRoots [r]) k) hd0
          have hL : ascCoeff f.polynomial.coeffs.reverse k -
              f.polynomial.leadingCoeff * ascCoeff (monicFromRoots [r]) k +
              f.polynomial.leadingCoeff * ascCoeff (monicFromRoots [r]) k =
              ascCoeff f.polynomial.coeffs.reverse k := by ring0
          have hR0 : (0 : Canonical) + f.polynomial.leadingCoeff * ascCoeff (monicFromRoots [r]) k =
              f.polynomial.leadingCoeff * ascCoeff (monicFromRoots [r]) k := by ring0
          rw [hL, hR0] at h1; exact h1
        rw [heq]
        have h0 : f.polynomial.leadingCoeff * ascCoeff (monicFromRoots [r]) k -
            f.polynomial.leadingCoeff * ascCoeff (monicFromRoots [r]) k = 0 := by ring0
        rw [h0, Norm.Basic.normSq_zero]
        exact Arithmetic.sq_nonneg_direct δ
      · intro x hx
        cases mem_cons_iff.mp hx with
        | inl he =>
            rw [he, exactRoot.root, Norm.Basic.normSq_zero]
            exact Arithmetic.sq_nonneg_direct δ
        | inr h0 => cases h0
  | higher boxResult hdeg2 =>
      let tracks : Fin d → Track.Basic.WindingOneTrack f.polynomial _ :=
        fun i => boxResult.isolation.trackAt i
      obtain ⟨R, gap, hR1, hgapPos, hRbound, hgapBound⟩ :=
        exists_box_family_bounds (fun i : Fin d => (tracks i).initial.box)
          (fun i j hij => boxResult.isolation.trackAt_pairwiseSeparated i j hij)
      have hRnn : 0 ≤ R := (by decide : (0 : Rational) ≤ 1).trans hR1
      let L : Rational := ((1 + R) * gap⁻¹) ^ (d - 1)
      have hLpos : 0 < L :=
        rat_pow_pos (Arithmetic.mul_pos_direct
          (rat_lt_of_lt_of_le (by decide : (0 : Rational) < 1)
            (by
              have := rat_add_le_add_left hRnn (1 : Rational)
              have h0 : (1 : Rational) + 0 = 1 := by ring0
              rw [h0] at this; exact this))
          (Fraction.Order.Field.inv_pos_direct hgapPos)) (d - 1)
      let denom : Rational := (d : Rational) * L + 1
      have hdLnn : 0 ≤ (d : Rational) * L := Arithmetic.mul_nonneg_direct (natCast_nonneg d) hLpos.le
      have hdenomPos : 0 < denom := rat_add_one_pos hdLnn
      refine ⟨R, hR1, fun δ hδ => ?_⟩
      let epsRes : Rational := δ / denom
      have hepsResPos : 0 < epsRes := rat_div_pos hδ hdenomPos
      have htauPos : 0 < epsRes ^ 2 := by
        rw [rat_sq_eq_mul epsRes]; exact Arithmetic.mul_pos_direct hepsResPos hepsResPos
      let amb := Polynomial.Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox f.polynomial
      let rad := Polynomial.Dense.Gaussian.Bounds.Box.Residual.Radius.residualRefinementRadius
        f.polynomial amb (epsRes ^ 2)
      have hradPos := Polynomial.Dense.Gaussian.Bounds.Box.Residual.Radius.residualRefinementRadius_pos
        f.polynomial amb htauPos
      let pts : Fin d → Canonical := fun i =>
        ((tracks i).refine (tracks i).initial rad hradPos).box.anchor
      have hptsBox : ∀ i : Fin d, (tracks i).initial.box.Contains (pts i) := fun i =>
        Box.Refines.contains ((tracks i).nested (tracks i).initial rad hradPos)
          (Box.contains_anchor _)
      have hptsBound : ∀ i : Fin d, normSq (pts i) ≤ R ^ 2 := fun i =>
        (Box.normSq_le_normSqBound (hptsBox i)).trans (hRbound i)
      have hptsSep : ∀ i j : Fin d, i ≠ j → gap ^ 2 ≤ normSq (pts i - pts j) := fun i j hij =>
        hgapBound i j hij (pts i) (pts j) (hptsBox i) (hptsBox j)
      have hptsDist : ∀ i j : Fin d, i ≠ j → pts i ≠ pts j := by
        intro i j hij heq
        have hle := hptsSep i j hij
        rw [heq] at hle
        have h0 : pts j - pts j = 0 := by ring0
        rw [h0, Norm.Basic.normSq_zero] at hle
        have hpos : 0 < gap ^ 2 := by
          have heq2 : gap ^ 2 = gap * gap := by ring0
          rw [heq2]; exact Arithmetic.mul_pos_direct hgapPos hgapPos
        exact rat_not_lt_of_ge hle hpos
      have hptsRes : ∀ i : Fin d, normSq (f.polynomial.eval (pts i)) ≤ epsRes ^ 2 := fun i =>
        Track.Residual.refined_anchor_residual_le f.degreePositive (tracks i) (tracks i).initial htauPos
      let rs : List Canonical := list_ofFn pts
      have hrsLen : rs.length = d := length_list_ofFn pts
      refine ⟨rs, hrsLen, ?_, ?_, ?_⟩
      · intro r hr
        have hex : ∀ {n : Nat} (g : Fin n → Canonical) (x : Canonical),
            x ∈ list_ofFn g → ∃ i : Fin n, g i = x := by
          intro n; induction n with
          | zero => intro _ _ h; cases h
          | succ n ihn =>
              intro g x h
              cases mem_cons_iff.mp h with
              | inl he => exact ⟨0, he.symm⟩
              | inr htail =>
                  obtain ⟨j, hj⟩ := ihn (fun k => g k.succ) x htail
                  exact ⟨j.succ, hj⟩
        obtain ⟨i, hi⟩ := hex pts r hr
        rw [← hi]; exact hptsBound i
      · intro k
        let diff := ascSub f.polynomial.coeffs.reverse
          (ascScale f.polynomial.leadingCoeff (monicFromRoots rs))
        have hdiffDeg : ∀ j : Nat, d ≤ j → ascCoeff diff j = 0 := by
          intro j hj
          unfold diff
          rw [ascCoeff_sub, ascCoeff_scale]
          cases Nat.decEq j d with
          | isTrue hjd =>
              subst hjd
              rw [hrevSpec.2]
              have hm : ascCoeff (monicFromRoots rs) d = 1 := by
                rw [← hrsLen]; exact lead_monicFromRoots rs
              rw [hm]; ring0
          | isFalse hne =>
              have hge : d + 1 ≤ j := by omega0
              rw [ascCoeff_of_ge _ j (by rw [hrevSpec.1]; exact hge),
                ascCoeff_of_ge _ j (by rw [length_monicFromRoots, hrsLen]; exact hge)]
              ring0
        have hlag := lagrange_coeff_eq diff pts hdiffDeg hptsDist k
        have hevalDiff : ∀ i : Fin d, ascEval diff (pts i) = f.polynomial.eval (pts i) := by
          intro i
          unfold diff
          rw [ascEval_sub, ascEval_reverse_eq_eval, ascEval_scale, ascEval_monicFromRoots]
          have hprod0 : finProd (fun idx : Fin rs.length => pts i - listGetFin rs idx) = 0 := by
            let idx : Fin rs.length := ⟨i.val, by rw [hrsLen]; exact i.isLt⟩
            apply finProd_zero_of_exists _ idx
            have hget : listGetFin rs idx = pts i := listGetFin_ofFn pts idx
            rw [hget]; ring0
          rw [hprod0]; ring0
        have hterm : ∀ i : Fin d,
            normSq (ascEval diff (pts i) * ascCoeff (lagrangeBasis pts i) k) ≤ (epsRes * L) ^ 2 := by
          intro i
          rw [hevalDiff i]
          exact normSq_mul_le_sq (hptsRes i)
            (normSq_ascCoeff_lagrangeBasis_le pts hRnn hgapPos hptsBound hptsSep i k)
        have hsumBound := normSq_finSum_le
          (fun i : Fin d => ascEval diff (pts i) * ascCoeff (lagrangeBasis pts i) k)
          (Arithmetic.mul_nonneg_direct hepsResPos.le hLpos.le) hterm
        have hdiffEq : ascCoeff diff k =
            ascCoeff f.polynomial.coeffs.reverse k - f.polynomial.leadingCoeff * ascCoeff (monicFromRoots rs) k := by
          unfold diff; rw [ascCoeff_sub, ascCoeff_scale]
        rw [← hdiffEq, hlag]
        have hscale : (d : Rational) * (epsRes * L) ≤ δ := by
          have hassoc : ∀ x y z : Rational, x * (y * z) = (x * z) * y := fun x y z => by ring0
          rw [hassoc (d : Rational) epsRes L]
          exact rat_mul_div_add_one_le hdLnn hδ
        exact hsumBound.trans (Arithmetic.pow_le_pow_direct
          (Arithmetic.mul_nonneg_direct (natCast_nonneg d) (Arithmetic.mul_nonneg_direct hepsResPos.le hLpos.le))
          hscale 2)
      · intro r hr
        have hex : ∀ {n : Nat} (g : Fin n → Canonical) (x : Canonical),
            x ∈ list_ofFn g → ∃ i : Fin n, g i = x := by
          intro n; induction n with
          | zero => intro _ _ h; cases h
          | succ n ihn =>
              intro g x h
              cases mem_cons_iff.mp h with
              | inl he => exact ⟨0, he.symm⟩
              | inr htail =>
                  obtain ⟨j, hj⟩ := ihn (fun k => g k.succ) x htail
                  exact ⟨j.succ, hj⟩
        obtain ⟨i, hi⟩ := hex pts r hr
        rw [← hi]
        have hle : epsRes ≤ δ := rat_div_add_one_le hdLnn hδ
        exact (hptsRes i).trans (Arithmetic.pow_le_pow_direct hepsResPos.le hle 2)

/-! ## Product of factors and general-polynomial FTA approximate roots -/

/-- Uniform bound on `ascEval p z` for `normSq z ≤ R^2`. -/
private theorem exists_ascEval_bound (p : List Canonical) {R : Rational} (hR : 1 ≤ R) :
    ∃ M : Rational, 1 ≤ M ∧ ∀ z : Canonical, normSq z ≤ R ^ 2 → normSq (ascEval p z) ≤ M ^ 2 := by
  induction p with
  | nil =>
      refine ⟨1, Basic.le_refl 1, fun _ _ => ?_⟩
      change normSq (0 : Canonical) ≤ (1 : Rational) ^ 2
      rw [Norm.Basic.normSq_zero]; decide +kernel
  | cons a rest ih =>
      obtain ⟨M0, hM0, hrest⟩ := ih
      let A := normSq a + 1
      have hA : 1 ≤ A := by
        have := Arithmetic.add_le_add_right_direct (Norm.Basic.normSq_nonneg a) (1 : Rational)
        have h0 : (0 : Rational) + 1 = 1 := by ring0
        rw [h0] at this; exact this
      let M := A + R * M0
      have hRnn : 0 ≤ R := (by decide : (0 : Rational) ≤ 1).trans hR
      have hM0nn : 0 ≤ M0 := (by decide : (0 : Rational) ≤ 1).trans hM0
      have hM1 : 1 ≤ M := by
        have hRM : 0 ≤ R * M0 := Arithmetic.mul_nonneg_direct hRnn hM0nn
        have := Arithmetic.add_le_add_direct hA hRM
        have hL : (1 : Rational) + 0 = 1 := by ring0
        rw [hL] at this; exact this
      refine ⟨M, hM1, fun z hz => ?_⟩
      change normSq (a + z * ascEval rest z) ≤ (A + R * M0) ^ 2
      exact normSq_add_le_sq (normSq_le_add_one_sq_local a)
        (normSq_mul_le_sq hz (hrest z hz))
        ((by decide : (0 : Rational) ≤ 1).trans hA)
        (Arithmetic.mul_nonneg_direct hRnn hM0nn)

/-- Uniform coefficient-closeness bound for `ascMul`: if `p ≈ p'` and `q ≈ q'`, then `p * q ≈ p' * q'`. -/
private theorem normSq_ascCoeff_mul_sub_le (p p' q q' : List Canonical) {Mp Mq' δp δq : Rational}
    (hMp : 0 ≤ Mp) (hMq' : 0 ≤ Mq') (hδp : 0 ≤ δp) (hδq : 0 ≤ δq)
    (hpB : ∀ k, normSq (ascCoeff p k) ≤ Mp ^ 2)
    (hq'B : ∀ k, normSq (ascCoeff q' k) ≤ Mq' ^ 2)
    (hpC : ∀ k, normSq (ascCoeff p k - ascCoeff p' k) ≤ δp ^ 2)
    (hqC : ∀ k, normSq (ascCoeff q k - ascCoeff q' k) ≤ δq ^ 2)
    (k : Nat) :
    normSq (ascCoeff (ascMul p q) k - ascCoeff (ascMul p' q') k) ≤
      (((natMax p.length p'.length : Nat) : Rational) * (Mp * δq + δp * Mq')) ^ 2 := by
  have hmulCoeff : ∀ (u v : List Canonical) (j : Nat),
      ascCoeff (ascMul u v) j =
        finSum (fun i : Fin u.length =>
          if i.val ≤ j then ascCoeff u i.val * ascCoeff v (j - i.val) else 0) := by
    intro u; induction u with
    | nil => intro _ _; rfl
    | cons a as ihu =>
        intro v j
        change ascCoeff (ascAdd (ascScale a v) (0 :: ascMul as v)) j =
          (if 0 ≤ j then a * ascCoeff v (j - 0) else 0) +
            finSum (fun t : Fin as.length =>
              if t.val + 1 ≤ j then ascCoeff as t.val * ascCoeff v (j - (t.val + 1)) else 0)
        rw [ascCoeff_add, ascCoeff_scale, ite_eq_left (Nat.zero_le j), Nat.sub_zero]
        cases j with
        | zero =>
            change a * ascCoeff v 0 + 0 = a * ascCoeff v 0 + finSum (fun t : Fin as.length =>
              if t.val + 1 ≤ 0 then ascCoeff as t.val * ascCoeff v (0 - (t.val + 1)) else 0)
            have h0 : ∀ {n : Nat} (f : Fin n → Canonical), (∀ i, f i = 0) → finSum f = 0 := by
              intro n; induction n with
              | zero => intro _ _; rfl
              | succ n ihn =>
                  intro f hf; change f 0 + finSum (fun r => f r.succ) = 0
                  rw [hf 0, ihn (fun r => f r.succ) (fun r => hf r.succ)]; ring0
            rw [h0 _ (fun t => ite_eq_right (by omega0))]
        | succ j' =>
            change a * ascCoeff v (j' + 1) + ascCoeff (ascMul as v) j' = _
            rw [ihu v j']
            congr 1
            apply finSum_congr
            intro t
            cases Nat.decLe t.val j' with
            | isTrue hle =>
                have hle1 : t.val + 1 ≤ j' + 1 := Nat.succ_le_succ hle
                rw [ite_eq_left hle, ite_eq_left hle1, Nat.succ_sub_succ]
            | isFalse hnle =>
                have hnle1 : ¬ (t.val + 1 ≤ j' + 1) := fun h => hnle (Nat.le_of_succ_le_succ h)
                rw [ite_eq_right hnle, ite_eq_right hnle1]
  let N := natMax p.length p'.length
  have hpad : ∀ (u v : List Canonical) (hu : u.length ≤ N),
      ascCoeff (ascMul u v) k =
        finSum (fun i : Fin N =>
          if i.val ≤ k then ascCoeff u i.val * ascCoeff v (k - i.val) else 0) := by
    intro u v hu
    rw [hmulCoeff u v k]
    have hsplit : ∀ (m n : Nat) (hmn : m ≤ n) (f : Nat → Canonical),
        (∀ idx, m ≤ idx → f idx = 0) →
        finSum (fun i : Fin m => f i.val) = finSum (fun i : Fin n => f i.val) := by
      intro m; induction m with
      | zero =>
          intro n _ f hf
          have h0 : ∀ {t : Nat} (g : Fin t → Canonical), (∀ i, g i = 0) → finSum g = 0 := by
            intro t; induction t with
            | zero => intro _ _; rfl
            | succ t iht =>
                intro g hg; change g 0 + finSum (fun r => g r.succ) = 0
                rw [hg 0, iht (fun r => g r.succ) (fun r => hg r.succ)]; ring0
          exact (h0 _ (fun i => hf i.val (Nat.zero_le _))).symm
      | succ m ihm =>
          intro n hmn f hf
          cases n with
          | zero => cases hmn
          | succ n =>
              change f 0 + finSum (fun j : Fin m => f (j.val + 1)) =
                f 0 + finSum (fun j : Fin n => f (j.val + 1))
              rw [ihm n (Nat.le_of_succ_le_succ hmn) (fun idx => f (idx + 1))
                (fun idx hidx => hf (idx + 1) (Nat.succ_le_succ hidx))]
    exact hsplit u.length N hu (fun idx => if idx ≤ k then ascCoeff u idx * ascCoeff v (k - idx) else 0)
      (fun idx hidx => by
        rw [ascCoeff_of_ge u idx hidx]
        cases Nat.decLe idx k with
        | isTrue h => rw [ite_eq_left h]; ring0
        | isFalse h => rw [ite_eq_right h])
  rw [hpad p q (natMax_le_left p.length p'.length), hpad p' q' (natMax_le_right p.length p'.length)]
  have hsubSum : ∀ {n : Nat} (f g : Fin n → Canonical),
      finSum f - finSum g = finSum (fun i => f i - g i) := by
    intro n; induction n with
    | zero => intro _ _; change (0 : Canonical) - 0 = 0; ring0
    | succ n ihn =>
        intro f g
        change (f 0 + finSum (fun j => f j.succ)) - (g 0 + finSum (fun j => g j.succ)) =
          (f 0 - g 0) + finSum (fun j => f j.succ - g j.succ)
        rw [← ihn (fun j => f j.succ) (fun j => g j.succ)]; ring0
  rw [hsubSum]
  apply normSq_finSum_le
  · exact rat_add_nonneg (Arithmetic.mul_nonneg_direct hMp hδq)
      (Arithmetic.mul_nonneg_direct hδp hMq')
  · intro i
    cases Nat.decLe i.val k with
    | isFalse hnle =>
        rw [ite_eq_right hnle, ite_eq_right hnle]
        have h0 : (0 : Canonical) - 0 = 0 := by ring0
        rw [h0, Norm.Basic.normSq_zero]
        exact Arithmetic.sq_nonneg_direct _
    | isTrue hle =>
        rw [ite_eq_left hle, ite_eq_left hle]
        have hdecomp : ascCoeff p i.val * ascCoeff q (k - i.val) -
              ascCoeff p' i.val * ascCoeff q' (k - i.val) =
            ascCoeff p i.val * (ascCoeff q (k - i.val) - ascCoeff q' (k - i.val)) +
              (ascCoeff p i.val - ascCoeff p' i.val) * ascCoeff q' (k - i.val) := by ring0
        rw [hdecomp]
        exact normSq_add_le_sq
          (normSq_mul_le_sq (hpB i.val) (hqC (k - i.val)))
          (normSq_mul_le_sq (hpC i.val) (hq'B (k - i.val)))
          (Arithmetic.mul_nonneg_direct hMp hδq)
          (Arithmetic.mul_nonneg_direct hδp hMq')

private theorem exists_ascCoeff_bound (p : List Canonical) :
    ∃ M : Rational, 1 ≤ M ∧ ∀ k : Nat, normSq (ascCoeff p k) ≤ M ^ 2 := by
  induction p with
  | nil =>
      refine ⟨1, Basic.le_refl 1, fun _ => ?_⟩
      change normSq (0 : Canonical) ≤ (1 : Rational) ^ 2
      rw [Norm.Basic.normSq_zero]; decide +kernel
  | cons a rest ih =>
      obtain ⟨M0, hM0, hrest⟩ := ih
      let A := normSq a + 1
      have hA : 1 ≤ A := by
        have := Arithmetic.add_le_add_right_direct (Norm.Basic.normSq_nonneg a) (1 : Rational)
        have h0 : (0 : Rational) + 1 = 1 := by ring0
        rw [h0] at this; exact this
      let M := max A M0
      refine ⟨M, hA.trans (Basic.le_max_left A M0), fun k => ?_⟩
      cases k with
      | zero =>
          exact (normSq_le_add_one_sq_local a).trans
            (Arithmetic.pow_le_pow_direct ((by decide : (0 : Rational) ≤ 1).trans hA)
              (Basic.le_max_left A M0) 2)
      | succ k' =>
          exact (hrest k').trans
            (Arithmetic.pow_le_pow_direct ((by decide : (0 : Rational) ≤ 1).trans hM0)
              (Basic.le_max_right A M0) 2)

/-- Approximate roots for a finite product of squarefree factors. -/
private theorem exists_factorProduct_approx_roots :
    ∀ factors : List Basic.Factor,
      ∃ R : Rational, 1 ≤ R ∧ ∀ δ : Rational, 0 < δ →
        ∃ (lead : Canonical) (rs : List Canonical),
          rs.length = (factors.map fun f => f.polynomial.natDegree).sum ∧
          (∀ r ∈ rs, normSq r ≤ R ^ 2) ∧
          (∀ k : Nat, normSq (ascCoeff (Basic.factorProduct factors).coeffs.reverse k -
            lead * ascCoeff (monicFromRoots rs) k) ≤ δ ^ 2) ∧
          (∀ r ∈ rs, normSq ((Basic.factorProduct factors).eval r) ≤ δ ^ 2)
  | [] => by
      refine ⟨1, Basic.le_refl 1, fun δ hδ => ⟨1, [], rfl, (fun _ h => by cases h), ?_, (fun _ h => by cases h)⟩⟩
      intro k
      have heq : ascCoeff (Basic.factorProduct []).coeffs.reverse k = 1 * ascCoeff (monicFromRoots []) k := by
        cases k with
        | zero => change (1 : Canonical) = 1 * 1; ring0
        | succ _ => change (0 : Canonical) = 1 * 0; ring0
      rw [heq]
      have h0 : (1 : Canonical) * ascCoeff (monicFromRoots []) k - 1 * ascCoeff (monicFromRoots []) k = 0 := by ring0
      rw [h0, Norm.Basic.normSq_zero]
      exact Arithmetic.sq_nonneg_direct δ
  | f :: rest => by
      obtain ⟨R1, hR1, hf⟩ := exists_factor_approx_roots f
      obtain ⟨R2, hR2, hrest⟩ := exists_factorProduct_approx_roots rest
      let R := max R1 R2
      have hRge1 : 1 ≤ R := hR1.trans (Basic.le_max_left R1 R2)
      have hRnn : 0 ≤ R := (by decide : (0 : Rational) ≤ 1).trans hRge1
      let P1 := f.polynomial.coeffs.reverse
      let P2 := (Basic.factorProduct rest).coeffs.reverse
      obtain ⟨Mp, hMp, hMpB⟩ := exists_ascCoeff_bound P1
      obtain ⟨Mq, hMq, hMqB⟩ := exists_ascCoeff_bound P2
      obtain ⟨Ev1, hEv1, hEv1B⟩ := exists_ascEval_bound P1 hRge1
      obtain ⟨Ev2, hEv2, hEv2B⟩ := exists_ascEval_bound P2 hRge1
      let d1 := f.polynomial.natDegree
      let d2 := (rest.map fun g => g.polynomial.natDegree).sum
      let Nlen : Nat := natMax P1.length (d1 + 1)
      let c1 : Rational := normSq f.polynomial.leadingCoeff + 1
      let cB : Rational := (Nlen : Rational) * (Mp + Mq + 1) + Ev1 + Ev2 + 1
      have hMpnn : 0 ≤ Mp := (by decide : (0 : Rational) ≤ 1).trans hMp
      have hMqnn : 0 ≤ Mq := (by decide : (0 : Rational) ≤ 1).trans hMq
      have hEv1nn : 0 ≤ Ev1 := (by decide : (0 : Rational) ≤ 1).trans hEv1
      have hEv2nn : 0 ≤ Ev2 := (by decide : (0 : Rational) ≤ 1).trans hEv2
      have hcBpos : 0 < cB := by
        have hnn1 : 0 ≤ (Nlen : Rational) * (Mp + Mq + 1) :=
          Arithmetic.mul_nonneg_direct (natCast_nonneg Nlen)
            (rat_add_nonneg (rat_add_nonneg hMpnn hMqnn) (by decide +kernel))
        have hnn : 0 ≤ (Nlen : Rational) * (Mp + Mq + 1) + Ev1 + Ev2 :=
          rat_add_nonneg (rat_add_nonneg hnn1 hEv1nn) hEv2nn
        have h1 : (0 : Rational) < (0 : Rational) + 1 := by decide +kernel
        exact rat_lt_of_lt_of_le h1 (Arithmetic.add_le_add_right_direct hnn 1)
      refine ⟨R, hRge1, fun δ hδ => ?_⟩
      -- Pick `δsub > 0` small enough that both coefficient closeness AND evaluation closeness hold!
      obtain ⟨δsub, hδsubPos, hδsubLeDiv, hδsubLe1⟩ :=
        min_pos_rat (rat_div_pos hδ hcBpos) (by decide : (0 : Rational) < 1)
      obtain ⟨rs1, hrs1Len, hrs1R, hrs1Coeff, hrs1Eval⟩ := hf δsub hδsubPos
      obtain ⟨lead2, rs2, hrs2Len, hrs2R, hrs2Coeff, hrs2Eval⟩ := hrest δsub hδsubPos
      let lead := f.polynomial.leadingCoeff * lead2
      let rs := rs1 ++ rs2
      refine ⟨lead, rs, ?_, ?_, ?_, ?_⟩
      · unfold rs
        rw [length_append_exact, hrs1Len, hrs2Len]; rfl
      · intro r hr
        cases mem_append_iff.mp hr with
        | inl h1 =>
            exact (hrs1R r h1).trans (Arithmetic.pow_le_pow_direct
              ((by decide : (0 : Rational) ≤ 1).trans hR1) (Basic.le_max_left R1 R2) 2)
        | inr h2 =>
            exact (hrs2R r h2).trans (Arithmetic.pow_le_pow_direct
              ((by decide : (0 : Rational) ≤ 1).trans hR2) (Basic.le_max_right R1 R2) 2)
      · intro k
        -- Relate `(f * factorProduct rest).coeffs.reverse` to `ascMul P1 P2`,
        -- and `lead * monicFromRoots (rs1 ++ rs2)` to `ascMul (lead1 * monic rs1) (lead2 * monic rs2)`.
        have hLHS : ascCoeff (Basic.factorProduct (f :: rest)).coeffs.reverse k =
            ascCoeff (ascMul P1 P2) k := by
          apply ascCoeff_eq_of_eval_eq
          intro z
          rw [ascEval_reverse_eq_eval, ascEval_mul, ascEval_reverse_eq_eval, ascEval_reverse_eq_eval]
          exact DensePolynomial.eval_mul f.polynomial (Basic.factorProduct rest) z
        let Q1 := ascScale f.polynomial.leadingCoeff (monicFromRoots rs1)
        let Q2 := ascScale lead2 (monicFromRoots rs2)
        have hRHS : lead * ascCoeff (monicFromRoots rs) k = ascCoeff (ascMul Q1 Q2) k := by
          rw [← ascCoeff_scale]
          apply ascCoeff_eq_of_eval_eq
          intro z
          rw [ascEval_scale, ascEval_mul, ascEval_scale, ascEval_scale,
            ascEval_monicFromRoots, ascEval_monicFromRoots, ascEval_monicFromRoots]
          have hprodApp : ∀ (u v : List Canonical),
              finProd (fun i : Fin (u ++ v).length => z - listGetFin (u ++ v) i) =
                finProd (fun i : Fin u.length => z - listGetFin u i) *
                  finProd (fun i : Fin v.length => z - listGetFin v i) := by
            intro u v; induction u with
            | nil =>
                change finProd (fun i : Fin v.length => z - listGetFin v i) =
                  1 * finProd (fun i : Fin v.length => z - listGetFin v i)
                ring0
            | cons a as ihu =>
                change (z - a) * finProd (fun j : Fin (as ++ v).length => z - listGetFin (as ++ v) j) =
                  ((z - a) * finProd (fun j : Fin as.length => z - listGetFin as j)) *
                    finProd (fun j : Fin v.length => z - listGetFin v j)
                rw [ihu]; ring0
          unfold rs lead
          rw [hprodApp rs1 rs2]; ring0
        rw [hLHS, hRHS]
        have hQ2bound : ∀ j : Nat, normSq (ascCoeff Q2 j) ≤ (Mq + 1) ^ 2 := by
          intro j
          have heq : ascCoeff Q2 j = ascCoeff P2 j - (ascCoeff P2 j - ascCoeff Q2 j) := by ring0
          rw [heq]
          have hsub : normSq (ascCoeff P2 j - ascCoeff Q2 j) ≤ (1 : Rational) ^ 2 := by
            unfold Q2; rw [ascCoeff_scale]
            exact (hrs2Coeff j).trans (Arithmetic.pow_le_pow_direct hδsubPos.le hδsubLe1 2)
          exact normSq_sub_le_sq (hMqB j) hsub hMqnn (by decide +kernel)
        have hmulBound := normSq_ascCoeff_mul_sub_le P1 Q1 P2 Q2 hMpnn
          (rat_add_nonneg hMqnn (by decide +kernel))
          hδsubPos.le hδsubPos.le hMpB hQ2bound
          (fun j => by unfold Q1; rw [ascCoeff_scale]; exact hrs1Coeff j)
          (fun j => by unfold Q2; rw [ascCoeff_scale]; exact hrs2Coeff j) k
        have hlenEq : natMax P1.length Q1.length = Nlen := by
          unfold Q1 Nlen d1
          rw [length_ascScale, length_monicFromRoots, hrs1Len]
        rw [hlenEq] at hmulBound
        have hleDelta : ((Nlen : Rational) * (Mp * δsub + δsub * (Mq + 1))) ≤ δ := by
          have hre : (Nlen : Rational) * (Mp * δsub + δsub * (Mq + 1)) =
              δsub * ((Nlen : Rational) * (Mp + Mq + 1)) := by ring0
          rw [hre]
          have h1 : (Nlen : Rational) * (Mp + Mq + 1) ≤ cB := by
            have hnn : 0 ≤ Ev1 + Ev2 + 1 :=
              rat_add_nonneg (rat_add_nonneg hEv1nn hEv2nn) (by decide +kernel)
            have := rat_add_le_add_left hnn ((Nlen : Rational) * (Mp + Mq + 1))
            have hL0 : (Nlen : Rational) * (Mp + Mq + 1) + 0 = (Nlen : Rational) * (Mp + Mq + 1) := by ring0
            have hR0 : (Nlen : Rational) * (Mp + Mq + 1) + (Ev1 + Ev2 + 1) = cB := by unfold cB; ring0
            rw [hL0, hR0] at this; exact this
          have h2 : δsub * ((Nlen : Rational) * (Mp + Mq + 1)) ≤ (δ / cB) * cB :=
            Arithmetic.mul_le_mul_direct hδsubLeDiv h1
              (Arithmetic.mul_nonneg_direct (natCast_nonneg Nlen)
                (rat_add_nonneg (rat_add_nonneg hMpnn hMqnn) (by decide +kernel)))
              (rat_div_pos hδ hcBpos).le
          have h3 : (δ / cB) * cB = δ := by
            rw [Fraction.Field.div_eq_mul_inv_direct]
            have ha : δ * cB⁻¹ * cB = δ * (cB⁻¹ * cB) := by ring0
            rw [ha, Fraction.Field.inv_mul_cancel _ (pos_ne_zero hcBpos)]; ring0
          rw [h3] at h2; exact h2
        exact hmulBound.trans (Arithmetic.pow_le_pow_direct
          (Arithmetic.mul_nonneg_direct (natCast_nonneg Nlen)
            (rat_add_nonneg (Arithmetic.mul_nonneg_direct hMpnn hδsubPos.le)
              (Arithmetic.mul_nonneg_direct hδsubPos.le
                (rat_add_nonneg hMqnn (by decide +kernel)))))
          hleDelta 2)
      · intro r hr
        change normSq ((f.polynomial * Basic.factorProduct rest).eval r) ≤ δ ^ 2
        rw [DensePolynomial.eval_mul]
        have hrR : normSq r ≤ R ^ 2 := by
          cases mem_append_iff.mp hr with
          | inl h1 =>
              exact (hrs1R r h1).trans (Arithmetic.pow_le_pow_direct
                ((by decide : (0 : Rational) ≤ 1).trans hR1) (Basic.le_max_left R1 R2) 2)
          | inr h2 =>
              exact (hrs2R r h2).trans (Arithmetic.pow_le_pow_direct
                ((by decide : (0 : Rational) ≤ 1).trans hR2) (Basic.le_max_right R1 R2) 2)
        have hcB1 : Ev1 ≤ cB := by
          have hnn1 : 0 ≤ (Nlen : Rational) * (Mp + Mq + 1) :=
            Arithmetic.mul_nonneg_direct (natCast_nonneg Nlen)
              (rat_add_nonneg (rat_add_nonneg hMpnn hMqnn) (by decide +kernel))
          have hnn2 : 0 ≤ Ev2 + 1 := rat_add_nonneg hEv2nn (by decide +kernel)
          have h1 := Arithmetic.add_le_add_direct (Arithmetic.add_le_add_right_direct hnn1 Ev1) hnn2
          have hL0 : (0 : Rational) + Ev1 + 0 = Ev1 := by ring0
          have hR0 : (Nlen : Rational) * (Mp + Mq + 1) + Ev1 + (Ev2 + 1) = cB := by unfold cB; ring0
          rw [hL0, hR0] at h1; exact h1
        have hcB2 : Ev2 ≤ cB := by
          have hnn1 : 0 ≤ (Nlen : Rational) * (Mp + Mq + 1) + Ev1 :=
            rat_add_nonneg
              (Arithmetic.mul_nonneg_direct (natCast_nonneg Nlen)
                (rat_add_nonneg (rat_add_nonneg hMpnn hMqnn) (by decide +kernel)))
              hEv1nn
          have h1 := Arithmetic.add_le_add_direct (Arithmetic.add_le_add_right_direct hnn1 Ev2)
            (by decide : (0 : Rational) ≤ 1)
          have hL0 : (0 : Rational) + Ev2 + 0 = Ev2 := by ring0
          have hR0 : (Nlen : Rational) * (Mp + Mq + 1) + Ev1 + Ev2 + 1 = cB := by unfold cB; ring0
          rw [hL0, hR0] at h1; exact h1
        cases mem_append_iff.mp hr with
        | inl h1 =>
            have h2ev : normSq ((Basic.factorProduct rest).eval r) ≤ Ev2 ^ 2 := by
              rw [← ascEval_reverse_eq_eval (Basic.factorProduct rest) r]
              exact hEv2B r hrR
            have hmul := normSq_mul_le_sq (hrs1Eval r h1) h2ev
            have hle : δsub * Ev2 ≤ δ := by
              have h2 := Arithmetic.mul_le_mul_direct hδsubLeDiv hcB2 hEv2nn (rat_div_pos hδ hcBpos).le
              have h3 : (δ / cB) * cB = δ := by
                rw [Fraction.Field.div_eq_mul_inv_direct]
                have ha : δ * cB⁻¹ * cB = δ * (cB⁻¹ * cB) := by ring0
                rw [ha, Fraction.Field.inv_mul_cancel _ (pos_ne_zero hcBpos)]; ring0
              rw [h3] at h2; exact h2
            exact hmul.trans (Arithmetic.pow_le_pow_direct
              (Arithmetic.mul_nonneg_direct hδsubPos.le hEv2nn) hle 2)
        | inr h2 =>
            have h1ev : normSq (f.polynomial.eval r) ≤ Ev1 ^ 2 := by
              rw [← ascEval_reverse_eq_eval f.polynomial r]
              exact hEv1B r hrR
            have hmul := normSq_mul_le_sq h1ev (hrs2Eval r h2)
            have hle : Ev1 * δsub ≤ δ := by
              have hcomm : Ev1 * δsub = δsub * Ev1 := by ring0
              rw [hcomm]
              have h2 := Arithmetic.mul_le_mul_direct hδsubLeDiv hcB1 hEv1nn (rat_div_pos hδ hcBpos).le
              have h3 : (δ / cB) * cB = δ := by
                rw [Fraction.Field.div_eq_mul_inv_direct]
                have ha : δ * cB⁻¹ * cB = δ * (cB⁻¹ * cB) := by ring0
                rw [ha, Fraction.Field.inv_mul_cancel _ (pos_ne_zero hcBpos)]; ring0
              rw [h3] at h2; exact h2
            exact hmul.trans (Arithmetic.pow_le_pow_direct
              (Arithmetic.mul_nonneg_direct hEv1nn hδsubPos.le) hle 2)

private theorem toDense_int_norm (Q : List Int) (m : Nat)
    (hlen : Q.length = m + 1) (hlead : coeff Q m ≠ 0) :
    let p : CoefficientPolynomial := ⟨Q.reverse.map (fun c : Int => (c : Canonical))⟩
    p.normalize = p ∧ p.isZero = false ∧ p.natDegree = m := by
  let p : CoefficientPolynomial := ⟨Q.reverse.map (fun c : Int => (c : Canonical))⟩
  have hhead : ∃ tail : List Canonical, p.coeffs = (coeff Q m : Canonical) :: tail ∧ tail.length = m := by
    have hlast : ∀ (l : List Int) (n : Nat), l.length = n + 1 →
        ∃ t : List Int, l.reverse = coeff l n :: t ∧ t.length = n := by
      intro l; induction l with
      | nil => intro _ h; cases h
      | cons a rest ih =>
          intro n hn
          cases n with
          | zero =>
              have hnil : rest = [] := by
                cases rest with
                | nil => rfl
                | cons _ _ => cases hn
              subst hnil
              exact ⟨[], rfl, rfl⟩
          | succ n' =>
              obtain ⟨t, ht, htLen⟩ := ih n' (Nat.succ.inj hn)
              have hrev : (a :: rest).reverse = rest.reverse ++ [a] :=
                Reverse.reverse_cons a rest
              rw [hrev, ht]
              refine ⟨t ++ [a], rfl, ?_⟩
              rw [length_append_exact, htLen]; rfl
    obtain ⟨t, ht, htLen⟩ := hlast Q m hlen
    refine ⟨t.map (fun c : Int => (c : Canonical)), ?_, ?_⟩
    · change Q.reverse.map (fun c : Int => (c : Canonical)) = _
      rw [ht]; rfl
    · rw [length_map_exact]; exact htLen
  obtain ⟨tail, hpCoeffs, htailLen⟩ := hhead
  have hleadNe : (coeff Q m : Canonical) ≠ 0 := intCast_ne_zero_of_ne_zero hlead
  have hpNorm : p.normalize = p := by
    apply DensePolynomial.ext
    change p.coeffs.dropWhile (fun value : Canonical => decide (value = 0)) = p.coeffs
    rw [hpCoeffs]
    exact Purelib.Data.List.DropWhile.cons_of_false (fun value : Canonical => decide (value = 0))
      (coeff Q m : Canonical) tail (decide_eq_false hleadNe)
  have hpNz : p.isZero = false := by
    unfold DensePolynomial.isZero
    rw [hpNorm, hpCoeffs]; rfl
  have hpDeg : p.natDegree = m := by
    unfold DensePolynomial.natDegree DensePolynomial.degreeCount
    rw [hpNorm, hpCoeffs]
    change (tail.length + 1) - 1 = m
    rw [htailLen]; omega0
  exact ⟨hpNorm, hpNz, hpDeg⟩

private theorem preprocess_int_poly (Q : List Int) (m : Nat)
    (hlen : Q.length = m + 1) (hm : 1 ≤ m) (hlead : coeff Q m ≠ 0) :
    ∃ factors : List Basic.Factor,
      (factors.map fun f => f.polynomial.natDegree).sum = m ∧
      (∀ z : Canonical, (Basic.factorProduct factors).eval z = eval Q z) ∧
      (∀ j : Nat, ascCoeff (Basic.factorProduct factors).coeffs.reverse j = (coeff Q j : Canonical)) := by
  let p : CoefficientPolynomial := ⟨Q.reverse.map (fun c : Int => (c : Canonical))⟩
  have hQcast : p.coeffs.reverse = Q.map (fun c : Int => (c : Canonical)) := by
    change (Q.reverse.map (fun c : Int => (c : Canonical))).reverse = _
    have hmapRev : ∀ l : List Int,
        (l.map (fun c : Int => (c : Canonical))).reverse = l.reverse.map (fun c : Int => (c : Canonical)) := by
      intro l; induction l with
      | nil => rfl
      | cons a rest ih =>
          have h1 : ((a : Canonical) :: rest.map (fun c : Int => (c : Canonical))).reverse =
              (rest.map (fun c : Int => (c : Canonical))).reverse ++ [(a : Canonical)] :=
            Reverse.reverse_cons (a : Canonical) _
          have h2 : (a :: rest).reverse = rest.reverse ++ [a] :=
            Reverse.reverse_cons a rest
          have hmapApp : ∀ u v : List Int,
              (u ++ v).map (fun c : Int => (c : Canonical)) =
                u.map (fun c : Int => (c : Canonical)) ++ v.map (fun c : Int => (c : Canonical)) := by
            intro u v; induction u with
            | nil => rfl
            | cons x xs ihu => exact congrArg ((x : Canonical) :: ·) ihu
          change ((a : Canonical) :: rest.map (fun c : Int => (c : Canonical))).reverse =
            (a :: rest).reverse.map (fun c : Int => (c : Canonical))
          rw [h1, h2, hmapApp, ih]; rfl
    rw [hmapRev, Reverse.reverse_reverse]
  have hevalP : ∀ z : Canonical, p.eval z = eval Q z := by
    intro z
    rw [← ascEval_reverse_eq_eval p z, hQcast]
    have haux : ∀ l : List Int, ascEval (l.map (fun c : Int => (c : Canonical))) z = eval l z := by
      intro l; induction l with
      | nil => rfl
      | cons a rest ih =>
          rw [eval_cons]
          change (a : Canonical) + z * ascEval (rest.map (fun c : Int => (c : Canonical))) z =
            (a : Canonical) + z * eval rest z
          rw [ih]
    exact haux Q
  obtain ⟨hpNorm, hpNz, hpDeg⟩ := toDense_int_norm Q m hlen hlead
  have hpPos : 0 < p.natDegree := by rw [hpDeg]; exact hm
  let decomp := Compute.decomposeNormalized p hpNorm hpNz hpPos
  let factors := decomp.factors
  have hdegSum : (factors.map fun f => f.polynomial.natDegree).sum = m :=
    decomp.degreeSum.trans hpDeg
  have hevalFac : ∀ z : Canonical, (Basic.factorProduct factors).eval z = eval Q z := fun z =>
    (decomp.evalIdentity z).symm.trans (hevalP z)
  have hcoeffFac : ∀ j : Nat,
      ascCoeff (Basic.factorProduct factors).coeffs.reverse j = (coeff Q j : Canonical) := by
    intro j
    have h1 : ascCoeff (Basic.factorProduct factors).coeffs.reverse j = ascCoeff p.coeffs.reverse j := by
      apply ascCoeff_eq_of_eval_eq
      intro z
      rw [ascEval_reverse_eq_eval, ascEval_reverse_eq_eval, hevalFac z, hevalP z]
    rw [h1, hQcast]
    have haux : ∀ (l : List Int) (idx : Nat),
        ascCoeff (l.map (fun c : Int => (c : Canonical))) idx = (coeff l idx : Canonical) := by
      intro l; induction l with
      | nil => intro _; exact (AddGroupWithOne.intCast_ofNat 0).symm
      | cons a rest ihl =>
          intro idx
          cases idx with
          | zero => rfl
          | succ idx' => exact ihl idx'
    exact haux Q j
  exact ⟨factors, hdegSum, hevalFac, hcoeffFac⟩

/-- **Constructive FTA approximate-roots theorem for ascending integer polynomials:**
for any `Q : List Int` of exact degree `m ≥ 1` (`Q.length = m + 1`, `coeff Q m ≠ 0`), there is
a fixed radius `R_Q ≥ 1` such that for every `ε > 0`, there exists `β : Fin m → Canonical` with:
1. `∀ i, normSq (β i) ≤ R_Q ^ 2`
2. `∀ k, normSq ((coeff Q m : Canonical) * e_{k+1}(β) - vietaSign Q m k) ≤ ε ^ 2`
3. `∀ i, normSq (eval Q (β i)) ≤ ε ^ 2`. -/
public theorem exists_fta_approx_roots (Q : List Int) (m : Nat)
    (hlen : Q.length = m + 1) (hm : 1 ≤ m) (hlead : coeff Q m ≠ 0) :
    ∃ R : Rational, 1 ≤ R ∧ ∀ ε : Rational, 0 < ε →
      ∃ β : Fin m → Canonical,
        (∀ i : Fin m, normSq (β i) ≤ R ^ 2) ∧
        (∀ k : Fin m,
          normSq ((coeff Q m : Canonical) * evalCast (elemSym m (k.val + 1)) β -
            (vietaSign Q m k : Canonical)) ≤ ε ^ 2) ∧
        (∀ i : Fin m, normSq (eval Q (β i)) ≤ ε ^ 2) := by
  obtain ⟨factors, hdegSum, hevalFac, hcoeffFac⟩ := preprocess_int_poly Q m hlen hm hlead
  obtain ⟨R, hR1, hfp⟩ := exists_factorProduct_approx_roots factors
  have hRnn : 0 ≤ R := (by decide : (0 : Rational) ≤ 1).trans hR1
  let Bmon : Rational := (1 + R) ^ m + 1
  have hBmonPos : 0 < Bmon :=
    rat_add_one_pos (rat_pow_nonneg (rat_add_nonneg (by decide : (0 : Rational) ≤ 1) hRnn) m)
  refine ⟨R, hR1, fun ε hε => ?_⟩
  let δ : Rational := ε / (Bmon + 1)
  have hBmon1 : 0 < Bmon + 1 := rat_add_one_pos hBmonPos.le
  have hδPos : 0 < δ := rat_div_pos hε hBmon1
  obtain ⟨lead, rs, hrsLen, hrsR, hrsCoeff, hrsEval⟩ := hfp δ hδPos
  have hrsM : rs.length = m := hrsLen.trans hdegSum
  let β : Fin m → Canonical := fun i => listGetFin rs ⟨i.val, by rw [hrsM]; exact i.isLt⟩
  have hleadClose : normSq ((coeff Q m : Canonical) - lead) ≤ δ ^ 2 := by
    have hm := hrsCoeff m
    have hmLead : ascCoeff (monicFromRoots rs) m = 1 := by
      rw [← hrsM]; exact lead_monicFromRoots rs
    rw [hcoeffFac m, hmLead] at hm
    have h1 : lead * 1 = lead := by ring0
    rw [h1] at hm; exact hm
  refine ⟨β, fun i => hrsR _ (listGetFin_mem rs _), ?_, fun i => ?_⟩
  · intro k
    have hk := hrsCoeff (m - (k.val + 1))
    rw [hcoeffFac (m - (k.val + 1))] at hk
    have hmonEq : signedTerm (k.val + 1) (evalCast (elemSym m (k.val + 1)) β) =
        ascCoeff (monicFromRoots rs) (m - (k.val + 1)) := by
      have htr : ∀ (n : Nat) (l : List Canonical) (hl : l.length = n) (j : Nat) (hj : j ≤ n),
          signedTerm j (evalCast (elemSym n j) (fun i : Fin n => listGetFin l ⟨i.val, by rw [hl]; exact i.isLt⟩)) =
            ascCoeff (monicFromRoots l) (n - j) := by
        intro n l hl j hj
        subst hl
        exact ascCoeff_monicFromRoots_eq_elemSym l j hj
      exact htr m rs hrsM (k.val + 1) (by omega0)
    have hmonBound : normSq (ascCoeff (monicFromRoots rs) (m - (k.val + 1))) ≤ Bmon ^ 2 := by
      have h1 := normSq_ascCoeff_monicFromRoots_le hRnn rs hrsR (m - (k.val + 1))
      rw [hrsM] at h1
      have hle : (1 + R) ^ m ≤ Bmon := by
        unfold Bmon
        have := rat_add_le_add_left (by decide : (0 : Rational) ≤ 1) ((1 + R) ^ m)
        have h0 : (1 + R) ^ m + 0 = (1 + R) ^ m := by generalize (1 + R) ^ m = P; ring0
        rw [h0] at this; exact this
      exact h1.trans (Arithmetic.pow_le_pow_direct
        (rat_pow_nonneg (rat_add_nonneg (by decide +kernel) hRnn) m) hle 2)
    have hdiff : normSq ((coeff Q m : Canonical) * ascCoeff (monicFromRoots rs) (m - (k.val + 1)) -
          (coeff Q (m - (k.val + 1)) : Canonical)) ≤ ε ^ 2 := by
      have hsplit : (coeff Q m : Canonical) * ascCoeff (monicFromRoots rs) (m - (k.val + 1)) -
            (coeff Q (m - (k.val + 1)) : Canonical) =
          ((coeff Q m : Canonical) - lead) * ascCoeff (monicFromRoots rs) (m - (k.val + 1)) -
            ((coeff Q (m - (k.val + 1)) : Canonical) - lead * ascCoeff (monicFromRoots rs) (m - (k.val + 1))) := by
        ring0
      rw [hsplit]
      have h1 := normSq_sub_le_sq (normSq_mul_le_sq hleadClose hmonBound) hk
        (Arithmetic.mul_nonneg_direct hδPos.le hBmonPos.le) hδPos.le
      have heq : δ * Bmon + δ = ε := rat_mul_add_div_add_one_eq hBmonPos.le
      rw [heq] at h1; exact h1
    unfold signedTerm at hmonEq
    unfold vietaSign
    cases Nat.decEq ((k.val + 1) % 2) 0 with
    | isTrue he =>
        rw [ite_eq_left he] at hmonEq
        rw [ite_eq_left he, hmonEq]
        exact hdiff
    | isFalse ho =>
        rw [ite_eq_right ho] at hmonEq
        rw [ite_eq_right ho]
        have hnegCast : ((-(coeff Q (m - (k.val + 1))) : Int) : Canonical) =
            -((coeff Q (m - (k.val + 1)) : Canonical)) := IntCast.neg _
        rw [hnegCast]
        have hpos : evalCast (elemSym m (k.val + 1)) β = -(ascCoeff (monicFromRoots rs) (m - (k.val + 1))) := by
          have h1 := congrArg (fun x : Canonical => -x) hmonEq
          have hL : -(-(evalCast (elemSym m (k.val + 1)) β)) = evalCast (elemSym m (k.val + 1)) β := by ring0
          rw [hL] at h1; exact h1
        rw [hpos]
        have hnegEq : (coeff Q m : Canonical) * -(ascCoeff (monicFromRoots rs) (m - (k.val + 1))) -
            -((coeff Q (m - (k.val + 1)) : Canonical)) =
          -((coeff Q m : Canonical) * ascCoeff (monicFromRoots rs) (m - (k.val + 1)) -
            (coeff Q (m - (k.val + 1)) : Canonical)) := by ring0
        rw [hnegEq, Norm.Basic.normSq_neg]
        exact hdiff
  · have hev := hrsEval (β i) (listGetFin_mem rs _)
    rw [hevalFac (β i)] at hev
    have hle : δ ≤ ε := rat_div_add_one_le hBmonPos.le hε
    exact hev.trans (Arithmetic.pow_le_pow_direct hδPos.le hle 2)

/-! ## Lower root radius when `Q(0) ≠ 0` -/

/-- If `coeff Q 0 ≠ 0` and `1 ≤ R`, there exist explicit positive `rMin` and `ε₀` such that every
`z` with `normSq z ≤ R^2` and `normSq (eval Q z) ≤ ε₀^2` satisfies `rMin^2 ≤ normSq z`. -/
public theorem exists_root_lower_radius_of_const_ne_zero (Q : List Int) (h0 : coeff Q 0 ≠ 0)
    {R : Rational} (hR : 1 ≤ R) :
    ∃ (rMin ε₀ : Rational), 0 < rMin ∧ 0 < ε₀ ∧
      ∀ z : Canonical, normSq z ≤ R ^ 2 → normSq (eval Q z) ≤ ε₀ ^ 2 → rMin ^ 2 ≤ normSq z := by
  cases Q with
  | nil => exact False.elim (h0 rfl)
  | cons c0 rest =>
      have hc0Ne : c0 ≠ 0 := h0
      have hc0Ge1 : (1 : Rational) ≤ (c0.natAbs : Rational) := by
        cases hna : c0.natAbs with
        | zero =>
            exfalso; apply hc0Ne
            cases c0 with
            | ofNat n => change n = 0 at hna; rw [hna]; rfl
            | negSucc n => change n + 1 = 0 at hna; omega0
        | succ k =>
            rw [Nat.cast_succ]
            have := Arithmetic.add_le_add_right_direct (natCast_nonneg k) (1 : Rational)
            have h00 : (0 : Rational) + 1 = 1 := by ring0
            rw [h00] at this; exact this
      have hc0Norm : (1 : Rational) ^ 2 ≤ normSq (c0 : Canonical) := by
        rw [normSq_intCast_eq]
        exact Arithmetic.pow_le_pow_direct (by decide +kernel) hc0Ge1 2
      obtain ⟨M, hM1, hMB⟩ := exists_ascEval_bound (rest.map (fun c : Int => (c : Canonical))) hR
      have hMpos : 0 < M := rat_lt_of_lt_of_le (by decide : (0 : Rational) < 1) hM1
      let rMin : Rational := (1 : Rational) / (2 * M)
      let ε₀ : Rational := (1 : Rational) / 4
      have h2Mpos : 0 < 2 * M := Arithmetic.mul_pos_direct (by decide +kernel) hMpos
      have hrMinPos : 0 < rMin := rat_div_pos (by decide +kernel) h2Mpos
      refine ⟨rMin, ε₀, hrMinPos, by decide +kernel, fun z hzR hzE => ?_⟩
      cases Basic.le_total (rMin ^ 2) (normSq z) with
      | inl h => exact h
      | inr hle =>
          exfalso
          have hevEq : eval (c0 :: rest) z = (c0 : Canonical) + z * eval rest z := eval_cons c0 rest z
          have hrestEq : eval rest z = ascEval (rest.map (fun c : Int => (c : Canonical))) z := by
            have haux : ∀ l : List Int, eval l z = ascEval (l.map (fun c : Int => (c : Canonical))) z := by
              intro l; induction l with
              | nil => rfl
              | cons a as iha =>
                  rw [eval_cons]
                  change (a : Canonical) + z * eval as z = (a : Canonical) + z * ascEval _ z
                  rw [iha]
            exact haux rest
          have hrestB : normSq (eval rest z) ≤ M ^ 2 := by rw [hrestEq]; exact hMB z hzR
          have hmulB : normSq (z * eval rest z) ≤ (rMin * M) ^ 2 :=
            normSq_mul_le_sq hle hrestB
          have hc0Eq : (c0 : Canonical) = eval (c0 :: rest) z - z * eval rest z := by
            rw [hevEq]; ring0
          have hrMinM : rMin * M = (1 : Rational) / 2 := by
            unfold rMin
            rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
            have hinv : (2 * M)⁻¹ = (2 : Rational)⁻¹ * M⁻¹ := by
              have h1 : (2 * M) * ((2 : Rational)⁻¹ * M⁻¹) = 1 := by
                have hre : (2 * M) * ((2 : Rational)⁻¹ * M⁻¹) = (2 * (2 : Rational)⁻¹) * (M * M⁻¹) := by ring0
                rw [hre, Fraction.Field.mul_inv_cancel _ (by decide +kernel),
                  Fraction.Field.mul_inv_cancel _ (pos_ne_zero hMpos)]; ring0
              have h2 := congrArg ((2 * M)⁻¹ * ·) h1
              have hL : (2 * M)⁻¹ * ((2 * M) * ((2 : Rational)⁻¹ * M⁻¹)) =
                  ((2 * M)⁻¹ * (2 * M)) * ((2 : Rational)⁻¹ * M⁻¹) := by ring0
              rw [hL, Fraction.Field.inv_mul_cancel _ (pos_ne_zero h2Mpos)] at h2
              have hL2 : (1 : Rational) * ((2 : Rational)⁻¹ * M⁻¹) = (2 : Rational)⁻¹ * M⁻¹ := by ring0
              have hR2 : (2 * M)⁻¹ * 1 = (2 * M)⁻¹ := by ring0
              rw [hL2, hR2] at h2; exact h2.symm
            rw [hinv]
            have hre : (1 : Rational) * ((2 : Rational)⁻¹ * M⁻¹) * M =
                (1 : Rational) * (2 : Rational)⁻¹ * (M⁻¹ * M) := by ring0
            rw [hre, Fraction.Field.inv_mul_cancel _ (pos_ne_zero hMpos)]; ring0
          have hsubB : normSq (c0 : Canonical) ≤ (ε₀ + rMin * M) ^ 2 := by
            rw [hc0Eq]
            exact normSq_sub_le_sq hzE hmulB (by decide +kernel)
              (Arithmetic.mul_nonneg_direct hrMinPos.le hMpos.le)
          rw [hrMinM] at hsubB
          have hlt1 : (ε₀ + (1 : Rational) / 2) ^ 2 < (1 : Rational) ^ 2 := by
            unfold ε₀; decide +kernel
          exact rat_not_lt_of_ge hc0Norm (rat_lt_of_le_of_lt hsubB hlt1)

/-! ## Exact integer zero-stripping identity for symmetric polynomial sums -/

/-- Pad a tuple `β : Fin M → Canonical` at the front with `K` exact zeros. -/
private def padZeros {M : Nat} (β : Fin M → Canonical) : (K : Nat) → Fin (M + K) → Canonical
  | 0, i => β i
  | K + 1, i => Fin.cases 0 (fun j => padZeros β K j) i

private theorem evalCast_elemSym_padZeros {M : Nat} (β : Fin M → Canonical) :
    ∀ (K k : Nat),
      evalCast (elemSym (M + K) k) (padZeros β K) =
        if k ≤ M then evalCast (elemSym M k) β else 0
  | 0, k => by
      cases Nat.decLe k M with
      | isTrue hle => rw [ite_eq_left hle]; rfl
      | isFalse hnle =>
          rw [ite_eq_right hnle]
          have hzero : elemSym M k = Sparse.zero := by
            apply Sparse.ext; intro mon; rw [coefficient_elemSym]
            change (if isZeroOne mon && decide (totalDegree mon = k) then (1 : Int) else 0) = 0
            cases hzo : isZeroOne mon with
            | false => rfl
            | true =>
                have hle : totalDegree mon ≤ M := by
                  have haux : ∀ {t : Nat} (u : Monomial t), isZeroOne u = true → totalDegree u ≤ t := by
                    intro t u; induction u with
                    | nil => intro _; exact Nat.le_refl 0
                    | cons a tail ihu =>
                        intro h1
                        have ha : a ≤ 1 := (isZeroOne_iff (.cons a tail)).mp h1 0
                        have ht := (isZeroOne_iff tail).mpr
                          (fun idx => (isZeroOne_iff (.cons a tail)).mp h1 idx.succ)
                        have iht := ihu ht; change a + totalDegree tail ≤ _ + 1; omega0
                  exact haux mon hzo
                rw [decide_eq_false (by omega0)]; rfl
          change evalCast (elemSym M k) β = 0
          rw [hzero, evalCast_zero]
  | K + 1, 0 => by
      rw [ite_eq_left (Nat.zero_le M)]
      have h0 : ∀ {n : Nat} (g : Fin n → Canonical), evalCast (elemSym n 0) g = 1 := by
        intro n g
        cases n with
        | zero =>
            change evalCast (Sparse.constant 1) g = 1
            rw [evalCast_constant]
            exact (AddGroupWithOne.intCast_ofNat 1).trans
              ((Nat.cast_succ 0).trans (by rw [Nat.cast_zero, zero_add]))
        | succ _ =>
            change evalCast (Sparse.constant 1) g = 1
            rw [evalCast_constant]
            exact (AddGroupWithOne.intCast_ofNat 1).trans
              ((Nat.cast_succ 0).trans (by rw [Nat.cast_zero, zero_add]))
      rw [h0, h0]
  | K + 1, k + 1 => by
      change evalCast (Sparse.add (liftTail (elemSym (M + K) (k + 1)))
          (Sparse.mul (Sparse.atom 0) (liftTail (elemSym (M + K) k)))) (padZeros β (K + 1)) = _
      rw [evalCast_add, evalCast_liftTail, evalCast_mul, evalCast_atom, evalCast_liftTail]
      change evalCast (elemSym (M + K) (k + 1)) (padZeros β K) +
          0 * evalCast (elemSym (M + K) k) (padZeros β K) = _
      have h0 : evalCast (elemSym (M + K) (k + 1)) (padZeros β K) +
          0 * evalCast (elemSym (M + K) k) (padZeros β K) =
          evalCast (elemSym (M + K) (k + 1)) (padZeros β K) := by ring0
      rw [h0]
      exact evalCast_elemSym_padZeros β K (k + 1)

private theorem finSum_eval_padZeros {M : Nat} (F : List Int) (β : Fin M → Canonical) :
    ∀ K : Nat,
      finSum (fun i : Fin (M + K) => eval F (padZeros β K i)) =
        (K : Canonical) * (coeff F 0 : Canonical) + finSum (fun i : Fin M => eval F (β i))
  | 0 => by
      change finSum (fun i : Fin M => eval F (β i)) = (0 : Canonical) * _ + _
      ring0
  | K + 1 => by
      have hev0 : eval F (0 : Canonical) = (coeff F 0 : Canonical) := by
        cases F with
        | nil => exact (AddGroupWithOne.intCast_ofNat 0).symm
        | cons a rest => rw [eval_cons]; change (a : Canonical) + 0 * _ = (a : Canonical); ring0
      change eval F 0 + finSum (fun j : Fin (M + K) => eval F (padZeros β K j)) = _
      rw [hev0, finSum_eval_padZeros F β K, Nat.cast_succ]
      ring0

private theorem exists_intEval_bound (U : List Int) {R : Rational} (hR : 1 ≤ R) :
    ∃ M : Rational, 1 ≤ M ∧ ∀ z : Canonical, normSq z ≤ R ^ 2 → normSq (eval U z) ≤ M ^ 2 := by
  obtain ⟨M, hM1, hMB⟩ := exists_ascEval_bound (U.map (fun c : Int => (c : Canonical))) hR
  refine ⟨M, hM1, fun z hz => ?_⟩
  have heq : eval U z = ascEval (U.map (fun c : Int => (c : Canonical))) z := by
    have haux : ∀ l : List Int, eval l z = ascEval (l.map (fun c : Int => (c : Canonical))) z := by
      intro l; induction l with
      | nil => rfl
      | cons a rest ih =>
          rw [eval_cons]
          change (a : Canonical) + z * eval rest z = (a : Canonical) + z * ascEval _ z
          rw [ih]
    exact haux U
  rw [heq]; exact hMB z hz

attribute [local irreducible] vietaSymInt in
/-- **Exact integer zero-stripping identity (`vieta_strip_decomp_int`):**
if `R(X) = X^K · R₀(X)` (`deg R = L = K + M`, `deg R₀ = M`, `lead R = lead R₀ ≠ 0`) and
`F(z) = c_scale · W(z) + R₀(z) · U(z)` on `Canonical`, then for any `D ≥ max F.length W.length`:
`vietaSymInt R L D (sumEvalPoly L F) = (lead R)^D · (K · F(0)) + c_scale · vietaSymInt R₀ M D (sumEvalPoly M W)`. -/
public theorem vieta_strip_decomp_int
    (R R₀ F W U : List Int) (K M L D : Nat) (cScale : Int)
    (hL : K + M = L) (hRlen : R.length = L + 1) (hR0len : R₀.length = M + 1)
    (hleadR : coeff R L ≠ 0) (hleadEq : coeff R₀ M = coeff R L)
    (hzeroPrefix : ∀ j : Nat, j < K → coeff R j = 0)
    (hshift : ∀ j : Nat, coeff R (K + j) = coeff R₀ j)
    (hDF : F.length ≤ D) (hDW : W.length ≤ D)
    (hdecomp : ∀ z : Canonical, eval F z = (cScale : Canonical) * eval W z + eval R₀ z * eval U z) :
    vietaSymInt R L D (sumEvalPoly L F) =
      Int.pow (coeff R L) D * ((K : Int) * coeff F 0) +
        cScale * vietaSymInt R₀ M D (sumEvalPoly M W) := by
  have hLMK : L = M + K := by omega0
  subst hLMK
  have hDFdeg : maxTotalDegree (sumEvalPoly (M + K) F) ≤ D :=
    (maxTotalDegree_sumEvalPoly_le (M + K) F).trans hDF
  have hDWdeg : maxTotalDegree (sumEvalPoly M W) ≤ D :=
    (maxTotalDegree_sumEvalPoly_le M W).trans hDW
  let N₁ : Int := vietaSymInt R (M + K) D (sumEvalPoly (M + K) F)
  let N₂ : Int := Int.pow (coeff R (M + K)) D * ((K : Int) * coeff F 0) +
    cScale * vietaSymInt R₀ M D (sumEvalPoly M W)
  apply int_eq_of_normSq_cast_lt_one
  cases M with
  | zero =>
      -- `M = 0`: `R(X) = a * X^K` has all `K` roots equal to `0` EXACTLY, and `sumEvalPoly 0 W = Sparse.zero`!
      have hW0 : vietaSymInt R₀ 0 D (sumEvalPoly 0 W) = 0 := by
        have hsp : sumEvalPoly 0 W = (Sparse.zero : Sparse Int 0) := rfl
        rw [hsp]
        -- `exists_approx_vieta_close` on `0` variables at `δ = 1/4` gives `normSq (vietaSymInt - 0) ≤ (1/4)^2 < 1`!
        obtain ⟨_, _, hcl⟩ := exists_approx_vieta_close R₀ 0 D Sparse.zero
          (isSymmetric_sumEvalPoly 0 W) (by change maxTotalDegree (sumEvalPoly 0 W) ≤ D; exact hDWdeg)
          (by decide : (0 : Rational) < (1 : Rational) / 4)
        have h0 := hcl (fun i : Fin 0 => Fin.elim0 i) (fun k => Fin.elim0 k)
        rw [evalCast_zero] at h0
        have hsub : (coeff R₀ 0 : Canonical) ^ D * 0 - (vietaSymInt R₀ 0 D Sparse.zero : Canonical) =
            -((vietaSymInt R₀ 0 D Sparse.zero : Canonical) - ((0 : Int) : Canonical)) := by
          rw [IntCast.cast_zero]; generalize (coeff R₀ 0 : Canonical) ^ D = cD; ring0
        rw [hsub, Norm.Basic.normSq_neg] at h0
        exact int_eq_of_normSq_cast_lt_one (rat_lt_of_le_of_lt h0 (by decide +kernel))
      -- `β₀ = fun _ : Fin (0 + K) => 0` satisfies EXACT Vieta for `R`!
      obtain ⟨εR, hεRpos, hclR⟩ := exists_approx_vieta_close R (0 + K) D (sumEvalPoly (0 + K) F)
        (isSymmetric_sumEvalPoly (0 + K) F) hDFdeg (by decide : (0 : Rational) < (1 : Rational) / 2)
      let γ : Fin (0 + K) → Canonical := padZeros (fun i : Fin 0 => Fin.elim0 i) K
      have hvieta0 : ∀ k : Fin (0 + K),
          normSq ((coeff R (0 + K) : Canonical) * evalCast (elemSym (0 + K) (k.val + 1)) γ -
            (vietaSign R (0 + K) k : Canonical)) ≤ εR ^ 2 := by
        intro k
        rw [evalCast_elemSym_padZeros (fun i : Fin 0 => Fin.elim0 i) K (k.val + 1),
          ite_eq_right (by omega0)]
        have hcoeff0 : coeff R (0 + K - (k.val + 1)) = 0 := hzeroPrefix _ (by omega0)
        unfold vietaSign
        rw [hcoeff0]
        have hvs0 : (if (k.val + 1) % 2 = 0 then (0 : Int) else -(0 : Int)) = 0 := by
          cases Nat.decEq ((k.val + 1) % 2) 0 with
          | isTrue h => rw [ite_eq_left h]
          | isFalse h => rw [ite_eq_right h]; rfl
        rw [hvs0, IntCast.cast_zero]
        have h0 : (coeff R (0 + K) : Canonical) * 0 - 0 = 0 := by ring0
        rw [h0, Norm.Basic.normSq_zero]
        exact Arithmetic.sq_nonneg_direct εR
      have hcl0 := hclR γ hvieta0
      rw [evalCast_sumEvalPoly, finSum_eval_padZeros F _ K] at hcl0
      have hfin0 : finSum (fun i : Fin 0 => (eval F (Fin.elim0 i) : Canonical)) = 0 := rfl
      rw [hfin0] at hcl0
      have hN2eq : (N₂ : Canonical) =
          (coeff R (0 + K) : Canonical) ^ D * ((K : Canonical) * (coeff F 0 : Canonical) + 0) := by
        unfold N₂
        rw [hW0]
        have hz : cScale * 0 = 0 := by ring0
        rw [hz]
        have hadd0 : Int.pow (coeff R (0 + K)) D * ((K : Int) * coeff F 0) + 0 =
            Int.pow (coeff R (0 + K)) D * ((K : Int) * coeff F 0) := by ring0
        have hKcast : ((K : Int) : Canonical) = (K : Canonical) := AddGroupWithOne.intCast_ofNat K
        rw [hadd0, IntCast.intCast_mul, IntCast.intCast_mul, int_pow_cast_canonical, hKcast]
        generalize (coeff R (0 + K) : Canonical) ^ D = cD; ring0
      have hflip : normSq ((N₁ : Canonical) - (N₂ : Canonical)) =
          normSq ((coeff R (0 + K) : Canonical) ^ D * ((K : Canonical) * (coeff F 0 : Canonical) + 0) -
            (N₁ : Canonical)) := by
        rw [← hN2eq]
        have heq : (N₁ : Canonical) - (N₂ : Canonical) = -((N₂ : Canonical) - (N₁ : Canonical)) := by ring0
        rw [heq, Norm.Basic.normSq_neg]
      rw [hflip]
      exact rat_lt_of_le_of_lt hcl0 (by decide +kernel)
  | succ M' =>
      let M := M' + 1
      have hleadR0 : coeff R₀ M ≠ 0 := by rw [hleadEq]; exact hleadR
      obtain ⟨Rrad, hRrad1, hfta⟩ := exists_fta_approx_roots R₀ M hR0len (Nat.succ_le_succ (Nat.zero_le M')) hleadR0
      obtain ⟨MU, hMU1, hMUB⟩ := exists_intEval_bound U hRrad1
      -- Step 1: get Vieta closeness tolerances for `R` (`sumEvalPoly (M+K) F`) and `R₀` (`sumEvalPoly M W`).
      obtain ⟨εR, hεRpos, hclR⟩ := exists_approx_vieta_close R (M + K) D (sumEvalPoly (M + K) F)
        (isSymmetric_sumEvalPoly (M + K) F) hDFdeg (by decide : (0 : Rational) < (1 : Rational) / 8)
      let cAbs : Rational := (cScale.natAbs : Rational) + 1
      have hcAbsPos : 0 < cAbs := by
        have h1 : (0 : Rational) < (0 : Rational) + 1 := by decide +kernel
        exact rat_lt_of_lt_of_le h1 (Arithmetic.add_le_add_right_direct (natCast_nonneg cScale.natAbs) 1)
      let δW : Rational := ((1 : Rational) / 8) / cAbs
      have hδWpos : 0 < δW := rat_div_pos (by decide +kernel) hcAbsPos
      obtain ⟨εW, hεWpos, hclW⟩ := exists_approx_vieta_close R₀ M D (sumEvalPoly M W)
        (isSymmetric_sumEvalPoly M W) hDWdeg hδWpos
      -- Step 2: compute residual tolerance `εU` so `‖a_R^D * ∑_{i : Fin M} R₀(β_i) U(β_i)‖ ≤ 1/8`.
      let aD : Rational := normSq ((coeff R (M + K) : Canonical) ^ D) + 1
      have haDpos : 0 < aD := by
        have h1 : (0 : Rational) < (0 : Rational) + 1 := by decide +kernel
        exact rat_lt_of_lt_of_le h1 (Arithmetic.add_le_add_right_direct (Norm.Basic.normSq_nonneg _) 1)
      let denomU : Rational := aD * ((M : Rational) * MU) + 1
      have hMUnn : 0 ≤ MU := (by decide : (0 : Rational) ≤ 1).trans hMU1
      have hdenomUpos : 0 < denomU := by
        have hnn := Arithmetic.mul_nonneg_direct haDpos.le (Arithmetic.mul_nonneg_direct (natCast_nonneg M) hMUnn)
        have h1 : (0 : Rational) < (0 : Rational) + 1 := by decide +kernel
        exact rat_lt_of_lt_of_le h1 (Arithmetic.add_le_add_right_direct hnn 1)
      let εU : Rational := ((1 : Rational) / 8) / denomU
      have hεUpos : 0 < εU := rat_div_pos (by decide +kernel) hdenomUpos
      -- Combine the three tolerances into one positive `ε`.
      obtain ⟨ε1, hε1pos, hε1R, hε1W⟩ := min_pos_rat hεRpos hεWpos
      obtain ⟨ε, hεpos, hε1, hεU⟩ := min_pos_rat hε1pos hεUpos
      obtain ⟨β, hβR, hβVieta, hβEval⟩ := hfta ε hεpos
      let γ : Fin (M + K) → Canonical := padZeros β K
      -- Verify `γ` satisfies approximate Vieta for `R` with tolerance `εR`.
      have hγVieta : ∀ k : Fin (M + K),
          normSq ((coeff R (M + K) : Canonical) * evalCast (elemSym (M + K) (k.val + 1)) γ -
            (vietaSign R (M + K) k : Canonical)) ≤ εR ^ 2 := by
        intro k
        rw [evalCast_elemSym_padZeros β K (k.val + 1)]
        cases Nat.decLe (k.val + 1) M with
        | isTrue hle =>
            rw [ite_eq_left hle]
            let k' : Fin M := ⟨k.val, by omega0⟩
            have hvsEq : vietaSign R (M + K) k = vietaSign R₀ M k' := by
              unfold vietaSign
              have hidx : M + K - (k.val + 1) = K + (M - (k'.val + 1)) := by
                change M + K - (k.val + 1) = K + (M - (k.val + 1)); omega0
              rw [hidx, hshift]
            rw [hvsEq, ← hleadEq]
            exact (hβVieta k').trans (Arithmetic.pow_le_pow_direct hεpos.le (hε1.trans hε1R) 2)
        | isFalse hnle =>
            rw [ite_eq_right hnle]
            have hcoeff0 : coeff R (M + K - (k.val + 1)) = 0 := hzeroPrefix _ (by omega0)
            unfold vietaSign
            rw [hcoeff0]
            have hvs0 : (if (k.val + 1) % 2 = 0 then (0 : Int) else -(0 : Int)) = 0 := by
              cases Nat.decEq ((k.val + 1) % 2) 0 with
              | isTrue h => rw [ite_eq_left h]
              | isFalse h => rw [ite_eq_right h]; rfl
            rw [hvs0, IntCast.cast_zero]
            have h0 : (coeff R (M + K) : Canonical) * 0 - 0 = 0 := by ring0
            rw [h0, Norm.Basic.normSq_zero]
            exact Arithmetic.sq_nonneg_direct εR
      have hclR1 := hclR γ hγVieta
      have hclW1 := hclW β (fun k => (hβVieta k).trans
        (Arithmetic.pow_le_pow_direct hεpos.le (hε1.trans hε1W) 2))
      rw [evalCast_sumEvalPoly, finSum_eval_padZeros F β K] at hclR1
      rw [evalCast_sumEvalPoly] at hclW1
      -- Expand `∑_{i : Fin M} eval F (β i)` using `hdecomp`.
      have hsumDecomp : finSum (fun i : Fin M => eval F (β i)) =
          (cScale : Canonical) * finSum (fun i : Fin M => eval W (β i)) +
            finSum (fun i : Fin M => eval R₀ (β i) * eval U (β i)) := by
        have hlin : ∀ {n : Nat} (f g : Fin n → Canonical),
            finSum (fun i => (cScale : Canonical) * f i + g i) =
              (cScale : Canonical) * finSum f + finSum g := by
          intro n; induction n with
          | zero => intro _ _; change (0 : Canonical) = (cScale : Canonical) * 0 + 0; ring0
          | succ n ihn =>
              intro f g
              change ((cScale : Canonical) * f 0 + g 0) +
                  finSum (fun j => (cScale : Canonical) * f j.succ + g j.succ) =
                (cScale : Canonical) * (f 0 + finSum (fun j => f j.succ)) + (g 0 + finSum (fun j => g j.succ))
              rw [ihn (fun j => f j.succ) (fun j => g j.succ)]; ring0
        rw [finSum_congr (fun i => hdecomp (β i))]
        exact hlin (fun i => eval W (β i)) (fun i => eval R₀ (β i) * eval U (β i))
      -- Bound the three pieces:
      -- Piece 1: `‖a_R^D * (K*F(0) + ∑ F(β)) - N₁‖ ≤ 1/8` (`hclR1`)
      -- Piece 2: `‖cScale * (a_R^D * ∑ W(β) - vietaSymInt R₀ M D ...)‖ ≤ 1/8`
      have hpiece2 : normSq ((cScale : Canonical) * ((coeff R (M + K) : Canonical) ^ D *
            finSum (fun i : Fin M => eval W (β i)) -
          (vietaSymInt R₀ M D (sumEvalPoly M W) : Canonical))) ≤ ((1 : Rational) / 8) ^ 2 := by
        rw [← hleadEq]
        have hcBound : normSq (cScale : Canonical) ≤ cAbs ^ 2 := by
          rw [normSq_intCast_eq]
          have hle : (cScale.natAbs : Rational) ≤ cAbs := by
            unfold cAbs
            have := rat_add_le_add_left (by decide : (0 : Rational) ≤ 1) (cScale.natAbs : Rational)
            have h0 : (cScale.natAbs : Rational) + 0 = (cScale.natAbs : Rational) := by ring0
            rw [h0] at this; exact this
          exact Arithmetic.pow_le_pow_direct (natCast_nonneg cScale.natAbs) hle 2
        have hmul := normSq_mul_le_sq hcBound hclW1
        have heq : cAbs * δW = (1 : Rational) / 8 := by
          unfold δW; rw [Fraction.Field.div_eq_mul_inv_direct]
          have hre : cAbs * ((1 : Rational) / 8 * cAbs⁻¹) = (1 : Rational) / 8 * (cAbs * cAbs⁻¹) := by ring0
          rw [hre, Fraction.Field.mul_inv_cancel _ (pos_ne_zero hcAbsPos)]; ring0
        rw [heq] at hmul; exact hmul
      -- Piece 3: `‖a_R^D * ∑_{i : Fin M} R₀(β_i) * U(β_i)‖ ≤ 1/8`
      have hpiece3 : normSq ((coeff R (M + K) : Canonical) ^ D *
          finSum (fun i : Fin M => eval R₀ (β i) * eval U (β i))) ≤ ((1 : Rational) / 8) ^ 2 := by
        have hsumU : normSq (finSum (fun i : Fin M => eval R₀ (β i) * eval U (β i))) ≤
            ((M : Rational) * (εU * MU)) ^ 2 :=
          normSq_finSum_le _ (Arithmetic.mul_nonneg_direct hεUpos.le hMUnn) (fun i =>
            normSq_mul_le_sq ((hβEval i).trans (Arithmetic.pow_le_pow_direct hεpos.le hεU 2))
              (hMUB (β i) (hβR i)))
        have hmul := normSq_mul_le_sq (normSq_le_add_one_sq_local ((coeff R (M + K) : Canonical) ^ D)) hsumU
        have hle : aD * ((M : Rational) * (εU * MU)) ≤ (1 : Rational) / 8 := by
          have hre : aD * ((M : Rational) * (εU * MU)) = εU * (aD * ((M : Rational) * MU)) := by ring0
          rw [hre]
          have h1 : aD * ((M : Rational) * MU) ≤ denomU := by
            unfold denomU
            have := rat_add_le_add_left (by decide : (0 : Rational) ≤ 1) (aD * ((M : Rational) * MU))
            have h0 : aD * ((M : Rational) * MU) + 0 = aD * ((M : Rational) * MU) := by ring0
            rw [h0] at this; exact this
          have h2 := Arithmetic.mul_le_mul_of_nonneg_left_direct h1 hεUpos.le
          have h3 : εU * denomU = (1 : Rational) / 8 := by
            unfold εU; rw [Fraction.Field.div_eq_mul_inv_direct]
            have ha : (1 : Rational) / 8 * denomU⁻¹ * denomU = (1 : Rational) / 8 * (denomU⁻¹ * denomU) := by ring0
            rw [ha, Fraction.Field.inv_mul_cancel _ (pos_ne_zero hdenomUpos)]; ring0
          rw [h3] at h2; exact h2
        exact hmul.trans (Arithmetic.pow_le_pow_direct
          (Arithmetic.mul_nonneg_direct haDpos.le
            (Arithmetic.mul_nonneg_direct (natCast_nonneg M) (Arithmetic.mul_nonneg_direct hεUpos.le hMUnn)))
          hle 2)
      -- Combine Pieces 1, 2, 3 via triangle inequality!
      have hN2cast : (N₂ : Canonical) =
          (coeff R (M + K) : Canonical) ^ D * ((K : Canonical) * (coeff F 0 : Canonical)) +
            (cScale : Canonical) * (vietaSymInt R₀ M D (sumEvalPoly M W) : Canonical) := by
        unfold N₂
        have hKcast : ((K : Int) : Canonical) = (K : Canonical) := AddGroupWithOne.intCast_ofNat K
        rw [IntCast.add, IntCast.intCast_mul, IntCast.intCast_mul, IntCast.intCast_mul,
          int_pow_cast_canonical, hKcast]
      have hdiffEq : (N₁ : Canonical) - (N₂ : Canonical) =
          -((coeff R (M + K) : Canonical) ^ D *
              ((K : Canonical) * (coeff F 0 : Canonical) + finSum (fun i : Fin M => eval F (β i))) -
            (N₁ : Canonical)) +
          ((cScale : Canonical) * ((coeff R (M + K) : Canonical) ^ D *
              finSum (fun i : Fin M => eval W (β i)) -
            (vietaSymInt R₀ M D (sumEvalPoly M W) : Canonical)) +
          (coeff R (M + K) : Canonical) ^ D *
            finSum (fun i : Fin M => eval R₀ (β i) * eval U (β i))) := by
        rw [hN2cast, hsumDecomp]
        generalize (coeff R (M + K) : Canonical) ^ D = aPow
        ring0
      rw [hdiffEq]
      have h12 : normSq (((cScale : Canonical) * ((coeff R (M + K) : Canonical) ^ D *
              finSum (fun i : Fin M => eval W (β i)) -
            (vietaSymInt R₀ M D (sumEvalPoly M W) : Canonical))) +
          ((coeff R (M + K) : Canonical) ^ D *
            finSum (fun i : Fin M => eval R₀ (β i) * eval U (β i)))) ≤
          ((1 : Rational) / 8 + (1 : Rational) / 8) ^ 2 :=
        normSq_add_le_sq hpiece2 hpiece3 (by decide +kernel) (by decide +kernel)
      have hneg1 : normSq (-((coeff R (M + K) : Canonical) ^ D *
            ((K : Canonical) * (coeff F 0 : Canonical) + finSum (fun i : Fin M => eval F (β i))) -
          (N₁ : Canonical))) ≤ ((1 : Rational) / 8) ^ 2 := by
        rw [Norm.Basic.normSq_neg]; exact hclR1
      have htot := normSq_add_le_sq hneg1 h12 (by decide +kernel) (by decide +kernel)
      exact rat_lt_of_le_of_lt htot (by decide +kernel)

end Purelib.Polynomial.Symmetric.ApproximateRoots
