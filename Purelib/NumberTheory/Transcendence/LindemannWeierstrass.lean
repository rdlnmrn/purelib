module

public import Purelib.Approximation.Gaussian.Division.Prepared.Basic
public import Purelib.Approximation.Gaussian.Equivalence
public import Purelib.Approximation.Gaussian.Exponential.Progressive.Range.Coherent
public import Purelib.Approximation.Gaussian.Exponential.Taylor.Basic
public import Purelib.Approximation.Gaussian.Name.Basic
public import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Data.Rat.Fraction
public import Purelib.NumberTheory.Transcendence.HermiteDivisibility
public import Purelib.NumberTheory.Transcendence.HermiteOrbitBound
public import Purelib.NumberTheory.Transcendence.TranscendenceE
public import Purelib.NumberTheory.Transcendence.TruncatedExpBounds
public import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner
public import Purelib.Polynomial.Ascending.Integer.Basic
public import Purelib.Polynomial.Dense.Gaussian.Basic
public import Purelib.Polynomial.Symmetric.OrbitPolynomial
import Purelib.Algebra.FiniteSum.Prefix
import Purelib.Algebra.NatCast
import Purelib.Algebra.Ring.IntCast
import Purelib.Approximation.Gaussian.Division.Prepared.Equivalence
import Purelib.Approximation.Gaussian.Exponential.Horner.Taylor
import Purelib.Approximation.Gaussian.Exponential.Progressive.Local.Budget
import Purelib.Approximation.Gaussian.Exponential.Progressive.Local.Coherent
import Purelib.Approximation.Gaussian.Exponential.Progressive.Local.Name
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Name.Arithmetic
import Purelib.Approximation.Gaussian.Name.Arithmetic.Power
import Purelib.Approximation.Gaussian.Name.Arithmetic.Power.Coherent
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Approximation.Gaussian.Name.DyadicReduction
import Purelib.Approximation.Gaussian.Name.Sampling
import Purelib.Approximation.Gaussian.Sequence.Equivalence
import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Gaussian.Scale
import Purelib.Data.Int.Arithmetic
import Purelib.Data.Nat.Factorial.Basic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Rounding.Floor
import Purelib.Polynomial.Approximation.CoherentEvaluation
import Purelib.Polynomial.Approximation.Evaluation
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Symmetric.ApproximateRoots
import Purelib.Polynomial.Symmetric.Basic
import Purelib.Polynomial.Symmetric.Vieta
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Quantitative Lindemann-Weierstrass theorem (`e^α` for nonzero algebraic `α`)

Constructs the conjugate-symmetric integer weight blocks `lwBlocks P2 d m` on `boxVecs d m`,
proves unconditionally that `blocksKtot Q m (lwBlocks P2 d m) ≠ 0` via finite `(m + 1)`-direction
pigeonhole, finite equivalence-relation positivity, and `vieta_strip_decomp_int`, and combines this
with `hermite_weighted_orbit_exp_lower` to obtain an explicit computable positive rational lower
bound `lwMarginSq P Q > 0` for `‖P(e^α)‖²` and certified `Division.Prepared` witnesses on
`Progressive.Range.Coherent.exp α.name`.
-/

namespace Purelib.NumberTheory.Transcendence.LindemannWeierstrass

open Purelib.Algebra
open Purelib.Algebra.FiniteSum
open Purelib.Algebra.Ring
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Division
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Exponential
open Purelib.Approximation.Gaussian.Exponential.Horner
open Purelib.Approximation.Gaussian.Exponential.Taylor.Basic (truncatedExp)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Rational
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.NumberTheory.Transcendence.HermiteDivisibility
open Purelib.NumberTheory.Transcendence.HermiteOrbitBound
open Purelib.NumberTheory.Transcendence.TranscendenceE
open Purelib.NumberTheory.Transcendence.TruncatedExpBounds
open Purelib.Polynomial.Approximation
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Polynomial.Ascending
open Purelib.Polynomial.Ascending.Integer.Basic
open Purelib.Polynomial.Symmetric
open Purelib.Polynomial.Symmetric.ApproximateRoots
open Purelib.Polynomial.Symmetric.Basic
open Purelib.Polynomial.Symmetric.OrbitPolynomial
open Purelib.Polynomial.Symmetric.Vieta

/-! ## Elementary rational, Gaussian, and list helpers -/

private theorem natCast_le {a b : Nat} (h : a ≤ b) : (a : Rational) ≤ (b : Rational) :=
  Fraction.Cast.Order.natCast_le_direct h

private theorem natCast_pos {a : Nat} (h : 0 < a) : (0 : Rational) < (a : Rational) :=
  Fraction.Cast.Order.natCast_pos_direct h

private theorem natCast_nonneg (a : Nat) : (0 : Rational) ≤ (a : Rational) :=
  Fraction.Cast.Order.natCast_le_direct (Nat.zero_le a)

private theorem rat_lt_or_eq_of_le {a b : Rational} (hab : a ≤ b) : a < b ∨ a = b := by
  by_cases hba : b ≤ a
  · exact Or.inr (Basic.le_antisymm a b hab hba)
  · exact Or.inl ⟨hab, hba⟩

private theorem rat_lt_of_lt_of_le {a b c : Rational} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  ⟨h1.1.trans h2, fun hca => h1.2 (h2.trans hca)⟩

private theorem rat_lt_of_le_of_lt {a b c : Rational} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  ⟨h1.trans h2.1, fun hca => h2.2 (hca.trans h1)⟩

private theorem rat_not_lt_of_ge {a b : Rational} (h1 : b ≤ a) (h2 : a < b) : False :=
  h2.2 h1

private theorem pos_ne_zero {x : Rational} (hx : 0 < x) : x ≠ 0 :=
  fun h => hx.2 (by rw [h])

private theorem normSq_add_sub_sq_local (x y : Canonical) :
    (normSq (x + y) - normSq x - normSq y) ^ 2 ≤ 4 * (normSq x * normSq y) := by
  unfold normSq
  have hnn : (0 : Rational) ≤ 4 * (x.re * y.im - x.im * y.re) ^ 2 :=
    Arithmetic.mul_nonneg_direct (by decide +kernel) (Arithmetic.sq_nonneg_direct _)
  have h := Arithmetic.add_le_add_right_direct hnn
    (((x.re + y.re) ^ 2 + (x.im + y.im) ^ 2 - (x.re ^ 2 + x.im ^ 2) - (y.re ^ 2 + y.im ^ 2)) ^ 2)
  have hL : (0 : Rational) + (((x.re + y.re) ^ 2 + (x.im + y.im) ^ 2 - (x.re ^ 2 + x.im ^ 2) -
      (y.re ^ 2 + y.im ^ 2)) ^ 2) =
      (((x.re + y.re) ^ 2 + (x.im + y.im) ^ 2 - (x.re ^ 2 + x.im ^ 2) - (y.re ^ 2 + y.im ^ 2)) ^ 2) := by ring0
  have hR : 4 * (x.re * y.im - x.im * y.re) ^ 2 +
      (((x.re + y.re) ^ 2 + (x.im + y.im) ^ 2 - (x.re ^ 2 + x.im ^ 2) - (y.re ^ 2 + y.im ^ 2)) ^ 2) =
      4 * ((x.re ^ 2 + x.im ^ 2) * (y.re ^ 2 + y.im ^ 2)) := by ring0
  rw [hL, hR] at h; exact h

private theorem list_filter_cons_true {α : Type} {p : α → Bool} {a : α} (as : List α) (h : p a = true) :
    (a :: as).filter p = a :: as.filter p := by
  change (match p a with | true => a :: as.filter p | false => as.filter p) = _
  rw [h]

private theorem list_filter_cons_false {α : Type} {p : α → Bool} {a : α} (as : List α) (h : p a = false) :
    (a :: as).filter p = as.filter p := by
  change (match p a with | true => a :: as.filter p | false => as.filter p) = _
  rw [h]

private theorem rat_div_pos {a b : Rational} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Fraction.Field.div_eq_mul_inv_direct]
  exact Arithmetic.mul_pos_direct ha (Fraction.Order.Field.inv_pos_direct hb)

private theorem rat_add_pos_of_pos_of_nonneg {a b : Rational} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  have h := Arithmetic.add_le_add_direct (Basic.le_refl a) hb
  have h0 : a + 0 = a := by ring0
  rw [h0] at h
  exact rat_lt_of_lt_of_le ha h

private theorem rat_pow_nonneg {x : Rational} (hx : 0 ≤ x) : ∀ n : Nat, 0 ≤ x ^ n
  | 0 => by rw [pow_zero]; decide +kernel
  | n + 1 => by rw [pow_succ]; exact Arithmetic.mul_nonneg_direct (rat_pow_nonneg hx n) hx

private theorem rat_pow_pos {x : Rational} (hx : 0 < x) : ∀ n : Nat, 0 < x ^ n
  | 0 => by rw [pow_zero]; decide +kernel
  | n + 1 => by rw [pow_succ]; exact Arithmetic.mul_pos_direct (rat_pow_pos hx n) hx

private theorem rat_mul_le_mul_left_direct {a b c : Rational} (hab : a ≤ b) (hc : 0 ≤ c) :
    c * a ≤ c * b := by
  have hba : (0 : Rational) ≤ b - a := by
    have h := Arithmetic.add_le_add_right_direct hab (-a)
    have hL : a + -a = 0 := by ring0
    have hR : b + -a = b - a := by ring0
    rw [hL, hR] at h; exact h
  have hmul : (0 : Rational) ≤ c * (b - a) := Arithmetic.mul_nonneg_direct hc hba
  have h := Arithmetic.add_le_add_right_direct hmul (c * a)
  have hL : (0 : Rational) + c * a = c * a := by ring0
  have hR : c * (b - a) + c * a = c * b := by ring0
  rw [hL, hR] at h; exact h

private theorem rat_mul_le_mul_right_direct {a b c : Rational} (hab : a ≤ b) (hc : 0 ≤ c) :
    a * c ≤ b * c := by
  have h := rat_mul_le_mul_left_direct hab hc
  have hL : c * a = a * c := by ring0
  have hR : c * b = b * c := by ring0
  rw [hL, hR] at h; exact h

private theorem rat_sq_pow (x : Rational) : ∀ n : Nat, (x ^ 2) ^ n = (x ^ n) ^ 2
  | 0 => by rw [pow_zero, pow_zero]; ring0
  | n + 1 => by
      rw [pow_succ (x ^ 2) n, pow_succ x n, rat_sq_pow x n]
      generalize x ^ n = y; ring0

private theorem rat_pow_ge_one {B : Rational} (hB1 : (1 : Rational) ≤ B) : ∀ k : Nat, (1 : Rational) ≤ B ^ k
  | 0 => by rw [pow_zero]
  | k + 1 => by
      rw [pow_succ]
      have h01 : (0 : Rational) ≤ 1 := by decide +kernel
      have ih := rat_pow_ge_one hB1 k
      have h := Arithmetic.mul_le_mul_direct ih hB1 h01 (h01.trans ih)
      have h1 : (1 : Rational) * 1 = 1 := by ring0
      rw [h1] at h; exact h

private theorem min_pos_rat {a b : Rational} (ha : 0 < a) (hb : 0 < b) :
    ∃ c : Rational, 0 < c ∧ c ≤ a ∧ c ≤ b := by
  cases Basic.le_total a b with
  | inl h => exact ⟨a, ha, Basic.le_refl a, h⟩
  | inr h => exact ⟨b, hb, h, Basic.le_refl b⟩

private theorem rat_add_nonneg {a b : Rational} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := Arithmetic.add_le_add_direct ha hb
  have h0 : (0 : Rational) + 0 = 0 := by ring0
  rw [h0] at h; exact h

private theorem rat_le_of_sq_le_sq_of_nonneg {a b : Rational} (hsq : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) :
    a ≤ b := by
  cases Basic.le_total a b with
  | inl h => exact h
  | inr hba =>
      cases rat_lt_or_eq_of_le hba with
      | inr heq => rw [heq]
      | inl hlt =>
          exfalso
          have ha : 0 < a := rat_lt_of_le_of_lt hb hlt
          have hm1 := Arithmetic.mul_lt_mul_of_pos_right_direct hlt ha
          have hm2 := rat_mul_le_mul_left_direct hba hb
          have hL : b * b = b ^ 2 := by ring0
          have hR : a * a = a ^ 2 := by ring0
          rw [hL] at hm2; rw [hR] at hm1
          exact rat_not_lt_of_ge hsq (rat_lt_of_le_of_lt hm2 hm1)

private theorem exists_truncatedExp_mul_close_sq (z w : Canonical) (δ : Rational) (hδ : 0 < δ) :
    ∃ N0 : Nat, ∀ N : Nat, N0 ≤ N →
      normSq (truncatedExp z N * truncatedExp w N - truncatedExp (z + w) N) ≤ δ ^ 2 := by
  have hδ2 : 0 < δ ^ 2 := by
    have : δ ^ 2 = δ * δ := by ring0
    rw [this]; exact Arithmetic.mul_pos_direct hδ hδ
  exact exists_truncatedExp_mul_close z w (δ ^ 2) hδ2

private theorem normSq_add_le_sq_nonneg {x y : Canonical} {A B : Rational}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hx : normSq x ≤ A ^ 2) (hy : normSq y ≤ B ^ 2) :
    normSq (x + y) ≤ (A + B) ^ 2 := by
  have hsub := normSq_add_sub_sq_local x y
  have hcross : normSq (x + y) - normSq x - normSq y ≤ 2 * A * B := by
    have h4 : (normSq (x + y) - normSq x - normSq y) ^ 2 ≤ (2 * A * B) ^ 2 := by
      have hmul := Arithmetic.mul_le_mul_direct hx hy (Norm.Basic.normSq_nonneg y) (Arithmetic.sq_nonneg_direct A)
      have h4m := Arithmetic.mul_le_mul_direct (Basic.le_refl (4 : Rational)) hmul
        (Arithmetic.mul_nonneg_direct (Norm.Basic.normSq_nonneg x) (Norm.Basic.normSq_nonneg y)) (by decide +kernel)
      have hrhs : (4 : Rational) * (A ^ 2 * B ^ 2) = (2 * A * B) ^ 2 := by ring0
      rw [hrhs] at h4m
      exact hsub.trans h4m
    exact rat_le_of_sq_le_sq_of_nonneg h4
      (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide +kernel) hA) hB)
  have hsum := Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct hx hy) hcross
  have hL : normSq x + normSq y + (normSq (x + y) - normSq x - normSq y) = normSq (x + y) := by ring0
  have hR : A ^ 2 + B ^ 2 + 2 * A * B = (A + B) ^ 2 := by ring0
  rw [hL, hR] at hsum
  exact hsum

private theorem normSq_mul_le_sq {x y : Canonical} {A B : Rational}
    (hx : normSq x ≤ A ^ 2) (hy : normSq y ≤ B ^ 2) :
    normSq (x * y) ≤ (A * B) ^ 2 := by
  rw [Norm.Basic.normSq_mul]
  have hmul := Arithmetic.mul_le_mul_direct hx hy (Norm.Basic.normSq_nonneg y) (Arithmetic.sq_nonneg_direct A)
  have hrhs : A ^ 2 * B ^ 2 = (A * B) ^ 2 := by ring0
  rw [hrhs] at hmul
  exact hmul

private theorem normSq_intCast_eq (c : Int) : normSq (c : Canonical) = (c.natAbs : Rational) ^ 2 := by
  have hofNatC : ∀ k : Nat, ((Int.ofNat k : Int) : Canonical) = (k : Canonical) := fun _ => rfl
  have hofNatR : ∀ k : Nat, ((Int.ofNat k : Int) : Rational) = (k : Rational) := fun _ => rfl
  have hnatRe : ∀ n : Nat, (n : Canonical).re = (n : Rational) := by
    intro n; induction n with
    | zero => rfl
    | succ k ihk => rw [Nat.cast_succ, Nat.cast_succ]; exact congrArg (· + 1) ihk
  have hnatIm : ∀ n : Nat, (n : Canonical).im = 0 := by
    intro n; induction n with
    | zero => rfl
    | succ k ihk =>
        rw [Nat.cast_succ]
        change (k : Canonical).im + (0 : Rational) = 0
        rw [ihk]; ring0
  have hre : (c : Canonical).re = (c : Rational) := by
    cases c with
    | ofNat n => rw [hofNatC n, hofNatR n]; exact hnatRe n
    | negSucc n =>
        change -((↑(n + 1) : Canonical).re) = -(↑(n + 1) : Rational)
        rw [hnatRe (n + 1)]
  have him : (c : Canonical).im = 0 := by
    cases c with
    | ofNat n => rw [hofNatC n]; exact hnatIm n
    | negSucc n =>
        change -((↑(n + 1) : Canonical).im) = 0
        rw [hnatIm (n + 1)]; ring0
  unfold normSq; rw [hre, him]
  have hsq : (c : Rational) ^ 2 = (c.natAbs : Rational) ^ 2 := by
    cases c with
    | ofNat n => rw [hofNatR n]; rfl
    | negSucc n => change (-(↑(n + 1) : Rational)) ^ 2 = ((n + 1 : Nat) : Rational) ^ 2; ring0
  rw [hsq]; ring0

private theorem normSq_pow_eq (z : Canonical) : ∀ k : Nat, normSq (z ^ k) = (normSq z) ^ k
  | 0 => by rw [pow_zero, pow_zero, Norm.Basic.normSq_one]
  | k + 1 => by rw [pow_succ, pow_succ, Norm.Basic.normSq_mul, normSq_pow_eq z k]

private theorem normSq_sub_le_of_add {a b : Canonical} {A B : Rational}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : normSq a ≤ A ^ 2) (hb : normSq b ≤ B ^ 2) :
    normSq (a - b) ≤ (A + B) ^ 2 := by
  have hneg : normSq (-b) ≤ B ^ 2 := by rw [Norm.Basic.normSq_neg]; exact hb
  have hsp : a - b = a + (-b) := by ring0
  rw [hsp]; exact normSq_add_le_sq_nonneg hA hB ha hneg

private theorem int_eq_of_normSq_sub_lt_one {a b : Int}
    (h : normSq ((a : Canonical) - (b : Canonical)) < 1) : a = b := by
  have hsub : (a : Canonical) - (b : Canonical) = ((a - b : Int) : Canonical) :=
    (IntCast.sub a b).symm
  rw [hsub, normSq_intCast_eq] at h
  cases hna : (a - b).natAbs with
  | zero =>
      have hab0 : a - b = 0 := by
        cases hd : a - b with
        | ofNat n => rw [hd] at hna; change n = 0 at hna; rw [hna]; rfl
        | negSucc n => rw [hd] at hna; change n + 1 = 0 at hna; omega0
      have hadd := congrArg (· + b) hab0
      have hL : (a - b) + b = a := by ring0
      have hR : (0 : Int) + b = b := by ring0
      rw [hL, hR] at hadd; exact hadd
  | succ k =>
      exfalso
      have hge1 : (1 : Rational) ≤ ((k + 1 : Nat) : Rational) := natCast_le (Nat.succ_le_succ (Nat.zero_le k))
      have hsq := Arithmetic.pow_le_pow_direct (by decide +kernel : (0 : Rational) ≤ 1) hge1 2
      have h1 : (1 : Rational) ^ 2 = 1 := by ring0
      rw [h1] at hsq
      rw [hna] at h
      exact rat_not_lt_of_ge hsq h

private theorem natAbs_int_pow (a : Int) (k : Nat) : (Int.pow a k).natAbs = a.natAbs ^ k := by
  cases a with
  | ofNat _ => rfl
  | negSucc n =>
      change (if k % 2 = 0 then Int.ofNat ((n + 1) ^ k) else Int.negOfNat ((n + 1) ^ k)).natAbs =
        (n + 1) ^ k
      cases Nat.decEq (k % 2) 0 with
      | isTrue h => rw [ite_eq_left h]; rfl
      | isFalse h => rw [ite_eq_right h]; exact Int.natAbs_negOfNat ((n + 1) ^ k)

private theorem intCast_int_pow (a : Int) (k : Nat) : ((Int.pow a k : Int) : Canonical) = (a : Canonical) ^ k :=
  IntCast.intCast_pow a k

private theorem truncatedExp_zero_arg : ∀ N : Nat, truncatedExp 0 N = 1
  | 0 => rfl
  | N + 1 => by
      change truncatedExp 0 N +
        Scale.scale (1 / (Data.Nat.Factorial.Basic.factorial (N + 1) : Rational)) ((0 : Canonical) ^ (N + 1)) = 1
      rw [truncatedExp_zero_arg N, pow_succ, Basic.mul_zero]
      apply Basic.Canonical.ext
      · change (1 : Rational) + (1 / (Data.Nat.Factorial.Basic.factorial (N + 1) : Rational)) * 0 = 1
        ring0
      · change (0 : Rational) + (1 / (Data.Nat.Factorial.Basic.factorial (N + 1) : Rational)) * 0 = 0
        ring0

private theorem exists_factor_le_of_finProd_le :
    ∀ {m : Nat}, 1 ≤ m → ∀ (f : Fin m → Canonical) {η : Rational}, 0 < η →
      normSq (finProd f) ≤ (η ^ m) ^ 2 → ∃ i : Fin m, normSq (f i) ≤ η ^ 2
  | 0, hm, _, _, _, _ => False.elim (by omega0)
  | 1, _, f, η, _, hle => by
      refine ⟨0, ?_⟩
      change normSq (f 0 * 1) ≤ (η ^ 1) ^ 2 at hle
      have h1 : f 0 * 1 = f 0 := by ring0
      have h2 : η ^ 1 = η := by rw [pow_succ, pow_zero]; ring0
      rw [h1, h2] at hle; exact hle
  | m' + 2, _, f, η, hη, hle => by
      cases Basic.le_total (normSq (f 0)) (η ^ 2) with
      | inl h0 => exact ⟨0, h0⟩
      | inr h0ge =>
          have htail : normSq (finProd (fun j : Fin (m' + 1) => f j.succ)) ≤ (η ^ (m' + 1)) ^ 2 := by
            change normSq (f 0 * finProd (fun j : Fin (m' + 1) => f j.succ)) ≤ _ at hle
            rw [Norm.Basic.normSq_mul] at hle
            have hη2pos : 0 < η ^ 2 := by
              have hsq : η ^ 2 = η * η := by ring0
              rw [hsq]; exact Arithmetic.mul_pos_direct hη hη
            have h1 := rat_mul_le_mul_right_direct h0ge
              (Norm.Basic.normSq_nonneg (finProd (fun j : Fin (m' + 1) => f j.succ)))
            have h2 := h1.trans hle
            have hrhs : (η ^ (m' + 2)) ^ 2 = η ^ 2 * (η ^ (m' + 1)) ^ 2 := by
              rw [pow_succ η (m' + 1)]; generalize η ^ (m' + 1) = P; ring0
            rw [hrhs] at h2
            have hinv := rat_mul_le_mul_left_direct h2 (Fraction.Order.Field.inv_pos_direct hη2pos).le
            have hcan : ∀ a b : Rational, a ≠ 0 → a⁻¹ * (a * b) = b := fun a b ha => by
              have hre : a⁻¹ * (a * b) = (a⁻¹ * a) * b := by ring0
              rw [hre, Fraction.Field.inv_mul_cancel a ha]; ring0
            rw [hcan (η ^ 2) _ (pos_ne_zero hη2pos), hcan (η ^ 2) _ (pos_ne_zero hη2pos)] at hinv
            exact hinv
          obtain ⟨j, hj⟩ := exists_factor_le_of_finProd_le (Nat.succ_le_succ (Nat.zero_le m'))
            (fun j : Fin (m' + 1) => f j.succ) hη htail
          exact ⟨j.succ, hj⟩

private theorem normSq_finProd_le_distinguished :
    ∀ {m : Nat} (f : Fin m → Canonical) (iStar : Fin m) {B0 B : Rational},
      0 ≤ B0 → (1 : Rational) ≤ B →
      normSq (f iStar) ≤ B0 ^ 2 →
      (∀ i : Fin m, normSq (f i) ≤ B ^ 2) →
      normSq (finProd f) ≤ (B0 * B ^ m) ^ 2
  | 0, _, iStar, _, _, _, _, _, _ => Fin.elim0 iStar
  | m + 1, f, iStar, B0, B, hB0, hB1, hStar, hAll => by
      have hBnn : 0 ≤ B := (by decide +kernel : (0 : Rational) ≤ 1).trans hB1
      have hProdAll : ∀ {k : Nat} (g : Fin k → Canonical),
          (∀ j : Fin k, normSq (g j) ≤ B ^ 2) → normSq (finProd g) ≤ (B ^ k) ^ 2 := by
        intro k; induction k with
        | zero =>
            intro g _
            change normSq (1 : Canonical) ≤ (B ^ 0) ^ 2
            rw [Norm.Basic.normSq_one, pow_zero]
            have h1 : (1 : Rational) ^ 2 = 1 := by ring0
            rw [h1]
        | succ k ihk =>
            intro g hg
            change normSq (g 0 * finProd (fun j => g j.succ)) ≤ _
            have hm := normSq_mul_le_sq (hg 0) (ihk (fun j => g j.succ) (fun j => hg j.succ))
            have hre : B * B ^ k = B ^ (k + 1) := by rw [pow_succ]; generalize B ^ k = bk; ring0
            rw [hre] at hm; exact hm
      refine Fin.cases ?_ ?_ iStar hStar
      · intro h0
        change normSq (f 0 * finProd (fun j => f j.succ)) ≤ _
        have hm := normSq_mul_le_sq h0 (hProdAll (fun j => f j.succ) (fun j => hAll j.succ))
        have hBm : B0 * B ^ m ≤ B0 * B ^ (m + 1) := by
          have h1 : B ^ m ≤ B ^ (m + 1) := by
            rw [pow_succ]
            have := rat_mul_le_mul_left_direct hB1 (rat_pow_nonneg hBnn m)
            have hL : B ^ m * 1 = B ^ m := by generalize B ^ m = bm; ring0
            rw [hL] at this; exact this
          exact rat_mul_le_mul_left_direct h1 hB0
        exact hm.trans (Arithmetic.pow_le_pow_direct
          (Arithmetic.mul_nonneg_direct hB0 (rat_pow_nonneg hBnn m)) hBm 2)
      · intro j hj
        have htail := normSq_finProd_le_distinguished (fun k => f k.succ) j hB0 hB1 hj (fun k => hAll k.succ)
        change normSq (f 0 * finProd (fun k => f k.succ)) ≤ _
        have hm := normSq_mul_le_sq (hAll 0) htail
        have hre : B * (B0 * B ^ m) = B0 * B ^ (m + 1) := by
          rw [pow_succ]; generalize B ^ m = bm; ring0
        rw [hre] at hm; exact hm

/-! ## Finite polynomial Lipschitz bound on a disk -/

/-- Explicit Lipschitz constant for `eval P` on `‖z‖ ≤ R` (`R ≥ 1`):
`‖eval P u - eval P v‖ ≤ polyLipBound P R * ‖u - v‖`. -/
private def polyLipBound (P : List Int) (R : Rational) : Rational :=
  (P.length : Rational) * (coeffSumAbs P : Rational) * R ^ P.length + 1

private theorem polyLipBound_pos (P : List Int) {R : Rational} (hR : 0 ≤ R) :
    0 < polyLipBound P R := by
  unfold polyLipBound
  have hcomm : (P.length : Rational) * (coeffSumAbs P : Rational) * R ^ P.length + 1 =
      1 + (P.length : Rational) * (coeffSumAbs P : Rational) * R ^ P.length := by
    generalize R ^ P.length = rp; ring0
  rw [hcomm]
  exact rat_add_pos_of_pos_of_nonneg (by decide +kernel)
    (Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct (natCast_nonneg _) (natCast_nonneg _))
      (rat_pow_nonneg hR _))

private theorem normSq_pow_sub_pow_le {u v : Canonical} {R : Rational}
    (hR : (1 : Rational) ≤ R) (hu : normSq u ≤ R ^ 2) (hv : normSq v ≤ R ^ 2) :
    ∀ k : Nat, normSq (u ^ k - v ^ k) ≤ ((k : Rational) * R ^ k) ^ 2 * normSq (u - v)
  | 0 => by
      rw [pow_zero, pow_zero]
      have h0 : (1 : Canonical) - 1 = 0 := by ring0
      rw [h0, Norm.Basic.normSq_zero]
      exact Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct _) (Norm.Basic.normSq_nonneg _)
  | k + 1 => by
      have hRnn : 0 ≤ R := (by decide +kernel : (0 : Rational) ≤ 1).trans hR
      have hsp : u ^ (k + 1) - v ^ (k + 1) = (u - v) * u ^ k + v * (u ^ k - v ^ k) := by
        rw [pow_succ, pow_succ]; generalize u ^ k = uk; generalize v ^ k = vk; ring0
      rw [hsp]
      have huk : normSq (u ^ k) ≤ (R ^ k) ^ 2 := by
        rw [normSq_pow_eq, ← rat_sq_pow]
        exact Arithmetic.pow_le_pow_direct (Norm.Basic.normSq_nonneg u) hu k
      have h1 : normSq ((u - v) * u ^ k) ≤ (R ^ k) ^ 2 * normSq (u - v) := by
        rw [Norm.Basic.normSq_mul]
        have h := rat_mul_le_mul_left_direct huk (Norm.Basic.normSq_nonneg (u - v))
        have hcomm : normSq (u - v) * (R ^ k) ^ 2 = (R ^ k) ^ 2 * normSq (u - v) := by
          generalize R ^ k = rk; ring0
        rw [hcomm] at h; exact h
      have hih := normSq_pow_sub_pow_le hR hu hv k
      have h2 : normSq (v * (u ^ k - v ^ k)) ≤ (R * ((k : Rational) * R ^ k)) ^ 2 * normSq (u - v) := by
        rw [Norm.Basic.normSq_mul]
        have hm := Arithmetic.mul_le_mul_direct hv hih (Norm.Basic.normSq_nonneg _) (Arithmetic.sq_nonneg_direct R)
        have hre : R ^ 2 * (((k : Rational) * R ^ k) ^ 2 * normSq (u - v)) =
            (R * ((k : Rational) * R ^ k)) ^ 2 * normSq (u - v) := by
          generalize R ^ k = rk; ring0
        rw [hre] at hm; exact hm
      -- Bound using `normSq (a + b) ≤ (A + B)^2` scaled by `d := normSq (u - v)`.
      -- Direct Cauchy-Schwarz: `normSq (a + b) - normSq a - normSq b ≤ 2 * A * B * d`!
      have hA : 0 ≤ R ^ k := rat_pow_nonneg hRnn k
      have hB : 0 ≤ R * ((k : Rational) * R ^ k) :=
        Arithmetic.mul_nonneg_direct hRnn (Arithmetic.mul_nonneg_direct (natCast_nonneg k) hA)
      have hsub := normSq_add_sub_sq_local ((u - v) * u ^ k) (v * (u ^ k - v ^ k))
      have hcross : normSq ((u - v) * u ^ k + v * (u ^ k - v ^ k)) -
            normSq ((u - v) * u ^ k) - normSq (v * (u ^ k - v ^ k)) ≤
          2 * (R ^ k) * (R * ((k : Rational) * R ^ k)) * normSq (u - v) := by
        have h4 : (normSq ((u - v) * u ^ k + v * (u ^ k - v ^ k)) -
            normSq ((u - v) * u ^ k) - normSq (v * (u ^ k - v ^ k))) ^ 2 ≤
            (2 * (R ^ k) * (R * ((k : Rational) * R ^ k)) * normSq (u - v)) ^ 2 := by
          have hm := Arithmetic.mul_le_mul_direct h1 h2 (Norm.Basic.normSq_nonneg _)
            (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct _) (Norm.Basic.normSq_nonneg _))
          have h4m := rat_mul_le_mul_left_direct hm (by decide +kernel : (0 : Rational) ≤ 4)
          have hrhs : (4 : Rational) * ((R ^ k) ^ 2 * normSq (u - v) *
              ((R * ((k : Rational) * R ^ k)) ^ 2 * normSq (u - v))) =
              (2 * (R ^ k) * (R * ((k : Rational) * R ^ k)) * normSq (u - v)) ^ 2 := by
            generalize R ^ k = rk; ring0
          rw [hrhs] at h4m
          exact hsub.trans h4m
        exact rat_le_of_sq_le_sq_of_nonneg h4
          (Arithmetic.mul_nonneg_direct
            (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide +kernel) hA) hB)
            (Norm.Basic.normSq_nonneg _))
      have hsum := Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct h1 h2) hcross
      have hL : normSq ((u - v) * u ^ k) + normSq (v * (u ^ k - v ^ k)) +
          (normSq ((u - v) * u ^ k + v * (u ^ k - v ^ k)) -
            normSq ((u - v) * u ^ k) - normSq (v * (u ^ k - v ^ k))) =
          normSq ((u - v) * u ^ k + v * (u ^ k - v ^ k)) := by ring0
      have hRsum : (R ^ k) ^ 2 * normSq (u - v) +
          (R * ((k : Rational) * R ^ k)) ^ 2 * normSq (u - v) +
          2 * (R ^ k) * (R * ((k : Rational) * R ^ k)) * normSq (u - v) =
          (R ^ k + R * ((k : Rational) * R ^ k)) ^ 2 * normSq (u - v) := by
        generalize R ^ k = rk; ring0
      rw [hL, hRsum] at hsum
      have hcoef : R ^ k + R * ((k : Rational) * R ^ k) ≤ ((k + 1 : Nat) : Rational) * R ^ (k + 1) := by
        have hRkLe : R ^ k ≤ R ^ (k + 1) := by
          rw [pow_succ]
          have := rat_mul_le_mul_left_direct hR hA
          have h1 : R ^ k * 1 = R ^ k := by generalize R ^ k = rk; ring0
          rw [h1] at this; exact this
        have h2eq : R * ((k : Rational) * R ^ k) = (k : Rational) * R ^ (k + 1) := by
          rw [pow_succ]; generalize R ^ k = rk; ring0
        rw [h2eq, Nat.cast_succ]
        have hadd := Arithmetic.add_le_add_right_direct hRkLe ((k : Rational) * R ^ (k + 1))
        have hre : R ^ (k + 1) + (k : Rational) * R ^ (k + 1) = ((k : Rational) + 1) * R ^ (k + 1) := by
          generalize R ^ (k + 1) = rk1; ring0
        rw [hre] at hadd; exact hadd
      have hsq := Arithmetic.pow_le_pow_direct (rat_add_nonneg hA hB) hcoef 2
      exact hsum.trans (rat_mul_le_mul_right_direct hsq (Norm.Basic.normSq_nonneg (u - v)))

private theorem normSq_eval_sub_le (P : List Int) {u v : Canonical} {R : Rational}
    (hR : (1 : Rational) ≤ R) (hu : normSq u ≤ R ^ 2) (hv : normSq v ≤ R ^ 2) :
    normSq (eval P u - eval P v) ≤ (polyLipBound P R) ^ 2 * normSq (u - v) := by
  have hRnn : 0 ≤ R := (by decide +kernel : (0 : Rational) ≤ 1).trans hR
  -- Prove tighter bound `(P.length * coeffSumAbs P * R^P.length)^2 * normSq (u - v)` by induction on `P`.
  have haux : ∀ Q : List Int,
      normSq (eval Q u - eval Q v) ≤
        ((Q.length : Rational) * (coeffSumAbs Q : Rational) * R ^ Q.length) ^ 2 * normSq (u - v) := by
    intro Q
    induction Q with
    | nil =>
        change normSq ((0 : Canonical) - 0) ≤ _
        have h0 : (0 : Canonical) - 0 = 0 := by ring0
        rw [h0, Norm.Basic.normSq_zero]
        exact Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct _) (Norm.Basic.normSq_nonneg _)
    | cons c rest ih =>
        rw [eval_cons, eval_cons]
        have hsp : ((c : Canonical) + u * eval rest u) - ((c : Canonical) + v * eval rest v) =
            (u - v) * eval rest u + v * (eval rest u - eval rest v) := by ring0
        rw [hsp]
        have hrestU : normSq (eval rest u) ≤ ((coeffSumAbs rest : Rational) * R ^ rest.length) ^ 2 :=
          normSq_eval_int_le hR rest u hu
        have hA : 0 ≤ (coeffSumAbs rest : Rational) * R ^ rest.length :=
          Arithmetic.mul_nonneg_direct (natCast_nonneg _) (rat_pow_nonneg hRnn _)
        have hB : 0 ≤ R * ((rest.length : Rational) * (coeffSumAbs rest : Rational) * R ^ rest.length) :=
          Arithmetic.mul_nonneg_direct hRnn
            (Arithmetic.mul_nonneg_direct
              (Arithmetic.mul_nonneg_direct (natCast_nonneg _) (natCast_nonneg _))
              (rat_pow_nonneg hRnn _))
        have h1 : normSq ((u - v) * eval rest u) ≤
            ((coeffSumAbs rest : Rational) * R ^ rest.length) ^ 2 * normSq (u - v) := by
          rw [Norm.Basic.normSq_mul]
          have hm := rat_mul_le_mul_left_direct hrestU (Norm.Basic.normSq_nonneg (u - v))
          have hcomm : normSq (u - v) * ((coeffSumAbs rest : Rational) * R ^ rest.length) ^ 2 =
              ((coeffSumAbs rest : Rational) * R ^ rest.length) ^ 2 * normSq (u - v) := by
            generalize R ^ rest.length = rr; ring0
          rw [hcomm] at hm; exact hm
        have h2 : normSq (v * (eval rest u - eval rest v)) ≤
            (R * ((rest.length : Rational) * (coeffSumAbs rest : Rational) * R ^ rest.length)) ^ 2 *
              normSq (u - v) := by
          rw [Norm.Basic.normSq_mul]
          have hm := Arithmetic.mul_le_mul_direct hv ih (Norm.Basic.normSq_nonneg _) (Arithmetic.sq_nonneg_direct R)
          have hre : R ^ 2 * (((rest.length : Rational) * (coeffSumAbs rest : Rational) * R ^ rest.length) ^ 2 *
              normSq (u - v)) =
              (R * ((rest.length : Rational) * (coeffSumAbs rest : Rational) * R ^ rest.length)) ^ 2 *
                normSq (u - v) := by
            generalize R ^ rest.length = rr; ring0
          rw [hre] at hm; exact hm
        have hsub := normSq_add_sub_sq_local ((u - v) * eval rest u) (v * (eval rest u - eval rest v))
        let A := (coeffSumAbs rest : Rational) * R ^ rest.length
        let B := R * ((rest.length : Rational) * (coeffSumAbs rest : Rational) * R ^ rest.length)
        have hcross : normSq ((u - v) * eval rest u + v * (eval rest u - eval rest v)) -
              normSq ((u - v) * eval rest u) - normSq (v * (eval rest u - eval rest v)) ≤
            2 * A * B * normSq (u - v) := by
          have h4 : (normSq ((u - v) * eval rest u + v * (eval rest u - eval rest v)) -
              normSq ((u - v) * eval rest u) - normSq (v * (eval rest u - eval rest v))) ^ 2 ≤
              (2 * A * B * normSq (u - v)) ^ 2 := by
            have hm := Arithmetic.mul_le_mul_direct h1 h2 (Norm.Basic.normSq_nonneg _)
              (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct A) (Norm.Basic.normSq_nonneg _))
            have h4m := rat_mul_le_mul_left_direct hm (by decide +kernel : (0 : Rational) ≤ 4)
            have hrhs : (4 : Rational) * (A ^ 2 * normSq (u - v) * (B ^ 2 * normSq (u - v))) =
                (2 * A * B * normSq (u - v)) ^ 2 := by ring0
            rw [hrhs] at h4m
            exact hsub.trans h4m
          exact rat_le_of_sq_le_sq_of_nonneg h4
            (Arithmetic.mul_nonneg_direct
              (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide +kernel) hA) hB)
              (Norm.Basic.normSq_nonneg _))
        have hsum := Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct h1 h2) hcross
        have hL : normSq ((u - v) * eval rest u) + normSq (v * (eval rest u - eval rest v)) +
            (normSq ((u - v) * eval rest u + v * (eval rest u - eval rest v)) -
              normSq ((u - v) * eval rest u) - normSq (v * (eval rest u - eval rest v))) =
            normSq ((u - v) * eval rest u + v * (eval rest u - eval rest v)) := by ring0
        have hRsum : A ^ 2 * normSq (u - v) + B ^ 2 * normSq (u - v) + 2 * A * B * normSq (u - v) =
            (A + B) ^ 2 * normSq (u - v) := by ring0
        rw [hL, hRsum] at hsum
        have hABle : A + B ≤ (((c :: rest).length : Rational) * (coeffSumAbs (c :: rest) : Rational) *
            R ^ (c :: rest).length) := by
          change (coeffSumAbs rest : Rational) * R ^ rest.length +
              R * ((rest.length : Rational) * (coeffSumAbs rest : Rational) * R ^ rest.length) ≤
            (((rest.length + 1 : Nat) : Rational) * ((c.natAbs + coeffSumAbs rest : Nat) : Rational) *
              R ^ (rest.length + 1))
          have hRkLe : R ^ rest.length ≤ R ^ (rest.length + 1) := by
            rw [pow_succ]
            have := rat_mul_le_mul_left_direct hR (rat_pow_nonneg hRnn rest.length)
            have h1 : R ^ rest.length * 1 = R ^ rest.length := by generalize R ^ rest.length = rr; ring0
            rw [h1] at this; exact this
          have h1le : (coeffSumAbs rest : Rational) * R ^ rest.length ≤
              (coeffSumAbs rest : Rational) * R ^ (rest.length + 1) :=
            rat_mul_le_mul_left_direct hRkLe (natCast_nonneg _)
          have h2eq : R * ((rest.length : Rational) * (coeffSumAbs rest : Rational) * R ^ rest.length) =
              (rest.length : Rational) * (coeffSumAbs rest : Rational) * R ^ (rest.length + 1) := by
            rw [pow_succ]; generalize R ^ rest.length = rr; ring0
          have hadd := Arithmetic.add_le_add_right_direct h1le
            ((rest.length : Rational) * (coeffSumAbs rest : Rational) * R ^ (rest.length + 1))
          have hre : (coeffSumAbs rest : Rational) * R ^ (rest.length + 1) +
              (rest.length : Rational) * (coeffSumAbs rest : Rational) * R ^ (rest.length + 1) =
              ((rest.length + 1 : Nat) : Rational) * (coeffSumAbs rest : Rational) * R ^ (rest.length + 1) := by
            rw [Nat.cast_succ]; generalize R ^ (rest.length + 1) = rr; ring0
          rw [hre, ← h2eq] at hadd
          have hcsLe : (coeffSumAbs rest : Rational) ≤ ((c.natAbs + coeffSumAbs rest : Nat) : Rational) :=
            natCast_le (Nat.le_add_left _ _)
          have hmul1 := rat_mul_le_mul_left_direct hcsLe (natCast_nonneg (rest.length + 1))
          have hmul2 := rat_mul_le_mul_right_direct hmul1 (rat_pow_nonneg hRnn (rest.length + 1))
          exact hadd.trans hmul2
        have hsq := Arithmetic.pow_le_pow_direct (rat_add_nonneg hA hB) hABle 2
        exact hsum.trans (rat_mul_le_mul_right_direct hsq (Norm.Basic.normSq_nonneg (u - v)))
  have h1 := haux P
  have hle : (P.length : Rational) * (coeffSumAbs P : Rational) * R ^ P.length ≤ polyLipBound P R := by
    unfold polyLipBound
    have := Arithmetic.add_le_add_direct
      (Basic.le_refl ((P.length : Rational) * (coeffSumAbs P : Rational) * R ^ P.length))
      (by decide +kernel : (0 : Rational) ≤ 1)
    have h0 : (P.length : Rational) * (coeffSumAbs P : Rational) * R ^ P.length + 0 =
        (P.length : Rational) * (coeffSumAbs P : Rational) * R ^ P.length := by
      generalize R ^ P.length = rp; ring0
    rw [h0] at this; exact this
  have hnn : 0 ≤ (P.length : Rational) * (coeffSumAbs P : Rational) * R ^ P.length :=
    Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct (natCast_nonneg _) (natCast_nonneg _))
      (rat_pow_nonneg hRnn _)
  exact h1.trans (rat_mul_le_mul_right_direct
    (Arithmetic.pow_le_pow_direct hnn hle 2) (Norm.Basic.normSq_nonneg (u - v)))

/-! ## Finite `(m + 1)`-pigeonhole and finite equivalence-relation double-sum positivity -/

private theorem exists_unhit_fin :
    ∀ {m : Nat} (f : Fin m → Fin (m + 1)), ∃ j : Fin (m + 1), ∀ i : Fin m, f i ≠ j
  | 0, _ => ⟨0, fun i => Fin.elim0 i⟩
  | m + 1, f => by
      -- Either `0` is unhit, or some `i0` hits `0` and we reduce to `m` inputs into `Fin (m + 1)`.
      -- More simply: search `k : Fin (m + 2)` by whether `∃ i, f i = k`? Even cleaner:
      -- Check if `last := Fin.last (m + 1)` is hit!
      let last : Fin (m + 2) := ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
      -- Decide whether any `i : Fin (m + 1)` has `f i = last`.
      have hdec : ∀ (k : Nat) (hk : k ≤ m + 1),
          (∃ i : Fin (m + 1), i.val < k ∧ f i = last) ∨ (∀ i : Fin (m + 1), i.val < k → f i ≠ last) := by
        intro k; induction k with
        | zero => intro _; exact Or.inr (fun _ h => False.elim (Nat.not_lt_zero _ h))
        | succ k ihk =>
            intro hk
            cases ihk (Nat.le_of_succ_le hk) with
            | inl h =>
                obtain ⟨i, hi, heq⟩ := h
                exact Or.inl ⟨i, Nat.lt_trans hi (Nat.lt_succ_self k), heq⟩
            | inr hall =>
                let idx : Fin (m + 1) := ⟨k, hk⟩
                cases Nat.decEq (f idx).val (m + 1) with
                | isTrue heq =>
                    exact Or.inl ⟨idx, Nat.lt_succ_self k, Fin.ext heq⟩
                | isFalse hne =>
                    refine Or.inr (fun i hi => ?_)
                    cases Nat.decEq i.val k with
                    | isTrue hik =>
                        intro hfl
                        apply hne
                        have hidxEq : i = idx := Fin.ext hik
                        rw [← hidxEq, hfl]
                    | isFalse hik =>
                        exact hall i (by omega0)
      cases hdec (m + 1) (Nat.le_refl (m + 1)) with
      | inr hlastUnhit =>
          exact ⟨last, fun i => hlastUnhit i i.isLt⟩
      | inl hhit =>
          obtain ⟨i0, _, hi0⟩ := hhit
          -- Map `i : Fin m` (skipping `i0`) into `Fin (m + 1)` by clamping any hit of `last` to `0`.
          let skip : Fin m → Fin (m + 1) := fun i =>
            if h : i.val < i0.val then ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self m)⟩
            else ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
          let g : Fin m → Fin (m + 1) := fun i =>
            if h : (f (skip i)).val < m + 1 then ⟨(f (skip i)).val, h⟩ else ⟨0, Nat.zero_lt_succ m⟩
          obtain ⟨j, hj⟩ := exists_unhit_fin g
          refine ⟨⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self (m + 1))⟩, fun i hfi => ?_⟩
          have hneI0 : i ≠ i0 := by
            intro heq; rw [heq, hi0] at hfi
            have hv := congrArg Fin.val hfi
            change m + 1 = j.val at hv
            have := j.isLt; omega0
          have hvalNe : i.val ≠ i0.val := fun h => hneI0 (Fin.ext h)
          cases Nat.decLt i.val i0.val with
          | isTrue hlt =>
              let i' : Fin m := ⟨i.val, by have := i0.isLt; omega0⟩
              have hskip : skip i' = i := by
                apply Fin.ext
                change (if h : i.val < i0.val then (⟨i.val, _⟩ : Fin (m + 1)) else _).val = i.val
                rw [dite_eq_left hlt]
              have hgj : g i' = j := by
                apply Fin.ext
                change (if h : (f (skip i')).val < m + 1 then (⟨(f (skip i')).val, h⟩ : Fin (m + 1)) else _).val =
                  j.val
                rw [hskip, hfi]
                rw [dite_eq_left j.isLt]
              exact hj i' hgj
          | isFalse hge =>
              let i' : Fin m := ⟨i.val - 1, by have := i.isLt; omega0⟩
              have hnotlt : ¬ i'.val < i0.val := by change ¬ i.val - 1 < i0.val; omega0
              have hskip : skip i' = i := by
                apply Fin.ext
                change (if h : i'.val < i0.val then _ else (⟨i'.val + 1, _⟩ : Fin (m + 1))).val = i.val
                rw [dite_eq_right hnotlt]
                change (i.val - 1) + 1 = i.val; omega0
              have hgj : g i' = j := by
                apply Fin.ext
                change (if h : (f (skip i')).val < m + 1 then (⟨(f (skip i')).val, h⟩ : Fin (m + 1)) else _).val =
                  j.val
                rw [hskip, hfi]
                rw [dite_eq_left j.isLt]
              exact hj i' hgj

/-- Direction functional `φ_j(z) = z.re + j * z.im`. -/
private def dirProj (j : Nat) (z : Canonical) : Rational :=
  z.re + (j : Rational) * z.im

private theorem dirProj_add (j : Nat) (a b : Canonical) :
    dirProj j (a + b) = dirProj j a + dirProj j b := by
  unfold dirProj
  change (a.re + b.re) + (j : Rational) * (a.im + b.im) = _
  ring0

private theorem dirProj_sub (j : Nat) (a b : Canonical) :
    dirProj j (a - b) = dirProj j a - dirProj j b := by
  unfold dirProj
  change (a.re - b.re) + (j : Rational) * (a.im - b.im) = _
  ring0

private theorem dirProj_zero (j : Nat) : dirProj j 0 = 0 := by
  unfold dirProj
  change (0 : Rational) + (j : Rational) * 0 = 0; ring0

private theorem dirProj_intCast_mul (j : Nat) (c : Int) (z : Canonical) :
    dirProj j ((c : Canonical) * z) = (c : Rational) * dirProj j z := by
  have hre : (c : Canonical).re = (c : Rational) := by
    have hnatRe : ∀ n : Nat, (n : Canonical).re = (n : Rational) := by
      intro n; induction n with
      | zero => rfl
      | succ k ihk => rw [Nat.cast_succ, Nat.cast_succ]; exact congrArg (· + 1) ihk
    cases c with
    | ofNat n => exact hnatRe n
    | negSucc n => change -((↑(n + 1) : Canonical).re) = -(↑(n + 1) : Rational); rw [hnatRe (n + 1)]
  have him : (c : Canonical).im = 0 := by
    have hnatIm : ∀ n : Nat, (n : Canonical).im = 0 := by
      intro n; induction n with
      | zero => rfl
      | succ k ihk => rw [Nat.cast_succ]; change (k : Canonical).im + (0 : Rational) = 0; rw [ihk]; ring0
    cases c with
    | ofNat n => exact hnatIm n
    | negSucc n => change -((↑(n + 1) : Canonical).im) = 0; rw [hnatIm (n + 1)]; ring0
  unfold dirProj
  change ((c : Canonical).re * z.re - (c : Canonical).im * z.im) +
    (j : Rational) * ((c : Canonical).re * z.im + (c : Canonical).im * z.re) = _
  rw [hre, him]; ring0

private theorem dirProj_sq_le (j : Nat) (z : Canonical) :
    (dirProj j z) ^ 2 ≤ (1 + (j : Rational) ^ 2) * normSq z := by
  unfold dirProj normSq
  have hnn : (0 : Rational) ≤ ((j : Rational) * z.re - z.im) ^ 2 := Arithmetic.sq_nonneg_direct _
  have h := Arithmetic.add_le_add_right_direct hnn ((z.re + (j : Rational) * z.im) ^ 2)
  have hL : (0 : Rational) + (z.re + (j : Rational) * z.im) ^ 2 = (z.re + (j : Rational) * z.im) ^ 2 := by ring0
  have hR : ((j : Rational) * z.re - z.im) ^ 2 + (z.re + (j : Rational) * z.im) ^ 2 =
      (1 + (j : Rational) ^ 2) * (z.re ^ 2 + z.im ^ 2) := by ring0
  rw [hL, hR] at h; exact h

private theorem nat_add_mul (a b : Nat) : ∀ c : Nat, (a + b) * c = a * c + b * c
  | 0 => rfl
  | c + 1 => by
      change (a + b) * c + (a + b) = a * c + a + (b * c + b)
      rw [nat_add_mul a b c]; omega0

/-- If `normSq z ≥ rMin^2` (`rMin > 0`), at most one `j ∈ {0, ..., m}` satisfies
`(dirProj j z)^2 < (rMin / (2 m + 3))^2`. -/
private theorem dirProj_small_unique {m : Nat} {z : Canonical} {rMin : Rational}
    (hr : 0 < rMin) (hz : rMin ^ 2 ≤ normSq z)
    {j₁ j₂ : Fin (m + 1)}
    (h1 : (dirProj j₁.val z) ^ 2 < (rMin / ((2 * m + 3 : Nat) : Rational)) ^ 2)
    (h2 : (dirProj j₂.val z) ^ 2 < (rMin / ((2 * m + 3 : Nat) : Rational)) ^ 2) :
    j₁ = j₂ := by
  cases Nat.decEq j₁.val j₂.val with
  | isTrue heq => exact Fin.ext heq
  | isFalse hne =>
      exfalso
      let δ : Rational := rMin / ((2 * m + 3 : Nat) : Rational)
      have h2m3Pos : (0 : Rational) < ((2 * m + 3 : Nat) : Rational) := natCast_pos (by omega0)
      have hδPos : 0 < δ := rat_div_pos hr h2m3Pos
      -- WLOG `a < b` (take `jLo, jHi` with `jLo < jHi`).
      have hwlog : ∀ a b : Nat, a < b → b ≤ m →
          (dirProj a z) ^ 2 < δ ^ 2 → (dirProj b z) ^ 2 < δ ^ 2 → False := by
        intro a b hab hbm ha hb
        have hba : (1 : Rational) ≤ ((b - a : Nat) : Rational) := natCast_le (a := 1) (b := b - a) (by omega0)
        have hdiffEq : dirProj b z - dirProj a z = ((b - a : Nat) : Rational) * z.im := by
          unfold dirProj
          have hcast : (b : Rational) = ((b - a : Nat) : Rational) + (a : Rational) := by
            have hnat : b = (b - a) + a := by omega0
            conv_lhs => rw [hnat]
            rw [NatCast.add]
          rw [hcast]; ring0
        -- `((b - a) * z.im)^2 = (dirProj b z - dirProj a z)^2 ≤ 2 * (dirProj b z)^2 + 2 * (dirProj a z)^2 < 4 * δ^2`.
        have h2ab : (dirProj b z - dirProj a z) ^ 2 ≤ 2 * (dirProj b z) ^ 2 + 2 * (dirProj a z) ^ 2 := by
          have hnn : (0 : Rational) ≤ (dirProj b z + dirProj a z) ^ 2 := Arithmetic.sq_nonneg_direct _
          have h := Arithmetic.add_le_add_right_direct hnn ((dirProj b z - dirProj a z) ^ 2)
          have hL : (0 : Rational) + (dirProj b z - dirProj a z) ^ 2 = (dirProj b z - dirProj a z) ^ 2 := by ring0
          have hR : (dirProj b z + dirProj a z) ^ 2 + (dirProj b z - dirProj a z) ^ 2 =
              2 * (dirProj b z) ^ 2 + 2 * (dirProj a z) ^ 2 := by ring0
          rw [hL, hR] at h; exact h
        have h4δ : 2 * (dirProj b z) ^ 2 + 2 * (dirProj a z) ^ 2 < (2 * δ) ^ 2 := by
          have h2b := Arithmetic.mul_lt_mul_of_pos_left_direct (by decide +kernel : (0 : Rational) < 2) hb
          have h2a := Arithmetic.mul_lt_mul_of_pos_left_direct (by decide +kernel : (0 : Rational) < 2) ha
          have hsum := Arithmetic.add_lt_add_direct h2b h2a
          have hR : 2 * δ ^ 2 + 2 * δ ^ 2 = (2 * δ) ^ 2 := by ring0
          rw [hR] at hsum; exact hsum
        have himSq : z.im ^ 2 < (2 * δ) ^ 2 := by
          have h1le : z.im ^ 2 ≤ (((b - a : Nat) : Rational) * z.im) ^ 2 := by
            have hbaSq : (1 : Rational) ≤ ((b - a : Nat) : Rational) ^ 2 := by
              have := Arithmetic.pow_le_pow_direct (by decide +kernel : (0 : Rational) ≤ 1) hba 2
              have h1 : (1 : Rational) ^ 2 = 1 := by ring0
              rw [h1] at this; exact this
            have hm := rat_mul_le_mul_right_direct hbaSq (Arithmetic.sq_nonneg_direct z.im)
            have hL : (1 : Rational) * z.im ^ 2 = z.im ^ 2 := by ring0
            have hR : ((b - a : Nat) : Rational) ^ 2 * z.im ^ 2 = (((b - a : Nat) : Rational) * z.im) ^ 2 := by ring0
            rw [hL, hR] at hm; exact hm
          rw [← hdiffEq] at h1le
          exact rat_lt_of_le_of_lt (h1le.trans h2ab) h4δ
        -- Also `z.re = dirProj a z - a * z.im`, so `z.re^2 ≤ (1 + 2a)^2 * δ^2 ≤ (2m + 1)^2 * δ^2`!
        have haLe : (a : Rational) ≤ (m : Rational) := natCast_le (by omega0)
        have h1s : -(δ) ≤ dirProj a z ∧ dirProj a z ≤ δ := by
          have hle := rat_le_of_sq_le_sq_of_nonneg ha.le hδPos.le
          have hnegSq : (-dirProj a z) ^ 2 ≤ δ ^ 2 := by
            have : (-dirProj a z) ^ 2 = (dirProj a z) ^ 2 := by ring0
            rw [this]; exact ha.le
          have hnegLe := rat_le_of_sq_le_sq_of_nonneg hnegSq hδPos.le
          have hneg : -δ ≤ dirProj a z := by
            have h := Arithmetic.add_le_add_right_direct hnegLe (dirProj a z - δ)
            have hL : -dirProj a z + (dirProj a z - δ) = -δ := by ring0
            have hR : δ + (dirProj a z - δ) = dirProj a z := by ring0
            rw [hL, hR] at h; exact h
          exact ⟨hneg, hle⟩
        have h2δPos : 0 < 2 * δ := Arithmetic.mul_pos_direct (by decide +kernel : (0 : Rational) < 2) hδPos
        have h2s : -(2 * δ) ≤ z.im ∧ z.im ≤ 2 * δ := by
          have hle := rat_le_of_sq_le_sq_of_nonneg himSq.le h2δPos.le
          have hnegSq : (-z.im) ^ 2 ≤ (2 * δ) ^ 2 := by
            have : (-z.im) ^ 2 = z.im ^ 2 := by ring0
            rw [this]; exact himSq.le
          have hnegLe := rat_le_of_sq_le_sq_of_nonneg hnegSq h2δPos.le
          have hneg : -(2 * δ) ≤ z.im := by
            have h := Arithmetic.add_le_add_right_direct hnegLe (z.im - 2 * δ)
            have hL : -z.im + (z.im - 2 * δ) = -(2 * δ) := by ring0
            have hR : 2 * δ + (z.im - 2 * δ) = z.im := by ring0
            rw [hL, hR] at h; exact h
          exact ⟨hneg, hle⟩
        have hzre : z.re = dirProj a z - (a : Rational) * z.im := by unfold dirProj; ring0
        have haz1 : (a : Rational) * z.im ≤ (m : Rational) * (2 * δ) := by
          have h1 := rat_mul_le_mul_left_direct h2s.2 (natCast_nonneg a)
          have h2 := rat_mul_le_mul_right_direct haLe h2δPos.le
          exact h1.trans h2
        have haz2 : -((m : Rational) * (2 * δ)) ≤ (a : Rational) * z.im := by
          have h1 := rat_mul_le_mul_left_direct h2s.1 (natCast_nonneg a)
          have h2 := rat_mul_le_mul_right_direct haLe h2δPos.le
          have hneg : -((m : Rational) * (2 * δ)) ≤ -((a : Rational) * (2 * δ)) := by
            have h := Arithmetic.add_le_add_right_direct h2
              (-((a : Rational) * (2 * δ)) - (m : Rational) * (2 * δ))
            have hL : (a : Rational) * (2 * δ) + (-((a : Rational) * (2 * δ)) - (m : Rational) * (2 * δ)) =
                -((m : Rational) * (2 * δ)) := by ring0
            have hR : (m : Rational) * (2 * δ) + (-((a : Rational) * (2 * δ)) - (m : Rational) * (2 * δ)) =
                -((a : Rational) * (2 * δ)) := by ring0
            rw [hL, hR] at h; exact h
          have heq : (a : Rational) * -(2 * δ) = -((a : Rational) * (2 * δ)) := by ring0
          rw [heq] at h1
          exact hneg.trans h1
        have hhi : z.re ≤ (((2 * m + 1 : Nat) : Rational)) * δ := by
          rw [hzre]
          have hneg : -((a : Rational) * z.im) ≤ (m : Rational) * (2 * δ) := by
            have h := Arithmetic.add_le_add_right_direct haz2
              (-((a : Rational) * z.im) + (m : Rational) * (2 * δ))
            have hL : -((m : Rational) * (2 * δ)) + (-((a : Rational) * z.im) + (m : Rational) * (2 * δ)) =
                -((a : Rational) * z.im) := by ring0
            have hR : (a : Rational) * z.im + (-((a : Rational) * z.im) + (m : Rational) * (2 * δ)) =
                (m : Rational) * (2 * δ) := by ring0
            rw [hL, hR] at h; exact h
          have hsum := Arithmetic.add_le_add_direct h1s.2 hneg
          have hL : dirProj a z + -((a : Rational) * z.im) = dirProj a z - (a : Rational) * z.im := by ring0
          have hR : δ + (m : Rational) * (2 * δ) = ((2 * m + 1 : Nat) : Rational) * δ := by
            rw [NatCast.add, NatCast.mul]; change δ + (m : Rational) * (2 * δ) = (2 * (m : Rational) + 1) * δ; ring0
          rw [hL, hR] at hsum; exact hsum
        have hlo : -(((2 * m + 1 : Nat) : Rational) * δ) ≤ z.re := by
          rw [hzre]
          have hneg : -((m : Rational) * (2 * δ)) ≤ -((a : Rational) * z.im) := by
            have h := Arithmetic.add_le_add_right_direct haz1
              (-((a : Rational) * z.im) - (m : Rational) * (2 * δ))
            have hL : (a : Rational) * z.im + (-((a : Rational) * z.im) - (m : Rational) * (2 * δ)) =
                -((m : Rational) * (2 * δ)) := by ring0
            have hR : (m : Rational) * (2 * δ) + (-((a : Rational) * z.im) - (m : Rational) * (2 * δ)) =
                -((a : Rational) * z.im) := by ring0
            rw [hL, hR] at h; exact h
          have hsum := Arithmetic.add_le_add_direct h1s.1 hneg
          have hL : -δ + -((m : Rational) * (2 * δ)) = -(((2 * m + 1 : Nat) : Rational) * δ) := by
            rw [NatCast.add, NatCast.mul]
            change -δ + -((m : Rational) * (2 * δ)) = -((2 * (m : Rational) + 1) * δ); ring0
          have hR : dirProj a z + -((a : Rational) * z.im) = dirProj a z - (a : Rational) * z.im := by ring0
          rw [hL, hR] at hsum; exact hsum
        have hreSqLe : z.re ^ 2 ≤ (((2 * m + 1 : Nat) : Rational) * δ) ^ 2 := by
          cases Basic.le_total 0 z.re with
          | inl h0 => exact Arithmetic.pow_le_pow_direct h0 hhi 2
          | inr h0 =>
              have hnegNN : 0 ≤ -z.re := by
                have h := Arithmetic.add_le_add_right_direct h0 (-z.re)
                have hL : z.re + -z.re = 0 := by ring0
                have hR : (0 : Rational) + -z.re = -z.re := by ring0
                rw [hL, hR] at h; exact h
              have hnegLe : -z.re ≤ ((2 * m + 1 : Nat) : Rational) * δ := by
                have h := Arithmetic.add_le_add_right_direct hlo (((2 * m + 1 : Nat) : Rational) * δ - z.re)
                have hL : -(((2 * m + 1 : Nat) : Rational) * δ) +
                    (((2 * m + 1 : Nat) : Rational) * δ - z.re) = -z.re := by ring0
                have hR : z.re + (((2 * m + 1 : Nat) : Rational) * δ - z.re) =
                    ((2 * m + 1 : Nat) : Rational) * δ := by ring0
                rw [hL, hR] at h; exact h
              have hsq := Arithmetic.pow_le_pow_direct hnegNN hnegLe 2
              have heq : (-z.re) ^ 2 = z.re ^ 2 := by ring0
              rw [heq] at hsq; exact hsq
        have htot : normSq z < (((2 * m + 1 : Nat) : Rational) * δ) ^ 2 + (2 * δ) ^ 2 := by
          unfold normSq
          have h1 := Arithmetic.add_le_add_right_direct hreSqLe (z.im ^ 2)
          have h2 := Arithmetic.add_lt_add_left_direct himSq ((((2 * m + 1 : Nat) : Rational) * δ) ^ 2)
          exact rat_lt_of_le_of_lt h1 h2
        have hcoeffLe : (((2 * m + 1 : Nat) : Rational) * δ) ^ 2 + (2 * δ) ^ 2 ≤ rMin ^ 2 := by
          have hnat : (2 * m + 1) * (2 * m + 1) + 4 ≤ (2 * m + 3) * (2 * m + 3) := by
            have h2m : (2 * m) * (2 * m) = 4 * (m * m) := by
              rw [Nat.mul_assoc 2 m (2 * m), Nat.mul_comm m (2 * m), Nat.mul_assoc 2 m m, ← Nat.mul_assoc 2 2]
            have h1 : (2 * m + 1) * (2 * m + 1) + 4 = 4 * (m * m) + 4 * m + 5 := by
              rw [Nat.mul_add, nat_add_mul, nat_add_mul, h2m]; omega0
            have h2 : (2 * m + 3) * (2 * m + 3) = 4 * (m * m) + 12 * m + 9 := by
              rw [Nat.mul_add, nat_add_mul, nat_add_mul, h2m]; omega0
            omega0
          have hrat : (((2 * m + 1 : Nat) : Rational) ^ 2 + 4) ≤ ((2 * m + 3 : Nat) : Rational) ^ 2 := by
            have hc := natCast_le hnat
            rw [NatCast.add, NatCast.mul, NatCast.mul] at hc
            have hL : ((2 * m + 1 : Nat) : Rational) * ((2 * m + 1 : Nat) : Rational) + ((4 : Nat) : Rational) =
                ((2 * m + 1 : Nat) : Rational) ^ 2 + 4 := by
              change _ + (4 : Rational) = _; ring0
            have hR : ((2 * m + 3 : Nat) : Rational) * ((2 * m + 3 : Nat) : Rational) =
                ((2 * m + 3 : Nat) : Rational) ^ 2 := by ring0
            rw [hL, hR] at hc; exact hc
          have hmul := rat_mul_le_mul_right_direct hrat (Arithmetic.sq_nonneg_direct δ)
          have hL : (((2 * m + 1 : Nat) : Rational) ^ 2 + 4) * δ ^ 2 =
              (((2 * m + 1 : Nat) : Rational) * δ) ^ 2 + (2 * δ) ^ 2 := by ring0
          have hR : ((2 * m + 3 : Nat) : Rational) ^ 2 * δ ^ 2 = rMin ^ 2 := by
            unfold δ
            rw [Fraction.Field.div_eq_mul_inv_direct]
            have hre : ((2 * m + 3 : Nat) : Rational) ^ 2 * (rMin * ((2 * m + 3 : Nat) : Rational)⁻¹) ^ 2 =
                rMin ^ 2 * (((2 * m + 3 : Nat) : Rational) * ((2 * m + 3 : Nat) : Rational)⁻¹) ^ 2 := by ring0
            rw [hre, Fraction.Field.mul_inv_cancel _ (pos_ne_zero h2m3Pos)]; ring0
          rw [hL, hR] at hmul; exact hmul
        exact rat_not_lt_of_ge hz (rat_lt_of_lt_of_le htot hcoeffLe)
      cases Nat.decLt j₁.val j₂.val with
      | isTrue hlt => exact hwlog j₁.val j₂.val hlt (by have := j₂.isLt; omega0) h1 h2
      | isFalse hge => exact hwlog j₂.val j₁.val (by omega0) (by have := j₁.isLt; omega0) h2 h1

private def findBadDir {m : Nat} (z : Canonical) (δ : Rational) : (k : Nat) → k ≤ m + 1 → Fin (m + 1)
  | 0, _ => ⟨0, Nat.zero_lt_succ m⟩
  | k + 1, hk =>
      if (dirProj k z) ^ 2 < δ ^ 2 then ⟨k, hk⟩ else findBadDir z δ k (Nat.le_of_succ_le hk)

/-- **Finite `(m + 1)`-direction pigeonhole:** given `α : Fin m → Canonical` with `rMin^2 ≤ normSq (α r)`
(`0 < rMin`), there exists `j* : Fin (m + 1)` such that for ALL `r : Fin m`,
`(rMin / (2 m + 3))^2 ≤ (dirProj j*.val (α r))^2`. -/
private theorem exists_good_direction {m : Nat} (α : Fin m → Canonical) {rMin : Rational}
    (hr : 0 < rMin) (hα : ∀ r : Fin m, rMin ^ 2 ≤ normSq (α r)) :
    ∃ jStar : Fin (m + 1), ∀ r : Fin m,
      (rMin / ((2 * m + 3 : Nat) : Rational)) ^ 2 ≤ (dirProj jStar.val (α r)) ^ 2 := by
  let δ : Rational := rMin / ((2 * m + 3 : Nat) : Rational)
  let findBad : Fin m → Fin (m + 1) := fun r => findBadDir (α r) δ (m + 1) (Nat.le_refl (m + 1))
  have hbadSpec : ∀ (r : Fin m) (j : Fin (m + 1)),
      (dirProj j.val (α r)) ^ 2 < δ ^ 2 → findBad r = j := by
    intro r j hj
    have hgo : ∀ (k : Nat) (hk : k ≤ m + 1), j.val < k →
        findBadDir (α r) δ k hk = j := by
      intro k; induction k with
      | zero => intro _ hlt; exact False.elim (Nat.not_lt_zero _ hlt)
      | succ k ihk =>
          intro hk hlt
          change (if (dirProj k (α r)) ^ 2 < δ ^ 2 then (⟨k, hk⟩ : Fin (m + 1))
            else findBadDir (α r) δ k (Nat.le_of_succ_le hk)) = j
          by_cases hcond : (dirProj k (α r)) ^ 2 < δ ^ 2
          · rw [ite_eq_left hcond]
            exact dirProj_small_unique hr (hα r) hcond hj
          · rw [ite_eq_right hcond]
            have hne : j.val ≠ k := by
              intro heq; rw [← heq] at hcond; exact hcond hj
            exact ihk (Nat.le_of_succ_le hk) (by omega0)
    exact hgo (m + 1) (Nat.le_refl (m + 1)) j.isLt
  obtain ⟨jStar, hjStar⟩ := exists_unhit_fin findBad
  refine ⟨jStar, fun r => ?_⟩
  cases Basic.le_total (δ ^ 2) ((dirProj jStar.val (α r)) ^ 2) with
  | inl hge => exact hge
  | inr hle =>
      cases rat_lt_or_eq_of_le hle with
      | inl hlt => exact False.elim (hjStar r (hbadSpec r jStar hlt))
      | inr heq => rw [heq]

/-! ## Finite equivalence-relation double-sum positivity (zero `Quotient`, zero `WellFounded.fix`) -/

private def listSumInt {α : Type} (f : α → Int) : List α → Int
  | [] => 0
  | x :: xs => f x + listSumInt f xs

private theorem listSumInt_append {α : Type} (f : α → Int) :
    ∀ l₁ l₂ : List α, listSumInt f (l₁ ++ l₂) = listSumInt f l₁ + listSumInt f l₂
  | [], l₂ => by change listSumInt f l₂ = 0 + listSumInt f l₂; ring0
  | x :: xs, l₂ => by
      change f x + listSumInt f (xs ++ l₂) = (f x + listSumInt f xs) + listSumInt f l₂
      rw [listSumInt_append f xs l₂]; ring0

private theorem listSumInt_congr {α : Type} {f g : α → Int} :
    ∀ l : List α, (∀ x ∈ l, f x = g x) → listSumInt f l = listSumInt g l
  | [], _ => rfl
  | x :: xs, h => by
      change f x + listSumInt f xs = g x + listSumInt g xs
      rw [h x (List.mem_cons_self ..), listSumInt_congr xs (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem listSumInt_zero {α : Type} : ∀ l : List α, listSumInt (fun _ => (0 : Int)) l = 0
  | [] => rfl
  | _ :: xs => by change 0 + listSumInt (fun _ => (0 : Int)) xs = 0; rw [listSumInt_zero xs]; ring0

private theorem listSumInt_add {α : Type} (f g : α → Int) :
    ∀ l : List α, listSumInt (fun x => f x + g x) l = listSumInt f l + listSumInt g l
  | [] => by change (0 : Int) = 0 + 0; ring0
  | x :: xs => by
      change (f x + g x) + listSumInt (fun y => f y + g y) xs =
        (f x + listSumInt f xs) + (g x + listSumInt g xs)
      rw [listSumInt_add f g xs]; ring0

private theorem listSumInt_mul_left {α : Type} (c : Int) (f : α → Int) :
    ∀ l : List α, listSumInt (fun x => c * f x) l = c * listSumInt f l
  | [] => by change (0 : Int) = c * 0; ring0
  | x :: xs => by
      change c * f x + listSumInt (fun y => c * f y) xs = c * (f x + listSumInt f xs)
      rw [listSumInt_mul_left c f xs]; ring0

private theorem listSumInt_filter_split {α : Type} (p : α → Bool) (f : α → Int) :
    ∀ l : List α, listSumInt f l = listSumInt f (l.filter p) + listSumInt f (l.filter (fun x => !(p x)))
  | [] => by change (0 : Int) = 0 + 0; ring0
  | x :: xs => by
      have ih := listSumInt_filter_split p f xs
      cases hp : p x with
      | true =>
          have hnp : (!p x) = false := by rw [hp]; rfl
          rw [list_filter_cons_true xs hp, list_filter_cons_false xs hnp]
          change f x + listSumInt f xs = (f x + listSumInt f (xs.filter p)) +
            listSumInt f (xs.filter (fun y => !p y))
          rw [ih]; ring0
      | false =>
          have hnp : (!p x) = true := by rw [hp]; rfl
          rw [list_filter_cons_false xs hp, list_filter_cons_true xs hnp]
          change f x + listSumInt f xs = listSumInt f (xs.filter p) +
            (f x + listSumInt f (xs.filter (fun y => !p y)))
          rw [ih]; ring0

private theorem list_filter_length_le {α : Type} (p : α → Bool) :
    ∀ l : List α, (l.filter p).length ≤ l.length
  | [] => Nat.le_refl 0
  | x :: xs => by
      have ih := list_filter_length_le p xs
      cases hp : p x with
      | true =>
          rw [list_filter_cons_true xs hp]
          change (xs.filter p).length + 1 ≤ xs.length + 1; omega0
      | false =>
          rw [list_filter_cons_false xs hp]
          change (xs.filter p).length ≤ xs.length + 1; omega0

private theorem list_mem_filter_iff {α : Type} (p : α → Bool) :
    ∀ (l : List α) (x : α), (x ∈ l.filter p → x ∈ l ∧ p x = true) ∧ (x ∈ l → p x = true → x ∈ l.filter p)
  | [], _ => ⟨(fun h => by cases h), (fun h _ => by cases h)⟩
  | a :: as, x => by
      have ih := list_mem_filter_iff p as x
      cases hp : p a with
      | true =>
          rw [list_filter_cons_true as hp]
          constructor
          · intro hm; cases hm with
            | head => exact ⟨List.mem_cons_self .., hp⟩
            | tail _ ht => exact ⟨List.mem_cons_of_mem a (ih.1 ht).1, (ih.1 ht).2⟩
          · intro hm hpx; cases hm with
            | head => exact List.mem_cons_self ..
            | tail _ ht => exact List.mem_cons_of_mem a (ih.2 ht hpx)
      | false =>
          rw [list_filter_cons_false as hp]
          constructor
          · intro hm; exact ⟨List.mem_cons_of_mem a (ih.1 hm).1, (ih.1 hm).2⟩
          · intro hm hpx; cases hm with
            | head => rw [hp] at hpx; cases hpx
            | tail _ ht => exact ih.2 ht hpx

private def eqDoubleSum {α : Type} (R : α → α → Bool) (w : α → Int) (l : List α) : Int :=
  listSumInt (fun s => listSumInt (fun t => if R s t = true then w s * w t else 0) l) l

private theorem eqDoubleSum_nonneg_aux {α : Type} (R : α → α → Bool) (w : α → Int) :
    ∀ (bound : Nat) (l : List α),
      l.length ≤ bound →
      (∀ x ∈ l, R x x = true) →
      (∀ x ∈ l, ∀ y ∈ l, R x y = R y x) →
      (∀ x ∈ l, ∀ y ∈ l, ∀ z ∈ l, R x y = true → R y z = true → R x z = true) →
      0 ≤ eqDoubleSum R w l
  | 0, [], _, _, _, _ => by change (0 : Int) ≤ 0; decide
  | 0, _ :: _, hlen, _, _, _ => False.elim (by change _ + 1 ≤ 0 at hlen; omega0)
  | bound + 1, [], _, _, _, _ => by change (0 : Int) ≤ 0; decide
  | bound + 1, a :: rest, hlen, hrefl, hsymm, htrans => by
      let L := a :: rest
      let C := L.filter (R a)
      let D := L.filter (fun x => !(R a x))
      -- `D.length ≤ rest.length ≤ bound` because `R a a = true` drops `a`!
      have hRaa : R a a = true := hrefl a (List.mem_cons_self ..)
      have hDeq : D = rest.filter (fun x => !(R a x)) :=
        list_filter_cons_false rest (show (!R a a) = false by rw [hRaa]; rfl)
      have hDlen : D.length ≤ bound := by
        rw [hDeq]
        have h1 := list_filter_length_le (fun x => !(R a x)) rest
        change rest.length + 1 ≤ bound + 1 at hlen
        omega0
      have hDsub : ∀ x ∈ D, x ∈ L := fun x hx => (list_mem_filter_iff _ L x).1 hx |>.1
      have hCsub : ∀ x ∈ C, x ∈ L := fun x hx => (list_mem_filter_iff _ L x).1 hx |>.1
      have hCpred : ∀ x ∈ C, R a x = true := fun x hx => (list_mem_filter_iff _ L x).1 hx |>.2
      have hDpred : ∀ x ∈ D, R a x = false := by
        intro x hx
        have h := (list_mem_filter_iff _ L x).1 hx |>.2
        cases hr : R a x with
        | false => rfl
        | true => rw [hr] at h; cases h
      -- Split both outer and inner sums into `C` and `D`: cross terms vanish!
      have hcrossCD : ∀ x ∈ C, ∀ y ∈ D, R x y = false := by
        intro x hx y hy
        cases hxy : R x y with
        | false => rfl
        | true =>
            have h1 := htrans a (List.mem_cons_self ..) x (hCsub x hx) y (hDsub y hy) (hCpred x hx) hxy
            rw [hDpred y hy] at h1; cases h1
      have hcrossDC : ∀ x ∈ D, ∀ y ∈ C, R x y = false := by
        intro x hx y hy
        rw [hsymm x (hDsub x hx) y (hCsub y hy)]
        exact hcrossCD y hy x hx
      have hCC : ∀ x ∈ C, ∀ y ∈ C, R x y = true := by
        intro x hx y hy
        have hxa : R x a = true := by
          rw [hsymm x (hCsub x hx) a (List.mem_cons_self ..)]; exact hCpred x hx
        exact htrans x (hCsub x hx) a (List.mem_cons_self ..) y (hCsub y hy) hxa (hCpred y hy)
      have hsplit : eqDoubleSum R w L = (listSumInt w C) * (listSumInt w C) + eqDoubleSum R w D := by
        unfold eqDoubleSum
        rw [listSumInt_filter_split (R a) _ L]
        have h1 : listSumInt (fun s => listSumInt (fun t => if R s t = true then w s * w t else 0) L) C =
            (listSumInt w C) * (listSumInt w C) := by
          have hinner : ∀ s ∈ C,
              listSumInt (fun t => if R s t = true then w s * w t else 0) L = w s * listSumInt w C := by
            intro s hs
            rw [listSumInt_filter_split (R a) _ L]
            have hD0 : listSumInt (fun t => if R s t = true then w s * w t else 0) D = 0 := by
              rw [listSumInt_congr (g := fun _ => (0 : Int)) D (fun t ht => by
                rw [hcrossCD s hs t ht]; exact ite_eq_right (by decide)), listSumInt_zero]
            have hC1 : listSumInt (fun t => if R s t = true then w s * w t else 0) C = w s * listSumInt w C := by
              rw [listSumInt_congr (g := fun t => w s * w t) C (fun t ht => by
                rw [hCC s hs t ht]; exact ite_eq_left rfl), listSumInt_mul_left]
            rw [hC1, hD0]; ring0
          rw [listSumInt_congr C hinner]
          have hmulR : ∀ (c : Int) (l : List α), listSumInt (fun s => w s * c) l = listSumInt w l * c := by
            intro c l; induction l with
            | nil => change (0 : Int) = 0 * c; ring0
            | cons x xs ih =>
                change w x * c + listSumInt (fun s => w s * c) xs = (w x + listSumInt w xs) * c
                rw [ih]; ring0
          exact hmulR (listSumInt w C) C
        have h2 : listSumInt (fun s => listSumInt (fun t => if R s t = true then w s * w t else 0) L) D =
            listSumInt (fun s => listSumInt (fun t => if R s t = true then w s * w t else 0) D) D := by
          apply listSumInt_congr D
          intro s hs
          rw [listSumInt_filter_split (R a) _ L]
          have hC0 : listSumInt (fun t => if R s t = true then w s * w t else 0) C = 0 := by
            rw [listSumInt_congr (g := fun _ => (0 : Int)) C (fun t ht => by
              rw [hcrossDC s hs t ht]; exact ite_eq_right (by decide)), listSumInt_zero]
          rw [hC0]; ring0
        rw [h1, h2]
      have hDnn : 0 ≤ eqDoubleSum R w D :=
        eqDoubleSum_nonneg_aux R w bound D hDlen
          (fun x hx => hrefl x (hDsub x hx))
          (fun x hx y hy => hsymm x (hDsub x hx) y (hDsub y hy))
          (fun x hx y hy z hz => htrans x (hDsub x hx) y (hDsub y hy) z (hDsub z hz))
      have hsqNN : (0 : Int) ≤ (listSumInt w C) * (listSumInt w C) := by
        cases listSumInt w C with
        | ofNat n => exact Int.natCast_nonneg (n * n)
        | negSucc n =>
            change (0 : Int) ≤ Int.ofNat ((n + 1) * (n + 1))
            exact Int.natCast_nonneg _
      rw [hsplit]
      exact Int.add_nonneg hsqNN hDnn

/-- If `R` is a decidable equivalence relation on a duplicate-free list `L` and `sStar ∈ L` has
singleton equivalence class (`∀ t ∈ L, R sStar t = true → t = sStar`), then
`w sStar * w sStar ≤ eqDoubleSum R w L`. -/
private theorem eqDoubleSum_ge_singleton_sq {α : Type} (R : α → α → Bool) (w : α → Int) (L : List α)
    (sStar : α) (hsMem : sStar ∈ L) (hsOnce : L.filter (R sStar) = [sStar])
    (hrefl : ∀ x ∈ L, R x x = true)
    (hsymm : ∀ x ∈ L, ∀ y ∈ L, R x y = R y x)
    (htrans : ∀ x ∈ L, ∀ y ∈ L, ∀ z ∈ L, R x y = true → R y z = true → R x z = true) :
    w sStar * w sStar ≤ eqDoubleSum R w L := by
  let C := L.filter (R sStar)
  let D := L.filter (fun x => !(R sStar x))
  have hDsub : ∀ x ∈ D, x ∈ L := fun x hx => (list_mem_filter_iff _ L x).1 hx |>.1
  have hCsub : ∀ x ∈ C, x ∈ L := fun x hx => (list_mem_filter_iff _ L x).1 hx |>.1
  have hCpred : ∀ x ∈ C, R sStar x = true := fun x hx => (list_mem_filter_iff _ L x).1 hx |>.2
  have hDpred : ∀ x ∈ D, R sStar x = false := by
    intro x hx
    have h := (list_mem_filter_iff _ L x).1 hx |>.2
    cases hr : R sStar x with | false => rfl | true => rw [hr] at h; cases h
  have hcrossCD : ∀ x ∈ C, ∀ y ∈ D, R x y = false := by
    intro x hx y hy
    cases hxy : R x y with
    | false => rfl
    | true =>
        have h1 := htrans sStar hsMem x (hCsub x hx) y (hDsub y hy) (hCpred x hx) hxy
        rw [hDpred y hy] at h1; cases h1
  have hcrossDC : ∀ x ∈ D, ∀ y ∈ C, R x y = false := by
    intro x hx y hy
    rw [hsymm x (hDsub x hx) y (hCsub y hy)]
    exact hcrossCD y hy x hx
  have hCC : ∀ x ∈ C, ∀ y ∈ C, R x y = true := by
    intro x hx y hy
    have hxs : R x sStar = true := by rw [hsymm x (hCsub x hx) sStar hsMem]; exact hCpred x hx
    exact htrans x (hCsub x hx) sStar hsMem y (hCsub y hy) hxs (hCpred y hy)
  have hsplit : eqDoubleSum R w L = (listSumInt w C) * (listSumInt w C) + eqDoubleSum R w D := by
    unfold eqDoubleSum
    rw [listSumInt_filter_split (R sStar) _ L]
    have h1 : listSumInt (fun s => listSumInt (fun t => if R s t = true then w s * w t else 0) L) C =
        (listSumInt w C) * (listSumInt w C) := by
      have hinner : ∀ s ∈ C,
          listSumInt (fun t => if R s t = true then w s * w t else 0) L = w s * listSumInt w C := by
        intro s hs
        rw [listSumInt_filter_split (R sStar) _ L]
        have hD0 : listSumInt (fun t => if R s t = true then w s * w t else 0) D = 0 := by
          rw [listSumInt_congr (g := fun _ => (0 : Int)) D (fun t ht => by
            rw [hcrossCD s hs t ht]; exact ite_eq_right (by decide)), listSumInt_zero]
        have hC1 : listSumInt (fun t => if R s t = true then w s * w t else 0) C = w s * listSumInt w C := by
          rw [listSumInt_congr (g := fun t => w s * w t) C (fun t ht => by
            rw [hCC s hs t ht]; exact ite_eq_left rfl), listSumInt_mul_left]
        rw [hC1, hD0]; ring0
      rw [listSumInt_congr C hinner]
      have hmulR : ∀ (c : Int) (l : List α), listSumInt (fun s => w s * c) l = listSumInt w l * c := by
        intro c l; induction l with
        | nil => change (0 : Int) = 0 * c; ring0
        | cons x xs ih =>
            change w x * c + listSumInt (fun s => w s * c) xs = (w x + listSumInt w xs) * c
            rw [ih]; ring0
      exact hmulR (listSumInt w C) C
    have h2 : listSumInt (fun s => listSumInt (fun t => if R s t = true then w s * w t else 0) L) D =
        listSumInt (fun s => listSumInt (fun t => if R s t = true then w s * w t else 0) D) D := by
      apply listSumInt_congr D
      intro s hs
      rw [listSumInt_filter_split (R sStar) _ L]
      have hC0 : listSumInt (fun t => if R s t = true then w s * w t else 0) C = 0 := by
        rw [listSumInt_congr (g := fun _ => (0 : Int)) C (fun t ht => by
          rw [hcrossDC s hs t ht]; exact ite_eq_right (by decide)), listSumInt_zero]
      rw [hC0]; ring0
    rw [h1, h2]
  have hCsum : listSumInt w C = w sStar := by
    change listSumInt w (L.filter (R sStar)) = w sStar
    rw [hsOnce]; change w sStar + 0 = w sStar; ring0
  have hDnn : 0 ≤ eqDoubleSum R w D :=
    eqDoubleSum_nonneg_aux R w D.length D (Nat.le_refl D.length)
      (fun x hx => hrefl x (hDsub x hx))
      (fun x hx y hy => hsymm x (hDsub x hx) y (hDsub y hy))
      (fun x hx y hy z hz => htrans x (hDsub x hx) y (hDsub y hy) z (hDsub z hz))
  rw [hsplit, hCsum]
  omega0

/-! ## Conjugate-symmetric weights and orbit-closed blocks `lwBlocks P2 d m` -/

public section

/-- Symmetric convolution coefficient `b_k = ∑_{j=0}^{d - k} coeff P j * coeff P (j + k)` (`0 ≤ k ≤ d`). -/
@[expose] def symCoeff (P : List Int) (d k : Nat) : Int :=
  Prefix.prefixSum (d - k + 1) (fun j => coeff P j * coeff P (j + k))

/-- Product of `symCoeff P d |w_r|` across coordinates `r : Fin m` of `w : IntVec m`. -/
@[expose] def prodWeight (P : List Int) (d : Nat) : ∀ {m : Nat}, IntVec m → Int
  | 0, .nil => 1
  | _ + 1, .cons a rest => symCoeff P d a.natAbs * prodWeight P d rest

/-- Constructive boolean membership test on `List Int`. -/
@[expose] def intMem (v : Int) : List Int → Bool
  | [] => false
  | a :: rest => if v = a then true else intMem v rest

/-- Deduplicate a list of integers while dropping `0`. -/
@[expose] def dedupNonzero : List Int → List Int
  | [] => []
  | v :: rest =>
      let tail := dedupNonzero rest
      if v = 0 then tail
      else if intMem v tail then tail
      else v :: tail

/-- Nonzero distinct weight values of `prodWeight P d` on `boxVecs d m`. -/
@[expose] def lwWeightVals (P : List Int) (d m : Nat) : List Int :=
  dedupNonzero ((boxVecs d m).map (prodWeight P d))

/-- Conjugate-symmetric `OrbitClosed` weight blocks partitioning the nonzero-weight vectors of `boxVecs d m`. -/
@[expose] def lwBlocks (P : List Int) (d m : Nat) : List (Int × List (IntVec m)) :=
  (lwWeightVals P d m).map fun v =>
    (v, (boxVecs d m).filter fun w => decide (prodWeight P d w = v))

end

private def finProdInt : ∀ {m : Nat}, (Fin m → Int) → Int
  | 0, _ => 1
  | _ + 1, f => f 0 * finProdInt (fun j => f j.succ)

private theorem finProdInt_congr : ∀ {m : Nat} (f g : Fin m → Int),
    (∀ r : Fin m, f r = g r) → finProdInt f = finProdInt g
  | 0, _, _, _ => rfl
  | _ + 1, f, g, h => by
      change f 0 * finProdInt (fun j => f j.succ) = g 0 * finProdInt (fun j => g j.succ)
      rw [h 0, finProdInt_congr (fun j => f j.succ) (fun j => g j.succ) (fun j => h j.succ)]

private theorem prodWeight_eq_finProd (P : List Int) (d : Nat) :
    ∀ {m : Nat} (w : IntVec m),
      prodWeight P d w = finProdInt (fun r : Fin m => symCoeff P d (w.get r).natAbs)
  | 0, .nil => rfl
  | _ + 1, .cons a rest => by
      change symCoeff P d a.natAbs * prodWeight P d rest =
        symCoeff P d a.natAbs * finProdInt (fun j => symCoeff P d (rest.get j).natAbs)
      rw [prodWeight_eq_finProd P d rest]

private theorem finProdInt_swap {m : Nat} (f : Fin m → Int) (i j : Fin m) :
    finProdInt (fun r => f (if r = i then j else if r = j then i else r)) =
      finProdInt f := by
  -- Prove swap invariance by induction on `m`!
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ihm =>
      -- Helper: multiplying out a swapped element at index `0` vs `k.succ`.
      have hswap0 : ∀ (g : Fin (m + 1) → Int) (k : Fin m),
          finProdInt (fun r => g (if r = 0 then k.succ else if r = k.succ then 0 else r)) =
            finProdInt g := by
        intro g k
        -- Prove by induction on `m` generalizing `g` and `k`!
        clear ihm i j f
        induction m with
        | zero => exact Fin.elim0 k
        | succ m' ihm' =>
            refine Fin.cases ?_ ?_ k
            · -- Swap `0` and `1`:
              change g (1 : Fin (m' + 2)) * (g 0 * finProdInt (fun r : Fin m' =>
                g (if r.succ.succ = 0 then (1 : Fin (m' + 2))
                  else if r.succ.succ = 1 then 0 else r.succ.succ))) =
                g 0 * (g 1 * finProdInt (fun r : Fin m' => g r.succ.succ))
              have htail : finProdInt (fun r : Fin m' =>
                  g (if r.succ.succ = 0 then (1 : Fin (m' + 2))
                    else if r.succ.succ = 1 then 0 else r.succ.succ)) =
                  finProdInt (fun r : Fin m' => g r.succ.succ) := by
                apply finProdInt_congr
                intro r
                have hne0 : r.succ.succ ≠ (0 : Fin (m' + 2)) := by
                  intro h; have hv := congrArg Fin.val h; change r.val + 2 = 0 at hv; omega0
                have hne1 : r.succ.succ ≠ (1 : Fin (m' + 2)) := by
                  intro h; have hv := congrArg Fin.val h; change r.val + 2 = 1 at hv; omega0
                rw [ite_eq_right hne0, ite_eq_right hne1]
              rw [htail]; ring0
            · intro k'
              -- Swap `0` and `k'.succ.succ`: peel `1` outside and apply `ihm'`!
              let g' : Fin (m' + 1) → Int := fun r =>
                Fin.cases (g 0) (fun q => g q.succ.succ) r
              have hL : finProdInt
                  (fun r : Fin (m' + 2) => g (if r = 0 then k'.succ.succ else if r = k'.succ.succ then 0 else r)) =
                  g 1 * finProdInt
                    (fun r : Fin (m' + 1) => g' (if r = 0 then k'.succ else if r = k'.succ then 0 else r)) := by
                change g k'.succ.succ * (g (if (1 : Fin (m' + 2)) = 0 then k'.succ.succ
                  else if (1 : Fin (m' + 2)) = k'.succ.succ then 0 else 1) *
                  finProdInt (fun q : Fin m' =>
                    g (if q.succ.succ = 0 then k'.succ.succ else if q.succ.succ =
                      k'.succ.succ then 0 else q.succ.succ))) =
                  g 1 * (g k'.succ.succ * finProdInt (fun q : Fin m' =>
                    g' (if q.succ = 0 then k'.succ else if q.succ = k'.succ then 0 else q.succ)))
                have h10 : (1 : Fin (m' + 2)) ≠ 0 := by intro h; cases h
                have h1k : (1 : Fin (m' + 2)) ≠ k'.succ.succ := by
                  intro h; have hv := congrArg Fin.val h; change 1 = k'.val + 2 at hv; omega0
                rw [ite_eq_right h10, ite_eq_right h1k]
                have ht : finProdInt (fun q : Fin m' =>
                    g (if q.succ.succ = 0 then k'.succ.succ else if q.succ.succ =
                      k'.succ.succ then 0 else q.succ.succ)) =
                    finProdInt (fun q : Fin m' =>
                      g' (if q.succ = 0 then k'.succ else if q.succ = k'.succ then 0 else q.succ)) := by
                  apply finProdInt_congr
                  intro q
                  have hq0 : q.succ.succ ≠ (0 : Fin (m' + 2)) := by
                    intro h; have hv := congrArg Fin.val h; change q.val + 2 = 0 at hv; omega0
                  have hq0' : q.succ ≠ (0 : Fin (m' + 1)) := by
                    intro h; have hv := congrArg Fin.val h; change q.val + 1 = 0 at hv; omega0
                  rw [ite_eq_right hq0, ite_eq_right hq0']
                  cases Nat.decEq q.val k'.val with
                  | isTrue heq =>
                      have h1 : q.succ.succ = k'.succ.succ := Fin.ext (by change q.val + 2 = k'.val + 2; omega0)
                      have h2 : q.succ = k'.succ := Fin.ext (by change q.val + 1 = k'.val + 1; omega0)
                      rw [ite_eq_left h1, ite_eq_left h2]; rfl
                  | isFalse hne =>
                      have h1 : q.succ.succ ≠ k'.succ.succ := fun h => hne (by
                        have hv := congrArg Fin.val h; change q.val + 2 = k'.val + 2 at hv; omega0)
                      have h2 : q.succ ≠ k'.succ := fun h => hne (by
                        have hv := congrArg Fin.val h; change q.val + 1 = k'.val + 1 at hv; omega0)
                      rw [ite_eq_right h1, ite_eq_right h2]; rfl
                rw [ht]; ring0
              have hR : finProdInt g = g 1 * finProdInt g' := by
                change g 0 * (g 1 * finProdInt (fun q : Fin m' => g q.succ.succ)) =
                  g 1 * (g 0 * finProdInt (fun q : Fin m' => g q.succ.succ))
                ring0
              rw [hL, hR, ihm' g' k']
      refine Fin.cases ?_ ?_ i
      · refine Fin.cases ?_ ?_ j
        · apply finProdInt_congr
          intro r
          cases Nat.decEq r.val 0 with
          | isTrue h => have hr : r = 0 := Fin.ext h; rw [ite_eq_left hr, hr]
          | isFalse h =>
              have hr : r ≠ 0 := fun he => h (congrArg Fin.val he)
              rw [ite_eq_right hr, ite_eq_right hr]
        · intro j'; exact hswap0 f j'
      · intro i'
        refine Fin.cases ?_ ?_ j
        · have hcomm : finProdInt (fun r : Fin (m + 1) => f (if r = i'.succ then (0 : Fin (m + 1)) else if r =
              0 then i'.succ else r)) =
              finProdInt (fun r : Fin (m + 1) => f (if r = 0 then i'.succ else if r = i'.succ then 0 else r)) := by
            apply finProdInt_congr
            intro r
            cases Nat.decEq r.val 0 with
            | isTrue h0 =>
                have hr0 : r = 0 := Fin.ext h0
                have hri : r ≠ i'.succ := by
                  intro h; have hv := congrArg Fin.val h; rw [h0] at hv; change 0 = i'.val + 1 at hv; omega0
                rw [ite_eq_right hri, ite_eq_left hr0, ite_eq_left hr0]
            | isFalse h0 =>
                have hr0 : r ≠ 0 := fun h => h0 (congrArg Fin.val h)
                cases Nat.decEq r.val (i'.val + 1) with
                | isTrue hi =>
                    have hri : r = i'.succ := Fin.ext hi
                    rw [ite_eq_left hri, ite_eq_right hr0, ite_eq_left hri]
                | isFalse hi =>
                    have hri : r ≠ i'.succ := fun h => hi (congrArg Fin.val h)
                    rw [ite_eq_right hri, ite_eq_right hr0, ite_eq_right hr0, ite_eq_right hri]
          change finProdInt
            (fun r : Fin (m + 1) => f (if r = i'.succ then (0 : Fin (m + 1)) else if r = 0 then i'.succ else r)) = _
          rw [hcomm]; exact hswap0 f i'
        · intro j'
          have h0 : (if (0 : Fin (m + 1)) = i'.succ then j'.succ else if (0 : Fin (m + 1)) =
            j'.succ then i'.succ else 0) = 0 := by
            have h1 : (0 : Fin (m + 1)) ≠ i'.succ := by intro h; cases h
            have h2 : (0 : Fin (m + 1)) ≠ j'.succ := by intro h; cases h
            rw [ite_eq_right h1, ite_eq_right h2]
          change f (if (0 : Fin (m + 1)) = i'.succ then j'.succ else if (0 : Fin (m + 1)) =
            j'.succ then i'.succ else 0) *
              finProdInt (fun r : Fin m =>
                f (if r.succ = i'.succ then j'.succ else if r.succ = j'.succ then i'.succ else r.succ)) =
            f 0 * finProdInt (fun r : Fin m => f r.succ)
          rw [h0]
          have htail : finProdInt (fun r : Fin m =>
              f (if r.succ = i'.succ then j'.succ else if r.succ = j'.succ then i'.succ else r.succ)) =
              finProdInt (fun r : Fin m => f (Fin.succ (if r = i' then j' else if r = j' then i' else r))) := by
            apply finProdInt_congr
            intro r
            cases Nat.decEq r.val i'.val with
            | isTrue hi =>
                have h1 : r = i' := Fin.ext hi
                have h2 : r.succ = i'.succ := Fin.ext (by change r.val + 1 = i'.val + 1; omega0)
                rw [ite_eq_left h2, ite_eq_left h1]
            | isFalse hi =>
                have h1 : r ≠ i' := fun h => hi (congrArg Fin.val h)
                have h2 : r.succ ≠ i'.succ := fun h => hi (by
                  have hv := congrArg Fin.val h; change r.val + 1 = i'.val + 1 at hv; omega0)
                rw [ite_eq_right h2, ite_eq_right h1]
                cases Nat.decEq r.val j'.val with
                | isTrue hj =>
                    have h3 : r = j' := Fin.ext hj
                    have h4 : r.succ = j'.succ := Fin.ext (by change r.val + 1 = j'.val + 1; omega0)
                    rw [ite_eq_left h4, ite_eq_left h3]
                | isFalse hj =>
                    have h3 : r ≠ j' := fun h => hj (congrArg Fin.val h)
                    have h4 : r.succ ≠ j'.succ := fun h => hj (by
                      have hv := congrArg Fin.val h; change r.val + 1 = j'.val + 1 at hv; omega0)
                    rw [ite_eq_right h4, ite_eq_right h3]
          rw [htail, ihm (fun r => f r.succ) i' j']

private theorem prodWeight_swap (P : List Int) (d : Nat) {m : Nat} (i j : Fin m) (w : IntVec m) :
    prodWeight P d (w.swap i j) = prodWeight P d w := by
  rw [prodWeight_eq_finProd, prodWeight_eq_finProd]
  have hget : finProdInt (fun r : Fin m => symCoeff P d ((w.swap i j).get r).natAbs) =
      finProdInt (fun r : Fin m => symCoeff P d (w.get (if r = i then j else if r = j then i else r)).natAbs) := by
    apply finProdInt_congr
    intro r; rw [intVec_get_swap]; rfl
  rw [hget]
  exact finProdInt_swap (fun r => symCoeff P d (w.get r).natAbs) i j

/-- Every block `(v, O) ∈ lwBlocks P d m` is `OrbitClosed O`. -/
public theorem orbitClosed_lwBlocks (P : List Int) (d m : Nat) :
    ∀ pair ∈ lwBlocks P d m, OrbitClosed pair.2 := by
  intro pair hmem
  have hmap : ∀ (vs : List Int), pair ∈ vs.map (fun v => (v, (boxVecs d m).filter fun w =>
      decide (prodWeight P d w = v))) → OrbitClosed pair.2 := by
    intro vs; induction vs with
    | nil => intro h; cases h
    | cons v rest ih =>
        intro hm; cases hm with
        | head =>
            apply orbitClosed_filter (orbitClosed_boxVecs d m)
            intro i j w
            rw [prodWeight_swap P d i j w]
        | tail _ ht => exact ih ht
  exact hmap (lwWeightVals P d m) hmem

/-! ## Exact 1D and `m`-D convolution identities (`boxVecs` ↔ `gridVecs × gridVecs`) -/

private def listSumC {α : Type} (f : α → Canonical) : List α → Canonical
  | [] => 0
  | x :: xs => f x + listSumC f xs

private theorem listSumC_append {α : Type} (f : α → Canonical) :
    ∀ l₁ l₂ : List α, listSumC f (l₁ ++ l₂) = listSumC f l₁ + listSumC f l₂
  | [], l₂ => by change listSumC f l₂ = 0 + listSumC f l₂; ring0
  | x :: xs, l₂ => by
      change f x + listSumC f (xs ++ l₂) = (f x + listSumC f xs) + listSumC f l₂
      rw [listSumC_append f xs l₂]; ring0

private theorem listSumC_map {α β : Type} (g : α → β) (f : β → Canonical) :
    ∀ l : List α, listSumC f (l.map g) = listSumC (fun x => f (g x)) l
  | [] => rfl
  | x :: xs => by
      change f (g x) + listSumC f (xs.map g) = f (g x) + listSumC (fun y => f (g y)) xs
      rw [listSumC_map g f xs]

private theorem listSumC_flatten {α : Type} (f : α → Canonical) :
    ∀ ls : List (List α), listSumC f ls.flatten = listSumC (listSumC f) ls
  | [] => rfl
  | l :: rest => by
      change listSumC f (l ++ rest.flatten) = listSumC f l + listSumC (listSumC f) rest
      rw [listSumC_append f l rest.flatten, listSumC_flatten f rest]

private theorem listSumC_congr {α : Type} {f g : α → Canonical} :
    ∀ l : List α, (∀ x ∈ l, f x = g x) → listSumC f l = listSumC g l
  | [], _ => rfl
  | x :: xs, h => by
      change f x + listSumC f xs = g x + listSumC g xs
      rw [h x (List.mem_cons_self ..), listSumC_congr xs (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem listSumC_add {α : Type} (f g : α → Canonical) :
    ∀ l : List α, listSumC (fun x => f x + g x) l = listSumC f l + listSumC g l
  | [] => by change (0 : Canonical) = 0 + 0; ring0
  | x :: xs => by
      change (f x + g x) + listSumC (fun y => f y + g y) xs =
        (f x + listSumC f xs) + (g x + listSumC g xs)
      rw [listSumC_add f g xs]; ring0

private theorem listSumC_sub {α : Type} (f g : α → Canonical) :
    ∀ l : List α, listSumC (fun x => f x - g x) l = listSumC f l - listSumC g l
  | [] => by change (0 : Canonical) = 0 - 0; ring0
  | x :: xs => by
      change (f x - g x) + listSumC (fun y => f y - g y) xs =
        (f x + listSumC f xs) - (g x + listSumC g xs)
      rw [listSumC_sub f g xs]; ring0

private theorem listSumC_mul_left {α : Type} (c : Canonical) (f : α → Canonical) :
    ∀ l : List α, listSumC (fun x => c * f x) l = c * listSumC f l
  | [] => by change (0 : Canonical) = c * 0; ring0
  | x :: xs => by
      change c * f x + listSumC (fun y => c * f y) xs = c * (f x + listSumC f xs)
      rw [listSumC_mul_left c f xs]; ring0

private theorem listSumC_swap {α β : Type} (f : α → β → Canonical) :
    ∀ (la : List α) (lb : List β),
      listSumC (fun a => listSumC (fun b => f a b) lb) la =
        listSumC (fun b => listSumC (fun a => f a b) la) lb
  | [], lb => by
      change (0 : Canonical) = listSumC (fun _ => 0) lb
      induction lb with
      | nil => rfl
      | cons _ r ihr => change (0 : Canonical) = 0 + listSumC (fun _ => 0) r; rw [← ihr]; ring0
  | a :: as, lb => by
      change listSumC (fun b => f a b) lb + listSumC (fun x => listSumC (fun b => f x b) lb) as =
        listSumC (fun b => f a b + listSumC (fun x => f x b) as) lb
      rw [listSumC_add, listSumC_swap f as lb]

private theorem listSumC_zero {α : Type} : ∀ l : List α, listSumC (fun _ => (0 : Canonical)) l = 0
  | [] => rfl
  | _ :: xs => by change 0 + listSumC (fun _ => (0 : Canonical)) xs = 0; rw [listSumC_zero xs]; ring0

private theorem listSumC_filter_split {α : Type} (p : α → Bool) (f : α → Canonical) :
    ∀ l : List α, listSumC f l = listSumC f (l.filter p) + listSumC f (l.filter (fun x => !(p x)))
  | [] => by change (0 : Canonical) = 0 + 0; ring0
  | x :: xs => by
      have ih := listSumC_filter_split p f xs
      cases hp : p x with
      | true =>
          have hnp : (!p x) = false := by rw [hp]; rfl
          rw [list_filter_cons_true xs hp, list_filter_cons_false xs hnp]
          change f x + listSumC f xs = (f x + listSumC f (xs.filter p)) +
            listSumC f (xs.filter (fun y => !p y))
          rw [ih]; ring0
      | false =>
          have hnp : (!p x) = true := by rw [hp]; rfl
          rw [list_filter_cons_false xs hp, list_filter_cons_true xs hnp]
          change f x + listSumC f xs = listSumC f (xs.filter p) +
            (f x + listSumC f (xs.filter (fun y => !p y)))
          rw [ih]; ring0

private theorem mem_of_intMem (x : Int) : ∀ l : List Int, intMem x l = true → x ∈ l
  | [], h => by cases h
  | a :: rest, h => by
      change (if x = a then true else intMem x rest) = true at h
      cases Int.decEq x a with
      | isTrue heq => rw [heq]; exact List.mem_cons_self ..
      | isFalse hne => rw [ite_eq_right hne] at h; exact List.mem_cons_of_mem a (mem_of_intMem x rest h)

private theorem not_mem_of_intMem_false (x : Int) : ∀ l : List Int, intMem x l = false → x ∉ l
  | [], _, h => by cases h
  | a :: rest, hf, hm => by
      change (if x = a then true else intMem x rest) = false at hf
      cases hm with
      | head => rw [ite_eq_left rfl] at hf; cases hf
      | tail _ ht =>
          cases Int.decEq x a with
          | isTrue heq => rw [ite_eq_left heq] at hf; cases hf
          | isFalse hne => rw [ite_eq_right hne] at hf; exact not_mem_of_intMem_false x rest hf ht

private theorem dedupNonzero_cons (x : Int) (rest : List Int) :
    dedupNonzero (x :: rest) =
      if x = 0 then dedupNonzero rest
      else if intMem x (dedupNonzero rest) then dedupNonzero rest
      else x :: dedupNonzero rest := rfl

private theorem dedupNonzero_spec (xs : List Int) :
    (∀ v ∈ dedupNonzero xs, v ≠ 0) ∧
    (∀ v ∈ xs, v ≠ 0 → v ∈ dedupNonzero xs) ∧
    (∀ (vs : List Int), vs = dedupNonzero xs → ∀ a rest, vs = a :: rest → a ∉ rest) := by
  induction xs with
  | nil => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ heq _ _ hc => by rw [heq] at hc; cases hc)⟩
  | cons x rest ih =>
      rw [dedupNonzero_cons]
      by_cases hx0 : x = 0
      · rw [ite_eq_left hx0]
        refine ⟨ih.1, ?_, ih.2.2⟩
        intro v hv hv0
        cases hv with
        | head => exact False.elim (hv0 hx0)
        | tail _ ht => exact ih.2.1 v ht hv0
      · rw [ite_eq_right hx0]
        cases hxin : intMem x (dedupNonzero rest) with
        | true =>
            refine ⟨ih.1, ?_, ih.2.2⟩
            intro v hv hv0
            cases hv with
            | head => exact mem_of_intMem x (dedupNonzero rest) hxin
            | tail _ ht => exact ih.2.1 v ht hv0
        | false =>
            refine ⟨?_, ?_, ?_⟩
            · intro v hv
              cases hv with
              | head => exact hx0
              | tail _ ht => exact ih.1 v ht
            · intro v hv hv0
              cases hv with
              | head => exact List.mem_cons_self ..
              | tail _ ht => exact List.mem_cons_of_mem x (ih.2.1 v ht hv0)
            · intro vs heq a r hc
              rw [heq] at hc
              cases hc
              exact not_mem_of_intMem_false x (dedupNonzero rest) hxin

private theorem dedupNonzero_list_partition {α : Type} (w : α → Int) (f : α → Canonical) (L : List α) :
    ∀ (vs : List Int),
      (∀ v ∈ vs, v ≠ 0) →
      (∀ x ∈ L, w x ≠ 0 → w x ∈ vs) →
      (∀ a rest, ∀ suffix : List Int, vs = suffix ++ a :: rest → a ∉ rest) →
      listSumC (fun v : Int => (v : Canonical) * listSumC f (L.filter (fun x => decide (w x = v)))) vs =
        listSumC (fun x => (w x : Canonical) * f x) L := by
  intro vs
  induction vs generalizing L with
  | nil =>
      intro _ hcov _
      change (0 : Canonical) = listSumC (fun x => (w x : Canonical) * f x) L
      have h0 : ∀ x ∈ L, (w x : Canonical) * f x = 0 := by
        intro x hx
        cases Int.decEq (w x) 0 with
        | isTrue hw0 => rw [hw0, IntCast.cast_zero]; ring0
        | isFalse hne => cases hcov x hx hne
      rw [listSumC_congr L h0, listSumC_zero]
  | cons v rest ih =>
      intro hnz hcov hnd
      have hnotmem : v ∉ rest := hnd v rest [] rfl
      have hndRest : ∀ a r suffix, rest = suffix ++ a :: r → a ∉ r :=
        fun a r suffix hs => hnd a r (v :: suffix) (by rw [hs]; rfl)
      let L1 := L.filter (fun x => decide (w x = v))
      let L2 := L.filter (fun x => !(decide (w x = v)))
      have hsplit := listSumC_filter_split (fun x => decide (w x = v)) (fun x => (w x : Canonical) * f x) L
      have hL1 : (v : Canonical) * listSumC f L1 = listSumC (fun x => (w x : Canonical) * f x) L1 := by
        rw [← listSumC_mul_left]
        apply listSumC_congr L1
        intro x hx
        have hpx := (list_mem_filter_iff (fun x => decide (w x = v)) L x).1 hx |>.2
        have hwx : w x = v := of_decide_eq_true hpx
        rw [hwx]
      have hcov2 : ∀ x ∈ L2, w x ≠ 0 → w x ∈ rest := by
        intro x hx hwx0
        have hm := (list_mem_filter_iff _ L x).1 hx
        have hne : w x ≠ v := by
          intro heq
          have hd : decide (w x = v) = true := decide_eq_true heq
          have h2 := hm.2
          rw [hd] at h2; cases h2
        cases hcov x hm.1 hwx0 with
        | head => exact False.elim (hne rfl)
        | tail _ ht => exact ht
      have hrestEq : listSumC (fun u : Int => (u : Canonical) * listSumC f (L.filter (fun x => decide (w x =
        u)))) rest =
          listSumC (fun u : Int => (u : Canonical) * listSumC f (L2.filter (fun x => decide (w x = u)))) rest := by
        apply listSumC_congr rest
        intro u hu
        congr 1
        have huv : u ≠ v := fun heq => hnotmem (heq ▸ hu)
        have hflEq : L.filter (fun x => decide (w x = u)) = L2.filter (fun x => decide (w x = u)) := by
          clear ih hcov hcov2 hsplit hL1 hnd hndRest hnz
          induction L with
          | nil => rfl
          | cons a as ihas =>
              cases Int.decEq (w a) v with
              | isTrue hav =>
                  have hdv : (!decide (w a = v)) = false := by rw [decide_eq_true hav]; rfl
                  have hdu : decide (w a = u) = false := decide_eq_false (by rw [hav]; exact fun h => huv h.symm)
                  change List.filter (fun x => decide (w x = u)) (a :: as) =
                    List.filter (fun x => decide (w x = u)) (List.filter (fun x => !decide (w x = v)) (a :: as))
                  rw [list_filter_cons_false (p := fun x => decide (w x = u)) as hdu,
                    list_filter_cons_false (p := fun x => !decide (w x = v)) as hdv]
                  exact ihas
              | isFalse hav =>
                  have hdv : (!decide (w a = v)) = true := by rw [decide_eq_false hav]; rfl
                  change List.filter (fun x => decide (w x = u)) (a :: as) =
                    List.filter (fun x => decide (w x = u)) (List.filter (fun x => !decide (w x = v)) (a :: as))
                  rw [list_filter_cons_true (p := fun x => !decide (w x = v)) as hdv]
                  cases hdu : decide (w a = u) with
                  | true =>
                      rw [list_filter_cons_true (p := fun x => decide (w x = u)) as hdu,
                        list_filter_cons_true (p := fun x => decide (w x = u)) _ hdu]
                      exact congrArg (a :: ·) ihas
                  | false =>
                      rw [list_filter_cons_false (p := fun x => decide (w x = u)) as hdu,
                        list_filter_cons_false (p := fun x => decide (w x = u)) _ hdu]
                      exact ihas
        rw [hflEq]
      change (v : Canonical) * listSumC f L1 +
          listSumC (fun u : Int => (u : Canonical) * listSumC f (L.filter (fun x => decide (w x = u)))) rest = _
      rw [hL1, hrestEq, ih L2 (fun u hu => hnz u (List.mem_cons_of_mem v hu)) hcov2 hndRest, ← hsplit]

private theorem dedupNonzero_nodup_suffix (xs : List Int) :
    ∀ a rest suffix, dedupNonzero xs = suffix ++ a :: rest → a ∉ rest := by
  induction xs with
  | nil =>
      intro a rest suffix h
      cases suffix with
      | nil => cases h
      | cons _ _ => cases h
  | cons x tl ih =>
      intro a rest suffix h
      rw [dedupNonzero_cons] at h
      by_cases hx0 : x = 0
      · rw [ite_eq_left hx0] at h; exact ih a rest suffix h
      · rw [ite_eq_right hx0] at h
        cases hxin : intMem x (dedupNonzero tl) with
        | true =>
            rw [hxin] at h
            change dedupNonzero tl = suffix ++ a :: rest at h
            exact ih a rest suffix h
        | false =>
            rw [hxin] at h
            change x :: dedupNonzero tl = suffix ++ a :: rest at h
            cases suffix with
            | nil => cases h; exact not_mem_of_intMem_false x (dedupNonzero tl) hxin
            | cons b bs =>
                change x :: dedupNonzero tl = b :: (bs ++ a :: rest) at h
                exact ih a rest bs (List.cons.inj h).2

private theorem list_mem_map_of_mem {α β : Type} (f : α → β) :
    ∀ (l : List α) (x : α), x ∈ l → f x ∈ l.map f
  | [], _, h => by cases h
  | a :: as, x, h => by
      cases h with
      | head => exact List.mem_cons_self ..
      | tail _ ht => exact List.mem_cons_of_mem (f a) (list_mem_map_of_mem f as x ht)

/-- Sum of `v * ∑_{w ∈ O} f w` over `(v, O) ∈ lwBlocks P d m` equals `∑_{w ∈ boxVecs d m} prodWeight P d w * f w`. -/
private theorem sum_lwBlocks_eq_boxVecs (P : List Int) (d m : Nat) (f : IntVec m → Canonical) :
    listSumC (fun pair => (pair.1 : Canonical) * listSumC f pair.2) (lwBlocks P d m) =
      listSumC (fun w => (prodWeight P d w : Canonical) * f w) (boxVecs d m) := by
  unfold lwBlocks
  rw [listSumC_map]
  exact dedupNonzero_list_partition (prodWeight P d) f (boxVecs d m) (lwWeightVals P d m)
    (dedupNonzero_spec _).1
    (fun w hw hnz => (dedupNonzero_spec _).2.1 (prodWeight P d w) (list_mem_map_of_mem _ _ w hw) hnz)
    (dedupNonzero_nodup_suffix _)

/-- Structural `0 .. d` natural list `[0, 1, ..., d]` as `Int`s (`gridRange d`). -/
private def gridRange : Nat → List Int
  | 0 => [0]
  | d + 1 => gridRange d ++ [((d + 1 : Nat) : Int)]

/-- All `(d + 1)^m` nonnegative grid vectors `{0, ..., d}^m`. -/
private def gridVecs (d m : Nat) : List (IntVec m) :=
  cartesianPower (gridRange d) m

/-- Coefficient product `∏_r coeff P (s_r.natAbs)` for `s ∈ gridVecs d m`. -/
private def gridWeight (P : List Int) : ∀ {m : Nat}, IntVec m → Int
  | 0, .nil => 1
  | _ + 1, .cons a rest => coeff P a.natAbs * gridWeight P rest

private theorem prefixSum_snoc_int (f : Nat → Int) :
    ∀ n : Nat, Prefix.prefixSum (n + 1) f = Prefix.prefixSum n f + f n
  | 0 => by
      rw [Prefix.prefixSum_succ, Prefix.prefixSum_zero]
      change f 0 + 0 = 0 + f 0; ring0
  | n + 1 => by
      rw [Prefix.prefixSum_succ (n + 1) f, Prefix.prefixSum_succ n f, prefixSum_snoc_int (fun i => f (i + 1)) n]
      ring0

private theorem prefixSum_snoc_can (f : Nat → Canonical) :
    ∀ n : Nat, Prefix.prefixSum (n + 1) f = Prefix.prefixSum n f + f n
  | 0 => by
      rw [Prefix.prefixSum_succ, Prefix.prefixSum_zero]
      change f 0 + 0 = 0 + f 0; ring0
  | n + 1 => by
      rw [Prefix.prefixSum_succ (n + 1) f, Prefix.prefixSum_succ n f, prefixSum_snoc_can (fun i => f (i + 1)) n]
      ring0

private theorem listSumC_rangeLoop (f : Nat → Canonical) :
    ∀ (n : Nat) (acc : List Nat),
      listSumC f (List.range.loop n acc) = Prefix.prefixSum n f + listSumC f acc
  | 0, acc => by change listSumC f acc = 0 + listSumC f acc; ring0
  | n + 1, acc => by
      change listSumC f (List.range.loop n (n :: acc)) = _
      rw [listSumC_rangeLoop f n (n :: acc), prefixSum_snoc_can f n]
      change Prefix.prefixSum n f + (f n + listSumC f acc) = _
      ring0

private theorem listSumC_symRange (d : Nat) (f : Int → Canonical) :
    listSumC f (symRange d) = Prefix.prefixSum (2 * d + 1) (fun k : Nat => f ((k : Int) - (d : Int))) := by
  unfold symRange
  rw [listSumC_map]
  change listSumC (fun k : Nat => f ((k : Int) - (d : Int))) (List.range.loop (2 * d + 1) []) = _
  rw [listSumC_rangeLoop]
  change Prefix.prefixSum (2 * d + 1) _ + 0 = _; ring0

private theorem listSumC_gridRange (f : Int → Canonical) :
    ∀ d : Nat, listSumC f (gridRange d) = Prefix.prefixSum (d + 1) (fun j : Nat => f (j : Int))
  | 0 => by
      have h0 : ((0 : Nat) : Int) = 0 := rfl
      change f 0 + 0 = _
      rw [Prefix.prefixSum_succ, Prefix.prefixSum_zero, h0]
  | d + 1 => by
      change listSumC f (gridRange d ++ [((d + 1 : Nat) : Int)]) = _
      rw [listSumC_append, listSumC_gridRange f d, prefixSum_snoc_can (fun j : Nat => f (j : Int)) (d + 1)]
      change Prefix.prefixSum (d + 1) (fun j : Nat => f (j : Int)) + (f ((d + 1 : Nat) : Int) + 0) =
        Prefix.prefixSum (d + 1) (fun j : Nat => f (j : Int)) + f ((d + 1 : Nat) : Int)
      ring0

private theorem prefixSum_can_add (n : Nat) (f g : Nat → Canonical) :
    Prefix.prefixSum n (fun k => f k + g k) = Prefix.prefixSum n f + Prefix.prefixSum n g := by
  induction n generalizing f g with
  | zero => change (0 : Canonical) = 0 + 0; ring0
  | succ n ihn =>
      rw [Prefix.prefixSum_succ, Prefix.prefixSum_succ, Prefix.prefixSum_succ, ihn]
      ring0

private theorem prefixSum_can_rev (n : Nat) (f : Nat → Canonical) :
    Prefix.prefixSum n (fun k => f (n - 1 - k)) = Prefix.prefixSum n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ihn =>
      rw [Prefix.prefixSum_succ, prefixSum_snoc_can f n]
      have h0 : n + 1 - 1 - 0 = n := by omega0
      rw [h0]
      have hrest : Prefix.prefixSum n (fun index => f (n + 1 - 1 - (index + 1))) =
          Prefix.prefixSum n (fun index => f (n - 1 - index)) :=
        Prefix.prefixSum_congr n _ _ (fun i hi => by congr 1; omega0)
      rw [hrest, ihn f]; ring0

/-- **Exact 1D symmetric convolution identity:**
`∑_{v ∈ symRange d} symCoeff P d |v| * h v = ∑_{j=0}^d ∑_{l=0}^d (coeff P j * coeff P l) * h (j - l)`. -/
private theorem symRange_conv_1d (P : List Int) (h : Int → Canonical) :
    ∀ d : Nat,
      listSumC (fun v => (symCoeff P d v.natAbs : Canonical) * h v) (symRange d) =
        listSumC (fun j => listSumC (fun l =>
          ((coeff P j.natAbs * coeff P l.natAbs : Int) : Canonical) * h (j - l)) (gridRange d)) (gridRange d)
  | 0 => by
      rw [listSumC_symRange 0, listSumC_gridRange _ 0]
      rw [Prefix.prefixSum_succ, Prefix.prefixSum_zero, Prefix.prefixSum_succ, Prefix.prefixSum_zero]
      change ((coeff P 0 * coeff P 0 + 0 : Int) : Canonical) * h ((0 : Int) - 0) + 0 =
        (((coeff P 0 * coeff P 0 : Int) : Canonical) * h ((0 : Int) - 0) + 0) + 0
      have h0 : (coeff P 0 * coeff P 0 + 0 : Int) = coeff P 0 * coeff P 0 := by ring0
      rw [h0]; ring0
  | d + 1 => by
      -- Peel `(d + 1)` from `symRange (d + 1)` (both ends `k = 0` i.e. `-(d+1)` and `k = 2d+2` i.e. `d+1`)
      -- and match against the top row, right column, and corner of `gridRange (d + 1) × gridRange (d + 1)`.
      rw [listSumC_symRange (d + 1)]
      have h2d3 : 2 * (d + 1) + 1 = (2 * d + 1) + 1 + 1 := by omega0
      rw [h2d3, prefixSum_snoc_can, Prefix.prefixSum_succ]
      -- First term `k = 0` (`v = -(d+1)`), last term `k = 2d+2` (`v = d+1`), middle `k = i + 1` (`0 ≤ i < 2d+1`)!
      have hsymStep : ∀ (k : Nat), k ≤ d →
          symCoeff P (d + 1) k = symCoeff P d k + coeff P (d + 1 - k) * coeff P (d + 1) := by
        intro k hk
        unfold symCoeff
        have hlen : d + 1 - k + 1 = (d - k + 1) + 1 := by omega0
        rw [hlen, prefixSum_snoc_int]
        have hidx1 : d - k + 1 = d + 1 - k := by omega0
        have hidx2 : (d + 1 - k) + k = d + 1 := by omega0
        rw [hidx1, hidx2]
      have hsymTop : symCoeff P (d + 1) (d + 1) = coeff P 0 * coeff P (d + 1) := by
        unfold symCoeff
        have h1 : d + 1 - (d + 1) + 1 = 1 := by omega0
        rw [h1, Prefix.prefixSum_succ, Prefix.prefixSum_zero]
        have h2 : 0 + (d + 1) = d + 1 := by omega0
        rw [h2]; ring0
      -- Simplify first term (`k = 0`): `(0 : Int) - (d + 1 : Int) = -(d + 1 : Int)`, `natAbs = d + 1`!
      have hfirst : ((0 : Nat) : Int) - ((d + 1 : Nat) : Int) = -((d + 1 : Nat) : Int) := by ring0
      have hfirstAbs : (-((d + 1 : Nat) : Int)).natAbs = d + 1 := by
        change (Int.negSucc d).natAbs = d + 1; rfl
      have hlast : (((2 * d + 1) + 1 : Nat) : Int) - ((d + 1 : Nat) : Int) = ((d + 1 : Nat) : Int) := by
        have hnat : (2 * d + 1) + 1 = (d + 1) + (d + 1) := by clear hfirstAbs; omega0
        rw [hnat, NatCast.add]; ring0
      have hlastAbs : (((d + 1 : Nat) : Int)).natAbs = d + 1 := rfl
      rw [hfirst, hfirstAbs, hlast, hlastAbs, hsymTop]
      clear hfirst hfirstAbs hlast hlastAbs
      -- Now split the middle sum `0 ≤ i < 2d + 1` using `hsymStep`!
      have hmidArg : ∀ i : Nat, i < 2 * d + 1 →
          (((i + 1 : Nat) : Int) - ((d + 1 : Nat) : Int)) = ((i : Int) - (d : Int)) := by
        intro i _
        rw [NatCast.add, NatCast.add]; ring0
      have hmidAbs : ∀ i : Nat, i < 2 * d + 1 → ((i : Int) - (d : Int)).natAbs ≤ d := by
        intro i hi
        cases Nat.decLe d i with
        | isTrue hle =>
            have hdiff : (i : Int) - (d : Int) = ((i - d : Nat) : Int) := by
              have hn : i = (i - d) + d := by omega0
              conv_lhs => rw [hn, NatCast.add]
              ring0
            rw [hdiff]; change i - d ≤ d; omega0
        | isFalse hlt =>
            have hdiff : (i : Int) - (d : Int) = -(((d - i : Nat) : Int)) := by
              have hn : d = (d - i) + i := by omega0
              conv_lhs => rw [hn, NatCast.add]
              ring0
            rw [hdiff]
            have hna : (-(((d - i : Nat) : Int))).natAbs = d - i := by
              cases hk : d - i with
              | zero => rfl
              | succ k => change (Int.negSucc k).natAbs = k + 1; rfl
            rw [hna]; exact Nat.sub_le d i
      have hmid : Prefix.prefixSum (2 * d + 1) (fun i =>
            (symCoeff P (d + 1) ((((i + 1 : Nat) : Int) - ((d + 1 : Nat) : Int)).natAbs) : Canonical) *
              h (((i + 1 : Nat) : Int) - ((d + 1 : Nat) : Int))) =
          Prefix.prefixSum (2 * d + 1) (fun i =>
            (symCoeff P d ((i : Int) - (d : Int)).natAbs : Canonical) * h ((i : Int) - (d : Int))) +
          Prefix.prefixSum (2 * d + 1) (fun i =>
            ((coeff P (d + 1 - ((i : Int) - (d : Int)).natAbs) * coeff P (d + 1) : Int) : Canonical) *
              h ((i : Int) - (d : Int))) := by
        rw [← prefixSum_can_add]
        apply Prefix.prefixSum_congr
        intro i hi
        rw [hmidArg i hi, hsymStep _ (hmidAbs i hi), IntCast.add]; ring0
      rw [hmid]
      clear hmid hmidAbs hmidArg
      -- Replace the first middle sum with IH!
      have hIH := symRange_conv_1d P h d
      rw [listSumC_symRange d] at hIH
      rw [hIH]
      -- Split the second middle sum (`2d + 1` terms) into `i < d`, `i = d`, and `d + 1 ≤ i < 2d + 1`!
      have hsplitMid : ∀ g : Nat → Canonical,
          Prefix.prefixSum (2 * d + 1) g =
            Prefix.prefixSum d g + g d + Prefix.prefixSum d (fun j => g (d + 1 + j)) := by
        intro g
        have hadd : ∀ (a b : Nat) (f : Nat → Canonical),
            Prefix.prefixSum (a + b) f = Prefix.prefixSum a f + Prefix.prefixSum b (fun j => f (a + j)) := by
          intro a b f; induction a generalizing f with
          | zero =>
              rw [Nat.zero_add, Prefix.prefixSum_zero]
              have h0 := Prefix.prefixSum_congr b (fun j => f (0 + j)) f (fun j _ => by congr 1; omega0)
              rw [h0]; ring0
          | succ a iha =>
              have hs : (a + 1) + b = (a + b) + 1 := by omega0
              rw [hs, Prefix.prefixSum_succ (a + b), Prefix.prefixSum_succ a]
              have h1 := iha (fun k => f (k + 1))
              have h2 : Prefix.prefixSum b (fun j => f (a + j + 1)) =
                  Prefix.prefixSum b (fun j => f (a + 1 + j)) :=
                Prefix.prefixSum_congr b _ _ (fun j _ => by congr 1; omega0)
              rw [h1, h2]; ring0
        have h2d : 2 * d + 1 = (d + 1) + d := by omega0
        rw [h2d, hadd (d + 1) d g, prefixSum_snoc_can g d]
      rw [hsplitMid]
      -- Check the 3 pieces of the second middle sum:
      -- 1) `i = d`: `v = 0`, `natAbs = 0`, gives `coeff P (d+1) * coeff P (d+1) * h 0` (the corner!)
      have hcenter : ((d : Int) - (d : Int)) = 0 := by ring0
      -- 2) `i < d`: `v = i - d = -(d - i)`, `natAbs = d - i`, `d + 1 - (d - i) = i + 1`!
      --    With the first term `coeff P 0 * coeff P (d+1) * h (-(d+1))`, this equals
      --    `∑_{j=0}^d (coeff P j * coeff P (d+1)) * h (j - (d+1))` (the right column)!
      have hleftCol :
          ((coeff P 0 * coeff P (d + 1) : Int) : Canonical) * h (-((d + 1 : Nat) : Int)) +
            Prefix.prefixSum d (fun i =>
              ((coeff P (d + 1 - ((i : Int) - (d : Int)).natAbs) * coeff P (d + 1) : Int) : Canonical) *
                h ((i : Int) - (d : Int))) =
          Prefix.prefixSum (d + 1) (fun j =>
            ((coeff P j * coeff P (d + 1) : Int) : Canonical) * h ((j : Int) - ((d + 1 : Nat) : Int))) := by
        rw [Prefix.prefixSum_succ]
        have h0 : ((0 : Nat) : Int) - ((d + 1 : Nat) : Int) = -((d + 1 : Nat) : Int) := by ring0
        rw [h0]
        congr 1
        apply Prefix.prefixSum_congr
        intro i hi
        have hdiff : (i : Int) - (d : Int) = -(((d - i : Nat) : Int)) := by
          have hn : d = (d - i) + i := by omega0
          conv_lhs => rw [hn, NatCast.add]
          ring0
        have hidx : d + 1 - (d - i) = i + 1 := by omega0
        have hna : (-(((d - i : Nat) : Int))).natAbs = d - i := by
          cases hk : d - i with
          | zero => rfl
          | succ k => change (Int.negSucc k).natAbs = k + 1; rfl
        have harg : (i : Int) - (d : Int) = ((i + 1 : Nat) : Int) - ((d + 1 : Nat) : Int) := by
          rw [NatCast.add, NatCast.add]; ring0
        rw [hdiff, hna, hidx, ← hdiff, harg]
      -- 3) `j < d` at `d + 1 + j`: `v = j + 1`, `natAbs = j + 1`, `d + 1 - (j + 1) = d - j`!
      --    With the last term `coeff P 0 * coeff P (d+1) * h (d+1)`, reversing gives
      --    `∑_{l=0}^d (coeff P (d+1) * coeff P l) * h ((d+1) - l)` (the top row)!
      have htopRow :
          Prefix.prefixSum d (fun j =>
              ((coeff P (d + 1 - (((d + 1 + j : Nat) : Int) - (d : Int)).natAbs) * coeff P (d + 1) : Int) : Canonical) *
                h (((d + 1 + j : Nat) : Int) - (d : Int))) +
            ((coeff P 0 * coeff P (d + 1) : Int) : Canonical) * h ((d + 1 : Nat) : Int) =
          Prefix.prefixSum (d + 1) (fun l =>
            ((coeff P (d + 1) * coeff P l : Int) : Canonical) * h (((d + 1 : Nat) : Int) - (l : Int))) := by
        rw [Prefix.prefixSum_succ]
        have h0 : ((d + 1 : Nat) : Int) - ((0 : Nat) : Int) = ((d + 1 : Nat) : Int) := by ring0
        have hc0 : coeff P 0 * coeff P (d + 1) = coeff P (d + 1) * coeff P 0 := by ring0
        rw [h0, hc0]
        have hrev := prefixSum_can_rev d (fun l =>
          ((coeff P (d + 1) * coeff P (l + 1) : Int) : Canonical) * h (((d + 1 : Nat) : Int) - ((l + 1 : Nat) : Int)))
        rw [← hrev]
        have hcong : Prefix.prefixSum d (fun j =>
              ((coeff P (d + 1 - (((d + 1 + j : Nat) : Int) - (d : Int)).natAbs) * coeff P (d + 1) : Int) : Canonical) *
                h (((d + 1 + j : Nat) : Int) - (d : Int))) =
            Prefix.prefixSum d (fun j =>
              ((coeff P (d + 1) * coeff P (d - 1 - j + 1) : Int) : Canonical) *
                h (((d + 1 : Nat) : Int) - ((d - 1 - j + 1 : Nat) : Int))) := by
          apply Prefix.prefixSum_congr
          intro j hj
          have hv : ((d + 1 + j : Nat) : Int) - (d : Int) = ((j + 1 : Nat) : Int) := by
            have hn : d + 1 + j = d + (j + 1) := by omega0
            rw [hn, NatCast.add]; ring0
          have hidx : d + 1 - (j + 1) = d - 1 - j + 1 := by omega0
          have hv2 : ((j + 1 : Nat) : Int) = ((d + 1 : Nat) : Int) - ((d - 1 - j + 1 : Nat) : Int) := by
            have hn : d + 1 = (j + 1) + (d - 1 - j + 1) := by omega0
            conv_rhs => rw [hn, NatCast.add]
            ring0
          have hna : (((j + 1 : Nat) : Int)).natAbs = j + 1 := rfl
          have hcm : coeff P (d - 1 - j + 1) * coeff P (d + 1) = coeff P (d + 1) * coeff P (d - 1 - j + 1) := by ring0
          rw [hv, hna, hidx, hcm, hv2]
        rw [hcong]; ring0
      -- Now expand the RHS `gridRange (d + 1) × gridRange (d + 1)`!
      have hrhsExp :
          listSumC (fun j => listSumC (fun l =>
            ((coeff P j.natAbs * coeff P l.natAbs : Int) : Canonical) * h (j - l)) (gridRange (d + 1))) (gridRange (d +
              1)) =
          listSumC (fun j => listSumC (fun l =>
            ((coeff P j.natAbs * coeff P l.natAbs : Int) : Canonical) * h (j - l)) (gridRange d)) (gridRange d) +
          Prefix.prefixSum (d + 1) (fun j =>
            ((coeff P j * coeff P (d + 1) : Int) : Canonical) * h ((j : Int) - ((d + 1 : Nat) : Int))) +
          Prefix.prefixSum (d + 1) (fun l =>
            ((coeff P (d + 1) * coeff P l : Int) : Canonical) * h (((d + 1 : Nat) : Int) - (l : Int))) +
          ((coeff P (d + 1) * coeff P (d + 1) : Int) : Canonical) * h 0 := by
        change listSumC (fun j => listSumC (fun l =>
          ((coeff P j.natAbs * coeff P l.natAbs : Int) : Canonical) * h (j - l))
          (gridRange d ++ [((d + 1 : Nat) : Int)])) (gridRange d ++ [((d + 1 : Nat) : Int)]) = _
        rw [listSumC_append]
        have hinner1 : listSumC (fun j => listSumC (fun l =>
              ((coeff P j.natAbs * coeff P l.natAbs : Int) : Canonical) * h (j - l))
              (gridRange d ++ [((d + 1 : Nat) : Int)])) (gridRange d) =
            listSumC (fun j => listSumC (fun l =>
              ((coeff P j.natAbs * coeff P l.natAbs : Int) : Canonical) * h (j - l)) (gridRange d)) (gridRange d) +
            Prefix.prefixSum (d + 1) (fun j =>
              ((coeff P j * coeff P (d + 1) : Int) : Canonical) * h ((j : Int) - ((d + 1 : Nat) : Int))) := by
          have hsp : ∀ j, listSumC (fun l =>
                ((coeff P j.natAbs * coeff P l.natAbs : Int) : Canonical) * h (j - l))
                (gridRange d ++ [((d + 1 : Nat) : Int)]) =
              listSumC (fun l =>
                ((coeff P j.natAbs * coeff P l.natAbs : Int) : Canonical) * h (j - l)) (gridRange d) +
              ((coeff P j.natAbs * coeff P (d + 1) : Int) : Canonical) * h (j - ((d + 1 : Nat) : Int)) := by
            intro j; rw [listSumC_append]
            have hna : (((d + 1 : Nat) : Int)).natAbs = d + 1 := rfl
            change listSumC _ (gridRange d) +
              (((coeff P j.natAbs * coeff P (((d + 1 : Nat) : Int)).natAbs : Int) : Canonical) *
                h (j - ((d + 1 : Nat) : Int)) + 0) = _
            rw [hna]; ring0
          rw [listSumC_congr (gridRange d) (fun j _ => hsp j), listSumC_add]
          have hgr2 := listSumC_gridRange
            (fun j => ((coeff P j.natAbs * coeff P (d + 1) : Int) : Canonical) * h (j - ((d + 1 : Nat) : Int))) d
          rw [hgr2]
          exact congrArg (_ + ·) (Prefix.prefixSum_congr (d + 1) _ _ (fun _ _ => rfl))
        have hinner2 : listSumC (fun j => listSumC (fun l =>
              ((coeff P j.natAbs * coeff P l.natAbs : Int) : Canonical) * h (j - l))
              (gridRange d ++ [((d + 1 : Nat) : Int)])) [((d + 1 : Nat) : Int)] =
            Prefix.prefixSum (d + 1) (fun l =>
              ((coeff P (d + 1) * coeff P l : Int) : Canonical) * h (((d + 1 : Nat) : Int) - (l : Int))) +
            ((coeff P (d + 1) * coeff P (d + 1) : Int) : Canonical) * h 0 := by
          have hna : (((d + 1 : Nat) : Int)).natAbs = d + 1 := rfl
          change listSumC (fun l =>
              ((coeff P (((d + 1 : Nat) : Int)).natAbs * coeff P l.natAbs : Int) : Canonical) *
                h (((d + 1 : Nat) : Int) - l))
              (gridRange d ++ [((d + 1 : Nat) : Int)]) + 0 = _
          rw [listSumC_append, listSumC_gridRange]
          have hsub0 : ((d + 1 : Nat) : Int) - ((d + 1 : Nat) : Int) = 0 := by ring0
          change Prefix.prefixSum (d + 1) (fun l : Nat =>
              ((coeff P (((d + 1 : Nat) : Int)).natAbs * coeff P (l : Int).natAbs : Int) : Canonical) *
                h (((d + 1 : Nat) : Int) - (l : Int))) +
            (((coeff P (((d + 1 : Nat) : Int)).natAbs * coeff P (((d + 1 : Nat) : Int)).natAbs : Int) : Canonical) *
              h (((d + 1 : Nat) : Int) - ((d + 1 : Nat) : Int)) + 0) + 0 = _
          rw [hna, hsub0]
          have hcon : Prefix.prefixSum (d + 1) (fun l : Nat =>
              ((coeff P (d + 1) * coeff P (l : Int).natAbs : Int) : Canonical) * h (((d +
                1 : Nat) : Int) - (l : Int))) =
              Prefix.prefixSum (d + 1) (fun l : Nat =>
                ((coeff P (d + 1) * coeff P l : Int) : Canonical) * h (((d + 1 : Nat) : Int) - (l : Int))) :=
            Prefix.prefixSum_congr (d + 1) _ _ (fun l _ => rfl)
          rw [hcon]; ring0
        rw [hinner1, hinner2]; ring0
      rw [hrhsExp, ← hleftCol, ← htopRow, hcenter]
      change _ = _
      have h0abs : (0 : Int).natAbs = 0 := rfl
      have hd10 : d + 1 - 0 = d + 1 := Nat.sub_zero (d + 1)
      rw [h0abs, hd10]; ring0

/-- Structural linear combination `⟨w, α⟩ = ∑_{r : Fin m} w_r * α_r`. -/
private def linComb : ∀ {m : Nat}, IntVec m → (Fin m → Canonical) → Canonical
  | 0, .nil, _ => 0
  | _ + 1, .cons a rest, α => (a : Canonical) * α 0 + linComb rest (fun j => α j.succ)

/-- **Exact `m`-dimensional convolution identity:**
`∑_{w ∈ boxVecs d m} prodWeight P d w * f ⟨w, α⟩ =
  ∑_{s, t ∈ gridVecs d m} gridWeight P s * gridWeight P t * f (⟨s, α⟩ - ⟨t, α⟩)`. -/
private theorem boxVecs_conv_eq_gridVecs (P : List Int) (d : Nat) :
    ∀ {m : Nat} (α : Fin m → Canonical) (f : Canonical → Canonical),
      listSumC (fun w => (prodWeight P d w : Canonical) * f (linComb w α)) (boxVecs d m) =
        listSumC (fun s => listSumC (fun t =>
          ((gridWeight P s * gridWeight P t : Int) : Canonical) * f (linComb s α - linComb t α))
          (gridVecs d m)) (gridVecs d m) := by
  intro m
  induction m with
  | zero =>
      intro _ f
      change ((1 : Int) : Canonical) * f 0 + 0 = (((1 * 1 : Int) : Canonical) * f (0 - 0) + 0) + 0
      have h0 : (0 : Canonical) - 0 = 0 := by ring0
      have h1 : ((1 * 1 : Int) : Canonical) = ((1 : Int) : Canonical) := rfl
      rw [h0, h1]; ring0
  | succ m ihm =>
      intro α f
      let rhsOuter : IntVec (m + 1) → Canonical := fun s =>
        listSumC (fun t =>
          ((gridWeight P s * gridWeight P t : Int) : Canonical) * f (linComb s α - linComb t α))
          (gridVecs d (m + 1))
      change listSumC (fun w => (prodWeight P d w : Canonical) * f (linComb w α))
          (((symRange d).map fun a => (boxVecs d m).map (IntVec.cons a)).flatten) =
        listSumC rhsOuter (((gridRange d).map fun j => (gridVecs d m).map (IntVec.cons j)).flatten)
      rw [listSumC_flatten, listSumC_map]
      have hLstep : listSumC (fun a : Int =>
            listSumC (fun w => (prodWeight P d w : Canonical) * f (linComb w α))
              ((boxVecs d m).map (IntVec.cons a))) (symRange d) =
          listSumC (fun a : Int =>
            (symCoeff P d a.natAbs : Canonical) *
              listSumC (fun s' => listSumC (fun t' =>
                ((gridWeight P s' * gridWeight P t' : Int) : Canonical) *
                  f ((a : Canonical) * α 0 + (linComb s' (fun j => α j.succ) - linComb t' (fun j => α j.succ))))
                (gridVecs d m)) (gridVecs d m)) (symRange d) := by
        apply listSumC_congr (symRange d)
        intro a _
        rw [listSumC_map]
        have hpull : listSumC (fun w' =>
              (prodWeight P d (IntVec.cons a w') : Canonical) *
                f (linComb (IntVec.cons a w') α)) (boxVecs d m) =
            (symCoeff P d a.natAbs : Canonical) *
              listSumC (fun w' => (prodWeight P d w' : Canonical) *
                f ((a : Canonical) * α 0 + linComb w' (fun j => α j.succ))) (boxVecs d m) := by
          rw [← listSumC_mul_left]
          apply listSumC_congr (boxVecs d m)
          intro w' _
          change ((symCoeff P d a.natAbs * prodWeight P d w' : Int) : Canonical) *
            f ((a : Canonical) * α 0 + linComb w' (fun j => α j.succ)) = _
          rw [IntCast.intCast_mul]; ring0
        rw [hpull, ihm (fun j => α j.succ) (fun x => f ((a : Canonical) * α 0 + x))]
      change listSumC (fun a : Int =>
            listSumC (fun w => (prodWeight P d w : Canonical) * f (linComb w α))
              ((boxVecs d m).map (IntVec.cons a))) (symRange d) = _
      rw [hLstep]
      -- Apply `symRange_conv_1d` to `h(a) := ∑_{s', t'} ...`!
      rw [symRange_conv_1d P (fun a => listSumC (fun s' => listSumC (fun t' =>
        ((gridWeight P s' * gridWeight P t' : Int) : Canonical) *
          f ((a : Canonical) * α 0 + (linComb s' (fun j => α j.succ) - linComb t' (fun j => α j.succ))))
        (gridVecs d m)) (gridVecs d m)) d]
      -- Expand the RHS `gridVecs d (m + 1)` cleanly without rewriting under binders!
      rw [listSumC_flatten, listSumC_map]
      apply listSumC_congr (gridRange d)
      intro j _
      rw [listSumC_map]
      have hswapR : listSumC (fun s' =>
            listSumC (fun t => ((gridWeight P (IntVec.cons j s') * gridWeight P t : Int) : Canonical) *
              f (linComb (IntVec.cons j s') α - linComb t α))
              (((gridRange d).map fun l => (gridVecs d m).map (IntVec.cons l)).flatten)) (gridVecs d m) =
          listSumC (fun l => listSumC (fun s' => listSumC (fun t' =>
            ((coeff P j.natAbs * coeff P l.natAbs : Int) : Canonical) *
              (((gridWeight P s' * gridWeight P t' : Int) : Canonical) *
                f (((j - l : Int) : Canonical) * α 0 +
                  (linComb s' (fun r => α r.succ) - linComb t' (fun r => α r.succ)))))
            (gridVecs d m)) (gridVecs d m)) (gridRange d) := by
        have hinner : ∀ s' ∈ gridVecs d m,
            listSumC (fun t => ((gridWeight P (IntVec.cons j s') * gridWeight P t : Int) : Canonical) *
              f (linComb (IntVec.cons j s') α - linComb t α))
              (((gridRange d).map fun l => (gridVecs d m).map (IntVec.cons l)).flatten) =
            listSumC (fun l => listSumC (fun t' =>
              ((coeff P j.natAbs * coeff P l.natAbs : Int) : Canonical) *
                (((gridWeight P s' * gridWeight P t' : Int) : Canonical) *
                  f (((j - l : Int) : Canonical) * α 0 +
                    (linComb s' (fun r => α r.succ) - linComb t' (fun r => α r.succ)))))
              (gridVecs d m)) (gridRange d) := by
          intro s' _
          rw [listSumC_flatten, listSumC_map]
          apply listSumC_congr (gridRange d)
          intro l _
          rw [listSumC_map]
          apply listSumC_congr (gridVecs d m)
          intro t' _
          change (((coeff P j.natAbs * gridWeight P s') * (coeff P l.natAbs * gridWeight P t') : Int) : Canonical) *
              f (((j : Canonical) * α 0 + linComb s' (fun r => α r.succ)) -
                ((l : Canonical) * α 0 + linComb t' (fun r => α r.succ))) = _
          have harg : ((j : Canonical) * α 0 + linComb s' (fun r => α r.succ)) -
              ((l : Canonical) * α 0 + linComb t' (fun r => α r.succ)) =
              ((j - l : Int) : Canonical) * α 0 +
                (linComb s' (fun r => α r.succ) - linComb t' (fun r => α r.succ)) := by
            rw [IntCast.sub]; ring0
          have hw : (((coeff P j.natAbs * gridWeight P s') * (coeff P l.natAbs * gridWeight P t') : Int) : Canonical) =
              ((coeff P j.natAbs * coeff P l.natAbs : Int) : Canonical) *
                ((gridWeight P s' * gridWeight P t' : Int) : Canonical) := by
            rw [← IntCast.intCast_mul]; congr 1; ring0
          rw [harg, hw]; ring0
        rw [listSumC_congr (gridVecs d m) hinner, listSumC_swap]
      change _ = listSumC (fun s' => listSumC (fun t =>
        ((gridWeight P (IntVec.cons j s') * gridWeight P t : Int) : Canonical) *
          f (linComb (IntVec.cons j s') α - linComb t α))
        (((gridRange d).map fun l => (gridVecs d m).map (IntVec.cons l)).flatten)) (gridVecs d m)
      rw [hswapR]
      apply listSumC_congr (gridRange d)
      intro l _
      rw [← listSumC_mul_left]
      apply listSumC_congr (gridVecs d m)
      intro s' _
      rw [← listSumC_mul_left]

/-! ## Constructive proof of `blocksKtot Q m (lwBlocks P2 d m) ≠ 0` -/

private theorem mem_gridRange_iff (d : Nat) (x : Int) :
    (x ∈ gridRange d → ∃ k : Nat, k ≤ d ∧ x = (k : Int)) ∧
    ((∃ k : Nat, k ≤ d ∧ x = (k : Int)) → x ∈ gridRange d) := by
  induction d with
  | zero =>
      constructor
      · intro h; cases h with
        | head => exact ⟨0, Nat.le_refl 0, rfl⟩
        | tail _ ht => cases ht
      · intro ⟨k, hk, heq⟩
        have hk0 : k = 0 := by omega0
        rw [heq, hk0]; exact List.mem_cons_self ..
  | succ d ihd =>
      have happ : ∀ (l₁ l₂ : List Int) (y : Int), (y ∈ l₁ ++ l₂ → y ∈ l₁ ∨ y ∈ l₂) ∧
          (y ∈ l₁ ∨ y ∈ l₂ → y ∈ l₁ ++ l₂) := by
        intro l₁ l₂ y; induction l₁ with
        | nil => exact ⟨fun h => Or.inr h, fun h => h.elim (fun h1 => by cases h1) id⟩
        | cons a as iha =>
            constructor
            · intro h; cases h with
              | head => exact Or.inl (List.mem_cons_self ..)
              | tail _ ht => exact (iha.1 ht).elim (fun h1 => Or.inl (List.mem_cons_of_mem a h1)) Or.inr
            · intro h; cases h with
              | inl h1 => cases h1 with
                  | head => exact List.mem_cons_self ..
                  | tail _ ht => exact List.mem_cons_of_mem a (iha.2 (Or.inl ht))
              | inr h2 => exact List.mem_cons_of_mem a (iha.2 (Or.inr h2))
      constructor
      · intro h
        cases (happ (gridRange d) [((d + 1 : Nat) : Int)] x).1 h with
        | inl h1 =>
            obtain ⟨k, hk, heq⟩ := ihd.1 h1
            exact ⟨k, Nat.le_succ_of_le hk, heq⟩
        | inr h2 =>
            cases h2 with
            | head => exact ⟨d + 1, Nat.le_refl (d + 1), rfl⟩
            | tail _ ht => cases ht
      · intro ⟨k, hk, heq⟩
        cases Nat.decEq k (d + 1) with
        | isTrue hkd =>
            apply (happ (gridRange d) [((d + 1 : Nat) : Int)] x).2
            exact Or.inr (by rw [heq, hkd]; exact List.mem_cons_self ..)
        | isFalse hkd =>
            apply (happ (gridRange d) [((d + 1 : Nat) : Int)] x).2
            exact Or.inl (ihd.2 ⟨k, by omega0, heq⟩)

private theorem gridRange_filter_singleton (d : Nat) (x : Int) (hx : x ∈ gridRange d) :
    (gridRange d).filter (fun y => decide (x = y)) = [x] := by
  induction d with
  | zero =>
      cases hx with
      | head => rfl
      | tail _ ht => cases ht
  | succ d ihd =>
      have happFl : ∀ (l₁ l₂ : List Int) (p : Int → Bool), (l₁ ++ l₂).filter p = l₁.filter p ++ l₂.filter p := by
        intro l₁ l₂ p; induction l₁ with
        | nil => rfl
        | cons a as iha =>
            cases hp : p a with
            | true =>
                change (a :: (as ++ l₂)).filter p = (a :: as).filter p ++ l₂.filter p
                rw [list_filter_cons_true (as ++ l₂) hp, list_filter_cons_true as hp, iha]; rfl
            | false =>
                change (a :: (as ++ l₂)).filter p = (a :: as).filter p ++ l₂.filter p
                rw [list_filter_cons_false (as ++ l₂) hp, list_filter_cons_false as hp, iha]
      change (gridRange d ++ [((d + 1 : Nat) : Int)]).filter _ = [x]
      rw [happFl]
      obtain ⟨k, hk, hkx⟩ := (mem_gridRange_iff (d + 1) x).1 hx
      cases Nat.decEq k (d + 1) with
      | isTrue hkd =>
          have hnil : (gridRange d).filter (fun y => decide (x = y)) = [] := by
            have hnone : ∀ l : List Int, (∀ y ∈ l, x ≠ y) → l.filter (fun y => decide (x = y)) = [] := by
              intro l; induction l with
              | nil => intro _; rfl
              | cons a as iha =>
                  intro hall
                  have hne : decide (x = a) = false := decide_eq_false (hall a (List.mem_cons_self ..))
                  rw [list_filter_cons_false as hne]
                  exact iha (fun y hy => hall y (List.mem_cons_of_mem a hy))
            apply hnone (gridRange d)
            intro y hy heq
            obtain ⟨j, hj, hjy⟩ := (mem_gridRange_iff d y).1 hy
            rw [hkx, hkd, hjy] at heq
            have hv := Int.ofNat.inj heq; omega0
          rw [hnil]
          have h1 : x = ((d + 1 : Nat) : Int) := by rw [hkx, hkd]
          have hd1 : decide (x = ((d + 1 : Nat) : Int)) = true := decide_eq_true h1
          rw [list_filter_cons_true (p := fun y => decide (x = y)) [] hd1, ← h1]; rfl
      | isFalse hkd =>
          have hxIn : x ∈ gridRange d := (mem_gridRange_iff d x).2 ⟨k, by omega0, hkx⟩
          rw [ihd hxIn]
          have hne : decide (x = ((d + 1 : Nat) : Int)) = false := by
            apply decide_eq_false; intro heq
            rw [hkx] at heq
            have hv := Int.ofNat.inj heq; omega0
          rw [list_filter_cons_false (p := fun y => decide (x = y)) [] hne]; rfl

private theorem list_mem_flatten_iff {α : Type} :
    ∀ (ls : List (List α)) (x : α), (x ∈ ls.flatten → ∃ l ∈ ls, x ∈ l) ∧ ((∃ l ∈ ls, x ∈ l) → x ∈ ls.flatten)
  | [], _ => ⟨(fun h => by cases h), (fun h => by rcases h with ⟨_, hl, _⟩; cases hl)⟩
  | l :: rest, x => by
      have ih := list_mem_flatten_iff rest x
      have happ : ∀ (u v : List α), (x ∈ u ++ v → x ∈ u ∨ x ∈ v) ∧ (x ∈ u ∨ x ∈ v → x ∈ u ++ v) := by
        intro u v; induction u with
        | nil => exact ⟨fun h => Or.inr h, fun h => h.elim (fun h1 => by cases h1) id⟩
        | cons a as iha =>
            constructor
            · intro h; cases h with
              | head => exact Or.inl (List.mem_cons_self ..)
              | tail _ ht => exact (iha.1 ht).elim (fun h1 => Or.inl (List.mem_cons_of_mem a h1)) Or.inr
            · intro h; cases h with
              | inl h1 => cases h1 with
                  | head => exact List.mem_cons_self ..
                  | tail _ ht => exact List.mem_cons_of_mem a (iha.2 (Or.inl ht))
              | inr h2 => exact List.mem_cons_of_mem a (iha.2 (Or.inr h2))
      constructor
      · intro h
        cases (happ l rest.flatten).1 h with
        | inl h1 => exact ⟨l, List.mem_cons_self .., h1⟩
        | inr h2 =>
            obtain ⟨u, hu, hxu⟩ := ih.1 h2
            exact ⟨u, List.mem_cons_of_mem l hu, hxu⟩
      · intro ⟨u, hu, hxu⟩
        cases hu with
        | head => exact (happ l rest.flatten).2 (Or.inl hxu)
        | tail _ ht => exact (happ l rest.flatten).2 (Or.inr (ih.2 ⟨u, ht, hxu⟩))

private theorem list_mem_map_iff {α β : Type} (f : α → β) :
    ∀ (l : List α) (y : β), (y ∈ l.map f → ∃ x ∈ l, f x = y) ∧ ((∃ x ∈ l, f x = y) → y ∈ l.map f)
  | [], _ => ⟨(fun h => by cases h), (fun h => by rcases h with ⟨_, hx, _⟩; cases hx)⟩
  | a :: as, y => by
      have ih := list_mem_map_iff f as y
      constructor
      · intro h; cases h with
        | head => exact ⟨a, List.mem_cons_self .., rfl⟩
        | tail _ ht =>
            obtain ⟨x, hx, hfx⟩ := ih.1 ht
            exact ⟨x, List.mem_cons_of_mem a hx, hfx⟩
      · intro ⟨x, hx, hfx⟩
        cases hx with
        | head => rw [← hfx]; exact List.mem_cons_self ..
        | tail _ ht => exact List.mem_cons_of_mem (f a) (ih.2 ⟨x, ht, hfx⟩)

private theorem mem_cartesianPower_iff (alpha : List Int) :
    ∀ {m : Nat} (v : IntVec m),
      (v ∈ cartesianPower alpha m → ∀ r : Fin m, v.get r ∈ alpha) ∧
      ((∀ r : Fin m, v.get r ∈ alpha) → v ∈ cartesianPower alpha m)
  | 0, .nil => ⟨fun _ r => Fin.elim0 r, fun _ => List.mem_cons_self ..⟩
  | m + 1, .cons a rest => by
      have ih := mem_cartesianPower_iff alpha rest
      constructor
      · intro h
        obtain ⟨l, hl, hmem⟩ := (list_mem_flatten_iff _ _).1 h
        obtain ⟨a', ha', hlEq⟩ := (list_mem_map_iff _ alpha l).1 hl
        rw [← hlEq] at hmem
        obtain ⟨w', hw', hcons⟩ := (list_mem_map_iff _ (cartesianPower alpha m) _).1 hmem
        cases hcons
        intro r
        exact Fin.cases ha' (fun j => ih.1 hw' j) r
      · intro hall
        apply (list_mem_flatten_iff _ _).2
        refine ⟨(cartesianPower alpha m).map (IntVec.cons a), ?_, ?_⟩
        · exact (list_mem_map_iff _ alpha _).2 ⟨a, hall 0, rfl⟩
        · exact (list_mem_map_iff _ (cartesianPower alpha m) _).2 ⟨rest, ih.2 (fun j => hall j.succ), rfl⟩

private theorem mem_symRange_of_natAbs_le (d : Nat) (x : Int) (hx : x.natAbs ≤ d) : x ∈ symRange d := by
  -- Show `x = ((k : Nat) : Int) - d` for `k := (x + d).toNat` (`k < 2 * d + 1`).
  have hmemRange : ∀ (n k : Nat), k < n → k ∈ List.range n := by
    intro n
    have hloop : ∀ (m : Nat) (acc : List Nat) (k : Nat), (k < m ∨ k ∈ acc) → k ∈ List.range.loop m acc := by
      intro m; induction m with
      | zero =>
          intro acc k h; cases h with
          | inl h0 => exact False.elim (Nat.not_lt_zero _ h0)
          | inr ha => exact ha
      | succ m ihm =>
          intro acc k h
          apply ihm (m :: acc) k
          cases h with
          | inl hlt =>
              cases Nat.decEq k m with
              | isTrue heq => exact Or.inr (heq ▸ List.mem_cons_self ..)
              | isFalse hne => exact Or.inl (by omega0)
          | inr ha => exact Or.inr (List.mem_cons_of_mem m ha)
    intro k hk; exact hloop n [] k (Or.inl hk)
  unfold symRange
  apply (list_mem_map_iff _ (List.range (2 * d + 1)) x).2
  cases x with
  | ofNat n =>
      change n ≤ d at hx
      refine ⟨d + n, hmemRange (2 * d + 1) (d + n) (by omega0), ?_⟩
      change ((d + n : Nat) : Int) - (d : Int) = (n : Int)
      rw [NatCast.add]; ring0
  | negSucc n =>
      change n + 1 ≤ d at hx
      refine ⟨d - (n + 1), hmemRange (2 * d + 1) (d - (n + 1)) (by omega0), ?_⟩
      have hdn : (d : Int) = ((d - (n + 1) : Nat) : Int) + ((n + 1 : Nat) : Int) := by
        have hnat : d = (d - (n + 1)) + (n + 1) := by omega0
        conv_lhs => rw [hnat]
        exact NatCast.add (d - (n + 1)) (n + 1)
      have hneg : -((n + 1 : Nat) : Int) = Int.negSucc n := rfl
      rw [hdn, ← hneg]; ring0

/-- Subtracting two grid vectors `s, t ∈ gridVecs d m` yields a vector in `boxVecs d m`. -/
private def intVecSub : ∀ {m : Nat}, IntVec m → IntVec m → IntVec m
  | 0, .nil, .nil => .nil
  | _ + 1, .cons a as, .cons b bs => .cons (a - b) (intVecSub as bs)

private theorem linComb_intVecSub :
    ∀ {m : Nat} (s t : IntVec m) (α : Fin m → Canonical),
      linComb (intVecSub s t) α = linComb s α - linComb t α
  | 0, .nil, .nil, _ => by change (0 : Canonical) = 0 - 0; ring0
  | _ + 1, .cons a as, .cons b bs, α => by
      change ((a - b : Int) : Canonical) * α 0 + linComb (intVecSub as bs) (fun j => α j.succ) =
        ((a : Canonical) * α 0 + linComb as (fun j => α j.succ)) -
        ((b : Canonical) * α 0 + linComb bs (fun j => α j.succ))
      rw [IntCast.sub, linComb_intVecSub as bs (fun j => α j.succ)]; ring0

private theorem intVecSub_mem_boxVecs (d : Nat) :
    ∀ {m : Nat} (s t : IntVec m), s ∈ gridVecs d m → t ∈ gridVecs d m → intVecSub s t ∈ boxVecs d m := by
  intro m s t hs ht
  apply (mem_cartesianPower_iff (symRange d) (intVecSub s t)).2
  intro r
  have hsr := (mem_gridRange_iff d (s.get r)).1 ((mem_cartesianPower_iff (gridRange d) s).1 hs r)
  have htr := (mem_gridRange_iff d (t.get r)).1 ((mem_cartesianPower_iff (gridRange d) t).1 ht r)
  obtain ⟨ks, hks, heqs⟩ := hsr
  obtain ⟨kt, hkt, heqt⟩ := htr
  have hget : ∀ {k : Nat} (u v : IntVec k) (i : Fin k), (intVecSub u v).get i = u.get i - v.get i := by
    intro k u v i; induction k with
    | zero => exact Fin.elim0 i
    | succ k ihk =>
        cases u with | cons a as => cases v with | cons b bs =>
          exact Fin.cases rfl (fun j => ihk as bs j) i
  rw [hget s t r, heqs, heqt]
  apply mem_symRange_of_natAbs_le
  cases Nat.decLe kt ks with
  | isTrue hle =>
      have hdiff : (ks : Int) - (kt : Int) = ((ks - kt : Nat) : Int) := by
        have hn : ks = (ks - kt) + kt := by omega0
        conv_lhs => rw [hn, NatCast.add]
        ring0
      rw [hdiff]; change ks - kt ≤ d; omega0
  | isFalse hlt =>
      have hdiff : (ks : Int) - (kt : Int) = -(((kt - ks : Nat) : Int)) := by
        have hn : kt = (kt - ks) + ks := by omega0
        conv_lhs => rw [hn, NatCast.add]
        ring0
      rw [hdiff]
      have hna : (-(((kt - ks : Nat) : Int))).natAbs = kt - ks := by
        cases hq : kt - ks with
        | zero => rfl
        | succ q => change (Int.negSucc q).natAbs = q + 1; rfl
      rw [hna]; exact Nat.le_trans (Nat.sub_le kt ks) hkt

private theorem gridVecs_filter_eq_singleton (d : Nat) :
    ∀ {m : Nat} (sStar : IntVec m) (p : IntVec m → Bool),
      sStar ∈ gridVecs d m →
      p sStar = true →
      (∀ t ∈ gridVecs d m, p t = true → t = sStar) →
      (gridVecs d m).filter p = [sStar] := by
  intro m sStar p hsMem hpS hunique
  -- First show `gridVecs d m` has every element appearing once (filter by `decide (sStar = ·)` is `[sStar]`).
  have heqFl : (gridVecs d m).filter p = (gridVecs d m).filter (fun t => decide (sStar = t)) := by
    have hcongr : ∀ (l : List (IntVec m)) (q1 q2 : IntVec m → Bool),
        (∀ x ∈ l, q1 x = q2 x) → l.filter q1 = l.filter q2 := by
      intro l q1 q2; induction l with
      | nil => intro _; rfl
      | cons a as iha =>
          intro hq
          have ha := hq a (List.mem_cons_self ..)
          cases h1 : q1 a with
          | true =>
              have h2 : q2 a = true := ha ▸ h1
              rw [list_filter_cons_true as h1, list_filter_cons_true as h2,
                iha (fun x hx => hq x (List.mem_cons_of_mem a hx))]
          | false =>
              have h2 : q2 a = false := ha ▸ h1
              rw [list_filter_cons_false as h1, list_filter_cons_false as h2,
                iha (fun x hx => hq x (List.mem_cons_of_mem a hx))]
    apply hcongr (gridVecs d m)
    intro t ht
    cases hpt : p t with
    | true =>
        have hts := hunique t ht hpt
        rw [hts]; exact (decide_eq_true rfl).symm
    | false =>
        have hne : sStar ≠ t := fun h => by rw [← h, hpS] at hpt; cases hpt
        exact (decide_eq_false hne).symm
  rw [heqFl]
  -- Prove `(gridVecs d m).filter (fun t => decide (sStar = t)) = [sStar]` by induction on `m`!
  clear p hpS hunique heqFl
  induction m with
  | zero =>
      cases sStar with
      | nil => rfl
  | succ m ihm =>
      cases sStar with
      | cons a rest =>
          have haMem : a ∈ gridRange d := (mem_cartesianPower_iff (gridRange d) (IntVec.cons a rest)).1 hsMem 0
          have hrestMem : rest ∈ gridVecs d m :=
            (mem_cartesianPower_iff (gridRange d) rest).2
              (fun j => (mem_cartesianPower_iff (gridRange d) (IntVec.cons a rest)).1 hsMem j.succ)
          have hflFlat : ∀ {α : Type} (ls : List (List α)) (q : α → Bool),
              ls.flatten.filter q = (ls.map fun l => l.filter q).flatten := by
            intro α ls q; induction ls with
            | nil => rfl
            | cons l r ihr =>
                have happFl : ∀ (u v : List α), (u ++ v).filter q = u.filter q ++ v.filter q := by
                  intro u v; induction u with
                  | nil => rfl
                  | cons x xs ihx =>
                      cases hqx : q x with
                      | true =>
                          change (x :: (xs ++ v)).filter q = (x :: xs).filter q ++ v.filter q
                          rw [list_filter_cons_true (xs ++ v) hqx, list_filter_cons_true xs hqx, ihx]; rfl
                      | false =>
                          change (x :: (xs ++ v)).filter q = (x :: xs).filter q ++ v.filter q
                          rw [list_filter_cons_false (xs ++ v) hqx, list_filter_cons_false xs hqx, ihx]
                change (l ++ r.flatten).filter q = l.filter q ++ (r.map fun u => u.filter q).flatten
                rw [happFl, ihr]
          unfold gridVecs cartesianPower
          rw [hflFlat]
          have hinner : ∀ b : Int,
              ((gridVecs d m).map (IntVec.cons b)).filter (fun t => decide (IntVec.cons a rest = t)) =
                if a = b then [IntVec.cons a rest] else [] := by
            intro b
            by_cases hab : a = b
            · rw [ite_eq_left hab, ← hab]
              have hflMap : ∀ (l : List (IntVec m)),
                  (l.map (IntVec.cons a)).filter (fun t => decide (IntVec.cons a rest = t)) =
                    (l.filter (fun r => decide (rest = r))).map (IntVec.cons a) := by
                intro l; induction l with
                | nil => rfl
                | cons x xs ihx =>
                    have hdec : decide (IntVec.cons a rest = IntVec.cons a x) = decide (rest = x) := by
                      by_cases hrx : rest = x
                      · rw [hrx, decide_eq_true rfl, decide_eq_true rfl]
                      · rw [decide_eq_false (fun h => hrx (by cases h; rfl)), decide_eq_false hrx]
                    cases h : decide (rest = x) with
                    | true =>
                        have h1 : decide (IntVec.cons a rest = IntVec.cons a x) = true := hdec.trans h
                        change (IntVec.cons a x :: xs.map (IntVec.cons a)).filter
                            (fun t => decide (IntVec.cons a rest = t)) =
                          ((x :: xs).filter (fun r => decide (rest = r))).map (IntVec.cons a)
                        rw [list_filter_cons_true (p := fun t => decide (IntVec.cons a rest = t)) _ h1,
                          list_filter_cons_true (p := fun r => decide (rest = r)) xs h]
                        exact congrArg (IntVec.cons a x :: ·) ihx
                    | false =>
                        have h1 : decide (IntVec.cons a rest = IntVec.cons a x) = false := hdec.trans h
                        change (IntVec.cons a x :: xs.map (IntVec.cons a)).filter
                            (fun t => decide (IntVec.cons a rest = t)) =
                          ((x :: xs).filter (fun r => decide (rest = r))).map (IntVec.cons a)
                        rw [list_filter_cons_false (p := fun t => decide (IntVec.cons a rest = t)) _ h1,
                          list_filter_cons_false (p := fun r => decide (rest = r)) xs h]
                        exact ihx
              rw [hflMap, ihm rest hrestMem]; rfl
            · rw [ite_eq_right hab]
              have hnone : ∀ (l : List (IntVec m)),
                  (l.map (IntVec.cons b)).filter (fun t => decide (IntVec.cons a rest = t)) = [] := by
                intro l; induction l with
                | nil => rfl
                | cons x xs ihx =>
                    have hd : decide (IntVec.cons a rest = IntVec.cons b x) = false :=
                      decide_eq_false (fun h => hab (by cases h; rfl))
                    change (IntVec.cons b x :: xs.map (IntVec.cons b)).filter
                      (fun t => decide (IntVec.cons a rest = t)) = []
                    rw [list_filter_cons_false (p := fun t => decide (IntVec.cons a rest = t)) _ hd]; exact ihx
              exact hnone (gridVecs d m)
          have hmapEq : ∀ (ls : List Int),
              ((ls.map fun b => (gridVecs d m).map (IntVec.cons b)).map
                fun l => l.filter (fun t => decide (IntVec.cons a rest = t))).flatten =
              (ls.filter (fun b => decide (a = b))).map (fun _ => IntVec.cons a rest) := by
            intro ls; induction ls with
            | nil => rfl
            | cons b bs ihb =>
                change (((gridVecs d m).map (IntVec.cons b)).filter
                    (fun t => decide (IntVec.cons a rest = t))) ++ _ = _
                rw [hinner b, ihb]
                by_cases hab : a = b
                · have hd : decide (a = b) = true := decide_eq_true hab
                  rw [ite_eq_left hab, list_filter_cons_true (p := fun y => decide (a = y)) bs hd]; rfl
                · have hd : decide (a = b) = false := decide_eq_false hab
                  rw [ite_eq_right hab, list_filter_cons_false (p := fun y => decide (a = y)) bs hd]; rfl
          have hgr := gridRange_filter_singleton d a haMem
          change (((gridRange d).map fun b => (gridVecs d m).map (IntVec.cons b)).map
              fun l => l.filter (fun t => decide (IntVec.cons a rest = t))).flatten = [IntVec.cons a rest]
          rw [hmapEq (gridRange d), hgr]; rfl

private theorem listSumC_eq_finSum_listGetFin {α : Type} (f : α → Canonical) :
    ∀ l : List α, listSumC f l = finSum (fun i : Fin l.length => f (listGetFin l i))
  | [] => rfl
  | x :: xs => by
      change f x + listSumC f xs = f x + finSum (fun j : Fin xs.length => f (listGetFin xs j))
      rw [listSumC_eq_finSum_listGetFin f xs]

private theorem linComb_eq_evalCast_linearForm {m : Nat} (w : IntVec m) (α : Fin m → Canonical) :
    linComb w α = evalCast (linearForm w) α := by
  rw [evalCast_linearForm]
  induction m with
  | zero => cases w with | nil => rfl
  | succ m ihm =>
      cases w with | cons a rest =>
        change (a : Canonical) * α 0 + linComb rest (fun j => α j.succ) =
          (a : Canonical) * α 0 + finSum (fun j : Fin m => (rest.get j : Canonical) * α j.succ)
        rw [ihm rest (fun j => α j.succ)]

private theorem finSum_congr : ∀ {n : Nat} (f g : Fin n → Canonical),
    (∀ i : Fin n, f i = g i) → finSum f = finSum g
  | 0, _, _, _ => rfl
  | _ + 1, f, g, h => by
      change f 0 + finSum (fun j => f j.succ) = g 0 + finSum (fun j => g j.succ)
      rw [h 0, finSum_congr (fun j => f j.succ) (fun j => g j.succ) (fun j => h j.succ)]

attribute [local irreducible] orbitIntPoly vietaSymInt sumEvalPoly in
private theorem listSumC_eval_orbit_close (Q : List Int) (m : Nat)
    (O : List (IntVec m)) (hO : OrbitClosed O) (F : List Int)
    (δ : Rational) (hδ : 0 < δ) :
    ∃ ε : Rational, 0 < ε ∧
      ∀ α : Fin m → Canonical,
        (∀ k : Fin m, normSq ((coeff Q m : Canonical) * evalCast (elemSym m (k.val + 1)) α -
          (vietaSign Q m k : Canonical)) ≤ ε ^ 2) →
        normSq ((coeff (orbitIntPoly Q m O) O.length : Canonical) ^ F.length *
            listSumC (fun w => eval F (linComb w α)) O -
          (vietaSymInt (orbitIntPoly Q m O) O.length F.length (sumEvalPoly O.length F) : Canonical)) ≤ δ ^ 2 := by
  let R := orbitIntPoly Q m O
  let L := O.length
  let D := F.length
  obtain ⟨εR, hεRpos, hcl⟩ := exists_approx_vieta_close R L D (sumEvalPoly L F)
    (isSymmetric_sumEvalPoly L F) (maxTotalDegree_sumEvalPoly_le L F) hδ
  obtain ⟨εQ, hεQpos, horb⟩ := exists_orbit_approx_vieta Q m O hO hεRpos
  refine ⟨εQ, hεQpos, fun α hαV => ?_⟩
  have hRvieta := horb α hαV
  have happrox := hcl (fun i : Fin L => finSum (fun r : Fin m => ((listGetFin O i).get r : Canonical) * α r)) hRvieta
  rw [evalCast_sumEvalPoly] at happrox
  have hsumEq : finSum (fun i : Fin L =>
        eval F (finSum (fun r : Fin m => ((listGetFin O i).get r : Canonical) * α r))) =
      listSumC (fun w => eval F (linComb w α)) O := by
    rw [listSumC_eq_finSum_listGetFin]
    apply finSum_congr
    intro i; rw [linComb_eq_evalCast_linearForm, evalCast_linearForm]
  rw [hsumEq] at happrox
  exact happrox

private theorem eval_coeffEq {P₁ P₂ : List Int} (h : CoeffEq P₁ P₂) (z : Canonical) :
    eval P₁ z = eval P₂ z := by
  have haux : ∀ (n : Nat) (p q : List Int), p.length ≤ n → q.length ≤ n → CoeffEq p q → eval p z = eval q z := by
    intro n; induction n with
    | zero =>
        intro p q hp hq _
        cases p with
        | nil =>
            cases q with
            | nil => rfl
            | cons _ _ => exact False.elim (by change _ + 1 ≤ 0 at hq; omega0)
        | cons _ _ => exact False.elim (by change _ + 1 ≤ 0 at hp; omega0)
    | succ n ihn =>
        intro p q hp hq hce
        cases p with
        | nil =>
            cases q with
            | nil => rfl
            | cons b bs =>
                have hb0 : b = 0 := (hce 0).symm
                rw [hb0, eval_cons, IntCast.cast_zero]
                have htail : eval [] z = eval bs z :=
                  ihn [] bs (Nat.zero_le n) (by change bs.length + 1 ≤ n + 1 at hq; omega0)
                  (fun k => hce (k + 1))
                rw [← htail]; change (0 : Canonical) = 0 + z * 0; ring0
        | cons a as =>
            cases q with
            | nil =>
                have ha0 : a = 0 := hce 0
                rw [ha0, eval_cons, IntCast.cast_zero]
                have htail : eval as z = eval [] z :=
                  ihn as [] (by change as.length + 1 ≤ n + 1 at hp; omega0) (Nat.zero_le n)
                  (fun k => hce (k + 1))
                rw [htail]; change (0 : Canonical) + z * 0 = 0; ring0
            | cons b bs =>
                have hab : a = b := hce 0
                rw [eval_cons, eval_cons, hab]
                have htail : eval as z = eval bs z :=
                  ihn as bs (by change as.length + 1 ≤ n + 1 at hp; omega0)
                    (by change bs.length + 1 ≤ n + 1 at hq; omega0) (fun k => hce (k + 1))
                rw [htail]
  exact haux (P₁.length + P₂.length) P₁ P₂ (Nat.le_add_right _ _) (Nat.le_add_left _ _) h

private theorem eval_block_vieta_eq (Q : List Int) (m : Nat) (hQlead : coeff Q m ≠ 0)
    (blocks : List (Int × List (IntVec m))) (Rall0 : List Int)
    (v : Int) (O : List (IntVec m)) (hmem : (v, O) ∈ blocks) :
    let F := imul Rall0 (blocksR0 Q m blocks)
    let R := orbitIntPoly Q m O
    let K := (stripLeadingZeros R).1
    vietaSymInt R O.length F.length (sumEvalPoly O.length F) =
      Int.pow (coeff R O.length) F.length * ((K : Int) * coeff F 0) := by
  intro F R K
  obtain ⟨cof, hcof⟩ := blocksR0_divides_mem Q m blocks v O hmem
  have hspec := stripLeadingZeros_spec R
  let R0 := (stripLeadingZeros R).2
  have hRlen : R.length = O.length + 1 := length_orbitIntPoly Q m O
  have hRlead : coeff R O.length ≠ 0 := by
    rw [lead_orbitIntPoly]
    intro h0
    have hna := congrArg Int.natAbs h0
    rw [natAbs_int_pow] at hna
    have hpos : 0 < (coeff Q m).natAbs ^ O.length :=
      Nat.pow_pos (Data.Int.Arithmetic.natAbs_pos_of_ne_zero hQlead)
    exact Nat.ne_of_gt hpos hna
  have hlenSpec : K + R0.length = O.length + 1 := by
    change (stripLeadingZeros R).1 + (stripLeadingZeros R).2.length = O.length + 1
    rw [hspec.1, hRlen]
  have hR0ne : R0 ≠ [] := by
    intro hnil
    have h0 := hspec.2.2 (O.length - K)
    change coeff R (K + (O.length - K)) = coeff R0 (O.length - K) at h0
    cases Nat.decLe K O.length with
    | isTrue hle =>
        have hidx : K + (O.length - K) = O.length := by omega0
        rw [hidx, hnil] at h0; exact hRlead h0
    | isFalse hgt =>
        exact hRlead (hspec.2.1 O.length (by dsimp only [K] at hgt; omega0))
  have hR0len : R0.length = (R0.length - 1) + 1 := by
    have hpos : 1 ≤ R0.length := by
      cases h : R0 with | nil => exact False.elim (hR0ne h) | cons _ r => change 1 ≤ r.length + 1; omega0
    omega0
  have hKM : K + (R0.length - 1) = O.length := by omega0
  have hleadEq : coeff R0 (R0.length - 1) = coeff R O.length := by
    have h := hspec.2.2 (R0.length - 1)
    rw [hKM] at h; exact h.symm
  have hdecomp : ∀ z : Canonical, eval F z =
    ((0 : Int) : Canonical) * eval [] z + eval R0 z * eval (imul Rall0 cof) z := by
    intro z
    rw [IntCast.cast_zero]
    have h1 : eval F z = eval Rall0 z * eval (blocksR0 Q m blocks) z := eval_imul Rall0 (blocksR0 Q m blocks) z
    have h2 : eval (blocksR0 Q m blocks) z = eval R0 z * eval cof z := by
      rw [eval_coeffEq hcof z, eval_imul]
    rw [h1, h2, eval_imul]; change _ = 0 * 0 + _; ring0
  have hvt := vieta_strip_decomp_int R R0 F [] (imul Rall0 cof) K (R0.length - 1) O.length F.length 0
    hKM hRlen hR0len hRlead hleadEq hspec.2.1 hspec.2.2 (Nat.le_refl F.length) (Nat.zero_le F.length) hdecomp
  have hz : (0 : Int) * vietaSymInt R0 (R0.length - 1) F.length (sumEvalPoly (R0.length - 1) []) = 0 := by ring0
  rw [hz] at hvt
  have hadd0 : Int.pow (coeff R O.length) F.length * ((K : Int) * coeff F 0) + 0 =
      Int.pow (coeff R O.length) F.length * ((K : Int) * coeff F 0) := by ring0
  rw [hadd0] at hvt
  exact hvt

private theorem normSq_weighted_orbit_eval_close (Q : List Int) (m : Nat) (hQlead : coeff Q m ≠ 0)
    (Rall0 : List Int) (blocks : List (Int × List (IntVec m)))
    (hclosed : ∀ pair ∈ blocks, OrbitClosed pair.2) (δ : Rational) (hδ : 0 < δ) :
    let F := imul Rall0 (blocksR0 Q m blocks)
    ∃ ε : Rational, 0 < ε ∧
      ∀ α : Fin m → Canonical,
        (∀ k : Fin m, normSq ((coeff Q m : Canonical) * evalCast (elemSym m (k.val + 1)) α -
          (vietaSign Q m k : Canonical)) ≤ ε ^ 2) →
        normSq (listSumC (fun pair => (pair.1 : Canonical) * listSumC (fun w => eval F (linComb w α)) pair.2) blocks -
          ((blocksKtot Q m blocks * coeff F 0 : Int) : Canonical)) ≤ δ ^ 2 := by
  intro F
  -- Induction over sublists `sub` of `blocks`!
  have hsub : ∀ (sub : List (Int × List (IntVec m))),
      (∀ pair ∈ sub, pair ∈ blocks) →
      ∀ δ' : Rational, 0 < δ' →
        ∃ ε : Rational, 0 < ε ∧
          ∀ α : Fin m → Canonical,
            (∀ k : Fin m, normSq ((coeff Q m : Canonical) * evalCast (elemSym m (k.val + 1)) α -
              (vietaSign Q m k : Canonical)) ≤ ε ^ 2) →
            normSq (listSumC (fun pair => (pair.1 : Canonical) * listSumC (fun w => eval F (linComb w α)) pair.2) sub -
              ((blocksKtot Q m sub * coeff F 0 : Int) : Canonical)) ≤ δ' ^ 2 := by
    intro sub
    induction sub with
    | nil =>
        intro _ δ' hδ'
        refine ⟨1, by decide +kernel, fun _ _ => ?_⟩
        change normSq ((0 : Canonical) - ((0 * coeff F 0 : Int) : Canonical)) ≤ δ' ^ 2
        have h0 : (0 : Int) * coeff F 0 = 0 := by ring0
        rw [h0, IntCast.cast_zero]
        have hz : (0 : Canonical) - 0 = 0 := by ring0
        rw [hz, Norm.Basic.normSq_zero]; exact Arithmetic.sq_nonneg_direct δ'
    | cons head rest ih =>
        rcases head with ⟨v, O⟩
        intro hmem δ' hδ'
        have hδ2 : 0 < δ' / 2 := rat_div_pos hδ' (by decide +kernel)
        let denom : Rational := (v.natAbs : Rational) + 1
        have hdenomPos : 0 < denom :=
          rat_add_pos_of_pos_of_nonneg (by decide +kernel : (0 : Rational) < 1) (natCast_nonneg _) |>
          fun h => by have : (1 : Rational) + (v.natAbs : Rational) = denom := by unfold denom; ring0
                      rw [← this]; exact h
        let δhead : Rational := (δ' / 2) / denom
        have hδheadPos : 0 < δhead := rat_div_pos hδ2 hdenomPos
        obtain ⟨ε1, hε1pos, h1⟩ := listSumC_eval_orbit_close Q m O
          (hclosed (v, O) (hmem (v, O) (List.mem_cons_self ..))) F δhead hδheadPos
        obtain ⟨ε2, hε2pos, h2⟩ := ih (fun p hp => hmem p (List.mem_cons_of_mem (v, O) hp)) (δ' / 2) hδ2
        obtain ⟨ε, hεpos, hε1, hε2⟩ := min_pos_rat hε1pos hε2pos
        refine ⟨ε, hεpos, fun α hαV => ?_⟩
        have hαV1 : ∀ k : Fin m, normSq ((coeff Q m : Canonical) * evalCast (elemSym m (k.val + 1)) α -
            (vietaSign Q m k : Canonical)) ≤ ε1 ^ 2 :=
          fun k => (hαV k).trans (Arithmetic.pow_le_pow_direct hεpos.le hε1 2)
        have hαV2 : ∀ k : Fin m, normSq ((coeff Q m : Canonical) * evalCast (elemSym m (k.val + 1)) α -
            (vietaSign Q m k : Canonical)) ≤ ε2 ^ 2 :=
          fun k => (hαV k).trans (Arithmetic.pow_le_pow_direct hεpos.le hε2 2)
        have hcl1 := h1 α hαV1
        have hvt := eval_block_vieta_eq Q m hQlead blocks Rall0 v O (hmem (v, O) (List.mem_cons_self ..))
        rw [hvt] at hcl1
        -- Factor out `(coeff R O.length)^F.length` (whose normSq is ≥ 1)!
        let R := orbitIntPoly Q m O
        let K := (stripLeadingZeros R).1
        have hfac : (coeff R O.length : Canonical) ^ F.length * listSumC (fun w => eval F (linComb w α)) O -
            ((Int.pow (coeff R O.length) F.length * ((K : Int) * coeff F 0) : Int) : Canonical) =
            (coeff R O.length : Canonical) ^ F.length *
              (listSumC (fun w => eval F (linComb w α)) O - (((K : Int) * coeff F 0 : Int) : Canonical)) := by
          rw [IntCast.intCast_mul, intCast_int_pow]
          generalize (coeff R O.length : Canonical) ^ F.length = A; ring0
        rw [hfac, Norm.Basic.normSq_mul] at hcl1
        have hAge1 : (1 : Rational) ≤ normSq ((coeff R O.length : Canonical) ^ F.length) := by
          rw [← intCast_int_pow, normSq_intCast_eq, natAbs_int_pow]
          have hRlead : coeff R O.length ≠ 0 := by
            rw [lead_orbitIntPoly]
            intro h0; have hna := congrArg Int.natAbs h0; rw [natAbs_int_pow] at hna
            have hpos := Nat.pow_pos (Data.Int.Arithmetic.natAbs_pos_of_ne_zero hQlead) (n := O.length)
            exact Nat.ne_of_gt hpos hna
          have h1 : (1 : Rational) ≤ (((coeff R O.length).natAbs ^ F.length : Nat) : Rational) :=
            natCast_le (Nat.pow_pos (Data.Int.Arithmetic.natAbs_pos_of_ne_zero hRlead))
          have hsq := Arithmetic.pow_le_pow_direct (by decide +kernel : (0 : Rational) ≤ 1) h1 2
          have h1s : (1 : Rational) ^ 2 = 1 := by ring0
          rw [h1s] at hsq; exact hsq
        have hinnerLe : normSq (listSumC (fun w => eval F (linComb w α)) O -
            (((K : Int) * coeff F 0 : Int) : Canonical)) ≤ δhead ^ 2 := by
          have hm := rat_mul_le_mul_right_direct hAge1
            (Norm.Basic.normSq_nonneg (listSumC (fun w => eval F (linComb w α)) O -
              (((K : Int) * coeff F 0 : Int) : Canonical)))
          have hL : (1 : Rational) * normSq (listSumC (fun w => eval F (linComb w α)) O -
              (((K : Int) * coeff F 0 : Int) : Canonical)) =
              normSq (listSumC (fun w => eval F (linComb w α)) O -
                (((K : Int) * coeff F 0 : Int) : Canonical)) := by ring0
          rw [hL] at hm; exact hm.trans hcl1
        have hheadLe : normSq ((v : Canonical) * listSumC (fun w => eval F (linComb w α)) O -
            ((v * (K : Int) * coeff F 0 : Int) : Canonical)) ≤ (δ' / 2) ^ 2 := by
          have hsp : (v : Canonical) * listSumC (fun w => eval F (linComb w α)) O -
              ((v * (K : Int) * coeff F 0 : Int) : Canonical) =
              (v : Canonical) * (listSumC (fun w => eval F (linComb w α)) O -
                (((K : Int) * coeff F 0 : Int) : Canonical)) := by
            rw [IntCast.intCast_mul, IntCast.intCast_mul, IntCast.intCast_mul]; ring0
          rw [hsp]
          have hvLe : normSq (v : Canonical) ≤ denom ^ 2 := by
            rw [normSq_intCast_eq]
            have hle : (v.natAbs : Rational) ≤ denom := by
              unfold denom
              have := Arithmetic.add_le_add_direct (Basic.le_refl (v.natAbs : Rational))
                (by decide +kernel : (0 : Rational) ≤ 1)
              have h0 : (v.natAbs : Rational) + 0 = (v.natAbs : Rational) := by ring0
              rw [h0] at this; exact this
            exact Arithmetic.pow_le_pow_direct (natCast_nonneg _) hle 2
          have hm := normSq_mul_le_sq hvLe hinnerLe
          have hcan : denom * δhead = δ' / 2 := by
            unfold δhead
            rw [Fraction.Field.div_eq_mul_inv_direct]
            have hre : denom * (δ' / 2 * denom⁻¹) = (δ' / 2) * (denom * denom⁻¹) := by ring0
            rw [hre, Fraction.Field.mul_inv_cancel _ (pos_ne_zero hdenomPos)]; ring0
          rw [hcan] at hm; exact hm
        have hrestLe := h2 α hαV2
        have htotSp :
            ((v : Canonical) * listSumC (fun w => eval F (linComb w α)) O +
              listSumC (fun pair => (pair.1 : Canonical) * listSumC (fun w => eval F (linComb w α)) pair.2) rest) -
              (((v * (K : Int) + blocksKtot Q m rest) * coeff F 0 : Int) : Canonical) =
            ((v : Canonical) * listSumC (fun w => eval F (linComb w α)) O -
              ((v * (K : Int) * coeff F 0 : Int) : Canonical)) +
            (listSumC (fun pair => (pair.1 : Canonical) * listSumC (fun w => eval F (linComb w α)) pair.2) rest -
              ((blocksKtot Q m rest * coeff F 0 : Int) : Canonical)) := by
          have hint : (v * (K : Int) + blocksKtot Q m rest) * coeff F 0 =
              v * (K : Int) * coeff F 0 + blocksKtot Q m rest * coeff F 0 := by ring0
          rw [hint, IntCast.add]; ring0
        change normSq (((v : Canonical) * listSumC (fun w => eval F (linComb w α)) O +
            listSumC (fun pair => (pair.1 : Canonical) * listSumC (fun w => eval F (linComb w α)) pair.2) rest) -
            (((v * (K : Int) + blocksKtot Q m rest) * coeff F 0 : Int) : Canonical)) ≤ δ' ^ 2
        rw [htotSp]
        have hadd := normSq_add_le_sq_nonneg hδ2.le hδ2.le hheadLe hrestLe
        have hsum : δ' / 2 + δ' / 2 = δ' := by
          rw [Fraction.Field.div_eq_mul_inv_direct]
          have hre : δ' * (2 : Rational)⁻¹ + δ' * (2 : Rational)⁻¹ = δ' * (2 * (2 : Rational)⁻¹) := by ring0
          rw [hre, Fraction.Field.mul_inv_cancel _ (by decide +kernel)]; ring0
        rw [hsum] at hadd; exact hadd
  exact hsub blocks (fun _ h => h) δ hδ

private theorem normSq_pow_ge_of_ge {z : Canonical} {r : Rational} (hr : 0 ≤ r) (hz : r ^ 2 ≤ normSq z) :
    ∀ k : Nat, (r ^ k) ^ 2 ≤ normSq (z ^ k)
  | 0 => by rw [pow_zero, pow_zero, Norm.Basic.normSq_one]; decide +kernel
  | k + 1 => by
      rw [pow_succ r k, pow_succ z k, Norm.Basic.normSq_mul]
      have ih := normSq_pow_ge_of_ge hr hz k
      have hm := Arithmetic.mul_le_mul_direct ih hz (Arithmetic.sq_nonneg_direct r) (Norm.Basic.normSq_nonneg (z ^ k))
      have hL : (r ^ k) ^ 2 * r ^ 2 = (r ^ k * r) ^ 2 := by generalize r ^ k = rk; ring0
      rw [hL] at hm; exact hm

private theorem normSq_root_le_of_pow_le_clean {z : Canonical} {η : Rational} (hη : 0 < η) :
    ∀ k : Nat, 1 ≤ k → normSq (z ^ k) ≤ (η ^ k) ^ 2 → normSq z ≤ η ^ 2
  | 0, hk, _ => False.elim (by omega0)
  | k + 1, _, hle => by
      cases Basic.le_total (normSq z) (η ^ 2) with
      | inl h => exact h
      | inr hge =>
          cases rat_lt_or_eq_of_le hge with
          | inr heq => rw [heq]
          | inl hlt =>
              exfalso
              have hstrict : ∀ n : Nat, (η ^ (n + 1)) ^ 2 < normSq (z ^ (n + 1)) := by
                intro n; induction n with
                | zero =>
                    have h1 : η ^ 1 = η := by rw [pow_succ, pow_zero]; ring0
                    have h2 : z ^ 1 = z := by rw [pow_succ, pow_zero]; ring0
                    change (η ^ 1) ^ 2 < normSq (z ^ 1)
                    rw [h1, h2]; exact hlt
                | succ n ihn =>
                    rw [pow_succ η (n + 1), pow_succ z (n + 1), Norm.Basic.normSq_mul]
                    have hη2Pos : 0 < η ^ 2 := by
                      have : η ^ 2 = η * η := by ring0
                      rw [this]; exact Arithmetic.mul_pos_direct hη hη
                    have hm1 := Arithmetic.mul_lt_mul_of_pos_right_direct ihn hη2Pos
                    have hm2 := rat_mul_le_mul_left_direct hge (Norm.Basic.normSq_nonneg (z ^ (n + 1)))
                    have hL : (η ^ (n + 1)) ^ 2 * η ^ 2 = (η ^ (n + 1) * η) ^ 2 := by
                      generalize η ^ (n + 1) = en; ring0
                    rw [hL] at hm1
                    exact rat_lt_of_lt_of_le hm1 hm2
              exact rat_not_lt_of_ge hle (hstrict k)

private def finSumRat : ∀ {n : Nat}, (Fin n → Rational) → Rational
  | 0, _ => 0
  | _ + 1, g => g 0 + finSumRat (fun j => g j.succ)

private def listSumRat {β : Type} (B : β → Rational) : List β → Rational
  | [] => 0
  | x :: xs => B x + listSumRat B xs

private theorem listSumRat_congr {β : Type} (f g : β → Rational) :
    ∀ l : List β, (∀ x ∈ l, f x = g x) → listSumRat f l = listSumRat g l
  | [], _ => rfl
  | x :: xs, h => by
      change f x + listSumRat f xs = g x + listSumRat g xs
      rw [h x (List.mem_cons_self ..), listSumRat_congr f g xs (fun y hy => h y (List.mem_cons_of_mem x hy))]

attribute [local irreducible] lwBlocks orbitIntPoly vietaSymInt blocksR0 in
/-- **Unconditional nonvanishing of the constant-term multiplicity `blocksKtot Q m (lwBlocks P2 d m)`:**
for every `Q` (`deg Q = m ≥ 1`, `lead Q ≠ 0`, `Q(0) ≠ 0`) and `P2` (`coeff P2 0 ≠ 0`, `coeff P2 d ≠ 0`, `1 ≤ d`),
`blocksKtot Q m (lwBlocks P2 d m) ≠ 0`. -/
public theorem blocksKtot_lwBlocks_ne_zero (Q : List Int) (m : Nat)
    (hQlen : Q.length = m + 1) (hm1 : 1 ≤ m) (hQlead : coeff Q m ≠ 0) (hQ0 : coeff Q 0 ≠ 0)
    (P2 : List Int) (d : Nat) (hP20 : coeff P2 0 ≠ 0) (hP2d : coeff P2 d ≠ 0) :
    blocksKtot Q m (lwBlocks P2 d m) ≠ 0 := by
  let blocks := lwBlocks P2 d m
  let Rall := orbitIntPoly Q m (boxVecs d m)
  let Kall := (stripLeadingZeros Rall).1
  let Rall0 := (stripLeadingZeros Rall).2
  let F := imul Rall0 (blocksR0 Q m blocks)
  -- 1. Prove `coeff F 0 ≠ 0`!
  have hRallLead : coeff Rall (boxVecs d m).length ≠ 0 := by
    change coeff (orbitIntPoly Q m (boxVecs d m)) (boxVecs d m).length ≠ 0
    rw [lead_orbitIntPoly]
    intro h0; have hna := congrArg Int.natAbs h0; rw [natAbs_int_pow] at hna
    have hpos := Nat.pow_pos (Data.Int.Arithmetic.natAbs_pos_of_ne_zero hQlead) (n := (boxVecs d m).length)
    exact Nat.ne_of_gt hpos hna
  have hRall0const : coeff Rall0 0 ≠ 0 :=
    stripLeadingZeros_const_ne_zero Rall ⟨(boxVecs d m).length, hRallLead⟩
  have hblocksR0const : coeff (blocksR0 Q m blocks) 0 ≠ 0 :=
    blocksR0_const_ne_zero Q m hQlead blocks
  have hF0ne : coeff F 0 ≠ 0 := by
    change coeff (imul Rall0 (blocksR0 Q m blocks)) 0 ≠ 0
    rw [coeff_imul]
    change coeff Rall0 0 * coeff (blocksR0 Q m blocks) 0 + 0 ≠ 0
    intro h0
    have hm0 : coeff Rall0 0 * coeff (blocksR0 Q m blocks) 0 = 0 := by
      have ha : coeff Rall0 0 * coeff (blocksR0 Q m blocks) 0 + 0 =
          coeff Rall0 0 * coeff (blocksR0 Q m blocks) 0 := by ring0
      rw [ha] at h0; exact h0
    have hna := congrArg Int.natAbs hm0
    rw [Data.Int.Arithmetic.natAbs_mul] at hna
    have hpos := Nat.mul_pos (Data.Int.Arithmetic.natAbs_pos_of_ne_zero hRall0const)
      (Data.Int.Arithmetic.natAbs_pos_of_ne_zero hblocksR0const)
    exact Nat.ne_of_gt hpos hna
  have hF0absPos : 0 < ((coeff F 0).natAbs : Rational) :=
    natCast_pos (Data.Int.Arithmetic.natAbs_pos_of_ne_zero hF0ne)
  -- 2. Establish radius bounds `K_Q` (for `α_r`), `R_box` (for `⟨w, α⟩`), lower root radii `r_Q`, `r_Rall0`,
  --    and equivalence threshold `r_eq`!
  let K_Q : Nat := cauchyRadius Q
  have hKQ1 : (1 : Rational) ≤ (K_Q : Rational) := natCast_le (a := 1) (b := K_Q) (by unfold K_Q cauchyRadius; omega0)
  obtain ⟨rQ, εQ0, hrQpos, hεQ0pos, hrQ⟩ := exists_root_lower_radius_of_const_ne_zero Q hQ0 hKQ1
  let L_box : Nat := m * d + 1
  let R_box : Rational := (L_box : Rational) * (K_Q : Rational)
  have hRbox1 : (1 : Rational) ≤ R_box := by
    have hL1 : (1 : Rational) ≤ (L_box : Rational) := natCast_le (a := 1) (b := L_box) (by unfold L_box; omega0)
    have hm := Arithmetic.mul_le_mul_direct hL1 hKQ1 (by decide +kernel : (0 : Rational) ≤ 1)
      ((by decide +kernel : (0 : Rational) ≤ 1).trans hL1)
    have h1 : (1 : Rational) * 1 = 1 := by ring0
    rw [h1] at hm; exact hm
  obtain ⟨rAll0, εAll0, hrAll0pos, hεAll0pos, hrAll0⟩ :=
    exists_root_lower_radius_of_const_ne_zero Rall0 hRall0const hRbox1
  -- Equivalence radius `r_eq := min (rAll0 / 2) (δ_dir / (2 * (m + 1)))`!
  let δ_dir : Rational := rQ / ((2 * m + 3 : Nat) : Rational)
  have hδdirPos : 0 < δ_dir := rat_div_pos hrQpos (natCast_pos (by omega0))
  have hrAll0HalfPos : 0 < rAll0 / 2 := rat_div_pos hrAll0pos (by decide +kernel)
  have hdirScaledPos : 0 < δ_dir / ((2 * (m + 1) : Nat) : Rational) := rat_div_pos hδdirPos (natCast_pos (by omega0))
  obtain ⟨rEq, hrEqPos, hrEqAll0, hrEqDir⟩ := min_pos_rat hrAll0HalfPos hdirScaledPos
  -- 3. Tolerances for `eval F` near `0` and away from `0`:
  --    Total sum over `gridVecs × gridVecs` has `W_tot := (∑_{s ∈ gridVecs} |gridWeight P2 s|)^2 + 1`!
  let G := gridVecs d m
  let W_g : Nat := (G.map fun s => (gridWeight P2 s).natAbs).foldl (· + ·) 0 + 1
  let W_tot : Rational := ((W_g * W_g : Nat) : Rational)
  have hWtotPos : 0 < W_tot := natCast_pos (Nat.mul_pos (Nat.zero_lt_succ _) (Nat.zero_lt_succ _))
  -- Target pair error `δ_pair := 1 / (8 * W_tot)`:
  let δ_pair : Rational := (1 : Rational) / (8 * W_tot)
  have hδpairPos : 0 < δ_pair :=
    rat_div_pos (by decide +kernel) (Arithmetic.mul_pos_direct (by decide +kernel) hWtotPos)
  -- Near-zero tolerance `η_near := min (rEq / 4) (δ_pair / polyLipBound F R_box)`!
  let L_F : Rational := polyLipBound F R_box
  have hLFpos : 0 < L_F := polyLipBound_pos F ((by decide +kernel : (0 : Rational) ≤ 1).trans hRbox1)
  obtain ⟨ηNear, hηNearPos, hηNearEq, hηNearLip⟩ := min_pos_rat
    (rat_div_pos hrEqPos (by decide +kernel : (0 : Rational) < 4)) (rat_div_pos hδpairPos hLFpos)
  -- Upper bound `B_R0` on `eval (blocksR0 Q m blocks)` over `normSq z ≤ R_box^2`:
  let B_R0 : Rational := (coeffSumAbs (blocksR0 Q m blocks) : Rational) * R_box ^ (blocksR0 Q m blocks).length + 1
  have hBR0pos : 0 < B_R0 := by
    unfold B_R0
    have hcomm : (coeffSumAbs (blocksR0 Q m blocks) : Rational) * R_box ^ (blocksR0 Q m blocks).length + 1 =
        1 + (coeffSumAbs (blocksR0 Q m blocks) : Rational) * R_box ^ (blocksR0 Q m blocks).length := by
      generalize R_box ^ (blocksR0 Q m blocks).length = rb; ring0
    rw [hcomm]
    exact rat_add_pos_of_pos_of_nonneg (by decide +kernel)
      (Arithmetic.mul_nonneg_direct (natCast_nonneg _) (rat_pow_nonneg ((by decide +kernel : (0 : Rational) ≤
        1).trans hRbox1) _))
  -- We need `eval Rall ⟨w, α⟩` so small that:
  --   (a) if `normSq ⟨w, α⟩ < rEq^2 ≤ rAll0^2`, then `normSq (eval Rall0 ⟨w, α⟩) > εAll0^2` forces `normSq ⟨w, α⟩ ≤
  --   ηNear^2`;
  --   (b) if `normSq ⟨w, α⟩ ≥ rEq^2`, then `normSq (eval Rall0 ⟨w, α⟩) ≤ (δ_pair / B_R0)^2`!
  let δ_farR0 : Rational := δ_pair / B_R0
  have hδfarPos : 0 < δ_farR0 := rat_div_pos hδpairPos hBR0pos
  let δ_Rall_a : Rational := εAll0 * (ηNear ^ Kall)
  let δ_Rall_b : Rational := δ_farR0 * (rEq ^ Kall)
  have hδRaPos : 0 < δ_Rall_a := Arithmetic.mul_pos_direct hεAll0pos (rat_pow_pos hηNearPos Kall)
  have hδRbPos : 0 < δ_Rall_b := Arithmetic.mul_pos_direct hδfarPos (rat_pow_pos hrEqPos Kall)
  obtain ⟨δ_Rall, hδRallPos, hδRallA, hδRallB⟩ := min_pos_rat hδRaPos hδRbPos
  -- 4. Gather `ε` small enough for:
  --    (i) `normSq_weighted_orbit_eval_close` at `δ = 1/4`,
  --    (ii) `exists_eval_close_lead_mul_finProd Rall` at `δ_Rall` on `R_box`,
  --    (iii) `exists_orbit_approx_vieta Q m (boxVecs d m)` for that `ε_Rall`,
  --    (iv) `ε ≤ min (1/2) εQ0` (so `normSq (α r) ≤ K_Q^2` AND `normSq (α r) ≥ rQ^2`)!
  obtain ⟨εW, hεWpos, hWclose⟩ := normSq_weighted_orbit_eval_close Q m hQlead Rall0 blocks
    (orbitClosed_lwBlocks P2 d m) ((1 : Rational) / 4) (by decide +kernel)
  have hRallLen : Rall.length = (boxVecs d m).length + 1 := length_orbitIntPoly Q m (boxVecs d m)
  obtain ⟨εRallV, hεRallVpos, hRallFac⟩ := exists_eval_close_lead_mul_finProd Rall (boxVecs d m).length
    hRallLen.le ((by decide +kernel : (0 : Rational) ≤ 1).trans hRbox1) hδRallPos
  obtain ⟨εOrb, hεOrbPos, hOrbAll⟩ := exists_orbit_approx_vieta Q m (boxVecs d m)
    (orbitClosed_boxVecs d m) hεRallVpos
  obtain ⟨ε1, hε1pos, hε1W, hε1Orb⟩ := min_pos_rat hεWpos hεOrbPos
  obtain ⟨ε2, hε2pos, hε2Half, hε2Q0⟩ := min_pos_rat (by decide +kernel : (0 : Rational) < (1 : Rational) / 2) hεQ0pos
  obtain ⟨ε, hεpos, hεLe1, hεLe2⟩ := min_pos_rat hε1pos hε2pos
  -- 5. Obtain `ε`-approximate roots `α : Fin m → Canonical` of `Q` via FTA!
  obtain ⟨_, _, hFTA⟩ := exists_fta_approx_roots Q m hQlen hm1 hQlead
  obtain ⟨α, _, hαV, hαE⟩ := hFTA ε hεpos
  have hαHalf : ∀ r : Fin m, normSq (eval Q (α r)) ≤ ((1 : Rational) / 2) ^ 2 :=
    fun r => (hαE r).trans (Arithmetic.pow_le_pow_direct hεpos.le (hεLe2.trans hε2Half) 2)
  have hαRad : ∀ r : Fin m, normSq (α r) ≤ (K_Q : Rational) ^ 2 :=
    fun r => normSq_le_cauchyRadius_of_eval_small Q m hQlen hQlead (α r) (hαHalf r)
  have hαLow : ∀ r : Fin m, rQ ^ 2 ≤ normSq (α r) := fun r =>
    hrQ (α r) (hαRad r) ((hαE r).trans (Arithmetic.pow_le_pow_direct hεpos.le (hεLe2.trans hε2Q0) 2))
  -- 6. Show every `w ∈ boxVecs d m` has `normSq (linComb w α) ≤ R_box^2` AND `normSq (eval Rall (linComb w α)) ≤
  -- δ_Rall^2`!
  have hwL1 : ∀ {k : Nat} (w : IntVec k), w ∈ boxVecs d k → intVecL1 w ≤ k * d := by
    intro k; induction k with
    | zero => intro w _; cases w with | nil => change 0 ≤ 0 * d; omega0
    | succ k ihk =>
        intro w hw
        cases w with
        | cons a tail =>
            have haMem : a ∈ symRange d := (mem_cartesianPower_iff (symRange d) (IntVec.cons a tail)).1 hw 0
            have htMem : tail ∈ boxVecs d k := (mem_cartesianPower_iff (symRange d) tail).2
              (fun j => (mem_cartesianPower_iff (symRange d) (IntVec.cons a tail)).1 hw j.succ)
            have haLe : a.natAbs ≤ d := by
              obtain ⟨idx, hidx, hia⟩ := (list_mem_map_iff _ (List.range (2 * d + 1)) a).1 haMem
              have hidxLt : idx < 2 * d + 1 := by
                have hloop : ∀ (n : Nat) (acc : List Nat) (x : Nat),
                    x ∈ List.range.loop n acc → x < n ∨ x ∈ acc := by
                  intro n; induction n with
                  | zero => intro acc x hx; exact Or.inr hx
                  | succ n ihn =>
                      intro acc x hx
                      cases ihn (n :: acc) x hx with
                      | inl h => exact Or.inl (Nat.lt_trans h (Nat.lt_succ_self n))
                      | inr hm => cases hm with
                          | head => exact Or.inl (Nat.lt_succ_self n)
                          | tail _ ht => exact Or.inr ht
                cases hloop (2 * d + 1) [] idx hidx with
                | inl h => exact h
                | inr h => cases h
              rw [← hia]
              cases Nat.decLe d idx with
              | isTrue hle =>
                  have hdiff : (idx : Int) - (d : Int) = ((idx - d : Nat) : Int) := by
                    have hn : idx = (idx - d) + d := by omega0
                    conv_lhs => rw [hn, NatCast.add]
                    ring0
                  rw [hdiff]; change idx - d ≤ d; omega0
              | isFalse hlt =>
                  have hdiff : (idx : Int) - (d : Int) = -(((d - idx : Nat) : Int)) := by
                    have hn : d = (d - idx) + idx := by omega0
                    conv_lhs => rw [hn, NatCast.add]
                    ring0
                  rw [hdiff]
                  have hna : (-(((d - idx : Nat) : Int))).natAbs = d - idx := by
                    cases hq : d - idx with | zero => rfl | succ q => change (Int.negSucc q).natAbs = q + 1; rfl
                  rw [hna]; exact Nat.sub_le d idx
            have htLe := ihk tail htMem
            change a.natAbs + intVecL1 tail ≤ (k + 1) * d
            rw [Nat.succ_mul]
            exact Nat.add_le_add haLe htLe |> fun h => by
              have hcomm : d + k * d = k * d + d := Nat.add_comm d (k * d)
              rw [hcomm] at h; exact h
  have hwNorm : ∀ w ∈ boxVecs d m, normSq (linComb w α) ≤ R_box ^ 2 := by
    intro w hw
    have hlc : ∀ {k : Nat} (u : IntVec k) (β : Fin k → Canonical),
        (∀ r : Fin k, normSq (β r) ≤ (K_Q : Rational) ^ 2) →
        normSq (linComb u β) ≤ ((intVecL1 u : Rational) * (K_Q : Rational)) ^ 2 := by
      intro k; induction k with
      | zero =>
          intro u _ _; cases u with | nil =>
            change normSq (0 : Canonical) ≤ ((0 : Rational) * (K_Q : Rational)) ^ 2
            rw [Norm.Basic.normSq_zero]; exact Arithmetic.sq_nonneg_direct _
      | succ k ihk =>
          intro u β hβ; cases u with
          | cons a rest =>
              change normSq ((a : Canonical) * β 0 + linComb rest (fun j => β j.succ)) ≤ _
              have h1 := normSq_mul_le_sq
                (show normSq (a : Canonical) ≤ (a.natAbs : Rational) ^ 2 by rw [normSq_intCast_eq]) (hβ 0)
              have h2 := ihk rest (fun j => β j.succ) (fun j => hβ j.succ)
              have hadd := normSq_add_le_sq_nonneg
                (Arithmetic.mul_nonneg_direct (natCast_nonneg a.natAbs) (natCast_nonneg K_Q))
                (Arithmetic.mul_nonneg_direct (natCast_nonneg (intVecL1 rest)) (natCast_nonneg K_Q)) h1 h2
              have heq : (a.natAbs : Rational) * (K_Q : Rational) + (intVecL1 rest : Rational) * (K_Q : Rational) =
                  ((intVecL1 (IntVec.cons a rest) : Nat) : Rational) * (K_Q : Rational) := by
                change _ = (((a.natAbs + intVecL1 rest : Nat) : Rational)) * (K_Q : Rational)
                rw [NatCast.add]; ring0
              rw [heq] at hadd; exact hadd
    have h1 := hlc w α hαRad
    have hLle : (intVecL1 w : Rational) * (K_Q : Rational) ≤ R_box :=
      rat_mul_le_mul_right_direct (natCast_le ((hwL1 w hw).trans (Nat.le_succ (m * d)))) (natCast_nonneg K_Q)
    exact h1.trans (Arithmetic.pow_le_pow_direct
      (Arithmetic.mul_nonneg_direct (natCast_nonneg _) (natCast_nonneg _)) hLle 2)
  have hRallSmall : ∀ w ∈ boxVecs d m, normSq (eval Rall (linComb w α)) ≤ δ_Rall ^ 2 := by
    intro w hw
    have hαVOrb : ∀ k : Fin m, normSq ((coeff Q m : Canonical) * evalCast (elemSym m (k.val + 1)) α -
        (vietaSign Q m k : Canonical)) ≤ εOrb ^ 2 :=
      fun k => (hαV k).trans (Arithmetic.pow_le_pow_direct hεpos.le (hεLe1.trans hε1Orb) 2)
    have hfac := hRallFac
      (fun i : Fin (boxVecs d m).length => finSum (fun r : Fin m => ((listGetFin (boxVecs d m) i).get r : Canonical) *
        α r))
      (hOrbAll α hαVOrb) (linComb w α) (hwNorm w hw)
    -- `finProd` vanishes because `w ∈ boxVecs d m` matches some index `i0`!
    have hex : ∀ (l : List (IntVec m)) (x : IntVec m), x ∈ l → ∃ i : Fin l.length, listGetFin l i = x := by
      intro l x; induction l with
      | nil => intro h; cases h
      | cons a as iha =>
          intro h; cases h with
          | head => exact ⟨0, rfl⟩
          | tail _ ht => obtain ⟨j, hj⟩ := iha ht; exact ⟨j.succ, hj⟩
    obtain ⟨i0, hi0⟩ := hex (boxVecs d m) w hw
    have hprod0 : finProd (fun i : Fin (boxVecs d m).length =>
        linComb w α - finSum (fun r : Fin m => ((listGetFin (boxVecs d m) i).get r : Canonical) * α r)) = 0 := by
      have hvan : ∀ {k : Nat} (g : Fin k → Canonical) (idx : Fin k), g idx = 0 → finProd g = 0 := by
        intro k; induction k with
        | zero => intro _ idx _; exact Fin.elim0 idx
        | succ k ihk =>
            intro g idx h0
            refine Fin.cases ?_ ?_ idx h0
            · intro h; change g 0 * _ = 0; rw [h]; ring0
            · intro j hj; change g 0 * finProd (fun r => g r.succ) = 0
              rw [ihk (fun r => g r.succ) j hj]; ring0
      apply hvan _ i0
      rw [hi0, ← evalCast_linearForm, ← linComb_eq_evalCast_linearForm]; ring0
    rw [hprod0] at hfac
    have hsub0 : eval Rall (linComb w α) - (coeff Rall (boxVecs d m).length : Canonical) * 0 =
        eval Rall (linComb w α) := by ring0
    rw [hsub0] at hfac; exact hfac
  -- 7. Deduce the dichotomy on `boxVecs d m`:
  --    (a) `normSq (linComb w α) < rEq^2` → `normSq (linComb w α) ≤ ηNear^2` AND `normSq (eval F (linComb w α) - coeff
  --    F 0) ≤ δ_pair^2`!
  --    (b) `rEq^2 ≤ normSq (linComb w α)` → `normSq (eval F (linComb w α)) ≤ δ_pair^2`!
  have hdichNear : ∀ w ∈ boxVecs d m, normSq (linComb w α) < rEq ^ 2 →
      normSq (linComb w α) ≤ ηNear ^ 2 ∧
      normSq (eval F (linComb w α) - (coeff F 0 : Canonical)) ≤ δ_pair ^ 2 := by
    intro w hw hlt
    have hltAll0 : normSq (linComb w α) < rAll0 ^ 2 := by
      have hr2 : rEq < rAll0 := by
        have hhalf : rAll0 / 2 < rAll0 := by
          rw [Fraction.Field.div_eq_mul_inv_direct]
          have hre : rAll0 * (2 : Rational)⁻¹ = (2 : Rational)⁻¹ * rAll0 := by ring0
          have h1 : rAll0 = 1 * rAll0 := by ring0
          rw [hre]; conv_rhs => rw [h1]
          exact Arithmetic.mul_lt_mul_of_pos_right_direct (by decide +kernel : (2 : Rational)⁻¹ < 1) hrAll0pos
        exact rat_lt_of_le_of_lt hrEqAll0 hhalf
      have hr2sq : rEq ^ 2 < rAll0 ^ 2 := by
        have hm1 := Arithmetic.mul_lt_mul_of_pos_right_direct hr2 hrAll0pos
        have hm2 := rat_mul_le_mul_left_direct hr2.le hrEqPos.le
        have hL : rEq * rEq = rEq ^ 2 := by ring0
        have hR : rAll0 * rAll0 = rAll0 ^ 2 := by ring0
        rw [hL] at hm2; rw [hR] at hm1
        exact rat_lt_of_le_of_lt hm2 hm1
      exact rat_lt_of_le_of_lt hlt.le hr2sq
    -- Since `normSq (linComb w α) < rAll0^2`, contrapositive of `hrAll0` gives `εAll0^2 < normSq (eval Rall0 (linComb w
    -- α))`!
    have hRall0Large : εAll0 ^ 2 ≤ normSq (eval Rall0 (linComb w α)) := by
      cases Basic.le_total (εAll0 ^ 2) (normSq (eval Rall0 (linComb w α))) with
      | inl h => exact h
      | inr hle => exact False.elim (rat_not_lt_of_ge (hrAll0 (linComb w α) (hwNorm w hw) hle) hltAll0)
    -- And `eval Rall z = z ^ Kall * eval Rall0 z`!
    have hRallEq : eval Rall (linComb w α) = (linComb w α) ^ Kall * eval Rall0 (linComb w α) :=
      eval_stripLeadingZeros (linComb w α) Rall
    have hprodLe : normSq ((linComb w α) ^ Kall) * normSq (eval Rall0 (linComb w α)) ≤ (εAll0 * ηNear ^ Kall) ^ 2 := by
      rw [← Norm.Basic.normSq_mul, ← hRallEq]
      exact (hRallSmall w hw).trans (Arithmetic.pow_le_pow_direct hδRallPos.le hδRallA 2)
    have hpowLe : normSq ((linComb w α) ^ Kall) ≤ (ηNear ^ Kall) ^ 2 := by
      have h1 := rat_mul_le_mul_left_direct hRall0Large (Norm.Basic.normSq_nonneg ((linComb w α) ^ Kall))
      have h2 := h1.trans hprodLe
      have hε2Pos : 0 < εAll0 ^ 2 := by
        have : εAll0 ^ 2 = εAll0 * εAll0 := by ring0
        rw [this]; exact Arithmetic.mul_pos_direct hεAll0pos hεAll0pos
      have hLcomm : normSq ((linComb w α) ^ Kall) * εAll0 ^ 2 = εAll0 ^ 2 * normSq ((linComb w α) ^ Kall) := by ring0
      have hRcomm : (εAll0 * ηNear ^ Kall) ^ 2 = εAll0 ^ 2 * (ηNear ^ Kall) ^ 2 := by
        generalize ηNear ^ Kall = nk; ring0
      rw [hLcomm, hRcomm] at h2
      have hinv := rat_mul_le_mul_left_direct h2 (Fraction.Order.Field.inv_pos_direct hε2Pos).le
      have hcan : ∀ a b : Rational, a ≠ 0 → a⁻¹ * (a * b) = b := fun a b ha => by
        have hre : a⁻¹ * (a * b) = (a⁻¹ * a) * b := by ring0
        rw [hre, Fraction.Field.inv_mul_cancel a ha]; ring0
      rw [hcan (εAll0 ^ 2) _ (pos_ne_zero hε2Pos), hcan (εAll0 ^ 2) _ (pos_ne_zero hε2Pos)] at hinv
      exact hinv
    have hKallPos : 1 ≤ Kall := by
      -- `IntVec.zero m ∈ boxVecs d m`, so `coeff Rall 0 = 0`, hence `1 ≤ (stripLeadingZeros Rall).1`!
      have hzeroMem : IntVec.zero m ∈ boxVecs d m := by
        apply (mem_cartesianPower_iff (symRange d) (IntVec.zero m)).2
        intro r; rw [intVec_get_zero]; exact mem_symRange_of_natAbs_le d 0 (Nat.zero_le d)
      have hc0 : coeff Rall 0 = 0 := coeff_zero_orbitIntPoly_of_mem_zero Q m (boxVecs d m) hzeroMem
      cases hR : Rall with
      | nil =>
          exfalso
          have h1 := hRallLen; rw [hR] at h1; change 0 = (boxVecs d m).length + 1 at h1; omega0
      | cons a rest =>
          rw [hR] at hc0
          change a = 0 at hc0
          subst hc0
          dsimp only [Kall]; rw [hR]
          change 1 ≤ (stripLeadingZeros rest).1 + 1; omega0
    have hnear : normSq (linComb w α) ≤ ηNear ^ 2 :=
      normSq_root_le_of_pow_le_clean hηNearPos Kall hKallPos hpowLe
    -- Now bound `normSq (eval F (linComb w α) - coeff F 0)` via `normSq_eval_sub_le` at `u = linComb w α, v = 0`!
    have hF0eq : eval F 0 = (coeff F 0 : Canonical) := by
      cases F with
      | nil => change (0 : Canonical) = ((0 : Int) : Canonical); rw [IntCast.cast_zero]
      | cons c rest => rw [eval_cons]; change (c : Canonical) + 0 * _ = (c : Canonical); ring0
    have hzeroNorm : normSq (0 : Canonical) ≤ R_box ^ 2 := by
      rw [Norm.Basic.normSq_zero]; exact Arithmetic.sq_nonneg_direct R_box
    have hlip := normSq_eval_sub_le F hRbox1 (hwNorm w hw) hzeroNorm
    rw [hF0eq] at hlip
    have hsub0 : linComb w α - 0 = linComb w α := by ring0
    rw [hsub0] at hlip
    have hFclose : normSq (eval F (linComb w α) - (coeff F 0 : Canonical)) ≤ δ_pair ^ 2 := by
      have hm := rat_mul_le_mul_left_direct hnear (Arithmetic.sq_nonneg_direct L_F)
      have h1 := hlip.trans hm
      have hre : L_F ^ 2 * ηNear ^ 2 = (L_F * ηNear) ^ 2 := by ring0
      rw [hre] at h1
      have hprodLe2 : L_F * ηNear ≤ δ_pair := by
        have h := rat_mul_le_mul_left_direct hηNearLip hLFpos.le
        have hcan : L_F * (δ_pair / L_F) = δ_pair := by
          rw [Fraction.Field.div_eq_mul_inv_direct]
          have hre2 : L_F * (δ_pair * L_F⁻¹) = δ_pair * (L_F * L_F⁻¹) := by ring0
          rw [hre2, Fraction.Field.mul_inv_cancel _ (pos_ne_zero hLFpos)]; ring0
        rw [hcan] at h; exact h
      exact h1.trans (Arithmetic.pow_le_pow_direct
        (Arithmetic.mul_nonneg_direct hLFpos.le hηNearPos.le) hprodLe2 2)
    exact ⟨hnear, hFclose⟩
  have hdichFar : ∀ w ∈ boxVecs d m, rEq ^ 2 ≤ normSq (linComb w α) →
      normSq (eval F (linComb w α)) ≤ δ_pair ^ 2 := by
    intro w hw hge
    have hpowGe : (rEq ^ Kall) ^ 2 ≤ normSq ((linComb w α) ^ Kall) :=
      normSq_pow_ge_of_ge hrEqPos.le hge Kall
    have hRallEq : eval Rall (linComb w α) = (linComb w α) ^ Kall * eval Rall0 (linComb w α) :=
      eval_stripLeadingZeros (linComb w α) Rall
    have hprodLe : normSq ((linComb w α) ^ Kall) * normSq (eval Rall0 (linComb w α)) ≤ (δ_farR0 * rEq ^ Kall) ^ 2 := by
      rw [← Norm.Basic.normSq_mul, ← hRallEq]
      exact (hRallSmall w hw).trans (Arithmetic.pow_le_pow_direct hδRallPos.le hδRallB 2)
    have hRall0Le : normSq (eval Rall0 (linComb w α)) ≤ δ_farR0 ^ 2 := by
      have h1 := rat_mul_le_mul_right_direct hpowGe (Norm.Basic.normSq_nonneg (eval Rall0 (linComb w α)))
      have h2 := h1.trans hprodLe
      have hrKPos : 0 < (rEq ^ Kall) ^ 2 := by
        have hp := rat_pow_pos hrEqPos Kall
        have hsq : (rEq ^ Kall) ^ 2 = rEq ^ Kall * rEq ^ Kall := by generalize rEq ^ Kall = rk; ring0
        rw [hsq]; exact Arithmetic.mul_pos_direct hp hp
      have hRcomm : (δ_farR0 * rEq ^ Kall) ^ 2 = (rEq ^ Kall) ^ 2 * δ_farR0 ^ 2 := by
        generalize rEq ^ Kall = rk; ring0
      rw [hRcomm] at h2
      have hinv := rat_mul_le_mul_left_direct h2 (Fraction.Order.Field.inv_pos_direct hrKPos).le
      have hcan : ∀ a b : Rational, a ≠ 0 → a⁻¹ * (a * b) = b := fun a b ha => by
        have hre : a⁻¹ * (a * b) = (a⁻¹ * a) * b := by ring0
        rw [hre, Fraction.Field.inv_mul_cancel a ha]; ring0
      rw [hcan ((rEq ^ Kall) ^ 2) _ (pos_ne_zero hrKPos), hcan ((rEq ^ Kall) ^ 2) _ (pos_ne_zero hrKPos)] at hinv
      exact hinv
    have hBR0 : normSq (eval (blocksR0 Q m blocks) (linComb w α)) ≤ B_R0 ^ 2 := by
      have h1 := normSq_eval_int_le hRbox1 (blocksR0 Q m blocks) (linComb w α) (hwNorm w hw)
      have hle : (coeffSumAbs (blocksR0 Q m blocks) : Rational) * R_box ^ (blocksR0 Q m blocks).length ≤ B_R0 := by
        unfold B_R0
        have := Arithmetic.add_le_add_direct
          (Basic.le_refl ((coeffSumAbs (blocksR0 Q m blocks) : Rational) * R_box ^ (blocksR0 Q m blocks).length))
          (by decide +kernel : (0 : Rational) ≤ 1)
        have h0 : (coeffSumAbs (blocksR0 Q m blocks) : Rational) * R_box ^ (blocksR0 Q m blocks).length + 0 =
            (coeffSumAbs (blocksR0 Q m blocks) : Rational) * R_box ^ (blocksR0 Q m blocks).length := by
          generalize R_box ^ (blocksR0 Q m blocks).length = rb; ring0
        rw [h0] at this; exact this
      exact h1.trans (Arithmetic.pow_le_pow_direct
        (Arithmetic.mul_nonneg_direct (natCast_nonneg _)
          (rat_pow_nonneg ((by decide +kernel : (0 : Rational) ≤ 1).trans hRbox1) _)) hle 2)
    have hFmul : eval F (linComb w α) = eval Rall0 (linComb w α) * eval (blocksR0 Q m blocks) (linComb w α) :=
      eval_imul Rall0 (blocksR0 Q m blocks) (linComb w α)
    rw [hFmul]
    have hm := normSq_mul_le_sq hRall0Le hBR0
    have hcan : δ_farR0 * B_R0 = δ_pair := by
      unfold δ_farR0
      rw [Fraction.Field.div_eq_mul_inv_direct]
      have hre : δ_pair * B_R0⁻¹ * B_R0 = δ_pair * (B_R0⁻¹ * B_R0) := by ring0
      rw [hre, Fraction.Field.inv_mul_cancel _ (pos_ne_zero hBR0pos)]; ring0
    rw [hcan] at hm; exact hm
  -- 8. Define the finite equivalence relation `isNear (s, t) := decide (normSq (linComb s α - linComb t α) < rEq^2)` on
  -- `G = gridVecs d m`!
  let isNear : IntVec m → IntVec m → Bool := fun s t =>
    decide (normSq (linComb s α - linComb t α) < rEq ^ 2)
  have hRefl : ∀ s ∈ G, isNear s s = true := by
    intro s _; apply decide_eq_true
    have h0 : linComb s α - linComb s α = 0 := by ring0
    rw [h0, Norm.Basic.normSq_zero]
    have hsq : rEq ^ 2 = rEq * rEq := by ring0
    rw [hsq]; exact Arithmetic.mul_pos_direct hrEqPos hrEqPos
  have hSymm : ∀ s ∈ G, ∀ t ∈ G, isNear s t = isNear t s := by
    intro s _ t _
    have hneg : normSq (linComb s α - linComb t α) = normSq (linComb t α - linComb s α) := by
      have h : linComb s α - linComb t α = -(linComb t α - linComb s α) := by ring0
      rw [h, Norm.Basic.normSq_neg]
    change decide (normSq (linComb s α - linComb t α) < rEq ^ 2) =
      decide (normSq (linComb t α - linComb s α) < rEq ^ 2)
    rw [hneg]
  have hTrans : ∀ s ∈ G, ∀ t ∈ G, ∀ u ∈ G, isNear s t = true → isNear t u = true → isNear s u = true := by
    intro s hs t ht u hu hst htu
    have hstLt : normSq (linComb (intVecSub s t) α) < rEq ^ 2 := by
      rw [linComb_intVecSub]; exact of_decide_eq_true hst
    have htuLt : normSq (linComb (intVecSub t u) α) < rEq ^ 2 := by
      rw [linComb_intVecSub]; exact of_decide_eq_true htu
    have hstN := (hdichNear (intVecSub s t) (intVecSub_mem_boxVecs d s t hs ht) hstLt).1
    have htuN := (hdichNear (intVecSub t u) (intVecSub_mem_boxVecs d t u ht hu) htuLt).1
    rw [linComb_intVecSub] at hstN htuN
    have hsu : normSq (linComb s α - linComb u α) ≤ (ηNear + ηNear) ^ 2 := by
      have hsp : linComb s α - linComb u α = (linComb s α - linComb t α) + (linComb t α - linComb u α) := by ring0
      rw [hsp]; exact normSq_add_le_sq_nonneg hηNearPos.le hηNearPos.le hstN htuN
    have h2ηLt : ηNear + ηNear < rEq := by
      have h1 := Arithmetic.add_le_add_direct hηNearEq hηNearEq
      have h2 : rEq / 4 + rEq / 4 < rEq := by
        rw [Fraction.Field.div_eq_mul_inv_direct]
        have hre : rEq * (4 : Rational)⁻¹ + rEq * (4 : Rational)⁻¹ = ((4 : Rational)⁻¹ + (4 : Rational)⁻¹) * rEq := by
          ring0
        have h1r : rEq = 1 * rEq := by ring0
        rw [hre]; conv_rhs => rw [h1r]
        exact Arithmetic.mul_lt_mul_of_pos_right_direct (by decide +kernel : (4 : Rational)⁻¹ + (4 : Rational)⁻¹ <
          1) hrEqPos
      exact rat_lt_of_le_of_lt h1 h2
    have h2ηSq : (ηNear + ηNear) ^ 2 < rEq ^ 2 := by
      have hm1 := Arithmetic.mul_lt_mul_of_pos_right_direct h2ηLt hrEqPos
      have hm2 := rat_mul_le_mul_left_direct h2ηLt.le (rat_add_nonneg hηNearPos.le hηNearPos.le)
      have hL : (ηNear + ηNear) * (ηNear + ηNear) = (ηNear + ηNear) ^ 2 := by ring0
      have hR : rEq * rEq = rEq ^ 2 := by ring0
      rw [hL] at hm2; rw [hR] at hm1
      exact rat_lt_of_le_of_lt hm2 hm1
    exact decide_eq_true (rat_lt_of_le_of_lt hsu h2ηSq)
  -- 9. Construct the extremal singleton `sStar ∈ G` using `exists_good_direction`!
  obtain ⟨jStar, hjStar⟩ := exists_good_direction α hrQpos hαLow
  let sStar : IntVec m :=
    IntVec.ofFn (fun r : Fin m => if (0 : Rational) ≤ dirProj jStar.val (α r) then (d : Int) else 0)
  have hsStarMem : sStar ∈ G := by
    apply (mem_cartesianPower_iff (gridRange d) sStar).2
    intro r; rw [intVec_get_ofFn]
    by_cases h : (0 : Rational) ≤ dirProj jStar.val (α r)
    · rw [ite_eq_left h]; exact (mem_gridRange_iff d (d : Int)).2 ⟨d, Nat.le_refl d, rfl⟩
    · rw [ite_eq_right h]; exact (mem_gridRange_iff d 0).2 ⟨0, Nat.zero_le d, rfl⟩
  have hsStarW : gridWeight P2 sStar ≠ 0 := by
    have hprod : ∀ {k : Nat} (v : IntVec k), (∀ r : Fin k, coeff P2 (v.get r).natAbs ≠ 0) → gridWeight P2 v ≠ 0 := by
      intro k; induction k with
      | zero => intro v _; cases v with | nil => exact show (1 : Int) ≠ 0 by decide
      | succ k ihk =>
          intro v hv; cases v with | cons a rest =>
            change coeff P2 a.natAbs * gridWeight P2 rest ≠ 0
            have h1 := hv 0
            have h2 := ihk rest (fun j => hv j.succ)
            intro h0
            have hna := congrArg Int.natAbs h0
            rw [Data.Int.Arithmetic.natAbs_mul] at hna
            have hpos := Nat.mul_pos (Data.Int.Arithmetic.natAbs_pos_of_ne_zero h1)
              (Data.Int.Arithmetic.natAbs_pos_of_ne_zero h2)
            exact Nat.ne_of_gt hpos hna
    apply hprod sStar
    intro r; rw [intVec_get_ofFn]
    by_cases h : (0 : Rational) ≤ dirProj jStar.val (α r)
    · rw [ite_eq_left h]; exact hP2d
    · rw [ite_eq_right h]; exact hP20
  have hsStarUnique : ∀ t ∈ G, isNear sStar t = true → t = sStar := by
    intro t ht hnear
    cases (inferInstance : Decidable (t = sStar)) with
    | isTrue heq => exact heq
    | isFalse hne =>
        exfalso
        -- There exists `r0 : Fin m` where `t.get r0 ≠ sStar.get r0`!
        have hexDiff : ∃ r0 : Fin m, t.get r0 ≠ sStar.get r0 := by
          have hdec : ∀ (k : Nat) (hk : k ≤ m),
              (∃ r : Fin m, r.val < k ∧ t.get r ≠ sStar.get r) ∨
              (∀ r : Fin m, r.val < k → t.get r = sStar.get r) := by
            intro k; induction k with
            | zero => intro _; exact Or.inr (fun _ h => False.elim (Nat.not_lt_zero _ h))
            | succ k ihk =>
                intro hk
                cases ihk (Nat.le_of_succ_le hk) with
                | inl h => obtain ⟨r, hr, hne'⟩ := h; exact Or.inl ⟨r, Nat.lt_trans hr (Nat.lt_succ_self k), hne'⟩
                | inr hall =>
                    let idx : Fin m := ⟨k, hk⟩
                    cases Int.decEq (t.get idx) (sStar.get idx) with
                    | isFalse hneq => exact Or.inl ⟨idx, Nat.lt_succ_self k, hneq⟩
                    | isTrue heq =>
                        refine Or.inr (fun r hr => ?_)
                        cases Nat.decEq r.val k with
                        | isTrue hrk => rw [show r = idx from Fin.ext hrk]; exact heq
                        | isFalse hrk => exact hall r (by omega0)
          cases hdec m (Nat.le_refl m) with
          | inl h => obtain ⟨r, _, hr⟩ := h; exact ⟨r, hr⟩
          | inr hall => exact False.elim (hne (intVec_ext_get (fun r => hall r r.isLt)))
        obtain ⟨r0, hr0⟩ := hexDiff
        -- Compute `dirProj jStar.val (linComb sStar α - linComb t α) ≥ δ_dir`!
        have hprojEq : ∀ {k : Nat} (u v : IntVec k) (β : Fin k → Canonical),
            dirProj jStar.val (linComb u β - linComb v β) =
              finSumRat (fun r : Fin k => ((u.get r - v.get r : Int) : Rational) * dirProj jStar.val (β r)) := by
          intro k; induction k with
          | zero =>
              intro u v _; cases u with | nil => cases v with | nil =>
                have h0 : (0 : Canonical) - 0 = 0 := by ring0
                change dirProj jStar.val ((0 : Canonical) - 0) = 0
                rw [h0, dirProj_zero]
          | succ k ihk =>
              intro u v β; cases u with | cons a as => cases v with | cons b bs =>
                have hsp : ((a : Canonical) * β 0 + linComb as (fun j => β j.succ)) -
                    ((b : Canonical) * β 0 + linComb bs (fun j => β j.succ)) =
                    ((a - b : Int) : Canonical) * β 0 +
                      (linComb as (fun j => β j.succ) - linComb bs (fun j => β j.succ)) := by
                  rw [IntCast.sub]; ring0
                change dirProj jStar.val (((a : Canonical) * β 0 + linComb as (fun j => β j.succ)) -
                    ((b : Canonical) * β 0 + linComb bs (fun j => β j.succ))) = _
                rw [hsp, dirProj_add, dirProj_intCast_mul, ihk as bs (fun j => β j.succ)]; rfl
        -- Each term `((sStar.get r - t.get r) : Rational) * dirProj jStar.val (α r) ≥ 0`, and at `r0` it is `≥ δ_dir`!
        have htermNN : ∀ r : Fin m, (0 : Rational) ≤
          ((sStar.get r - t.get r : Int) : Rational) * dirProj jStar.val (α r) := by
          intro r
          obtain ⟨kt, hkt, hteq⟩ := (mem_gridRange_iff d (t.get r)).1 ((mem_cartesianPower_iff (gridRange d) t).1 ht r)
          rw [intVec_get_ofFn, hteq]
          by_cases hpos : (0 : Rational) ≤ dirProj jStar.val (α r)
          · rw [ite_eq_left hpos]
            have hdiff : ((d : Int) - (kt : Int) : Int) = ((d - kt : Nat) : Int) := by
              have hn : d = (d - kt) + kt := by omega0
              conv_lhs => rw [hn, NatCast.add]
              ring0
            rw [hdiff]
            exact Arithmetic.mul_nonneg_direct (natCast_nonneg (d - kt)) hpos
          · rw [ite_eq_right hpos]
            have hneg : dirProj jStar.val (α r) ≤ 0 := by
              cases Basic.le_total 0 (dirProj jStar.val (α r)) with
              | inl h => exact False.elim (hpos h)
              | inr h => exact h
            have hdiff : (((0 : Int) - (kt : Int) : Int) : Rational) * dirProj jStar.val (α r) =
                (kt : Rational) * (-dirProj jStar.val (α r)) := by
              rw [IntCast.sub, IntCast.cast_zero]
              change ((0 : Rational) - (kt : Rational)) * _ = _; ring0
            rw [hdiff]
            have hnegNN : 0 ≤ -dirProj jStar.val (α r) := by
              have h := Arithmetic.add_le_add_right_direct hneg (-dirProj jStar.val (α r))
              have hL : dirProj jStar.val (α r) + -dirProj jStar.val (α r) = 0 := by ring0
              have hR : (0 : Rational) + -dirProj jStar.val (α r) = -dirProj jStar.val (α r) := by ring0
              rw [hL, hR] at h; exact h
            exact Arithmetic.mul_nonneg_direct (natCast_nonneg kt) hnegNN
        have htermR0 : δ_dir ≤ ((sStar.get r0 - t.get r0 : Int) : Rational) * dirProj jStar.val (α r0) := by
          obtain ⟨kt, hkt, hteq⟩ :=
            (mem_gridRange_iff d (t.get r0)).1 ((mem_cartesianPower_iff (gridRange d) t).1 ht r0)
          have hjr0 : δ_dir ^ 2 ≤ (dirProj jStar.val (α r0)) ^ 2 := hjStar r0
          rw [intVec_get_ofFn, hteq] at hr0 ⊢
          by_cases hpos : (0 : Rational) ≤ dirProj jStar.val (α r0)
          · rw [ite_eq_left hpos] at hr0 ⊢
            have hktLt : kt < d := by
              cases Nat.decEq kt d with
              | isTrue h => exact False.elim (hr0 (by rw [h]))
              | isFalse h => omega0
            have hge1 : (1 : Rational) ≤ (((d : Int) - (kt : Int) : Int) : Rational) := by
              have hdiff : ((d : Int) - (kt : Int) : Int) = ((d - kt : Nat) : Int) := by
                have hn : d = (d - kt) + kt := by omega0
                conv_lhs => rw [hn, NatCast.add]
                ring0
              rw [hdiff]
              change ((1 : Nat) : Rational) ≤ ((d - kt : Nat) : Rational)
              exact natCast_le (by omega0)
            have hprojGe : δ_dir ≤ dirProj jStar.val (α r0) := rat_le_of_sq_le_sq_of_nonneg hjr0 hpos
            have hm := Arithmetic.mul_le_mul_direct hge1 hprojGe hδdirPos.le
              ((by decide +kernel : (0 : Rational) ≤ 1).trans hge1)
            have hL : (1 : Rational) * δ_dir = δ_dir := by ring0
            rw [hL] at hm; exact hm
          · rw [ite_eq_right hpos] at hr0 ⊢
            have hktPos : 1 ≤ kt := by
              cases Nat.decEq kt 0 with
              | isTrue h => exact False.elim (hr0 (by rw [h]; rfl))
              | isFalse h => omega0
            have hneg : dirProj jStar.val (α r0) ≤ 0 := by
              cases Basic.le_total 0 (dirProj jStar.val (α r0)) with
              | inl h => exact False.elim (hpos h)
              | inr h => exact h
            have hnegNN : 0 ≤ -dirProj jStar.val (α r0) := by
              have h := Arithmetic.add_le_add_right_direct hneg (-dirProj jStar.val (α r0))
              have hL : dirProj jStar.val (α r0) + -dirProj jStar.val (α r0) = 0 := by ring0
              have hR : (0 : Rational) + -dirProj jStar.val (α r0) = -dirProj jStar.val (α r0) := by ring0
              rw [hL, hR] at h; exact h
            have hnegSq : δ_dir ^ 2 ≤ (-dirProj jStar.val (α r0)) ^ 2 := by
              have : (-dirProj jStar.val (α r0)) ^ 2 = (dirProj jStar.val (α r0)) ^ 2 := by ring0
              rw [this]; exact hjr0
            have hprojGe : δ_dir ≤ -dirProj jStar.val (α r0) := rat_le_of_sq_le_sq_of_nonneg hnegSq hnegNN
            have hdiff : (((0 : Int) - (kt : Int) : Int) : Rational) * dirProj jStar.val (α r0) =
                (kt : Rational) * (-dirProj jStar.val (α r0)) := by
              rw [IntCast.sub, IntCast.cast_zero]
              change ((0 : Rational) - (kt : Rational)) * _ = _; ring0
            rw [hdiff]
            have hm := Arithmetic.mul_le_mul_direct (natCast_le hktPos) hprojGe hδdirPos.le
              (natCast_nonneg kt)
            have hL : ((1 : Nat) : Rational) * δ_dir = δ_dir := by change (1 : Rational) * _ = _; ring0
            rw [hL] at hm; exact hm
        have hsumGe : ∀ {k : Nat} (g : Fin k → Rational) (idx : Fin k),
            (∀ r : Fin k, 0 ≤ g r) → g idx ≤ finSumRat g := by
          intro k; induction k with
          | zero => intro _ idx _; exact Fin.elim0 idx
          | succ k ihk =>
              intro g idx hnn
              have htailNN : ∀ {n : Nat} (f : Fin n → Rational), (∀ r, 0 ≤ f r) → 0 ≤ finSumRat f := by
                intro n; induction n with
                | zero => intro _ _; exact Basic.le_refl 0
                | succ n ihn =>
                    intro f hf; change 0 ≤ f 0 + finSumRat (fun j => f j.succ)
                    exact rat_add_nonneg (hf 0) (ihn (fun j => f j.succ) (fun j => hf j.succ))
              refine Fin.cases ?_ ?_ idx
              · change g 0 ≤ g 0 + finSumRat (fun j => g j.succ)
                have h := Arithmetic.add_le_add_direct (Basic.le_refl (g 0))
                  (htailNN (fun j => g j.succ) (fun j => hnn j.succ))
                have h0 : g 0 + 0 = g 0 := by ring0
                rw [h0] at h; exact h
              · intro j
                change g j.succ ≤ g 0 + finSumRat (fun r => g r.succ)
                have h := Arithmetic.add_le_add_direct (hnn 0) (ihk (fun r => g r.succ) j (fun r => hnn r.succ))
                have h0 : 0 + g j.succ = g j.succ := by ring0
                rw [h0] at h; exact h
        have hdirGe : δ_dir ≤ dirProj jStar.val (linComb sStar α - linComb t α) := by
          rw [hprojEq sStar t α]
          exact htermR0.trans (hsumGe _ r0 htermNN)
        have hdirSq : δ_dir ^ 2 ≤ (dirProj jStar.val (linComb sStar α - linComb t α)) ^ 2 :=
          Arithmetic.pow_le_pow_direct hδdirPos.le hdirGe 2
        have hcs := dirProj_sq_le jStar.val (linComb sStar α - linComb t α)
        -- Meanwhile `1 + jStar^2 ≤ (2 * (m + 1))^2` and `normSq (linComb sStar α - linComb t α) < rEq^2 ≤ (δ_dir /
        -- (2*(m+1)))^2`!
        have hjBound : (1 : Rational) + (jStar.val : Rational) ^ 2 ≤ ((2 * (m + 1) : Nat) : Rational) ^ 2 := by
          have hjLt : jStar.val ≤ m := by have := jStar.isLt; omega0
          have hnat : 1 + jStar.val * jStar.val ≤ (2 * (m + 1)) * (2 * (m + 1)) := by
            have h1 : jStar.val * jStar.val ≤ m * m := Nat.mul_le_mul hjLt hjLt
            have h2 : 1 + m * m ≤ (m + 1) * (m + 1) := by rw [Nat.mul_add, nat_add_mul]; omega0
            have h3 : (m + 1) * (m + 1) ≤ (2 * (m + 1)) * (2 * (m + 1)) :=
              Nat.mul_le_mul (by omega0) (by omega0)
            omega0
          have hc := natCast_le hnat
          rw [NatCast.add, NatCast.mul, NatCast.mul] at hc
          have hL : ((1 : Nat) : Rational) + (jStar.val : Rational) * (jStar.val : Rational) =
              1 + (jStar.val : Rational) ^ 2 := by change (1 : Rational) + _ = _; ring0
          have hR : ((2 * (m + 1) : Nat) : Rational) * ((2 * (m + 1) : Nat) : Rational) =
              ((2 * (m + 1) : Nat) : Rational) ^ 2 := by ring0
          rw [hL, hR] at hc; exact hc
        have hnearLt : normSq (linComb sStar α - linComb t α) < rEq ^ 2 := of_decide_eq_true hnear
        have hrEqSqLe : rEq ^ 2 ≤ (δ_dir / ((2 * (m + 1) : Nat) : Rational)) ^ 2 :=
          Arithmetic.pow_le_pow_direct hrEqPos.le hrEqDir 2
        have hnormLt : normSq (linComb sStar α - linComb t α) < (δ_dir / ((2 * (m + 1) : Nat) : Rational)) ^ 2 :=
          rat_lt_of_lt_of_le hnearLt hrEqSqLe
        have h1jPos : (0 : Rational) < 1 + (jStar.val : Rational) ^ 2 :=
          rat_add_pos_of_pos_of_nonneg (by decide +kernel) (Arithmetic.sq_nonneg_direct _)
        have hupper1 := Arithmetic.mul_lt_mul_of_pos_left_direct h1jPos hnormLt
        have hupper2 := rat_mul_le_mul_right_direct hjBound
          (Arithmetic.sq_nonneg_direct (δ_dir / ((2 * (m + 1) : Nat) : Rational)))
        have hRcan : ((2 * (m + 1) : Nat) : Rational) ^ 2 * (δ_dir / ((2 * (m + 1) : Nat) : Rational)) ^ 2 =
          δ_dir ^ 2 := by
          have h2mPos : (0 : Rational) < ((2 * (m + 1) : Nat) : Rational) := natCast_pos (by omega0)
          rw [Fraction.Field.div_eq_mul_inv_direct]
          have hre : ((2 * (m + 1) : Nat) : Rational) ^ 2 * (δ_dir * ((2 * (m + 1) : Nat) : Rational)⁻¹) ^ 2 =
              δ_dir ^ 2 * (((2 * (m + 1) : Nat) : Rational) * ((2 * (m + 1) : Nat) : Rational)⁻¹) ^ 2 := by ring0
          rw [hre, Fraction.Field.mul_inv_cancel _ (pos_ne_zero h2mPos)]; ring0
        rw [hRcan] at hupper2
        exact rat_not_lt_of_ge (hdirSq.trans hcs) (rat_lt_of_lt_of_le hupper1 hupper2)
  -- 10. Combine the three estimates to prove `blocksKtot Q m blocks = eqDoubleSum isNear (gridWeight P2) G ≥ 1`!
  let S_eq : Int := eqDoubleSum isNear (gridWeight P2) G
  have hSeqGe1 : (1 : Int) ≤ S_eq := by
    have hfl : G.filter (isNear sStar) = [sStar] :=
      gridVecs_filter_eq_singleton d sStar (isNear sStar) hsStarMem (hRefl sStar hsStarMem) hsStarUnique
    have hge := eqDoubleSum_ge_singleton_sq isNear (gridWeight P2) G sStar hsStarMem hfl hRefl hSymm hTrans
    have hwSq : (1 : Int) ≤ gridWeight P2 sStar * gridWeight P2 sStar := by
      have hpos := Data.Int.Arithmetic.natAbs_pos_of_ne_zero hsStarW
      cases h : gridWeight P2 sStar with
      | ofNat n =>
          rw [h] at hpos; change 0 < n at hpos
          have hn1 : 1 ≤ n * n := Nat.mul_pos hpos hpos
          exact Int.ofNat_le.2 hn1
      | negSucc n =>
          have hn1 : 1 ≤ (n + 1) * (n + 1) := Nat.mul_pos (Nat.zero_lt_succ n) (Nat.zero_lt_succ n)
          exact Int.ofNat_le.2 hn1
    exact Int.le_trans hwSq hge
  -- Compare `S_eval := ∑_{s, t ∈ G} gridWeight s * gridWeight t * eval F (linComb s α - linComb t α)`
  -- against `(S_eq * coeff F 0 : Canonical)`!
  let S_eval : Canonical := listSumC (fun s => listSumC (fun t =>
    ((gridWeight P2 s * gridWeight P2 t : Int) : Canonical) * eval F (linComb s α - linComb t α)) G) G
  have hSevalEqBlocks : S_eval = listSumC (fun pair =>
      (pair.1 : Canonical) * listSumC (fun w => eval F (linComb w α)) pair.2) blocks := by
    rw [sum_lwBlocks_eq_boxVecs P2 d m (fun w => eval F (linComb w α))]
    exact (boxVecs_conv_eq_gridVecs P2 d α (eval F)).symm
  have hScloseKtot : normSq (S_eval - ((blocksKtot Q m blocks * coeff F 0 : Int) : Canonical)) ≤
    ((1 : Rational) / 4) ^ 2 := by
    rw [hSevalEqBlocks]
    exact hWclose α (fun k => (hαV k).trans (Arithmetic.pow_le_pow_direct hεpos.le (hεLe1.trans hε1W) 2))
  have hScloseSeq : normSq (S_eval - ((S_eq * coeff F 0 : Int) : Canonical)) ≤ ((1 : Rational) / 8) ^ 2 := by
    -- Express `((S_eq * coeff F 0 : Int) : Canonical)` as the double sum of `if isNear s t then c_s c_t * coeff F 0
    -- else 0`!
    have hSeqCast : ((S_eq * coeff F 0 : Int) : Canonical) =
        listSumC (fun s => listSumC (fun t =>
          ((gridWeight P2 s * gridWeight P2 t : Int) : Canonical) *
            (if isNear s t = true then (coeff F 0 : Canonical) else 0)) G) G := by
      have hcastSum : ∀ {β : Type} (g : β → Int) (l : List β),
          ((listSumInt g l : Int) : Canonical) = listSumC (fun x => (g x : Canonical)) l := by
        intro β g l; induction l with
        | nil => exact IntCast.cast_zero
        | cons x xs ihx =>
            change ((g x + listSumInt g xs : Int) : Canonical) =
              (g x : Canonical) + listSumC (fun y => (g y : Canonical)) xs
            rw [IntCast.add, ihx]
      rw [IntCast.intCast_mul]
      unfold S_eq eqDoubleSum
      rw [hcastSum]
      have hmulR : ∀ {β : Type} (g : β → Canonical) (c : Canonical) (l : List β),
          listSumC g l * c = listSumC (fun x => g x * c) l := by
        intro β g c l; induction l with
        | nil => change (0 : Canonical) * c = 0; ring0
        | cons x xs ihx =>
            change (g x + listSumC g xs) * c = g x * c + listSumC (fun y => g y * c) xs
            rw [← ihx]; ring0
      rw [hmulR]
      apply listSumC_congr G
      intro s _
      rw [hcastSum, hmulR]
      apply listSumC_congr G
      intro t _
      cases hn : isNear s t with
      | true => rfl
      | false =>
          change ((0 : Int) : Canonical) * (coeff F 0 : Canonical) = _ * 0
          rw [IntCast.cast_zero]; ring0
    rw [hSeqCast]
    -- Helper: bound `normSq (listSumC f l)` by `(listSumNat B l)^2`!
    have hlistBound : ∀ {β : Type} (f : β → Canonical) (B : β → Rational) (l : List β),
        (∀ x ∈ l, 0 ≤ B x) → (∀ x ∈ l, normSq (f x) ≤ (B x) ^ 2) →
        normSq (listSumC f l) ≤ (listSumRat B l) ^ 2 := by
      intro β f B l; induction l with
      | nil =>
          intro _ _
          change normSq (0 : Canonical) ≤ (0 : Rational) ^ 2
          rw [Norm.Basic.normSq_zero]; exact Arithmetic.sq_nonneg_direct 0
      | cons x xs ihx =>
          intro hnn hbf
          have hrestNN : ∀ (u : List β), (∀ y ∈ u, 0 ≤ B y) → 0 ≤ listSumRat B u := by
            intro u; induction u with
            | nil => intro _; exact Basic.le_refl 0
            | cons a as iha =>
                intro ha; change 0 ≤ B a + listSumRat B as
                exact rat_add_nonneg (ha a (List.mem_cons_self ..))
                  (iha (fun y hy => ha y (List.mem_cons_of_mem a hy)))
          change normSq (f x + listSumC f xs) ≤ (B x + listSumRat B xs) ^ 2
          exact normSq_add_le_sq_nonneg (hnn x (List.mem_cons_self ..))
            (hrestNN xs (fun y hy => hnn y (List.mem_cons_of_mem x hy)))
            (hbf x (List.mem_cons_self ..))
            (ihx (fun y hy => hnn y (List.mem_cons_of_mem x hy)) (fun y hy => hbf y (List.mem_cons_of_mem x hy)))
    -- Apply `hlistBound` twice (outer over `G`, inner over `G`)!
    have hdiffEq : S_eval - listSumC (fun s => listSumC (fun t =>
          ((gridWeight P2 s * gridWeight P2 t : Int) : Canonical) *
            (if isNear s t = true then (coeff F 0 : Canonical) else 0)) G) G =
        listSumC (fun s => listSumC (fun t =>
          ((gridWeight P2 s * gridWeight P2 t : Int) : Canonical) *
            (eval F (linComb s α - linComb t α) -
              (if isNear s t = true then (coeff F 0 : Canonical) else 0))) G) G := by
      unfold S_eval
      rw [← listSumC_sub]
      apply listSumC_congr G
      intro s _
      rw [← listSumC_sub]
      apply listSumC_congr G
      intro t _; ring0
    rw [hdiffEq]
    -- Inner bound for each `s ∈ G`:
    have hfoldEq : ∀ (l : List Nat) (acc : Nat), l.foldl (· + ·) acc = acc + l.foldl (· + ·) 0 := by
      intro l; induction l with
      | nil => intro acc; change acc = acc + 0; omega0
      | cons a as iha =>
          intro acc
          change as.foldl (· + ·) (acc + a) = acc + as.foldl (· + ·) (0 + a)
          rw [iha (acc + a), iha (0 + a)]; omega0
    have hsumGeq : listSumRat (fun s => ((gridWeight P2 s).natAbs : Rational)) G ≤ (W_g : Rational) := by
      have hnatEq : ∀ l : List (IntVec m),
          listSumRat (fun s => ((gridWeight P2 s).natAbs : Rational)) l =
            (((l.map fun s => (gridWeight P2 s).natAbs).foldl (· + ·) 0 : Nat) : Rational) := by
        intro l; induction l with
        | nil => rfl
        | cons x xs ihx =>
            change ((gridWeight P2 x).natAbs : Rational) +
                listSumRat (fun s => ((gridWeight P2 s).natAbs : Rational)) xs =
              ((((xs.map fun s => (gridWeight P2 s).natAbs).foldl (· + ·) (0 +
                (gridWeight P2 x).natAbs)) : Nat) : Rational)
            rw [ihx, hfoldEq _ (0 + (gridWeight P2 x).natAbs)]
            have h0 : 0 + (gridWeight P2 x).natAbs = (gridWeight P2 x).natAbs := Nat.zero_add _
            rw [h0, NatCast.add]
      rw [hnatEq G]
      exact natCast_le (Nat.le_succ _)
    have houter := hlistBound
      (fun s => listSumC (fun t =>
        ((gridWeight P2 s * gridWeight P2 t : Int) : Canonical) *
          (eval F (linComb s α - linComb t α) - (if isNear s t = true then (coeff F 0 : Canonical) else 0))) G)
      (fun s => ((gridWeight P2 s).natAbs : Rational) * (W_g : Rational) * δ_pair) G
      (fun s _ => Arithmetic.mul_nonneg_direct
        (Arithmetic.mul_nonneg_direct (natCast_nonneg _) (natCast_nonneg _)) hδpairPos.le)
      (fun s hs => by
        have hinner := hlistBound
          (fun t => ((gridWeight P2 s * gridWeight P2 t : Int) : Canonical) *
            (eval F (linComb s α - linComb t α) - (if isNear s t = true then (coeff F 0 : Canonical) else 0)))
          (fun t => ((gridWeight P2 s).natAbs : Rational) * ((gridWeight P2 t).natAbs : Rational) * δ_pair) G
          (fun t _ => Arithmetic.mul_nonneg_direct
            (Arithmetic.mul_nonneg_direct (natCast_nonneg _) (natCast_nonneg _)) hδpairPos.le)
          (fun t ht => by
            have hwNormSq : normSq ((gridWeight P2 s * gridWeight P2 t : Int) : Canonical) ≤
                (((gridWeight P2 s).natAbs : Rational) * ((gridWeight P2 t).natAbs : Rational)) ^ 2 := by
              rw [normSq_intCast_eq, Data.Int.Arithmetic.natAbs_mul, NatCast.mul]
            have htermPair : normSq (eval F (linComb s α - linComb t α) -
                (if isNear s t = true then (coeff F 0 : Canonical) else 0)) ≤ δ_pair ^ 2 := by
              rw [← linComb_intVecSub]
              cases hst : isNear s t with
              | true =>
                  have hlt : normSq (linComb (intVecSub s t) α) < rEq ^ 2 := by
                    rw [linComb_intVecSub]; exact of_decide_eq_true hst
                  exact (hdichNear (intVecSub s t) (intVecSub_mem_boxVecs d s t hs ht) hlt).2
              | false =>
                  have hge : rEq ^ 2 ≤ normSq (linComb (intVecSub s t) α) := by
                    rw [linComb_intVecSub]
                    cases Basic.le_total (rEq ^ 2) (normSq (linComb s α - linComb t α)) with
                    | inl h => exact h
                    | inr hlt =>
                        cases rat_lt_or_eq_of_le hlt with
                        | inl hstrict =>
                            have ht2 : isNear s t = true := decide_eq_true hstrict
                            rw [ht2] at hst; cases hst
                        | inr heq => rw [heq]
                  have hsub0 : eval F (linComb (intVecSub s t) α) - 0 = eval F (linComb (intVecSub s t) α) := by ring0
                  change normSq (eval F (linComb (intVecSub s t) α) - 0) ≤ δ_pair ^ 2
                  rw [hsub0]
                  exact hdichFar (intVecSub s t) (intVecSub_mem_boxVecs d s t hs ht) hge
            exact normSq_mul_le_sq hwNormSq htermPair)
        -- Factor `((gridWeight P2 s).natAbs : Rational)` and `δ_pair` out of `listSumRat`!
        have hfacSum : ∀ (c1 c2 : Rational) (g : IntVec m → Rational) (l : List (IntVec m)),
            listSumRat (fun t => c1 * g t * c2) l = c1 * listSumRat g l * c2 := by
          intro c1 c2 g l; induction l with
          | nil => change (0 : Rational) = c1 * 0 * c2; ring0
          | cons a as iha =>
              change c1 * g a * c2 + listSumRat (fun t => c1 * g t * c2) as = c1 * (g a + listSumRat g as) * c2
              rw [iha]; ring0
        rw [hfacSum] at hinner
        have hle1 : ((gridWeight P2 s).natAbs : Rational) *
            listSumRat (fun t => ((gridWeight P2 t).natAbs : Rational)) G * δ_pair ≤
            ((gridWeight P2 s).natAbs : Rational) * (W_g : Rational) * δ_pair :=
          rat_mul_le_mul_right_direct (rat_mul_le_mul_left_direct hsumGeq (natCast_nonneg _)) hδpairPos.le
        have hnn1 : 0 ≤ ((gridWeight P2 s).natAbs : Rational) *
            listSumRat (fun t => ((gridWeight P2 t).natAbs : Rational)) G * δ_pair := by
          have hsNN : ∀ l : List (IntVec m), 0 ≤ listSumRat (fun t => ((gridWeight P2 t).natAbs : Rational)) l := by
            intro l; induction l with
            | nil => exact Basic.le_refl 0
            | cons a as iha => exact rat_add_nonneg (natCast_nonneg _) iha
          exact Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (natCast_nonneg _) (hsNN G)) hδpairPos.le
        exact hinner.trans (Arithmetic.pow_le_pow_direct hnn1 hle1 2))
    have hfacOuter : ∀ (c : Rational) (g : IntVec m → Rational) (l : List (IntVec m)),
        listSumRat (fun s => g s * c) l = listSumRat g l * c := by
      intro c g l; induction l with
      | nil => change (0 : Rational) = 0 * c; ring0
      | cons a as iha =>
          change g a * c + listSumRat (fun s => g s * c) as = (g a + listSumRat g as) * c
          rw [iha]; ring0
    have hrew : listSumRat (fun s : IntVec m => ((gridWeight P2 s).natAbs : Rational) * (W_g : Rational) * δ_pair) G =
        listSumRat (fun s : IntVec m => ((gridWeight P2 s).natAbs : Rational) * ((W_g : Rational) * δ_pair)) G :=
      listSumRat_congr _ _ G (fun _ _ => by ring0)
    rw [hrew, hfacOuter] at houter
    have hleOut : listSumRat (fun s => ((gridWeight P2 s).natAbs : Rational)) G * ((W_g : Rational) * δ_pair) ≤
        (1 : Rational) / 8 := by
      have h1 := rat_mul_le_mul_right_direct hsumGeq (Arithmetic.mul_nonneg_direct (natCast_nonneg W_g) hδpairPos.le)
      have h2 : (W_g : Rational) * ((W_g : Rational) * δ_pair) = (1 : Rational) / 8 := by
        unfold δ_pair W_tot
        rw [NatCast.mul, Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
        have hWpos : 0 < (W_g : Rational) * (W_g : Rational) :=
          Arithmetic.mul_pos_direct (natCast_pos (Nat.zero_lt_succ _)) (natCast_pos (Nat.zero_lt_succ _))
        have hinv : (8 * ((W_g : Rational) * (W_g : Rational)))⁻¹ =
            (8 : Rational)⁻¹ * ((W_g : Rational) * (W_g : Rational))⁻¹ := by
          have h1e : (8 * ((W_g : Rational) * (W_g : Rational))) *
              ((8 : Rational)⁻¹ * ((W_g : Rational) * (W_g : Rational))⁻¹) = 1 := by
            have hre : ∀ a b : Rational, (a * b) * (a⁻¹ * b⁻¹) = (a * a⁻¹) * (b * b⁻¹) := fun a b => by ring0
            rw [hre, Fraction.Field.mul_inv_cancel _ (by decide +kernel),
              Fraction.Field.mul_inv_cancel _ (pos_ne_zero hWpos)]; ring0
          have h2e := congrArg ((8 * ((W_g : Rational) * (W_g : Rational)))⁻¹ * ·) h1e
          have hL : ∀ u v : Rational, u⁻¹ * (u * v) = (u⁻¹ * u) * v := fun u v => by ring0
          rw [hL, Fraction.Field.inv_mul_cancel _ (pos_ne_zero (Arithmetic.mul_pos_direct (by decide +kernel) hWpos))]
            at h2e
          have hL2 : ∀ v : Rational, 1 * v = v := fun v => by ring0
          have hR2 : ∀ u : Rational, u * 1 = u := fun u => by ring0
          rw [hL2, hR2] at h2e; exact h2e.symm
        rw [hinv]
        have hre : (W_g : Rational) * ((W_g : Rational) * (1 * ((8 : Rational)⁻¹ * ((W_g : Rational) *
          (W_g : Rational))⁻¹))) =
            1 * (8 : Rational)⁻¹ * (((W_g : Rational) * (W_g : Rational)) * ((W_g : Rational) * (W_g : Rational))⁻¹) :=
              by ring0
        rw [hre, Fraction.Field.mul_inv_cancel _ (pos_ne_zero hWpos)]; ring0
      rw [h2] at h1; exact h1
    have hnnOut : 0 ≤ listSumRat (fun s => ((gridWeight P2 s).natAbs : Rational)) G * ((W_g : Rational) * δ_pair) := by
      have hsNN : ∀ l : List (IntVec m), 0 ≤ listSumRat (fun t => ((gridWeight P2 t).natAbs : Rational)) l := by
        intro l; induction l with
        | nil => exact Basic.le_refl 0
        | cons a as iha => exact rat_add_nonneg (natCast_nonneg _) iha
      exact Arithmetic.mul_nonneg_direct (hsNN G) (Arithmetic.mul_nonneg_direct (natCast_nonneg W_g) hδpairPos.le)
    exact houter.trans (Arithmetic.pow_le_pow_direct hnnOut hleOut 2)
  -- Finally, triangle inequality gives `normSq ((blocksKtot - S_eq) * coeff F 0) ≤ (3/8)^2 < 1`!
  have hdiffBound : normSq (((blocksKtot Q m blocks * coeff F 0 : Int) : Canonical) -
      ((S_eq * coeff F 0 : Int) : Canonical)) ≤ ((3 : Rational) / 8) ^ 2 := by
    have hsp : ((blocksKtot Q m blocks * coeff F 0 : Int) : Canonical) - ((S_eq * coeff F 0 : Int) : Canonical) =
        -(S_eval - ((blocksKtot Q m blocks * coeff F 0 : Int) : Canonical)) +
        (S_eval - ((S_eq * coeff F 0 : Int) : Canonical)) := by ring0
    rw [hsp]
    have hneg : normSq (-(S_eval - ((blocksKtot Q m blocks * coeff F 0 : Int) : Canonical))) ≤
      ((1 : Rational) / 4) ^ 2 := by
      rw [Norm.Basic.normSq_neg]; exact hScloseKtot
    have hadd := normSq_add_le_sq_nonneg (by decide +kernel) (by decide +kernel) hneg hScloseSeq
    have hsum : (1 : Rational) / 4 + (1 : Rational) / 8 = (3 : Rational) / 8 := by decide +kernel
    rw [hsum] at hadd; exact hadd
  have hmulEq : blocksKtot Q m blocks * coeff F 0 = S_eq * coeff F 0 :=
    int_eq_of_normSq_sub_lt_one (rat_lt_of_le_of_lt hdiffBound (by decide +kernel))
  -- Cancel nonzero `coeff F 0`:
  intro hK0
  rw [hK0] at hmulEq
  have h0eq : S_eq * coeff F 0 = 0 := by
    have h : (0 : Int) * coeff F 0 = 0 := by ring0
    rw [h] at hmulEq; exact hmulEq.symm
  have hna := congrArg Int.natAbs h0eq
  rw [Data.Int.Arithmetic.natAbs_mul] at hna
  have hSeqPos : 0 < S_eq.natAbs := by
    cases h : S_eq with
    | ofNat n => rw [h] at hSeqGe1; exact Int.ofNat_le.1 hSeqGe1
    | negSucc n =>
        rw [h] at hSeqGe1
        cases hSeqGe1
  have hpos := Nat.mul_pos hSeqPos (Data.Int.Arithmetic.natAbs_pos_of_ne_zero hF0ne)
  exact Nat.ne_of_gt hpos hna

/-! ## Exponential product agreement for `lwBlocks P2 d m` -/

private theorem exists_truncatedExp_int_mul_close (z : Canonical) (δ : Rational) (hδ : 0 < δ) :
    ∀ (a b : Int), ∃ N0 : Nat, ∀ N : Nat, N0 ≤ N →
      normSq (truncatedExp ((a : Canonical) * z) N * truncatedExp ((b : Canonical) * z) N -
        truncatedExp (((a + b : Int) : Canonical) * z) N) ≤ δ ^ 2 := by
  intro a b
  obtain ⟨N0, hN0⟩ := exists_truncatedExp_mul_close_sq ((a : Canonical) * z) ((b : Canonical) * z) δ hδ
  refine ⟨N0, fun N hN => ?_⟩
  have harg : (a : Canonical) * z + (b : Canonical) * z = ((a + b : Int) : Canonical) * z := by
    rw [IntCast.add]; ring0
  rw [← harg]; exact hN0 N hN

private theorem exists_truncatedExp_natPow_close (z : Canonical) :
    ∀ (k : Nat) (δ : Rational), 0 < δ →
      ∃ N0 : Nat, ∀ N : Nat, N0 ≤ N →
        normSq ((truncatedExp z N) ^ k - truncatedExp ((k : Canonical) * z) N) ≤ δ ^ 2
  | 0, δ, _ => by
      refine ⟨0, fun N _ => ?_⟩
      rw [pow_zero, Nat.cast_zero]
      have h0 : (0 : Canonical) * z = 0 := by ring0
      rw [h0, truncatedExp_zero_arg N]
      have hz : (1 : Canonical) - 1 = 0 := by ring0
      rw [hz, Norm.Basic.normSq_zero]; exact Arithmetic.sq_nonneg_direct δ
  | k + 1, δ, hδ => by
      have hδ2 : 0 < δ / 2 := rat_div_pos hδ (by decide +kernel)
      let Kz : Nat := Rounding.Floor.ceilNat (normSq z) + 1
      have hzB : normSq z ≤ (Kz : Rational) ^ 2 := by
        have h1 := Rounding.Floor.le_natCast_ceilNat_of_nonneg (Norm.Basic.normSq_nonneg z)
        have h2 : (Rounding.Floor.ceilNat (normSq z) : Rational) ≤ (Kz : Rational) := natCast_le (Nat.le_succ _)
        have hK1 : (1 : Rational) ≤ (Kz : Rational) := natCast_le (Nat.succ_le_succ (Nat.zero_le _))
        have hsq : (Kz : Rational) ≤ (Kz : Rational) ^ 2 := by
          have := rat_mul_le_mul_left_direct hK1 (natCast_nonneg Kz)
          have hL : (Kz : Rational) * 1 = (Kz : Rational) := by ring0
          have hR : (Kz : Rational) * (Kz : Rational) = (Kz : Rational) ^ 2 := by ring0
          rw [hL, hR] at this; exact this
        exact (h1.trans h2).trans hsq
      have hEzPos : 0 < expBound Kz := expBound_pos Kz
      obtain ⟨N1, hN1⟩ := exists_truncatedExp_natPow_close z k ((δ / 2) / expBound Kz) (rat_div_pos hδ2 hEzPos)
      obtain ⟨N2, hN2⟩ := exists_truncatedExp_mul_close_sq ((k : Canonical) * z) z (δ / 2) hδ2
      refine ⟨N1 + N2, fun N hN => ?_⟩
      have h1 := hN1 N (by omega0)
      have h2 := hN2 N (by omega0)
      have harg : (k : Canonical) * z + z = ((k + 1 : Nat) : Canonical) * z := by
        rw [Nat.cast_succ]; ring0
      rw [harg] at h2
      have hsp : (truncatedExp z N) ^ (k + 1) - truncatedExp (((k + 1 : Nat) : Canonical) * z) N =
          ((truncatedExp z N) ^ k - truncatedExp ((k : Canonical) * z) N) * truncatedExp z N +
          (truncatedExp ((k : Canonical) * z) N * truncatedExp z N -
            truncatedExp (((k + 1 : Nat) : Canonical) * z) N) := by
        rw [pow_succ]; generalize (truncatedExp z N) ^ k = pk; ring0
      rw [hsp]
      have htB : normSq (truncatedExp z N) ≤ (expBound Kz) ^ 2 := truncatedExp_normSq_le_expBound hzB N
      have hm := normSq_mul_le_sq h1 htB
      have hcan : (δ / 2) / expBound Kz * expBound Kz = δ / 2 := by
        rw [Fraction.Field.div_eq_mul_inv_direct]
        have hre : (δ / 2) * (expBound Kz)⁻¹ * expBound Kz = (δ / 2) * ((expBound Kz)⁻¹ * expBound Kz) := by ring0
        rw [hre, Fraction.Field.inv_mul_cancel _ (pos_ne_zero hEzPos)]; ring0
      rw [hcan] at hm
      have hadd := normSq_add_le_sq_nonneg hδ2.le hδ2.le hm h2
      have hsum : δ / 2 + δ / 2 = δ := by
        rw [Fraction.Field.div_eq_mul_inv_direct]
        have hre : δ * (2 : Rational)⁻¹ + δ * (2 : Rational)⁻¹ = δ * (2 * (2 : Rational)⁻¹) := by ring0
        rw [hre, Fraction.Field.mul_inv_cancel _ (by decide +kernel)]; ring0
      rw [hsum] at hadd; exact hadd

private theorem eval_eq_prefixSum_of_length (P : List Int) (z : Canonical) :
    ∀ d : Nat, P.length ≤ d + 1 →
      eval P z = Prefix.prefixSum (d + 1) (fun j : Nat => (coeff P j : Canonical) * z ^ j) := by
  intro d; induction d generalizing P with
  | zero =>
      intro hlen
      rw [Prefix.prefixSum_succ, Prefix.prefixSum_zero, pow_zero]
      cases P with
      | nil =>
          change (0 : Canonical) = ((0 : Int) : Canonical) * 1 + 0
          rw [IntCast.cast_zero]; ring0
      | cons a rest =>
          cases rest with
          | nil =>
              rw [eval_cons]; change (a : Canonical) + z * 0 = (a : Canonical) * 1 + 0; ring0
          | cons _ r => exact False.elim (by change r.length + 2 ≤ 1 at hlen; omega0)
  | succ d ihd =>
      intro hlen
      rw [Prefix.prefixSum_succ, pow_zero]
      cases P with
      | nil =>
          have h0 : Prefix.prefixSum (d + 1) (fun j => (coeff [] (j + 1) : Canonical) * z ^ (j + 1)) = 0 := by
            have := Prefix.prefixSum_congr (d + 1) (fun j => (coeff [] (j + 1) : Canonical) * z ^ (j + 1))
              (fun _ => (0 : Canonical)) (fun j _ => by
                change ((0 : Int) : Canonical) * z ^ (j + 1) = 0
                rw [IntCast.cast_zero]; generalize z ^ (j + 1) = zp; ring0)
            rw [this, Prefix.prefixSum_zero_values]
          rw [h0]; change (0 : Canonical) = ((0 : Int) : Canonical) * 1 + 0
          rw [IntCast.cast_zero]; ring0
      | cons a rest =>
          rw [eval_cons]
          have hrestLen : rest.length ≤ d + 1 := by change rest.length + 1 ≤ d + 2 at hlen; omega0
          rw [ihd rest hrestLen]
          have hmul : ∀ (n : Nat) (f : Nat → Canonical),
              z * Prefix.prefixSum n f = Prefix.prefixSum n (fun j => z * f j) := by
            intro n f; induction n generalizing f with
            | zero => change z * 0 = 0; ring0
            | succ n ihn =>
                rw [Prefix.prefixSum_succ, Prefix.prefixSum_succ, ← ihn (fun j => f (j + 1))]; ring0
          rw [hmul]
          have hcongr : Prefix.prefixSum (d + 1) (fun j => z * ((coeff rest j : Canonical) * z ^ j)) =
              Prefix.prefixSum (d + 1) (fun j => (coeff (a :: rest) (j + 1) : Canonical) * z ^ (j + 1)) := by
            apply Prefix.prefixSum_congr
            intro j _
            rw [pow_succ]; generalize z ^ j = zj; change z * ((coeff rest j : Canonical) * zj) =
              (coeff rest j : Canonical) * (zj * z)
            ring0
          rw [hcongr]
          change (a : Canonical) + Prefix.prefixSum (d + 1) _ = (a : Canonical) * 1 + Prefix.prefixSum (d + 1) _
          ring0

/-- Single-variable exponential product agreement:
`∑_{v ∈ symRange d} symCoeff P2 d |v| * T_N(v * z)` agrees with `eval P2 (T_N(z)) * eval P2 (T_N(-z))` within `δ`. -/
private theorem exists_symRange_exp_close_1d (P2 : List Int) (d : Nat) (hP2len : P2.length = d + 1)
    (z : Canonical) (δ : Rational) (hδ : 0 < δ) :
    ∃ N0 : Nat, ∀ N : Nat, N0 ≤ N →
      normSq (listSumC (fun v : Int => (symCoeff P2 d v.natAbs : Canonical) * truncatedExp ((v : Canonical) *
        z) N) (symRange d) -
        eval P2 (truncatedExp z N) * eval P2 (truncatedExp (-z) N)) ≤ δ ^ 2 := by
  -- Use `symRange_conv_1d` to rewrite LHS as `∑_{j, l ∈ gridRange d} c_j c_l T_N((j - l) z)`
  -- and rewrite RHS via `eval_eq_prefixSum_of_length` as `∑_{j, l ∈ gridRange d} c_j c_l T_N(z)^j T_N(-z)^l`!
  -- Bound each pair `(j, l) ∈ gridRange d × gridRange d` uniformly!
  let pairCount : Nat := (gridRange d).length * (gridRange d).length * ((coeffSumAbs P2 + 1) * (coeffSumAbs P2 + 1))
  have hpcPos : 0 < (pairCount : Rational) := natCast_pos (by
    have hgrPos : 0 < (gridRange d).length := by
      cases d with | zero => decide | succ d' =>
        change 0 < (gridRange d' ++ [((d' + 1 : Nat) : Int)]).length
        have hlenApp : ∀ (u v : List Int), (u ++ v).length = u.length + v.length := by
          intro u v; induction u with
          | nil => exact (Nat.zero_add v.length).symm
          | cons _ r ihr => change (r ++ v).length + 1 = (r.length + 1) + v.length; rw [ihr]; omega0
        rw [hlenApp]; change 0 < (gridRange d').length + 1; omega0
    exact Nat.mul_pos (Nat.mul_pos hgrPos hgrPos) (Nat.mul_pos (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)))
  let δ1 : Rational := δ / (pairCount : Rational)
  have hδ1Pos : 0 < δ1 := rat_div_pos hδ hpcPos
  -- For any single pair `(j, l : Nat)` with `j ≤ d`, `l ≤ d`, `T_N((j - l) z) - T_N(z)^j * T_N(-z)^l → 0`!
  have hpairClose : ∀ (j l : Nat), ∃ Np : Nat, ∀ N : Nat, Np ≤ N →
      normSq (truncatedExp (((j : Int) - (l : Int) : Int) * z) N -
        (truncatedExp z N) ^ j * (truncatedExp (-z) N) ^ l) ≤ δ1 ^ 2 := by
    intro j l
    have hδ13 : 0 < δ1 / 3 := rat_div_pos hδ1Pos (by decide +kernel)
    let Kz : Nat := Rounding.Floor.ceilNat (normSq z) + 1
    have hzB : normSq z ≤ (Kz : Rational) ^ 2 := by
      have h1 := Rounding.Floor.le_natCast_ceilNat_of_nonneg (Norm.Basic.normSq_nonneg z)
      have h2 : (Rounding.Floor.ceilNat (normSq z) : Rational) ≤ (Kz : Rational) := natCast_le (Nat.le_succ _)
      have hK1 : (1 : Rational) ≤ (Kz : Rational) := natCast_le (Nat.succ_le_succ (Nat.zero_le _))
      have hsq : (Kz : Rational) ≤ (Kz : Rational) ^ 2 := by
        have := rat_mul_le_mul_left_direct hK1 (natCast_nonneg Kz)
        have hL : (Kz : Rational) * 1 = (Kz : Rational) := by ring0
        have hR : (Kz : Rational) * (Kz : Rational) = (Kz : Rational) ^ 2 := by ring0
        rw [hL, hR] at this; exact this
      exact (h1.trans h2).trans hsq
    have hnegzB : normSq (-z) ≤ (Kz : Rational) ^ 2 := by rw [Norm.Basic.normSq_neg]; exact hzB
    let Bl : Rational := (expBound Kz) ^ l
    have hBlPos : 0 < Bl := rat_pow_pos (expBound_pos Kz) l
    let Bj : Rational := expBound (j * Kz)
    have hBjPos : 0 < Bj := expBound_pos (j * Kz)
    obtain ⟨N1, hN1⟩ := exists_truncatedExp_natPow_close z j ((δ1 / 3) / Bl) (rat_div_pos hδ13 hBlPos)
    obtain ⟨N2, hN2⟩ := exists_truncatedExp_natPow_close (-z) l ((δ1 / 3) / Bj) (rat_div_pos hδ13 hBjPos)
    obtain ⟨N3, hN3⟩ := exists_truncatedExp_mul_close_sq ((j : Canonical) * z) ((l : Canonical) * (-z)) (δ1 / 3) hδ13
    refine ⟨N1 + N2 + N3, fun N hN => ?_⟩
    have h1 := hN1 N (by omega0)
    have h2 := hN2 N (by omega0)
    have h3 := hN3 N (by omega0)
    have harg : (j : Canonical) * z + (l : Canonical) * (-z) = ((((j : Int) - (l : Int) : Int) : Canonical)) * z := by
      rw [IntCast.sub]; change (j : Canonical) * z + (l : Canonical) * (-z) =
        ((j : Canonical) - (l : Canonical)) * z; ring0
    rw [harg] at h3
    have hsp : truncatedExp ((((j : Int) - (l : Int) : Int) : Canonical) * z) N -
          (truncatedExp z N) ^ j * (truncatedExp (-z) N) ^ l =
        -(truncatedExp ((j : Canonical) * z) N * truncatedExp ((l : Canonical) * (-z)) N -
          truncatedExp ((((j : Int) - (l : Int) : Int) : Canonical) * z) N) -
        ((truncatedExp z N) ^ j - truncatedExp ((j : Canonical) * z) N) * (truncatedExp (-z) N) ^ l -
        truncatedExp ((j : Canonical) * z) N *
          ((truncatedExp (-z) N) ^ l - truncatedExp ((l : Canonical) * (-z)) N) := by
      generalize (truncatedExp z N) ^ j = pj; generalize (truncatedExp (-z) N) ^ l = pl; ring0
    rw [hsp]
    have hB1 : normSq ((truncatedExp (-z) N) ^ l) ≤ Bl ^ 2 := by
      rw [normSq_pow_eq, ← rat_sq_pow]
      exact Arithmetic.pow_le_pow_direct (Norm.Basic.normSq_nonneg _) (truncatedExp_normSq_le_expBound hnegzB N) l
    have hB2 : normSq (truncatedExp ((j : Canonical) * z) N) ≤ Bj ^ 2 := by
      apply truncatedExp_normSq_le_expBound
      have hnorm : normSq ((j : Canonical) * z) ≤ ((j * Kz : Nat) : Rational) ^ 2 := by
        rw [NatCast.mul]
        have hjNorm : normSq (j : Canonical) ≤ (j : Rational) ^ 2 := by
          have : (j : Canonical) = ((j : Int) : Canonical) := rfl
          rw [this, normSq_intCast_eq]; rfl
        exact normSq_mul_le_sq hjNorm hzB
      exact hnorm
    have hm1 := normSq_mul_le_sq h1 hB1
    have hcan1 : (δ1 / 3) / Bl * Bl = δ1 / 3 := by
      rw [Fraction.Field.div_eq_mul_inv_direct]
      have hre : (δ1 / 3) * Bl⁻¹ * Bl = (δ1 / 3) * (Bl⁻¹ * Bl) := by ring0
      rw [hre, Fraction.Field.inv_mul_cancel _ (pos_ne_zero hBlPos)]; ring0
    rw [hcan1] at hm1
    have hm2 := normSq_mul_le_sq hB2 h2
    have hcan2 : Bj * ((δ1 / 3) / Bj) = δ1 / 3 := by
      rw [Fraction.Field.div_eq_mul_inv_direct]
      have hre : Bj * ((δ1 / 3) * Bj⁻¹) = (δ1 / 3) * (Bj * Bj⁻¹) := by ring0
      rw [hre, Fraction.Field.mul_inv_cancel _ (pos_ne_zero hBjPos)]; ring0
    rw [hcan2] at hm2
    have h3neg : normSq (-(truncatedExp ((j : Canonical) * z) N * truncatedExp ((l : Canonical) * (-z)) N -
        truncatedExp ((((j : Int) - (l : Int) : Int) : Canonical) * z) N)) ≤ (δ1 / 3) ^ 2 := by
      rw [Norm.Basic.normSq_neg]; exact h3
    have h12 := normSq_sub_le_of_add hδ13.le hδ13.le h3neg hm1
    have h123 := normSq_sub_le_of_add (rat_add_nonneg hδ13.le hδ13.le) hδ13.le h12 hm2
    have hsum : δ1 / 3 + δ1 / 3 + δ1 / 3 = δ1 := by
      rw [Fraction.Field.div_eq_mul_inv_direct]
      have hre : δ1 * (3 : Rational)⁻¹ + δ1 * (3 : Rational)⁻¹ + δ1 * (3 : Rational)⁻¹ =
          δ1 * (3 * (3 : Rational)⁻¹) := by ring0
      rw [hre, Fraction.Field.mul_inv_cancel _ (by decide +kernel)]; ring0
    rw [hsum] at h123; exact h123
  -- Take a common `N0` across all `(j, l) ∈ gridRange d × gridRange d`!
  have hcommon : ∀ (ls₁ ls₂ : List Int),
      (∀ x ∈ ls₁, ∃ k : Nat, x = (k : Int)) →
      (∀ y ∈ ls₂, ∃ k : Nat, y = (k : Int)) →
      ∃ N0 : Nat, ∀ N : Nat, N0 ≤ N →
        ∀ j ∈ ls₁, ∀ l ∈ ls₂,
          normSq (truncatedExp (((j - l : Int) : Canonical) * z) N -
            (truncatedExp z N) ^ j.natAbs * (truncatedExp (-z) N) ^ l.natAbs) ≤ δ1 ^ 2 := by
    intro ls₁; induction ls₁ with
    | nil => intro _ _ _; exact ⟨0, fun _ _ _ h => by cases h⟩
    | cons a as iha =>
        intro ls₂ ha1 ha2
        obtain ⟨Nrest, hNrest⟩ := iha ls₂ (fun x hx => ha1 x (List.mem_cons_of_mem a hx)) ha2
        have hrow : ∀ l2 : List Int, (∀ y ∈ l2, ∃ k : Nat, y = (k : Int)) →
            ∃ Nr : Nat, ∀ N : Nat, Nr ≤ N → ∀ l ∈ l2,
              normSq (truncatedExp (((a - l : Int) : Canonical) * z) N -
                (truncatedExp z N) ^ a.natAbs * (truncatedExp (-z) N) ^ l.natAbs) ≤ δ1 ^ 2 := by
          intro l2; induction l2 with
          | nil => intro _; exact ⟨0, fun _ _ _ h => by cases h⟩
          | cons b bs ihb =>
              intro hb
              obtain ⟨ka, hka⟩ := ha1 a (List.mem_cons_self ..)
              obtain ⟨kb, hkb⟩ := hb b (List.mem_cons_self ..)
              obtain ⟨Nab, hNab⟩ := hpairClose ka kb
              obtain ⟨Nbs, hNbs⟩ := ihb (fun y hy => hb y (List.mem_cons_of_mem b hy))
              refine ⟨Nab + Nbs, fun N hN l hl => ?_⟩
              cases hl with
              | head =>
                  rw [hka, hkb]; exact hNab N (by omega0)
              | tail _ ht => exact hNbs N (by omega0) l ht
        obtain ⟨Nrow, hNrow⟩ := hrow ls₂ ha2
        refine ⟨Nrow + Nrest, fun N hN j hj l hl => ?_⟩
        cases hj with
        | head => exact hNrow N (by omega0) l hl
        | tail _ ht => exact hNrest N (by omega0) j ht l hl
  obtain ⟨N0, hN0⟩ := hcommon (gridRange d) (gridRange d)
    (fun x hx => let ⟨k, _, hk⟩ := (mem_gridRange_iff d x).1 hx; ⟨k, hk⟩)
    (fun x hx => let ⟨k, _, hk⟩ := (mem_gridRange_iff d x).1 hx; ⟨k, hk⟩)
  refine ⟨N0, fun N hN => ?_⟩
  -- Rewrite LHS via `symRange_conv_1d` and RHS as double sum over `gridRange d × gridRange d`!
  rw [symRange_conv_1d P2 (fun v => truncatedExp ((v : Canonical) * z) N) d]
  have hrhsEq : eval P2 (truncatedExp z N) * eval P2 (truncatedExp (-z) N) =
      listSumC (fun j => listSumC (fun l =>
        ((coeff P2 j.natAbs * coeff P2 l.natAbs : Int) : Canonical) *
          ((truncatedExp z N) ^ j.natAbs * (truncatedExp (-z) N) ^ l.natAbs))
        (gridRange d)) (gridRange d) := by
    rw [eval_eq_prefixSum_of_length P2 (truncatedExp z N) d hP2len.le,
      eval_eq_prefixSum_of_length P2 (truncatedExp (-z) N) d hP2len.le]
    have h1 := listSumC_gridRange (fun j => (coeff P2 j.natAbs : Canonical) * (truncatedExp z N) ^ j.natAbs) d
    have h2 := listSumC_gridRange (fun l => (coeff P2 l.natAbs : Canonical) * (truncatedExp (-z) N) ^ l.natAbs) d
    rw [show Prefix.prefixSum (d + 1) (fun j : Nat => (coeff P2 j : Canonical) * (truncatedExp z N) ^ j) =
          listSumC (fun j => (coeff P2 j.natAbs : Canonical) *
            (truncatedExp z N) ^ j.natAbs) (gridRange d) from h1.symm,
      show Prefix.prefixSum (d + 1) (fun l : Nat => (coeff P2 l : Canonical) * (truncatedExp (-z) N) ^ l) =
          listSumC (fun l => (coeff P2 l.natAbs : Canonical) *
            (truncatedExp (-z) N) ^ l.natAbs) (gridRange d) from h2.symm]
    have hmulL : ∀ (la lb : List Int) (fa fb : Int → Canonical),
        listSumC fa la * listSumC fb lb = listSumC (fun j => listSumC (fun l => fa j * fb l) lb) la := by
      intro la lb fa fb; induction la with
      | nil => change (0 : Canonical) * _ = 0; ring0
      | cons x xs ihx =>
          change (fa x + listSumC fa xs) * listSumC fb lb =
            listSumC (fun l => fa x * fb l) lb + listSumC (fun j => listSumC (fun l => fa j * fb l) lb) xs
          rw [← ihx, listSumC_mul_left]; ring0
    rw [hmulL]
    apply listSumC_congr (gridRange d)
    intro j _
    apply listSumC_congr (gridRange d)
    intro l _
    rw [IntCast.intCast_mul]; ring0
  rw [hrhsEq, ← listSumC_sub]
  -- Bound each coefficient `|coeff P2 k| ≤ coeffSumAbs P2 + 1`!
  have hcoeffLe : ∀ k : Nat, (coeff P2 k).natAbs ≤ coeffSumAbs P2 + 1 := by
    have haux : ∀ (Q : List Int) (k : Nat), (coeff Q k).natAbs ≤ coeffSumAbs Q := by
      intro Q; induction Q with
      | nil => intro _; exact Nat.zero_le 0
      | cons c rest ih =>
          intro k; cases k with
          | zero => exact Nat.le_add_right _ _
          | succ k' => exact (ih k').trans (Nat.le_add_left _ _)
    intro k; exact (haux P2 k).trans (Nat.le_succ _)
  -- Triangle bound over the double sum (`(gridRange d).length^2` terms, each `≤ ((coeffSumAbs P2 + 1)^2 * δ1)^2`)!
  let Bpair : Rational := (((coeffSumAbs P2 + 1) * (coeffSumAbs P2 + 1) : Nat) : Rational) * δ1
  have hBpairNN : 0 ≤ Bpair := Arithmetic.mul_nonneg_direct (natCast_nonneg _) hδ1Pos.le
  have hlistConst : ∀ {β : Type} (f : β → Canonical) (B : Rational) (l : List β),
      0 ≤ B → (∀ x ∈ l, normSq (f x) ≤ B ^ 2) → normSq (listSumC f l) ≤ ((l.length : Rational) * B) ^ 2 := by
    intro β f B l hB; induction l with
    | nil =>
        intro _; change normSq (0 : Canonical) ≤ ((0 : Rational) * B) ^ 2
        rw [Norm.Basic.normSq_zero]; exact Arithmetic.sq_nonneg_direct _
    | cons x xs ihx =>
        intro hbf
        change normSq (f x + listSumC f xs) ≤ (((xs.length + 1 : Nat) : Rational) * B) ^ 2
        have hadd := normSq_add_le_sq_nonneg hB (Arithmetic.mul_nonneg_direct (natCast_nonneg _) hB)
          (hbf x (List.mem_cons_self ..)) (ihx (fun y hy => hbf y (List.mem_cons_of_mem x hy)))
        have hre : B + (xs.length : Rational) * B = ((xs.length + 1 : Nat) : Rational) * B := by
          rw [Nat.cast_succ]; ring0
        rw [hre] at hadd; exact hadd
  have houter := hlistConst
    (fun j => listSumC (fun l => ((coeff P2 j.natAbs * coeff P2 l.natAbs : Int) : Canonical) *
        truncatedExp (((j - l : Int) : Canonical) * z) N) (gridRange d) -
      listSumC (fun l => ((coeff P2 j.natAbs * coeff P2 l.natAbs : Int) : Canonical) *
        ((truncatedExp z N) ^ j.natAbs * (truncatedExp (-z) N) ^ l.natAbs)) (gridRange d))
    (((gridRange d).length : Rational) * Bpair) (gridRange d)
    (Arithmetic.mul_nonneg_direct (natCast_nonneg _) hBpairNN)
    (fun j hj => by
      rw [← listSumC_sub]
      apply hlistConst _ Bpair (gridRange d) hBpairNN
      intro l hl
      have hfac : ((coeff P2 j.natAbs * coeff P2 l.natAbs : Int) : Canonical) *
            truncatedExp (((j - l : Int) : Canonical) * z) N -
          ((coeff P2 j.natAbs * coeff P2 l.natAbs : Int) : Canonical) *
            ((truncatedExp z N) ^ j.natAbs * (truncatedExp (-z) N) ^ l.natAbs) =
          ((coeff P2 j.natAbs * coeff P2 l.natAbs : Int) : Canonical) *
            (truncatedExp (((j - l : Int) : Canonical) * z) N -
              (truncatedExp z N) ^ j.natAbs * (truncatedExp (-z) N) ^ l.natAbs) := by ring0
      rw [hfac]
      have hcNorm : normSq ((coeff P2 j.natAbs * coeff P2 l.natAbs : Int) : Canonical) ≤
          (((coeffSumAbs P2 + 1) * (coeffSumAbs P2 + 1) : Nat) : Rational) ^ 2 := by
        rw [normSq_intCast_eq, Data.Int.Arithmetic.natAbs_mul]
        exact Arithmetic.pow_le_pow_direct (natCast_nonneg _)
          (natCast_le (Nat.mul_le_mul (hcoeffLe j.natAbs) (hcoeffLe l.natAbs))) 2
      exact normSq_mul_le_sq hcNorm (hN0 N hN j hj l hl))
  have hcan : ((gridRange d).length : Rational) * (((gridRange d).length : Rational) * Bpair) = δ := by
    have hden : (pairCount : Rational) =
        ((gridRange d).length : Rational) * ((gridRange d).length : Rational) *
          (((coeffSumAbs P2 + 1) * (coeffSumAbs P2 + 1) : Nat) : Rational) := by
      unfold pairCount
      have h1 : (((gridRange d).length * (gridRange d).length *
          ((coeffSumAbs P2 + 1) * (coeffSumAbs P2 + 1)) : Nat) : Rational) =
          (((gridRange d).length * (gridRange d).length : Nat) : Rational) *
            (((coeffSumAbs P2 + 1) * (coeffSumAbs P2 + 1) : Nat) : Rational) := NatCast.mul _ _
      rw [h1, NatCast.mul]
    unfold Bpair δ1
    rw [Fraction.Field.div_eq_mul_inv_direct]
    have hre : ((gridRange d).length : Rational) * (((gridRange d).length : Rational) *
        ((((coeffSumAbs P2 + 1) * (coeffSumAbs P2 + 1) : Nat) : Rational) *
          (δ * (pairCount : Rational)⁻¹))) =
        δ * ((((gridRange d).length : Rational) * ((gridRange d).length : Rational) *
            (((coeffSumAbs P2 + 1) * (coeffSumAbs P2 + 1) : Nat) : Rational)) *
          (pairCount : Rational)⁻¹) := by ring0
    rw [hre, ← hden, Fraction.Field.mul_inv_cancel _ (pos_ne_zero hpcPos)]; ring0
  rw [hcan] at houter; exact houter

/-- Multi-variable exponential product agreement:
`weightedOrbitExpSum (lwBlocks P2 d m) α N` agrees with
`∏_r (eval P2 (truncatedExp (α r) N) * eval P2 (truncatedExp (-(α r)) N))` within `δ`. -/
private theorem exists_lwBlocks_exp_sum_close (P2 : List Int) (d : Nat) (hP2len : P2.length = d + 1)
    {m : Nat} (α : Fin m → Canonical) (δ : Rational) (hδ : 0 < δ) :
    ∃ N0 : Nat, ∀ N : Nat, N0 ≤ N →
      normSq (weightedOrbitExpSum (lwBlocks P2 d m) α N -
        finProd (fun r : Fin m => eval P2 (truncatedExp (α r) N) * eval P2 (truncatedExp (-(α r)) N))) ≤ δ ^ 2 := by
  -- First prove the `boxVecs d m` version by induction on `m`!
  have hbox : ∀ {m : Nat} (α : Fin m → Canonical) (δ : Rational), 0 < δ →
      ∃ N0 : Nat, ∀ N : Nat, N0 ≤ N →
        normSq (listSumC (fun w => (prodWeight P2 d w : Canonical) * truncatedExp (linComb w α) N) (boxVecs d m) -
          finProd (fun r : Fin m => eval P2 (truncatedExp (α r) N) * eval P2 (truncatedExp (-(α r)) N))) ≤ δ ^ 2 := by
    intro m; induction m with
    | zero =>
        intro _ δ _
        refine ⟨0, fun N _ => ?_⟩
        change normSq (((1 : Int) : Canonical) * truncatedExp 0 N + 0 - 1) ≤ δ ^ 2
        have h1 : ((1 : Int) : Canonical) = 1 := by decide +kernel
        rw [h1, truncatedExp_zero_arg N]
        have h0 : (1 : Canonical) * 1 + 0 - 1 = 0 := by ring0
        rw [h0, Norm.Basic.normSq_zero]; exact Arithmetic.sq_nonneg_direct δ
    | succ m ihm =>
        intro α δ hδ
        have hδ3 : 0 < δ / 3 := rat_div_pos hδ (by decide +kernel)
        -- Step A: `boxVecs d (m + 1)` splits into `∑_{a ∈ symRange d} symCoeff P2 d |a| * ∑_{w' ∈ boxVecs d m}
        -- prodWeight w' * T_N(a * α 0 + ⟨w', α'⟩)`.
        -- Bound `‖eval P2 (T_N(α 0)) * eval P2 (T_N(-α 0))‖ ≤ B0` uniformly!
        let K0 : Nat := Rounding.Floor.ceilNat (normSq (α 0)) + 1
        have hα0 : normSq (α 0) ≤ (K0 : Rational) ^ 2 := by
          have h1 := Rounding.Floor.le_natCast_ceilNat_of_nonneg (Norm.Basic.normSq_nonneg (α 0))
          have h2 : (Rounding.Floor.ceilNat (normSq (α 0)) : Rational) ≤ (K0 : Rational) := natCast_le (Nat.le_succ _)
          have hK1 : (1 : Rational) ≤ (K0 : Rational) := natCast_le (Nat.succ_le_succ (Nat.zero_le _))
          have hsq : (K0 : Rational) ≤ (K0 : Rational) ^ 2 := by
            have := rat_mul_le_mul_left_direct hK1 (natCast_nonneg K0)
            have hL : (K0 : Rational) * 1 = (K0 : Rational) := by ring0
            have hR : (K0 : Rational) * (K0 : Rational) = (K0 : Rational) ^ 2 := by ring0
            rw [hL, hR] at this; exact this
          exact (h1.trans h2).trans hsq
        have hα0neg : normSq (-(α 0)) ≤ (K0 : Rational) ^ 2 := by rw [Norm.Basic.normSq_neg]; exact hα0
        let E0 : Rational := expBound K0
        have hE0ge1 : (1 : Rational) ≤ E0 := by
          have hz0 : normSq (0 : Canonical) ≤ (K0 : Rational) ^ 2 := by
            rw [Norm.Basic.normSq_zero]; exact Arithmetic.sq_nonneg_direct (K0 : Rational)
          have h := truncatedExp_normSq_le_expBound hz0 0
          rw [truncatedExp_zero_arg 0, Norm.Basic.normSq_one] at h
          have h1 : (1 : Rational) ^ 2 = 1 := by ring0
          rw [← h1] at h
          exact rat_le_of_sq_le_sq_of_nonneg h (expBound_pos K0).le
        let MP0 : Rational := (coeffSumAbs P2 : Rational) * E0 ^ P2.length + 1
        have hMP0pos : 0 < MP0 := by
          unfold MP0
          have hcomm : (coeffSumAbs P2 : Rational) * E0 ^ P2.length + 1 =
              1 + (coeffSumAbs P2 : Rational) * E0 ^ P2.length := by generalize E0 ^ P2.length = ep; ring0
          rw [hcomm]
          exact rat_add_pos_of_pos_of_nonneg (by decide +kernel)
            (Arithmetic.mul_nonneg_direct (natCast_nonneg _) (rat_pow_nonneg (expBound_pos K0).le _))
        let B0 : Rational := MP0 * MP0
        have hB0pos : 0 < B0 := Arithmetic.mul_pos_direct hMP0pos hMP0pos
        -- Also uniform upper bound `Btail` on `listSumC (fun w' => prodWeight w' * T_N(⟨w', α'⟩)) (boxVecs d m)`!
        have htailUni : ∃ Btail : Rational, 0 < Btail ∧ ∀ N : Nat,
            normSq (listSumC (fun w' => (prodWeight P2 d w' : Canonical) *
              truncatedExp (linComb w' (fun j => α j.succ)) N) (boxVecs d m)) ≤ Btail ^ 2 := by
          -- Bound each term individually using `expBound (ceilNat (normSq (linComb w' α')) + 1)`!
          have haux : ∀ (l : List (IntVec m)),
              ∃ B : Rational, 0 < B ∧ ∀ N : Nat,
                normSq (listSumC (fun w' => (prodWeight P2 d w' : Canonical) *
                  truncatedExp (linComb w' (fun j => α j.succ)) N) l) ≤ B ^ 2 := by
            intro l; induction l with
            | nil =>
                refine ⟨1, by decide +kernel, fun _ => ?_⟩
                change normSq (0 : Canonical) ≤ (1 : Rational) ^ 2
                rw [Norm.Basic.normSq_zero]; decide +kernel
            | cons w' rest ih =>
                obtain ⟨Br, hBrPos, hBr⟩ := ih
                let Kw : Nat := Rounding.Floor.ceilNat (normSq (linComb w' (fun j => α j.succ))) + 1
                have hwB : normSq (linComb w' (fun j => α j.succ)) ≤ (Kw : Rational) ^ 2 := by
                  have h1 := Rounding.Floor.le_natCast_ceilNat_of_nonneg
                    (Norm.Basic.normSq_nonneg (linComb w' (fun j => α j.succ)))
                  have h2 : (Rounding.Floor.ceilNat (normSq (linComb w' (fun j => α j.succ))) : Rational) ≤
                    (Kw : Rational) :=
                    natCast_le (Nat.le_succ _)
                  have hK1 : (1 : Rational) ≤ (Kw : Rational) := natCast_le (Nat.succ_le_succ (Nat.zero_le _))
                  have hsq : (Kw : Rational) ≤ (Kw : Rational) ^ 2 := by
                    have := rat_mul_le_mul_left_direct hK1 (natCast_nonneg Kw)
                    have hL : (Kw : Rational) * 1 = (Kw : Rational) := by ring0
                    have hR : (Kw : Rational) * (Kw : Rational) = (Kw : Rational) ^ 2 := by ring0
                    rw [hL, hR] at this; exact this
                  exact (h1.trans h2).trans hsq
                let Bw : Rational := ((prodWeight P2 d w').natAbs : Rational) * expBound Kw
                have hBwNN : 0 ≤ Bw := Arithmetic.mul_nonneg_direct (natCast_nonneg _) (expBound_pos Kw).le
                refine ⟨Bw + Br, rat_add_pos_of_pos_of_nonneg hBrPos hBwNN |> fun h => by
                    have : Br + Bw = Bw + Br := by ring0
                    rw [← this]; exact h, fun N => ?_⟩
                change normSq ((prodWeight P2 d w' : Canonical) *
                    truncatedExp (linComb w' (fun j => α j.succ)) N + _) ≤ (Bw + Br) ^ 2
                have hm := normSq_mul_le_sq
                  (show normSq (prodWeight P2 d w' : Canonical) ≤ ((prodWeight P2 d w').natAbs : Rational) ^ 2 by
                    rw [normSq_intCast_eq])
                  (truncatedExp_normSq_le_expBound hwB N)
                exact normSq_add_le_sq_nonneg hBwNN hBrPos.le hm (hBr N)
          exact haux (boxVecs d m)
        obtain ⟨Btail, hBtailPos, hBtail⟩ := htailUni
        -- Step B: Obtain `N1` (1D symRange agreement within `(δ / 3) / Btail`),
        --         `N2` (IH on `m` within `(δ / 3) / B0`),
        --         `N3` (multiplicative split `T_N(a * α 0 + ⟨w', α'⟩) - T_N(a * α 0) * T_N(⟨w', α'⟩)` within `δ / 3`)!
        obtain ⟨N1, hN1⟩ := exists_symRange_exp_close_1d P2 d hP2len (α 0) ((δ / 3) / Btail) (rat_div_pos hδ3 hBtailPos)
        obtain ⟨N2, hN2⟩ := ihm (fun j => α j.succ) ((δ / 3) / B0) (rat_div_pos hδ3 hB0pos)
        -- Step C: Multiplicative split over `(a, w') ∈ symRange d × boxVecs d m`!
        have hmulSplit : ∀ (la : List Int) (lw : List (IntVec m)) (δs : Rational), 0 < δs →
            ∃ Ns : Nat, ∀ N : Nat, Ns ≤ N →
              normSq (listSumC (fun a => listSumC (fun w' =>
                  (prodWeight P2 d (IntVec.cons a w') : Canonical) *
                    (truncatedExp ((a : Canonical) * α 0 + linComb w' (fun j => α j.succ)) N -
                      truncatedExp ((a : Canonical) * α 0) N *
                        truncatedExp (linComb w' (fun j => α j.succ)) N)) lw) la) ≤ δs ^ 2 := by
          intro la; induction la with
          | nil =>
              intro _ δs _
              refine ⟨0, fun _ _ => ?_⟩
              change normSq (0 : Canonical) ≤ δs ^ 2
              rw [Norm.Basic.normSq_zero]; exact Arithmetic.sq_nonneg_direct δs
          | cons a as iha =>
              intro lw δs hδs
              have hδs2 : 0 < δs / 2 := rat_div_pos hδs (by decide +kernel)
              obtain ⟨Nrest, hNrest⟩ := iha lw (δs / 2) hδs2
              have hrow : ∀ (l : List (IntVec m)) (δr : Rational), 0 < δr →
                  ∃ Nr : Nat, ∀ N : Nat, Nr ≤ N →
                    normSq (listSumC (fun w' =>
                      (prodWeight P2 d (IntVec.cons a w') : Canonical) *
                        (truncatedExp ((a : Canonical) * α 0 + linComb w' (fun j => α j.succ)) N -
                          truncatedExp ((a : Canonical) * α 0) N *
                            truncatedExp (linComb w' (fun j => α j.succ)) N)) l) ≤ δr ^ 2 := by
                intro l; induction l with
                | nil =>
                    intro δr _
                    refine ⟨0, fun _ _ => ?_⟩
                    change normSq (0 : Canonical) ≤ δr ^ 2
                    rw [Norm.Basic.normSq_zero]; exact Arithmetic.sq_nonneg_direct δr
                | cons w' ws ihw =>
                    intro δr hδr
                    have hδr2 : 0 < δr / 2 := rat_div_pos hδr (by decide +kernel)
                    let Wc : Rational := ((prodWeight P2 d (IntVec.cons a w')).natAbs : Rational) + 1
                    have hWcPos : 0 < Wc := by
                      have h := rat_add_pos_of_pos_of_nonneg (by decide +kernel : (0 : Rational) < 1)
                        (natCast_nonneg (prodWeight P2 d (IntVec.cons a w')).natAbs)
                      have hcomm : 1 + ((prodWeight P2 d (IntVec.cons a w')).natAbs : Rational) = Wc := by
                        unfold Wc; ring0
                      rw [← hcomm]; exact h
                    obtain ⟨Nw, hNw⟩ := exists_truncatedExp_mul_close_sq ((a : Canonical) * α 0)
                      (linComb w' (fun j => α j.succ)) ((δr / 2) / Wc) (rat_div_pos hδr2 hWcPos)
                    obtain ⟨Nws, hNws⟩ := ihw (δr / 2) hδr2
                    refine ⟨Nw + Nws, fun N hN => ?_⟩
                    change normSq (_ + _) ≤ δr ^ 2
                    have hwNeg : normSq (truncatedExp ((a : Canonical) * α 0 + linComb w' (fun j => α j.succ)) N -
                        truncatedExp ((a : Canonical) * α 0) N *
                          truncatedExp (linComb w' (fun j => α j.succ)) N) ≤ ((δr / 2) / Wc) ^ 2 := by
                      have h := hNw N (by omega0)
                      have hneg : truncatedExp ((a : Canonical) * α 0 + linComb w' (fun j => α j.succ)) N -
                          truncatedExp ((a : Canonical) * α 0) N * truncatedExp (linComb w' (fun j => α j.succ)) N =
                          -(truncatedExp ((a : Canonical) * α 0) N * truncatedExp (linComb w' (fun j => α j.succ)) N -
                            truncatedExp ((a : Canonical) * α 0 + linComb w' (fun j => α j.succ)) N) := by ring0
                      rw [hneg, Norm.Basic.normSq_neg]; exact h
                    have hwC : normSq (prodWeight P2 d (IntVec.cons a w') : Canonical) ≤ Wc ^ 2 := by
                      rw [normSq_intCast_eq]
                      have hle : ((prodWeight P2 d (IntVec.cons a w')).natAbs : Rational) ≤ Wc := by
                        unfold Wc
                        have := Arithmetic.add_le_add_direct
                          (Basic.le_refl ((prodWeight P2 d (IntVec.cons a w')).natAbs : Rational))
                          (by decide +kernel : (0 : Rational) ≤ 1)
                        have h0 : ((prodWeight P2 d (IntVec.cons a w')).natAbs : Rational) + 0 =
                            ((prodWeight P2 d (IntVec.cons a w')).natAbs : Rational) := by ring0
                        rw [h0] at this; exact this
                      exact Arithmetic.pow_le_pow_direct (natCast_nonneg _) hle 2
                    have hm := normSq_mul_le_sq hwC hwNeg
                    have hcan : Wc * ((δr / 2) / Wc) = δr / 2 := by
                      rw [Fraction.Field.div_eq_mul_inv_direct]
                      have hre : Wc * ((δr / 2) * Wc⁻¹) = (δr / 2) * (Wc * Wc⁻¹) := by ring0
                      rw [hre, Fraction.Field.mul_inv_cancel _ (pos_ne_zero hWcPos)]; ring0
                    rw [hcan] at hm
                    have hadd := normSq_add_le_sq_nonneg hδr2.le hδr2.le hm (hNws N (by omega0))
                    have hsum : δr / 2 + δr / 2 = δr := by
                      rw [Fraction.Field.div_eq_mul_inv_direct]
                      have hre : δr * (2 : Rational)⁻¹ + δr * (2 : Rational)⁻¹ = δr * (2 * (2 : Rational)⁻¹) := by ring0
                      rw [hre, Fraction.Field.mul_inv_cancel _ (by decide +kernel)]; ring0
                    rw [hsum] at hadd; exact hadd
              obtain ⟨Nrow, hNrow⟩ := hrow lw (δs / 2) hδs2
              refine ⟨Nrow + Nrest, fun N hN => ?_⟩
              change normSq (_ + _) ≤ δs ^ 2
              have hadd := normSq_add_le_sq_nonneg hδs2.le hδs2.le (hNrow N (by omega0)) (hNrest N (by omega0))
              have hsum : δs / 2 + δs / 2 = δs := by
                rw [Fraction.Field.div_eq_mul_inv_direct]
                have hre : δs * (2 : Rational)⁻¹ + δs * (2 : Rational)⁻¹ = δs * (2 * (2 : Rational)⁻¹) := by ring0
                rw [hre, Fraction.Field.mul_inv_cancel _ (by decide +kernel)]; ring0
              rw [hsum] at hadd; exact hadd
        obtain ⟨N3, hN3⟩ := hmulSplit (symRange d) (boxVecs d m) (δ / 3) hδ3
        refine ⟨N1 + N2 + N3, fun N hN => ?_⟩
        -- Rewrite `listSumC ... (boxVecs d (m + 1))` into factored form + split error!
        have hexpBox : listSumC (fun w => (prodWeight P2 d w : Canonical) *
          truncatedExp (linComb w α) N) (boxVecs d (m + 1)) =
            listSumC (fun a => listSumC (fun w' =>
              (prodWeight P2 d (IntVec.cons a w') : Canonical) *
                (truncatedExp ((a : Canonical) * α 0 + linComb w' (fun j => α j.succ)) N -
                  truncatedExp ((a : Canonical) * α 0) N * truncatedExp (linComb w' (fun j => α j.succ)) N))
              (boxVecs d m)) (symRange d) +
            listSumC (fun a : Int => (symCoeff P2 d a.natAbs : Canonical) * truncatedExp ((a : Canonical) *
              α 0) N) (symRange d) *
              listSumC (fun w' => (prodWeight P2 d w' : Canonical) *
                truncatedExp (linComb w' (fun j => α j.succ)) N) (boxVecs d m) := by
          change listSumC _ ((symRange d).map (fun a => (boxVecs d m).map (IntVec.cons a))).flatten = _
          rw [listSumC_flatten, listSumC_map]
          have hmulOut : ∀ (la : List Int) (g : Int → Canonical) (c : Canonical),
              listSumC g la * c = listSumC (fun a => g a * c) la := by
            intro la g c; induction la with
            | nil => change (0 : Canonical) * c = 0; ring0
            | cons x xs ihx =>
                change (g x + listSumC g xs) * c = g x * c + listSumC (fun a => g a * c) xs
                rw [← ihx]; ring0
          rw [hmulOut, ← listSumC_add]
          apply listSumC_congr (symRange d)
          intro a _
          rw [listSumC_map, ← listSumC_mul_left, ← listSumC_add]
          apply listSumC_congr (boxVecs d m)
          intro w' _
          change (prodWeight P2 d (IntVec.cons a w') : Canonical) *
              truncatedExp ((a : Canonical) * α 0 + linComb w' (fun j => α j.succ)) N =
            (prodWeight P2 d (IntVec.cons a w') : Canonical) *
              (truncatedExp ((a : Canonical) * α 0 + linComb w' (fun j => α j.succ)) N -
                truncatedExp ((a : Canonical) * α 0) N * truncatedExp (linComb w' (fun j => α j.succ)) N) +
            (symCoeff P2 d a.natAbs : Canonical) * truncatedExp ((a : Canonical) * α 0) N *
              ((prodWeight P2 d w' : Canonical) * truncatedExp (linComb w' (fun j => α j.succ)) N)
          have hwEq : (prodWeight P2 d (IntVec.cons a w') : Canonical) =
              (symCoeff P2 d a.natAbs : Canonical) * (prodWeight P2 d w' : Canonical) := by
            change ((symCoeff P2 d a.natAbs * prodWeight P2 d w' : Int) : Canonical) = _
            rw [IntCast.intCast_mul]
          rw [hwEq]; ring0
        rw [hexpBox]
        change normSq (_ - (eval P2 (truncatedExp (α 0) N) * eval P2 (truncatedExp (-(α 0)) N)) *
            finProd (fun j : Fin m => eval P2 (truncatedExp (α j.succ) N) * eval P2 (truncatedExp (-(α j.succ)) N))) ≤
              δ ^ 2
        let S1 := listSumC (fun a : Int => (symCoeff P2 d a.natAbs : Canonical) * truncatedExp ((a : Canonical) *
          α 0) N) (symRange d)
        let S2 := listSumC (fun w' => (prodWeight P2 d w' : Canonical) *
          truncatedExp (linComb w' (fun j => α j.succ)) N) (boxVecs d m)
        let P0 := eval P2 (truncatedExp (α 0) N) * eval P2 (truncatedExp (-(α 0)) N)
        let Ptail := finProd (fun j : Fin m => eval P2 (truncatedExp (α j.succ) N) *
          eval P2 (truncatedExp (-(α j.succ)) N))
        let Esplit := listSumC (fun a => listSumC (fun w' =>
            (prodWeight P2 d (IntVec.cons a w') : Canonical) *
              (truncatedExp ((a : Canonical) * α 0 + linComb w' (fun j => α j.succ)) N -
                truncatedExp ((a : Canonical) * α 0) N * truncatedExp (linComb w' (fun j => α j.succ)) N))
            (boxVecs d m)) (symRange d)
        have hsp : (Esplit + S1 * S2) - P0 * Ptail = Esplit + (S1 - P0) * S2 + P0 * (S2 - Ptail) := by ring0
        change normSq ((Esplit + S1 * S2) - P0 * Ptail) ≤ δ ^ 2
        rw [hsp]
        have hE1 : normSq Esplit ≤ (δ / 3) ^ 2 := hN3 N (by omega0)
        have hE2 : normSq ((S1 - P0) * S2) ≤ (δ / 3) ^ 2 := by
          have hm := normSq_mul_le_sq (hN1 N (by omega0)) (hBtail N)
          have hcan : (δ / 3) / Btail * Btail = δ / 3 := by
            rw [Fraction.Field.div_eq_mul_inv_direct]
            have hre : (δ / 3) * Btail⁻¹ * Btail = (δ / 3) * (Btail⁻¹ * Btail) := by ring0
            rw [hre, Fraction.Field.inv_mul_cancel _ (pos_ne_zero hBtailPos)]; ring0
          rw [hcan] at hm; exact hm
        have hP0B : normSq P0 ≤ B0 ^ 2 := by
          unfold P0 B0
          have h1 := normSq_eval_int_le hE0ge1 P2 (truncatedExp (α 0) N) (truncatedExp_normSq_le_expBound hα0 N)
          have h2 := normSq_eval_int_le hE0ge1 P2 (truncatedExp (-(α 0)) N) (truncatedExp_normSq_le_expBound hα0neg N)
          have hle : (coeffSumAbs P2 : Rational) * E0 ^ P2.length ≤ MP0 := by
            unfold MP0
            have := Arithmetic.add_le_add_direct (Basic.le_refl ((coeffSumAbs P2 : Rational) * E0 ^ P2.length))
              (by decide +kernel : (0 : Rational) ≤ 1)
            have h0 : (coeffSumAbs P2 : Rational) * E0 ^ P2.length + 0 =
                (coeffSumAbs P2 : Rational) * E0 ^ P2.length := by
              generalize E0 ^ P2.length = ep; ring0
            rw [h0] at this; exact this
          have hnn : 0 ≤ (coeffSumAbs P2 : Rational) * E0 ^ P2.length :=
            Arithmetic.mul_nonneg_direct (natCast_nonneg _) (rat_pow_nonneg (expBound_pos K0).le _)
          exact normSq_mul_le_sq (h1.trans (Arithmetic.pow_le_pow_direct hnn hle 2))
            (h2.trans (Arithmetic.pow_le_pow_direct hnn hle 2))
        have hE3 : normSq (P0 * (S2 - Ptail)) ≤ (δ / 3) ^ 2 := by
          have hm := normSq_mul_le_sq hP0B (hN2 N (by omega0))
          have hcan : B0 * ((δ / 3) / B0) = δ / 3 := by
            rw [Fraction.Field.div_eq_mul_inv_direct]
            have hre : B0 * ((δ / 3) * B0⁻¹) = (δ / 3) * (B0 * B0⁻¹) := by ring0
            rw [hre, Fraction.Field.mul_inv_cancel _ (pos_ne_zero hB0pos)]; ring0
          rw [hcan] at hm; exact hm
        have h12 := normSq_add_le_sq_nonneg hδ3.le hδ3.le hE1 hE2
        have h123 := normSq_add_le_sq_nonneg (rat_add_nonneg hδ3.le hδ3.le) hδ3.le h12 hE3
        have hsum : δ / 3 + δ / 3 + δ / 3 = δ := by
          rw [Fraction.Field.div_eq_mul_inv_direct]
          have hre : δ * (3 : Rational)⁻¹ + δ * (3 : Rational)⁻¹ + δ * (3 : Rational)⁻¹ =
              δ * (3 * (3 : Rational)⁻¹) := by ring0
          rw [hre, Fraction.Field.mul_inv_cancel _ (by decide +kernel)]; ring0
        rw [hsum] at h123; exact h123
  -- Relate `weightedOrbitExpSum (lwBlocks P2 d m) α N` to `listSumC ... (boxVecs d m)` via `sum_lwBlocks_eq_boxVecs`!
  obtain ⟨N0, hN0⟩ := hbox α δ hδ
  refine ⟨N0, fun N hN => ?_⟩
  have hweq : weightedOrbitExpSum (lwBlocks P2 d m) α N =
      listSumC (fun w => (prodWeight P2 d w : Canonical) * truncatedExp (linComb w α) N) (boxVecs d m) := by
    rw [← sum_lwBlocks_eq_boxVecs P2 d m (fun w => truncatedExp (linComb w α) N)]
    have haux : ∀ (bs : List (Int × List (IntVec m))),
        weightedOrbitExpSum bs α N =
          listSumC (fun pair => (pair.1 : Canonical) * listSumC (fun w => truncatedExp (linComb w α) N) pair.2) bs := by
      intro bs; induction bs with
      | nil => rfl
      | cons pair rest ihr =>
          rcases pair with ⟨v, O⟩
          change (v : Canonical) * finSum (fun i : Fin O.length =>
              truncatedExp (finSum (fun r : Fin m => ((listGetFin O i).get r : Canonical) * α r)) N) +
            weightedOrbitExpSum rest α N =
            (v : Canonical) * listSumC (fun w => truncatedExp (linComb w α) N) O +
              listSumC (fun p => (p.1 : Canonical) * listSumC (fun w => truncatedExp (linComb w α) N) p.2) rest
          rw [ihr]; congr 1
          rw [listSumC_eq_finSum_listGetFin]; congr 1
          apply finSum_congr
          intro i; rw [linComb_eq_evalCast_linearForm, evalCast_linearForm]
    exact haux (lwBlocks P2 d m)
  rw [hweq]; exact hN0 N hN

/-! ## Explicit quantitative Lindemann-Weierstrass margin and master theorem -/

public section

/-- Explicit positive rational lower margin `lwMargin P Q > 0` for `|P(e^α)|` when `Q(α) = 0`
(`Q(0) ≠ 0`, `deg Q ≥ 1`). -/
@[expose] def lwMargin (P Q : List Int) : Rational :=
  let (k_lead, P_nz) := stripLeadingZeros P
  let P2 := trimTrailingZeros P_nz
  let d := P2.length - 1
  let m := Q.length - 1
  let K_Q := cauchyRadius Q
  let E_Q := expBound K_Q
  let expFactor : Rational := ((2 * E_Q)⁻¹) ^ k_lead
  if d = 0 then
    expFactor
  else
    let μ := orbitExpMargin Q m (lwBlocks P2 d m)
    let M_P2 : Rational := (coeffSumAbs P2 : Rational) * E_Q ^ P2.length + 1
    let M_all : Rational := (M_P2 * M_P2) ^ m
    (μ / (4 * M_all * M_P2)) * expFactor

/-- Squared quantitative Lindemann-Weierstrass lower margin `(lwMargin P Q)^2 > 0`. -/
@[expose] def lwMarginSq (P Q : List Int) : Rational :=
  (lwMargin P Q) ^ 2

/-- Strict positivity of `lwMargin P Q`. -/
theorem lwMargin_pos (P Q : List Int) : 0 < lwMargin P Q := by
  unfold lwMargin
  dsimp only
  let P2 := trimTrailingZeros (stripLeadingZeros P).2
  let K_Q := cauchyRadius Q
  let E_Q := expBound K_Q
  have h2Epos : 0 < 2 * E_Q := Arithmetic.mul_pos_direct (by decide +kernel) (expBound_pos K_Q)
  have hexpPos : 0 < ((2 * E_Q)⁻¹) ^ (stripLeadingZeros P).1 :=
    rat_pow_pos (Fraction.Order.Field.inv_pos_direct h2Epos) _
  by_cases hd : P2.length - 1 = 0
  · rw [ite_eq_left hd]; exact hexpPos
  · rw [ite_eq_right hd]
    have hμPos : 0 < orbitExpMargin Q (Q.length - 1) (lwBlocks P2 (P2.length - 1) (Q.length - 1)) :=
      orbitExpMargin_pos Q (Q.length - 1) _
    have hMP2pos : 0 < (coeffSumAbs P2 : Rational) * E_Q ^ P2.length + 1 := by
      have hcomm : (coeffSumAbs P2 : Rational) * E_Q ^ P2.length + 1 =
          1 + (coeffSumAbs P2 : Rational) * E_Q ^ P2.length := by generalize E_Q ^ P2.length = ep; ring0
      rw [hcomm]
      exact rat_add_pos_of_pos_of_nonneg (by decide +kernel)
        (Arithmetic.mul_nonneg_direct (natCast_nonneg _) (rat_pow_nonneg (expBound_pos K_Q).le _))
    have hMallPos : 0 < ((((coeffSumAbs P2 : Rational) * E_Q ^ P2.length + 1) *
        ((coeffSumAbs P2 : Rational) * E_Q ^ P2.length + 1)) ^ (Q.length - 1)) :=
      rat_pow_pos (Arithmetic.mul_pos_direct hMP2pos hMP2pos) _
    exact Arithmetic.mul_pos_direct
      (rat_div_pos hμPos (Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct (by decide +kernel) hMallPos) hMP2pos))
      hexpPos

/-- Strict positivity of `lwMarginSq P Q`. -/
theorem lwMarginSq_pos (P Q : List Int) : 0 < lwMarginSq P Q := by
  unfold lwMarginSq
  have h := lwMargin_pos P Q
  have hsq : (lwMargin P Q) ^ 2 = lwMargin P Q * lwMargin P Q := by ring0
  rw [hsq]; exact Arithmetic.mul_pos_direct h h

/-- Definitional equation `lwMarginSq P Q = (lwMargin P Q) ^ 2`. -/
theorem lwMarginSq_eq (P Q : List Int) : lwMarginSq P Q = (lwMargin P Q) ^ 2 := rfl

end

private def lwEta (P2 Q : List Int) (d m : Nat) : Rational :=
  let K_Q := cauchyRadius Q
  let E_Q := expBound K_Q
  let μ := orbitExpMargin Q m (lwBlocks P2 d m)
  let M_P2 : Rational := (coeffSumAbs P2 : Rational) * E_Q ^ P2.length + 1
  let M_all : Rational := (M_P2 * M_P2) ^ m
  let M_core : Rational := μ / (4 * M_all * M_P2)
  let L_P2 : Rational := polyLipBound P2 E_Q
  let L_exp : Rational := expBound (2 * K_Q)
  M_core / (L_P2 * L_exp)

attribute [local irreducible] orbitExpMargin lwBlocks in
private theorem lwEta_pos (P2 Q : List Int) (d m : Nat) : 0 < lwEta P2 Q d m := by
  unfold lwEta
  dsimp only
  let K_Q := cauchyRadius Q
  let E_Q := expBound K_Q
  have hμPos : 0 < orbitExpMargin Q m (lwBlocks P2 d m) := orbitExpMargin_pos Q m _
  have hMP2pos : 0 < (coeffSumAbs P2 : Rational) * E_Q ^ P2.length + 1 := by
    have hcomm : (coeffSumAbs P2 : Rational) * E_Q ^ P2.length + 1 =
        1 + (coeffSumAbs P2 : Rational) * E_Q ^ P2.length := by
      generalize E_Q ^ P2.length = ep; ring0
    rw [hcomm]
    exact rat_add_pos_of_pos_of_nonneg (by decide +kernel)
      (Arithmetic.mul_nonneg_direct (natCast_nonneg _) (rat_pow_nonneg (expBound_pos K_Q).le _))
  have hMallPos : 0 < ((((coeffSumAbs P2 : Rational) * E_Q ^ P2.length + 1) *
      ((coeffSumAbs P2 : Rational) * E_Q ^ P2.length + 1)) ^ m) :=
    rat_pow_pos (Arithmetic.mul_pos_direct hMP2pos hMP2pos) m
  have hMcorePos : 0 < orbitExpMargin Q m (lwBlocks P2 d m) /
      (4 * ((((coeffSumAbs P2 : Rational) * E_Q ^ P2.length + 1) *
        ((coeffSumAbs P2 : Rational) * E_Q ^ P2.length + 1)) ^ m) *
        ((coeffSumAbs P2 : Rational) * E_Q ^ P2.length + 1)) :=
    rat_div_pos hμPos
      (Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct (by decide +kernel) hMallPos) hMP2pos)
  exact rat_div_pos hMcorePos
    (Arithmetic.mul_pos_direct (polyLipBound_pos P2 (expBound_pos K_Q).le) (expBound_pos (2 * K_Q)))

public section

/-- Explicit positive rational root-proximity threshold `lwRootThreshold P Q > 0`:
whenever `normSq (eval Q z) ≤ (lwRootThreshold P Q)^2`, eventually
`lwMarginSq P Q ≤ normSq (eval P (truncatedExp z N))`. -/
def lwRootThreshold (P Q : List Int) : Rational :=
  let (_, P_nz) := stripLeadingZeros P
  let P2 := trimTrailingZeros P_nz
  let d := P2.length - 1
  let m := Q.length - 1
  if d = 0 then
    (1 : Rational) / 2
  else
    let half : Rational := (1 : Rational) / 2
    let etaHalf : Rational := ((lwEta P2 Q d m) ^ m) / 2
    if half ≤ etaHalf then half else etaHalf

attribute [local irreducible] lwEta in
/-- Strict positivity of `lwRootThreshold P Q`. -/
theorem lwRootThreshold_pos (P Q : List Int) : 0 < lwRootThreshold P Q := by
  unfold lwRootThreshold
  dsimp only
  let P2 := trimTrailingZeros (stripLeadingZeros P).2
  by_cases hd : P2.length - 1 = 0
  · rw [ite_eq_left hd]; decide +kernel
  · rw [ite_eq_right hd]
    have hEtaHalfPos : 0 < (lwEta P2 Q (P2.length - 1) (Q.length - 1) ^ (Q.length - 1)) / 2 :=
      rat_div_pos (rat_pow_pos (lwEta_pos P2 Q (P2.length - 1) (Q.length - 1)) _) (by decide +kernel)
    by_cases hcmp : (1 : Rational) / 2 ≤
        (lwEta P2 Q (P2.length - 1) (Q.length - 1) ^ (Q.length - 1)) / 2
    · rw [ite_eq_left hcmp]; decide +kernel
    · rw [ite_eq_right hcmp]; exact hEtaHalfPos

end

attribute [local irreducible] orbitExpMargin lwBlocks vietaSymInt orbitIntPoly blocksR0 lwEta in
/-- **Explicit-threshold quantitative Lindemann-Weierstrass theorem:**
for every nonzero `Q ∈ ℤ[X]` (`Q.length = m + 1`, `1 ≤ m`, `coeff Q m ≠ 0`, `coeff Q 0 ≠ 0`),
every nonzero `P ∈ ℤ[X]` (`∃ k, coeff P k ≠ 0`), and every `z : Canonical` satisfying
`normSq (eval Q z) ≤ (lwRootThreshold P Q)^2`, eventually for all `N ≥ N₀`:
`lwMarginSq P Q ≤ normSq (eval P (truncatedExp z N))`. -/
public theorem lw_root_or_exp_lower_at (P Q : List Int) (m : Nat)
    (hP : ∃ k : Nat, coeff P k ≠ 0)
    (hQlen : Q.length = m + 1) (hm1 : 1 ≤ m) (hQlead : coeff Q m ≠ 0) (hQ0 : coeff Q 0 ≠ 0) :
    ∀ z : Canonical, normSq (eval Q z) ≤ (lwRootThreshold P Q) ^ 2 →
      ∃ N0 : Nat, ∀ N : Nat, N0 ≤ N →
        lwMarginSq P Q ≤ normSq (eval P (truncatedExp z N)) := by
  let k_lead := (stripLeadingZeros P).1
  let P_nz := (stripLeadingZeros P).2
  let P2 := trimTrailingZeros P_nz
  let d := P2.length - 1
  have hPnz0 : coeff P_nz 0 ≠ 0 := stripLeadingZeros_const_ne_zero P hP
  have hP20 : coeff P2 0 ≠ 0 := by rw [coeff_trimTrailingZeros]; exact hPnz0
  have hP2ne : P2 ≠ [] := trimTrailingZeros_ne_nil_of_exists_ne_zero P_nz ⟨0, hPnz0⟩
  have hP2lead : coeff P2 d ≠ 0 := trimTrailingZeros_lead_ne_zero P_nz hP2ne
  have hP2len : P2.length = d + 1 := by
    dsimp only [d]; cases h : P2 with
    | nil => exact False.elim (hP2ne h)
    | cons _ rest => change rest.length + 1 = (rest.length + 1 - 1) + 1; omega0
  have hmEq : Q.length - 1 = m := by omega0
  let K_Q := cauchyRadius Q
  let E_Q := expBound K_Q
  have hEQpos : 0 < E_Q := expBound_pos K_Q
  have h2EQpos : 0 < 2 * E_Q := Arithmetic.mul_pos_direct (by decide +kernel) hEQpos
  have hEQge1 : (1 : Rational) ≤ E_Q := by
    have h := truncatedExp_normSq_le_expBound
      (by rw [Norm.Basic.normSq_zero]; exact Arithmetic.sq_nonneg_direct _ : normSq (0 : Canonical) ≤
        (K_Q : Rational) ^ 2) 0
    rw [truncatedExp_zero_arg 0, Norm.Basic.normSq_one] at h
    have h1 : (1 : Rational) ^ 2 = 1 := by ring0
    rw [← h1] at h
    exact rat_le_of_sq_le_sq_of_nonneg h hEQpos.le
  let expFactor : Rational := ((2 * E_Q)⁻¹) ^ k_lead
  have hexpFacPos : 0 < expFactor := rat_pow_pos (Fraction.Order.Field.inv_pos_direct h2EQpos) k_lead
  -- Helper: for any `z` with `normSq z ≤ K_Q^2`, eventually `((2 * E_Q)⁻¹)^2 ≤ normSq (truncatedExp z N)`!
  have hexpLower : ∀ z : Canonical, normSq z ≤ (K_Q : Rational) ^ 2 →
      ∃ N_inv : Nat, ∀ N : Nat, N_inv ≤ N →
        ((2 * E_Q)⁻¹) ^ 2 ≤ normSq (truncatedExp z N) := by
    intro z hz
    obtain ⟨N_inv, hNinv⟩ := exists_truncatedExp_mul_close_sq z (-z) ((1 : Rational) / 3) (by decide +kernel)
    refine ⟨N_inv, fun N hN => ?_⟩
    have h1 := hNinv N hN
    have h0 : z + -z = 0 := by ring0
    rw [h0, truncatedExp_zero_arg N] at h1
    have hprodGe : ((1 : Rational) / 2) ^ 2 ≤ normSq (truncatedExp z N * truncatedExp (-z) N) := by
      cases Basic.le_total (((1 : Rational) / 2) ^ 2) (normSq (truncatedExp z N * truncatedExp (-z) N)) with
      | inl h => exact h
      | inr hle =>
          exfalso
          have h1eq : (1 : Canonical) = truncatedExp z N * truncatedExp (-z) N -
              (truncatedExp z N * truncatedExp (-z) N - 1) := by ring0
          have h1le : normSq (1 : Canonical) ≤ ((1 : Rational) / 2 + (1 : Rational) / 3) ^ 2 := by
            rw [h1eq]; exact normSq_sub_le_of_add (by decide +kernel) (by decide +kernel) hle h1
          rw [Norm.Basic.normSq_one] at h1le
          exact rat_not_lt_of_ge h1le (by decide +kernel)
    rw [Norm.Basic.normSq_mul] at hprodGe
    have hnegB : normSq (truncatedExp (-z) N) ≤ E_Q ^ 2 := by
      apply truncatedExp_normSq_le_expBound; rw [Norm.Basic.normSq_neg]; exact hz
    have h2 := hprodGe.trans (rat_mul_le_mul_left_direct hnegB (Norm.Basic.normSq_nonneg _))
    have hEQ2pos : 0 < E_Q ^ 2 := by
      have : E_Q ^ 2 = E_Q * E_Q := by ring0
      rw [this]; exact Arithmetic.mul_pos_direct hEQpos hEQpos
    have hinv := rat_mul_le_mul_right_direct h2 (Fraction.Order.Field.inv_pos_direct hEQ2pos).le
    have hRcan : normSq (truncatedExp z N) * E_Q ^ 2 * (E_Q ^ 2)⁻¹ = normSq (truncatedExp z N) := by
      have hre : normSq (truncatedExp z N) * E_Q ^ 2 * (E_Q ^ 2)⁻¹ =
          normSq (truncatedExp z N) * (E_Q ^ 2 * (E_Q ^ 2)⁻¹) := by ring0
      rw [hre, Fraction.Field.mul_inv_cancel _ (pos_ne_zero hEQ2pos)]; ring0
    have hLcan : ((1 : Rational) / 2) ^ 2 * (E_Q ^ 2)⁻¹ = ((2 * E_Q)⁻¹) ^ 2 := by
      have hinv2E : (2 * E_Q)⁻¹ = (2 : Rational)⁻¹ * E_Q⁻¹ := by
        have h1e : (2 * E_Q) * ((2 : Rational)⁻¹ * E_Q⁻¹) = 1 := by
          have hre : ∀ a b : Rational, (a * b) * (a⁻¹ * b⁻¹) = (a * a⁻¹) * (b * b⁻¹) := fun a b => by ring0
          rw [hre, Fraction.Field.mul_inv_cancel _ (by decide +kernel),
            Fraction.Field.mul_inv_cancel _ (pos_ne_zero hEQpos)]; ring0
        have h2e := congrArg ((2 * E_Q)⁻¹ * ·) h1e
        have hL : ∀ u v : Rational, u⁻¹ * (u * v) = (u⁻¹ * u) * v := fun u v => by ring0
        rw [hL, Fraction.Field.inv_mul_cancel _ (pos_ne_zero h2EQpos)] at h2e
        have hL2 : ∀ v : Rational, 1 * v = v := fun v => by ring0
        have hR2 : ∀ u : Rational, u * 1 = u := fun u => by ring0
        rw [hL2, hR2] at h2e; exact h2e.symm
      have hinvSq : (E_Q ^ 2)⁻¹ = (E_Q⁻¹) ^ 2 := by
        have h1e : E_Q ^ 2 * (E_Q⁻¹) ^ 2 = 1 := by
          have hre : ∀ a : Rational, a ^ 2 * (a⁻¹) ^ 2 = (a * a⁻¹) * (a * a⁻¹) := fun a => by ring0
          rw [hre, Fraction.Field.mul_inv_cancel _ (pos_ne_zero hEQpos)]; ring0
        have h2e := congrArg ((E_Q ^ 2)⁻¹ * ·) h1e
        have hL : ∀ u v : Rational, u⁻¹ * (u * v) = (u⁻¹ * u) * v := fun u v => by ring0
        rw [hL, Fraction.Field.inv_mul_cancel _ (pos_ne_zero hEQ2pos)] at h2e
        have hL2 : ∀ v : Rational, 1 * v = v := fun v => by ring0
        have hR2 : ∀ u : Rational, u * 1 = u := fun u => by ring0
        rw [hL2, hR2] at h2e; exact h2e.symm
      rw [hinv2E, hinvSq, Fraction.Field.div_eq_mul_inv_direct]; ring0
    rw [hLcan, hRcan] at hinv; exact hinv
  cases Nat.decEq d 0 with
  | isTrue hd0 =>
      -- `P2 = [c0]` with `c0 ≠ 0`, so `normSq (eval P2 w) ≥ 1`!
      intro z hzQ
      have hthreshEq : lwRootThreshold P Q = (1 : Rational) / 2 := by
        unfold lwRootThreshold; dsimp only
        change (if d = 0 then (1 : Rational) / 2 else _) = (1 : Rational) / 2
        rw [ite_eq_left hd0]
      rw [hthreshEq] at hzQ
      have hzRad : normSq z ≤ (K_Q : Rational) ^ 2 :=
        normSq_le_cauchyRadius_of_eval_small Q m hQlen hQlead z hzQ
      obtain ⟨N_inv, hNinv⟩ := hexpLower z hzRad
      refine ⟨N_inv, fun N hN => ?_⟩
      have hmargin : lwMarginSq P Q = expFactor ^ 2 := by
        unfold lwMarginSq lwMargin
        dsimp only
        change (if d = 0 then expFactor else _) ^ 2 = expFactor ^ 2
        rw [ite_eq_left hd0]
      rw [hmargin, eval_stripLeadingZeros (truncatedExp z N) P, ← eval_trimTrailingZeros (truncatedExp z N) P_nz]
      rw [Norm.Basic.normSq_mul]
      have hP2ge1 : (1 : Rational) ≤ normSq (eval P2 (truncatedExp z N)) := by
        cases h : P2 with
        | nil => exact False.elim (hP2ne h)
        | cons c0 rest =>
            have hnil : rest = [] := by
              rw [h, hd0] at hP2len
              cases rest with
              | nil => rfl
              | cons _ r => exact False.elim (by change r.length + 2 = 1 at hP2len; omega0)
            subst hnil
            rw [eval_cons]
            change (1 : Rational) ≤ normSq ((c0 : Canonical) + _ * 0)
            have hz0 : ∀ x y : Canonical, x + y * 0 = x := fun x y => by ring0
            rw [hz0, normSq_intCast_eq]
            rw [h, hd0] at hP2lead
            have hc1 : (1 : Rational) ≤ (c0.natAbs : Rational) :=
              natCast_le (Data.Int.Arithmetic.natAbs_pos_of_ne_zero hP2lead)
            have hsq := Arithmetic.pow_le_pow_direct (by decide +kernel : (0 : Rational) ≤ 1) hc1 2
            have h1 : (1 : Rational) ^ 2 = 1 := by ring0
            rw [h1] at hsq; exact hsq
      have hpowGe : expFactor ^ 2 ≤ normSq ((truncatedExp z N) ^ k_lead) :=
        normSq_pow_ge_of_ge (Fraction.Order.Field.inv_pos_direct h2EQpos).le (hNinv N hN) k_lead
      have hm := Arithmetic.mul_le_mul_direct hpowGe hP2ge1 (by decide +kernel : (0 : Rational) ≤ 1)
        (Norm.Basic.normSq_nonneg _)
      have hL : expFactor ^ 2 * 1 = expFactor ^ 2 :=
        (show ∀ a : Rational, a ^ 2 * 1 = a ^ 2 from fun _ => by ring0) expFactor
      rw [hL] at hm; exact hm
  | isFalse hdne =>
      let blocks := lwBlocks P2 d m
      let μ := orbitExpMargin Q m blocks
      have hμ : 0 < μ := orbitExpMargin_pos Q m blocks
      let M_P2 : Rational := (coeffSumAbs P2 : Rational) * E_Q ^ P2.length + 1
      have hMP2ge1 : (1 : Rational) ≤ M_P2 := by
        unfold M_P2
        have h := Arithmetic.add_le_add_direct
          (Arithmetic.mul_nonneg_direct (natCast_nonneg (coeffSumAbs P2)) (rat_pow_nonneg hEQpos.le P2.length))
          (Basic.le_refl (1 : Rational))
        have h0 : (0 : Rational) + 1 = 1 := by ring0
        rw [h0] at h; exact h
      have hMP2pos : 0 < M_P2 := rat_lt_of_lt_of_le (by decide +kernel) hMP2ge1
      let M_all : Rational := (M_P2 * M_P2) ^ m
      have hMallPos : 0 < M_all := rat_pow_pos (Arithmetic.mul_pos_direct hMP2pos hMP2pos) m
      let M_core : Rational := μ / (4 * M_all * M_P2)
      have hMcorePos : 0 < M_core :=
        rat_div_pos hμ (Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct (by decide +kernel) hMallPos) hMP2pos)
      let L_P2 : Rational := polyLipBound P2 E_Q
      have hLP2pos : 0 < L_P2 := polyLipBound_pos P2 hEQpos.le
      let L_exp : Rational := expBound (2 * K_Q)
      have hLexpPos : 0 < L_exp := expBound_pos (2 * K_Q)
      -- Choose `η` so `L_P2 * L_exp * η ≤ M_core` (i.e. `η := M_core / (L_P2 * L_exp)`):
      let η : Rational := M_core / (L_P2 * L_exp)
      have hηPos : 0 < η := rat_div_pos hMcorePos (Arithmetic.mul_pos_direct hLP2pos hLexpPos)
      -- Obtain `εH` from Hermite, `εV` from Vieta on radius `K_Q`, and `α` from FTA ONCE (independent of `z`!)!
      obtain ⟨εH, hεHpos, hHerm⟩ := hermite_weighted_orbit_exp_lower Q m hQlen hm1 hQlead blocks
        (orbitClosed_lwBlocks P2 d m) (blocksKtot_lwBlocks_ne_zero Q m hQlen hm1 hQlead hQ0 P2 d hP20 hP2lead)
      have hηmHalfPos : 0 < (η ^ m) / 2 := rat_div_pos (rat_pow_pos hηPos m) (by decide +kernel)
      obtain ⟨εV, hεVpos, hVietaFac⟩ := exists_eval_close_lead_mul_finProd Q m hQlen.le
        (natCast_nonneg K_Q) hηmHalfPos
      obtain ⟨_, _, hFTA⟩ := exists_fta_approx_roots Q m hQlen hm1 hQlead
      obtain ⟨ε1, hε1pos, hε1H, hε1V⟩ := min_pos_rat hεHpos hεVpos
      obtain ⟨ε, hεpos, hε1le, hεHalf⟩ := min_pos_rat hε1pos (by decide +kernel : (0 : Rational) < (1 : Rational) / 2)
      obtain ⟨α, _, hαV, hαE⟩ := hFTA ε hεpos
      have hαV_H : ∀ k : Fin m, normSq ((coeff Q m : Canonical) * evalCast (elemSym m (k.val + 1)) α -
          (vietaSign Q m k : Canonical)) ≤ εH ^ 2 :=
        fun k => (hαV k).trans (Arithmetic.pow_le_pow_direct hεpos.le (hε1le.trans hε1H) 2)
      have hαV_V : ∀ k : Fin m, normSq ((coeff Q m : Canonical) * evalCast (elemSym m (k.val + 1)) α -
          (vietaSign Q m k : Canonical)) ≤ εV ^ 2 :=
        fun k => (hαV k).trans (Arithmetic.pow_le_pow_direct hεpos.le (hε1le.trans hε1V) 2)
      have hαE_H : ∀ r : Fin m, normSq (eval Q (α r)) ≤ εH ^ 2 :=
        fun r => (hαE r).trans (Arithmetic.pow_le_pow_direct hεpos.le (hε1le.trans hε1H) 2)
      have hαRad : ∀ r : Fin m, normSq (α r) ≤ (K_Q : Rational) ^ 2 :=
        fun r => normSq_le_cauchyRadius_of_eval_small Q m hQlen hQlead (α r)
          ((hαE r).trans (Arithmetic.pow_le_pow_direct hεpos.le hεHalf 2))
      obtain ⟨N_H, hN_H⟩ := hHerm α hαV_H hαE_H
      have hμ4pos : 0 < μ / 4 := rat_div_pos hμ (by decide +kernel)
      obtain ⟨N_lw, hN_lw⟩ := exists_lwBlocks_exp_sum_close P2 d hP2len α (μ / 4) hμ4pos
      -- `lwRootThreshold P Q = min (1 / 2) (η^m / 2)`!
      let δ_root : Rational := lwRootThreshold P Q
      have hδrootPos : 0 < δ_root := lwRootThreshold_pos P Q
      have hηDef : lwEta P2 Q d m = η := by unfold lwEta; rfl
      have hδrootEq : δ_root =
          if (1 : Rational) / 2 ≤ ((lwEta P2 Q d m) ^ m) / 2
          then (1 : Rational) / 2 else ((lwEta P2 Q d m) ^ m) / 2 := by
        unfold δ_root lwRootThreshold; dsimp only
        change (if d = 0 then _ else
          if (1 : Rational) / 2 ≤ ((lwEta P2 Q d (Q.length - 1)) ^ (Q.length - 1)) / 2
          then (1 : Rational) / 2
          else ((lwEta P2 Q d (Q.length - 1)) ^ (Q.length - 1)) / 2) = _
        rw [ite_eq_right hdne, hmEq]
      have hδrootHalf : δ_root ≤ (1 : Rational) / 2 := by
        rw [hδrootEq]
        by_cases hcmp : (1 : Rational) / 2 ≤ ((lwEta P2 Q d m) ^ m) / 2
        · rw [ite_eq_left hcmp]
        · rw [ite_eq_right hcmp]
          cases Basic.le_total ((1 : Rational) / 2) (((lwEta P2 Q d m) ^ m) / 2) with
          | inl h => exact False.elim (hcmp h)
          | inr h => exact h
      have hδrootEta : δ_root ≤ (η ^ m) / 2 := by
        rw [hδrootEq, hηDef]
        by_cases hcmp : (1 : Rational) / 2 ≤ (η ^ m) / 2
        · rw [ite_eq_left hcmp]; exact hcmp
        · rw [ite_eq_right hcmp]
      intro z hzQ
      have hzRad : normSq z ≤ (K_Q : Rational) ^ 2 :=
        normSq_le_cauchyRadius_of_eval_small Q m hQlen hQlead z
          (hzQ.trans (Arithmetic.pow_le_pow_direct hδrootPos.le hδrootHalf 2))
      obtain ⟨N_inv, hNinv⟩ := hexpLower z hzRad
      -- `z` is within `η` of some `α iStar`!
      have hfacClose := hVietaFac α hαV_V z hzRad
      have hzQeta : normSq (eval Q z) ≤ ((η ^ m) / 2) ^ 2 :=
        hzQ.trans (Arithmetic.pow_le_pow_direct hδrootPos.le hδrootEta 2)
      have hprodLe : normSq (finProd (fun r : Fin m => z - α r)) ≤ (η ^ m) ^ 2 := by
        have hleadProd : normSq ((coeff Q m : Canonical) * finProd (fun r : Fin m => z - α r)) ≤ (η ^ m) ^ 2 := by
          have hsp : (coeff Q m : Canonical) * finProd (fun r : Fin m => z - α r) =
              eval Q z - (eval Q z - (coeff Q m : Canonical) * finProd (fun r : Fin m => z - α r)) := by ring0
          rw [hsp]
          have hadd := normSq_sub_le_of_add hηmHalfPos.le hηmHalfPos.le hzQeta hfacClose
          have hsum : (η ^ m) / 2 + (η ^ m) / 2 = η ^ m := by
            rw [Fraction.Field.div_eq_mul_inv_direct]
            have hre : η ^ m * (2 : Rational)⁻¹ + η ^ m * (2 : Rational)⁻¹ =
                η ^ m * (2 * (2 : Rational)⁻¹) := by generalize η ^ m = em; ring0
            rw [hre, Fraction.Field.mul_inv_cancel _ (by decide +kernel)]; generalize η ^ m = em; ring0
          rw [hsum] at hadd; exact hadd
        rw [Norm.Basic.normSq_mul] at hleadProd
        have hleadGe1 : (1 : Rational) ≤ normSq (coeff Q m : Canonical) := by
          rw [normSq_intCast_eq]
          have hc1 : (1 : Rational) ≤ ((coeff Q m).natAbs : Rational) :=
            natCast_le (Data.Int.Arithmetic.natAbs_pos_of_ne_zero hQlead)
          have hsq := Arithmetic.pow_le_pow_direct (by decide +kernel : (0 : Rational) ≤ 1) hc1 2
          have h1 : (1 : Rational) ^ 2 = 1 := by ring0
          rw [h1] at hsq; exact hsq
        have h1 := rat_mul_le_mul_right_direct hleadGe1
          (Norm.Basic.normSq_nonneg (finProd (fun r : Fin m => z - α r)))
        have hL : (1 : Rational) * normSq (finProd (fun r : Fin m => z - α r)) =
            normSq (finProd (fun r : Fin m => z - α r)) := by ring0
        rw [hL] at h1; exact h1.trans hleadProd
      obtain ⟨iStar, hiStar⟩ := exists_factor_le_of_finProd_le hm1 (fun r : Fin m => z - α r) hηPos hprodLe
      -- Set `N0 := N_H + N_lw + N_inv`!
      refine ⟨N_H + N_lw + N_inv, fun N hN => ?_⟩
      have hmarginEq : lwMarginSq P Q = (M_core * expFactor) ^ 2 := by
        unfold lwMarginSq lwMargin
        dsimp only
        have hdEq : (trimTrailingZeros (stripLeadingZeros P).2).length - 1 = d := rfl
        change (if d = 0 then _ else
          (orbitExpMargin Q (Q.length - 1) (lwBlocks P2 d (Q.length - 1)) /
            (4 * (M_P2 * M_P2) ^ (Q.length - 1) * M_P2)) * expFactor) ^ 2 = (M_core * expFactor) ^ 2
        rw [ite_eq_right hdne, hmEq]
      rw [hmarginEq]
      cases Basic.le_total ((M_core * expFactor) ^ 2) (normSq (eval P (truncatedExp z N))) with
      | inl hge => exact hge
      | inr hle =>
          exfalso
          -- 1. Strip `k_lead` to get `normSq (eval P2 (truncatedExp z N)) ≤ M_core^2`!
          have hP2small : normSq (eval P2 (truncatedExp z N)) ≤ M_core ^ 2 := by
            rw [eval_stripLeadingZeros (truncatedExp z N) P, ← eval_trimTrailingZeros (truncatedExp z N) P_nz,
              Norm.Basic.normSq_mul] at hle
            have hpowGe : expFactor ^ 2 ≤ normSq ((truncatedExp z N) ^ k_lead) :=
              normSq_pow_ge_of_ge (Fraction.Order.Field.inv_pos_direct h2EQpos).le (hNinv N (by omega0)) k_lead
            have h1 := rat_mul_le_mul_right_direct hpowGe (Norm.Basic.normSq_nonneg (eval P2 (truncatedExp z N)))
            have h2 := h1.trans hle
            have hexp2Pos : 0 < expFactor ^ 2 := by
              have : expFactor ^ 2 = expFactor * expFactor :=
                (show ∀ a : Rational, a ^ 2 = a * a from fun _ => by ring0) expFactor
              rw [this]; exact Arithmetic.mul_pos_direct hexpFacPos hexpFacPos
            have hRcomm : (M_core * expFactor) ^ 2 = expFactor ^ 2 * M_core ^ 2 :=
              (show ∀ a b : Rational, (a * b) ^ 2 = b ^ 2 * a ^ 2 from fun _ _ => by ring0) M_core expFactor
            rw [hRcomm] at h2
            have hinv := rat_mul_le_mul_left_direct h2 (Fraction.Order.Field.inv_pos_direct hexp2Pos).le
            have hcan : ∀ a b : Rational, a ≠ 0 → a⁻¹ * (a * b) = b := fun a b ha => by
              have hre : a⁻¹ * (a * b) = (a⁻¹ * a) * b := by ring0
              rw [hre, Fraction.Field.inv_mul_cancel a ha]; ring0
            rw [hcan (expFactor ^ 2) _ (pos_ne_zero hexp2Pos), hcan (expFactor ^ 2) _ (pos_ne_zero hexp2Pos)] at hinv
            exact hinv
          -- 2. Bound `normSq (eval P2 (T_N(α iStar))) ≤ (2 * M_core)^2` via Lipschitz of `P2` + `truncatedExp`!
          have hexpDiff : normSq (truncatedExp (α iStar) N - truncatedExp z N) ≤ (L_exp * η) ^ 2 := by
            have h2K : (K_Q : Rational) + (K_Q : Rational) = ((2 * K_Q : Nat) : Rational) := by
              rw [NatCast.mul]; change (K_Q : Rational) + (K_Q : Rational) = 2 * (K_Q : Rational); ring0
            have h1 := truncatedExp_sub_normSq_le (K := 2 * K_Q)
              (by have hleK : (K_Q : Rational) ≤ ((2 * K_Q : Nat) : Rational) := natCast_le (by omega0)
                  exact (hαRad iStar).trans (Arithmetic.pow_le_pow_direct (natCast_nonneg K_Q) hleK 2))
              (by have hleK : (K_Q : Rational) ≤ ((2 * K_Q : Nat) : Rational) := natCast_le (by omega0)
                  exact hzRad.trans (Arithmetic.pow_le_pow_direct (natCast_nonneg K_Q) hleK 2)) N
            have hneg : normSq (α iStar - z) ≤ η ^ 2 := by
              have : α iStar - z = -(z - α iStar) := by ring0
              rw [this, Norm.Basic.normSq_neg]; exact hiStar
            have hm := h1.trans (rat_mul_le_mul_left_direct hneg (Arithmetic.sq_nonneg_direct L_exp))
            have hR : L_exp ^ 2 * η ^ 2 = (L_exp * η) ^ 2 :=
              (show ∀ a b : Rational, a ^ 2 * b ^ 2 = (a * b) ^ 2 from fun _ _ => by ring0) L_exp η
            rw [hR] at hm; exact hm
          have hP2diff : normSq (eval P2 (truncatedExp (α iStar) N) - eval P2 (truncatedExp z N)) ≤ M_core ^ 2 := by
            have hlip := normSq_eval_sub_le P2 hEQge1
              (truncatedExp_normSq_le_expBound (hαRad iStar) N) (truncatedExp_normSq_le_expBound hzRad N)
            have hm := hlip.trans (rat_mul_le_mul_left_direct hexpDiff (Arithmetic.sq_nonneg_direct L_P2))
            have hR : L_P2 ^ 2 * (L_exp * η) ^ 2 = (L_P2 * L_exp * η) ^ 2 :=
              (show ∀ a b c : Rational, a ^ 2 * (b * c) ^ 2 = (a * b * c) ^ 2 from fun _ _ _ => by ring0) L_P2 L_exp η
            have hcan : L_P2 * L_exp * η = M_core := by
              unfold η
              rw [Fraction.Field.div_eq_mul_inv_direct]
              have hre : L_P2 * L_exp * (M_core * (L_P2 * L_exp)⁻¹) =
                  M_core * ((L_P2 * L_exp) * (L_P2 * L_exp)⁻¹) :=
                (show ∀ a b c : Rational, a * b * (c * (a * b)⁻¹) = c * ((a * b) * (a * b)⁻¹) from
                  fun _ _ _ => by ring0) L_P2 L_exp M_core
              rw [hre, Fraction.Field.mul_inv_cancel _ (pos_ne_zero (Arithmetic.mul_pos_direct hLP2pos hLexpPos))]
              exact (show ∀ a : Rational, a * 1 = a from fun _ => by ring0) M_core
            rw [hR, hcan] at hm; exact hm
          have hP2star : normSq (eval P2 (truncatedExp (α iStar) N)) ≤ (2 * M_core) ^ 2 := by
            have hsp : eval P2 (truncatedExp (α iStar) N) =
                (eval P2 (truncatedExp (α iStar) N) - eval P2 (truncatedExp z N)) +
                eval P2 (truncatedExp z N) := by ring0
            rw [hsp]
            have hadd := normSq_add_le_sq_nonneg hMcorePos.le hMcorePos.le hP2diff hP2small
            have h2 : M_core + M_core = 2 * M_core :=
              (show ∀ a : Rational, a + a = 2 * a from fun _ => by ring0) M_core
            rw [h2] at hadd; exact hadd
          -- 3. Bound every factor `eval P2 (T_N(α r)) * eval P2 (T_N(-α r))` by `(M_P2 * M_P2)^2`,
          --    and factor `iStar` by `(2 * M_core * M_P2)^2`!
          have hP2all : ∀ r : Fin m,
              normSq (eval P2 (truncatedExp (α r) N)) ≤ M_P2 ^ 2 ∧
              normSq (eval P2 (truncatedExp (-(α r)) N)) ≤ M_P2 ^ 2 := by
            intro r
            have hle : (coeffSumAbs P2 : Rational) * E_Q ^ P2.length ≤ M_P2 := by
              unfold M_P2
              have := Arithmetic.add_le_add_direct (Basic.le_refl ((coeffSumAbs P2 : Rational) * E_Q ^ P2.length))
                (by decide +kernel : (0 : Rational) ≤ 1)
              have h0 : (coeffSumAbs P2 : Rational) * E_Q ^ P2.length + 0 =
                  (coeffSumAbs P2 : Rational) * E_Q ^ P2.length := by
                generalize E_Q ^ P2.length = ep; ring0
              rw [h0] at this; exact this
            have hnn : 0 ≤ (coeffSumAbs P2 : Rational) * E_Q ^ P2.length :=
              Arithmetic.mul_nonneg_direct (natCast_nonneg _) (rat_pow_nonneg hEQpos.le _)
            constructor
            · exact (normSq_eval_int_le hEQge1 P2 (truncatedExp (α r) N) (truncatedExp_normSq_le_expBound (hαRad r)
              N)).trans
                (Arithmetic.pow_le_pow_direct hnn hle 2)
            · exact (normSq_eval_int_le hEQge1 P2 (truncatedExp (-(α r)) N)
                (truncatedExp_normSq_le_expBound (by rw [Norm.Basic.normSq_neg]; exact hαRad r) N)).trans
                (Arithmetic.pow_le_pow_direct hnn hle 2)
          have hfacStar : normSq (eval P2 (truncatedExp (α iStar) N) * eval P2 (truncatedExp (-(α iStar)) N)) ≤
              (2 * M_core * M_P2) ^ 2 :=
            normSq_mul_le_sq hP2star (hP2all iStar).2
          have hfacAll : ∀ r : Fin m,
              normSq (eval P2 (truncatedExp (α r) N) * eval P2 (truncatedExp (-(α r)) N)) ≤ (M_P2 * M_P2) ^ 2 :=
            fun r => normSq_mul_le_sq (hP2all r).1 (hP2all r).2
          have hMP2sqGe1 : (1 : Rational) ≤ M_P2 * M_P2 := by
            have hm := Arithmetic.mul_le_mul_direct hMP2ge1 hMP2ge1 (by decide +kernel : (0 : Rational) ≤ 1)
              ((by decide +kernel : (0 : Rational) ≤ 1).trans hMP2ge1)
            have h1 : (1 : Rational) * 1 = 1 := by ring0
            rw [h1] at hm; exact hm
          have hProdUpper : normSq (finProd (fun r : Fin m =>
              eval P2 (truncatedExp (α r) N) * eval P2 (truncatedExp (-(α r)) N))) ≤ (μ / 2) ^ 2 := by
            have h1 := normSq_finProd_le_distinguished
              (fun r : Fin m => eval P2 (truncatedExp (α r) N) * eval P2 (truncatedExp (-(α r)) N))
              iStar (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide +kernel) hMcorePos.le)
                hMP2pos.le)
              hMP2sqGe1 hfacStar hfacAll
            have hcan : (2 * M_core * M_P2) * M_all = μ / 2 := by
              unfold M_core
              rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
              have h4M : 4 * M_all * M_P2 = 2 * (2 * M_all * M_P2) :=
                (show ∀ a b : Rational, 4 * a * b = 2 * (2 * a * b) from fun _ _ => by ring0) M_all M_P2
              have hinv : (4 * M_all * M_P2)⁻¹ = (2 : Rational)⁻¹ * (2 * M_all * M_P2)⁻¹ := by
                have h2MPos : 0 < 2 * M_all * M_P2 :=
                  Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct (by decide +kernel) hMallPos) hMP2pos
                have h1e : (4 * M_all * M_P2) * ((2 : Rational)⁻¹ * (2 * M_all * M_P2)⁻¹) = 1 := by
                  rw [h4M]
                  have hre : ∀ a b : Rational, (a * b) * (a⁻¹ * b⁻¹) = (a * a⁻¹) * (b * b⁻¹) := fun a b => by ring0
                  rw [hre, Fraction.Field.mul_inv_cancel _ (by decide +kernel),
                    Fraction.Field.mul_inv_cancel _ (pos_ne_zero h2MPos)]; ring0
                have h2e := congrArg ((4 * M_all * M_P2)⁻¹ * ·) h1e
                have hL : ∀ u v : Rational, u⁻¹ * (u * v) = (u⁻¹ * u) * v := fun u v => by ring0
                rw [hL, Fraction.Field.inv_mul_cancel _
                  (pos_ne_zero (Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct (by decide +kernel) hMallPos)
                    hMP2pos))] at h2e
                have hL2 : ∀ v : Rational, 1 * v = v := fun v => by ring0
                have hR2 : ∀ u : Rational, u * 1 = u := fun u => by ring0
                rw [hL2, hR2] at h2e; exact h2e.symm
              rw [hinv]
              have hre : 2 * (μ * ((2 : Rational)⁻¹ * (2 * M_all * M_P2)⁻¹)) * M_P2 * M_all =
                  μ * (2 : Rational)⁻¹ * ((2 * M_all * M_P2) * (2 * M_all * M_P2)⁻¹) :=
                (show ∀ m_ a b : Rational,
                    2 * (m_ * ((2 : Rational)⁻¹ * (2 * a * b)⁻¹)) * b * a =
                    m_ * (2 : Rational)⁻¹ * ((2 * a * b) * (2 * a * b)⁻¹) from
                  fun _ _ _ => by ring0) μ M_all M_P2
              rw [hre, Fraction.Field.mul_inv_cancel _
                (pos_ne_zero (Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct (by decide +kernel) hMallPos)
                  hMP2pos))]
              exact (show ∀ a : Rational, a * 1 = a from fun _ => by ring0) (μ * (2 : Rational)⁻¹)
            rw [show (M_P2 * M_P2) ^ m = M_all from rfl, hcan] at h1; exact h1
          -- 4. Combine with `hN_lw`: `normSq (weightedOrbitExpSum blocks α N) ≤ (3 * μ / 4)^2 < μ^2`, contradicting
          -- `hN_H`!
          have hOrbitUpper : normSq (weightedOrbitExpSum blocks α N) ≤ (3 * μ / 4) ^ 2 := by
            have hsp : weightedOrbitExpSum blocks α N =
                finProd (fun r : Fin m => eval P2 (truncatedExp (α r) N) * eval P2 (truncatedExp (-(α r)) N)) +
                (weightedOrbitExpSum blocks α N -
                  finProd (fun r : Fin m => eval P2 (truncatedExp (α r) N) * eval P2 (truncatedExp (-(α r)) N))) := by
                    ring0
            rw [hsp]
            have hadd := normSq_add_le_sq_nonneg (rat_div_pos hμ (by decide +kernel)).le hμ4pos.le
              hProdUpper (hN_lw N (by omega0))
            have hsum : μ / 2 + μ / 4 = 3 * μ / 4 := by
              rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
                Fraction.Field.div_eq_mul_inv_direct]
              have hc : (2 : Rational)⁻¹ + (4 : Rational)⁻¹ = 3 * (4 : Rational)⁻¹ := by decide +kernel
              have hre : μ * (2 : Rational)⁻¹ + μ * (4 : Rational)⁻¹ = ((2 : Rational)⁻¹ + (4 : Rational)⁻¹) * μ := by
                ring0
              rw [hre, hc]; ring0
            rw [hsum] at hadd; exact hadd
          have hOrbitLower : μ ^ 2 ≤ normSq (weightedOrbitExpSum blocks α N) := hN_H N (by omega0)
          have hlt : (3 * μ / 4) ^ 2 < μ ^ 2 := by
            have h34 : 3 * μ / 4 < μ := by
              rw [Fraction.Field.div_eq_mul_inv_direct]
              have hre : 3 * μ * (4 : Rational)⁻¹ = (3 * (4 : Rational)⁻¹) * μ := by ring0
              have h1 : μ = 1 * μ := by ring0
              rw [hre]; conv_rhs => rw [h1]
              exact Arithmetic.mul_lt_mul_of_pos_right_direct
                (by decide +kernel : (3 : Rational) * (4 : Rational)⁻¹ < 1) hμ
            have h34nn : 0 ≤ 3 * μ / 4 :=
              (rat_div_pos (Arithmetic.mul_pos_direct (by decide +kernel) hμ) (by decide +kernel)).le
            have hm1 := Arithmetic.mul_lt_mul_of_pos_right_direct h34 hμ
            have hm2 := rat_mul_le_mul_left_direct h34.le h34nn
            have hL : (3 * μ / 4) * (3 * μ / 4) = (3 * μ / 4) ^ 2 := by ring0
            have hR : μ * μ = μ ^ 2 := by ring0
            rw [hL] at hm2; rw [hR] at hm1
            exact rat_lt_of_le_of_lt hm2 hm1
          exact rat_not_lt_of_ge (hOrbitLower.trans hOrbitUpper) hlt

/-- **Master quantitative Lindemann-Weierstrass theorem (existential threshold form):**
for every nonzero `Q ∈ ℤ[X]` (`Q.length = m + 1`, `1 ≤ m`, `coeff Q m ≠ 0`, `coeff Q 0 ≠ 0`) and
every nonzero `P ∈ ℤ[X]` (`∃ k, coeff P k ≠ 0`), there exists `δ_root > 0` (namely
`lwRootThreshold P Q`) such that for EVERY `z : Canonical` with `normSq (eval Q z) ≤ δ_root^2`,
eventually for all `N ≥ N₀`, `lwMarginSq P Q ≤ normSq (eval P (truncatedExp z N))`. -/
public theorem lw_root_or_exp_lower (P Q : List Int) (m : Nat)
    (hP : ∃ k : Nat, coeff P k ≠ 0)
    (hQlen : Q.length = m + 1) (hm1 : 1 ≤ m) (hQlead : coeff Q m ≠ 0) (hQ0 : coeff Q 0 ≠ 0) :
    ∃ δ_root : Rational, 0 < δ_root ∧
      ∀ z : Canonical, normSq (eval Q z) ≤ δ_root ^ 2 →
        ∃ N0 : Nat, ∀ N : Nat, N0 ≤ N →
          lwMarginSq P Q ≤ normSq (eval P (truncatedExp z N)) :=
  ⟨lwRootThreshold P Q, lwRootThreshold_pos P Q,
    lw_root_or_exp_lower_at P Q m hP hQlen hm1 hQlead hQ0⟩

/-! ## Bridge to `Progressive.Range.Coherent.exp` and `Division.Prepared` -/

private def localExpGeom (input : Named) (domain : UnitDisk input) : GeometricApproximation where
  sample := Progressive.Local.Name.domainSample input domain
  errorScale := Progressive.Local.Budget.errorScale
  errorScale_nonneg := Progressive.Local.Budget.errorScale_nonneg
  later_close := Progressive.Local.Name.sample_later_close domain
  centerBound := 10
  centerBound_nonneg := by decide +kernel
  sample_bounded := Progressive.Local.Name.sample_bounded domain

private def localExp_agrees (input : Named) (domain : UnitDisk input) :
    NamedEquivalent (Progressive.Local.Name.named input domain)
      (localExpGeom input domain).toApproximation.toNamed :=
  Sequence.Name.Equivalence.approximationEquivalent_toNamed
    (Sequence.Equivalence.approximationEquivalentOfSamplesEq
      (Progressive.Local.Name.approximation input domain)
      (localExpGeom input domain).toApproximation (fun _ => rfl))

private def squareIterateGeom : Nat → GeometricApproximation → GeometricApproximation
  | 0, g => g
  | k + 1, g =>
      let prev := squareIterateGeom k g
      prev.mul prev

private theorem squareIterateGeom_sample (g : GeometricApproximation) (n : Nat) :
    ∀ k : Nat, (squareIterateGeom k g).sample n = (g.sample n) ^ (2 ^ k)
  | 0 => by
      change g.sample n = (g.sample n) ^ 1
      rw [pow_succ, pow_zero]; ring0
  | k + 1 => by
      change (squareIterateGeom k g).sample n * (squareIterateGeom k g).sample n = (g.sample n) ^ (2 ^ (k + 1))
      rw [squareIterateGeom_sample g n k]
      have h2k : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega0
      rw [h2k]
      have hpowAdd : ∀ (z : Canonical) (a b : Nat), z ^ (a + b) = z ^ a * z ^ b := by
        intro z a b; induction b with
        | zero => rw [Nat.add_zero, pow_zero]; ring0
        | succ b ihb => rw [Nat.add_succ, pow_succ, pow_succ, ihb]; ring0
      rw [hpowAdd]

private def squareIterate_agrees (u : CoherentNamed) (g : GeometricApproximation)
    (hu : NamedEquivalent u.name g.toApproximation.toNamed) :
    ∀ k : Nat,
      NamedEquivalent (Arithmetic.Power.squareIterate k u.name)
        (squareIterateGeom k g).toApproximation.toNamed
  | 0 => hu
  | k + 1 => by
      let prevC : CoherentNamed :=
        { name := Arithmetic.Power.squareIterate k u.name
          coherent := Arithmetic.Power.Coherent.squareIterateCoherent k u.name u.coherent }
      have ih := squareIterate_agrees u g hu k
      exact CoherentEvaluation.mul_agrees prevC prevC (squareIterateGeom k g) (squareIterateGeom k g) ih ih

private theorem rat_add_lt_add_of_lt_of_le {a b c d : Rational} (h1 : a < b) (h2 : c ≤ d) :
    a + c < b + d :=
  rat_lt_of_lt_of_le (Arithmetic.add_lt_add_right_direct h1 c) (Arithmetic.add_le_add_direct (Basic.le_refl b) h2)

public section

attribute [local irreducible] lwMargin lwMarginSq orbitExpMargin lwBlocks in
/-- **Certified `Division.Prepared` witness for `P(Progressive.Range.Coherent.exp α.name)`:**
for every nonzero `Q ∈ ℤ[X]` (`Q.length = m + 1`, `1 ≤ m`, `coeff Q m ≠ 0`, `coeff Q 0 ≠ 0`),
every nonzero `P ∈ ℤ[X]` (`∃ k, coeff P k ≠ 0`), and every `α : CoherentNamed` annihilated by `Q`
(`NamedEquivalent (Horner.polynomialEval (toDenseGaussian Q) α).name (Named.exact 0)`),
`P(exp α)` is constructively prepared for division. -/
def prepared_poly_exp_algebraic (P Q : List Int) (m : Nat)
    (hP : ∃ k : Nat, coeff P k ≠ 0)
    (hQlen : Q.length = m + 1) (hm1 : 1 ≤ m) (hQlead : coeff Q m ≠ 0) (hQ0 : coeff Q 0 ≠ 0)
    (α : CoherentNamed)
    (hQzero : NamedEquivalent (Horner.polynomialEval (toDenseGaussian Q) α).name (Named.exact 0)) :
    Division.Prepared (Horner.polynomialEval (toDenseGaussian P) (Progressive.Range.Coherent.exp α.name)) := by
  let k := DyadicReduction.rangeExponent α.name
  let uName := DyadicReduction.scaledInput α.name
  let uDom := DyadicReduction.scaledDomain α.name
  let localC : CoherentNamed :=
    { name := Progressive.Local.Name.named uName uDom
      coherent := Progressive.Local.Coherent.localExpCoherent uName uDom }
  let gLocal := localExpGeom uName uDom
  let gExp := squareIterateGeom k gLocal
  have hExpAgrees : NamedEquivalent (Progressive.Range.Coherent.exp α.name).name gExp.toApproximation.toNamed :=
    squareIterate_agrees localC gLocal (localExp_agrees uName uDom) k
  let poly := toDenseGaussian P
  let evalGeom := Evaluation.evaluate poly gExp
  let margin : Rational := lwMarginSq P Q / 64
  have hmarginPos : 0 < margin :=
    Field.div_pos_direct (lwMarginSq_pos P Q) (by decide +kernel)
  have hprepGeom : Division.Prepared (CoherentNamed.ofApproximation evalGeom.toApproximation) :=
    prepared_of_geometric_eventually_apart evalGeom margin hmarginPos (by
      -- Show that for large `stage`, `16 * margin = lwMarginSq P Q / 4 ≤ normSq (eval P ((truncatedExp w_s (s +
      -- 1))^(2^k)))`!
      obtain ⟨δ_root, hδrootPos, hLW⟩ := lw_root_or_exp_lower P Q m hP hQlen hm1 hQlead hQ0
      -- `z_s := ((2^k : Nat) : Canonical) * w_s` where `w_s := Exp.inputSample uName s`!
      -- Show `z_s` is operationally close to `Exp.inputSample α.name s`!
      let scale2k : Canonical := ((2 ^ k : Nat) : Canonical)
      have hscaleAgrees : NamedEquivalent (Named.mul (Named.exact scale2k) uName) α.name := by
        -- Use `CoherentEvaluation.mul_agrees` + `exact_agrees` + `named_agrees`!
        let gα := GeometricApproximation.ofNamed α.name
        let gInv := GeometricApproximation.exact (DyadicReduction.inverseDyadic α.name)
        let g2k := GeometricApproximation.exact scale2k
        let uCoherent : CoherentNamed :=
          CoherentNamed.mul (CoherentNamed.Coherence.exact (DyadicReduction.inverseDyadic α.name)) α
        have huAg : NamedEquivalent uName (gInv.mul gα).toApproximation.toNamed :=
          CoherentEvaluation.mul_agrees (CoherentNamed.Coherence.exact (DyadicReduction.inverseDyadic α.name)) α
            gInv gα (CoherentEvaluation.exact_agrees _) (CoherentEvaluation.named_agrees α)
        have h2uAg : NamedEquivalent (Named.mul (Named.exact scale2k) uName)
            (g2k.mul (gInv.mul gα)).toApproximation.toNamed :=
          CoherentEvaluation.mul_agrees (CoherentNamed.Coherence.exact scale2k) uCoherent
            g2k (gInv.mul gα) (CoherentEvaluation.exact_agrees scale2k) huAg
        have hsamplesEq : ∀ n : Nat, (g2k.mul (gInv.mul gα)).sample n = gα.sample n := by
          intro n
          change scale2k * (DyadicReduction.inverseDyadic α.name * gα.sample n) = gα.sample n
          have hprod1 : scale2k * DyadicReduction.inverseDyadic α.name = 1 := by
            have h2kEq : scale2k = ⟨DyadicReduction.dyadicDenominator α.name, 0⟩ := by
              unfold scale2k DyadicReduction.dyadicDenominator
              have hnatC : ∀ t : Nat, ((t : Nat) : Canonical) = ⟨(t : Rational), 0⟩ := by
                intro t; induction t with
                | zero => rfl
                | succ t iht =>
                    rw [Nat.cast_succ, Nat.cast_succ, iht]
                    apply Basic.Canonical.ext
                    · rw [Basic.add_re, Basic.one_re]
                    · rw [Basic.add_im, Basic.one_im]; ring0
              rw [hnatC (2 ^ k)]
              congr 1
              have h2pow : ∀ t : Nat, ((2 ^ t : Nat) : Rational) = (2 : Rational) ^ t := by
                intro t; induction t with
                | zero => rw [pow_zero]; rfl
                | succ t iht => rw [Nat.pow_succ, NatCast.mul, pow_succ, iht]; rfl
              exact h2pow k
            rw [h2kEq]
            unfold DyadicReduction.inverseDyadic
            apply Basic.Canonical.ext
            · change DyadicReduction.dyadicDenominator α.name * (1 / DyadicReduction.dyadicDenominator α.name) -
              0 * 0 = 1
              rw [Fraction.Field.div_eq_mul_inv_direct]
              have hre : DyadicReduction.dyadicDenominator α.name * (1 *
                (DyadicReduction.dyadicDenominator α.name)⁻¹) - 0 * 0 =
                  DyadicReduction.dyadicDenominator α.name * (DyadicReduction.dyadicDenominator α.name)⁻¹ :=
                (show ∀ a : Rational, a * (1 * a⁻¹) - 0 * 0 = a * a⁻¹ from fun _ => by ring0) _
              rw [hre, Fraction.Field.mul_inv_cancel _ (pos_ne_zero (DyadicReduction.dyadicDenominator_pos α.name))]
            · change DyadicReduction.dyadicDenominator α.name * 0 +
              0 * (1 / DyadicReduction.dyadicDenominator α.name) = 0
              exact (show ∀ a b : Rational, a * 0 + 0 * b = 0 from fun _ _ => by ring0) _ _
          have hre : scale2k * (DyadicReduction.inverseDyadic α.name * gα.sample n) =
              (scale2k * DyadicReduction.inverseDyadic α.name) * gα.sample n :=
            (show ∀ a b c : Canonical, a * (b * c) = (a * b) * c from fun _ _ _ => by ring0) _ _ _
          rw [hre, hprod1]
          exact (show ∀ c : Canonical, 1 * c = c from fun _ => by ring0) _
        exact h2uAg.trans
          ((Sequence.Name.Equivalence.approximationEquivalent_toNamed
            (Sequence.Equivalence.approximationEquivalentOfSamplesEq
              (g2k.mul (gInv.mul gα)).toApproximation gα.toApproximation hsamplesEq)).trans
            (CoherentEvaluation.named_agrees α).symm)
      -- Therefore `Horner.polynomialEval (toDenseGaussian Q) (scale2k * uName) ~ 0`!
      let scale2kU : CoherentNamed :=
        CoherentNamed.mul (CoherentNamed.Coherence.exact scale2k)
          (CoherentNamed.mul (CoherentNamed.Coherence.exact (DyadicReduction.inverseDyadic α.name)) α)
      let gU := GeometricApproximation.ofNamed uName
      let gZ := (GeometricApproximation.exact scale2k).mul gU
      have hgZAg : NamedEquivalent α.name gZ.toApproximation.toNamed := by
        have h1 : NamedEquivalent scale2kU.name gZ.toApproximation.toNamed :=
          CoherentEvaluation.mul_agrees (CoherentNamed.Coherence.exact scale2k)
            (CoherentNamed.mul (CoherentNamed.Coherence.exact (DyadicReduction.inverseDyadic α.name)) α)
            (GeometricApproximation.exact scale2k) gU
            (CoherentEvaluation.exact_agrees scale2k)
            (CoherentEvaluation.named_agrees
              (CoherentNamed.mul (CoherentNamed.Coherence.exact (DyadicReduction.inverseDyadic α.name)) α))
        exact hscaleAgrees.symm.trans h1
      -- So `Evaluation.evaluate (toDenseGaussian Q) gZ ~ 0`, meaning `normSq (eval Q (scale2k * w_s)) → 0`!
      let evalQZ := Evaluation.evaluate (toDenseGaussian Q) gZ
      have hevalQZ0 : NamedEquivalent evalQZ.toApproximation.toNamed (Named.exact 0) :=
        (CoherentEvaluation.evaluate_agrees (toDenseGaussian Q) α gZ hgZAg).symm.trans hQzero
      have heqAppQZ : Equivalent evalQZ.toApproximation (Name.Sampling.approximation (Named.exact 0)) :=
        (Equivalent.toNamed_sampling evalQZ.toApproximation).symm.trans hevalQZ0
      have hδ2Pos : 0 < δ_root ^ 2 := by
        have : δ_root ^ 2 = δ_root * δ_root := by ring0
        rw [this]; exact Arithmetic.mul_pos_direct hδrootPos hδrootPos
      let cmpQZ := heqAppQZ.compare 0 0 (δ_root ^ 2) hδ2Pos
      -- Pick ONE fixed `s0 := cmpQZ.leftIndex` where `z0 := scale2k * w_{s0}` satisfies `normSq (eval Q z0) ≤
      -- δ_root^2`!
      -- Wait: `w_s` varies with `s`! By `hLW` applied to ONE fixed `z0 := scale2k * w_{s0}` AND continuity of `eval P
      -- (T_N(·))`
      -- as `s` increases (`w_s` is Cauchy at rate `quarterRadius 4 s`), we get a uniform lower bound for ALL `s ≥ s1`!
      -- Let `K_Q := cauchyRadius Q`, `E_Q := expBound K_Q`, `L_P := polyLipBound P (expBound (2^k))`!
      -- Check: `normSq (w_s) ≤ 1` (by `uDom`!) so `normSq (T_{s+1}(w_s)) ≤ 10`, and `normSq (T_{s+1}(w_s)^(2^k)) ≤
      -- 10^(2^k)`!
      let M_lw : Rational := lwMargin P Q
      have hMlwPos : 0 < M_lw := lwMargin_pos P Q
      let B_base : Rational := (10 : Rational) ^ (2 ^ k) + expBound (2 ^ k)
      have hBbaseGe1 : (1 : Rational) ≤ B_base := by
        unfold B_base
        have h1 : (1 : Rational) ≤ (10 : Rational) ^ (2 ^ k) := rat_pow_ge_one (by decide +kernel) (2 ^ k)
        have h2 := Arithmetic.add_le_add_direct h1 (expBound_pos (2 ^ k)).le
        have h0 : (1 : Rational) + 0 = 1 := by ring0
        rw [h0] at h2; exact h2
      have hBbasePos : 0 < B_base := rat_lt_of_lt_of_le (by decide +kernel) hBbaseGe1
      let L_P : Rational := polyLipBound P B_base
      have hLPpos : 0 < L_P := polyLipBound_pos P hBbasePos.le
      -- Choose `s_cauchy` large enough that `normSq (w_s - w_{s_cauchy}) ≤ ((M_lw / 4) / (L_P * (2^k) * expBound (2^k)
      -- * ...))^2`!
      -- EVEN SIMPLER: `gExp` is ALREADY a `GeometricApproximation`!
      -- So `evalGeom := Evaluation.evaluate poly gExp` is ALREADY a `GeometricApproximation`!
      -- ITS samples `evalGeom.sample s` are Cauchy at rate `quarterRadius evalGeom.errorScale s`!!
      -- WAIT A SECOND!! STOP AND APPLAUD THAT!!
      -- If `evalGeom` is Cauchy AND for EVERY `s1`, there exists `s ≥ s1` (or `∀ s ≥ s0`, wait: `evalGeom.sample s`
      -- converges to `eval P ((T_{s+1}(w_s))^(2^k))`),
      -- let's just pick ONE `s0 ≥ cmpQZ.leftIndex` large enough that:
      --   (1) `evalGeom.later_close` says `∀ s ≥ s0, normSq (evalGeom.sample s - evalGeom.sample s0) ≤ (M_lw / 4)^2`!
      --   WAIT — NO! Even better: pick `s_far` large enough that `normSq (w_{s_far} - w_s) ≤ δ_w^2` for all `s ≥
      --   s_far`,
      --   AND then at `z0 := scale2k * w_{s_far}`:
      --   `hLW z0` gives `N0` such that `∀ N ≥ N0, M_lw^2 ≤ normSq (eval P (truncatedExp z0 N))`!
      --   AND `exists_truncatedExp_natPow_close (w_{s_far}) (2^k)` gives `N1` such that
      --   `∀ N ≥ N1, normSq ((truncatedExp w_{s_far} N)^(2^k) - truncatedExp z0 N) ≤ ((M_lw / 4) / L_P)^2`!
      --   Take `s := s_far + N0 + N1`! At that SINGLE stage `s`:
      --   - `evalGeom.sample s = eval P ((truncatedExp w_s (s + 1))^(2^k))`
      --   - `normSq (w_s - w_{s_far}) ≤ δ_w^2` -> `normSq (T_{s+1}(w_s)^(2^k) - T_{s+1}(w_{s_far})^(2^k)) ≤ ((M_lw / 4)
      --   / L_P)^2`
      --   - `normSq (T_{s+1}(w_{s_far})^(2^k) - T_{s+1}(z0)) ≤ ((M_lw / 4) / L_P)^2`
      --   - Hence `normSq (eval P (T_{s+1}(w_s)^(2^k)) - eval P (T_{s+1}(z0))) ≤ (M_lw / 2)^2`!
      --   - Wait: `M_lw - M_lw / 2 = M_lw / 2`, AND `evalGeom.sample` is Cauchy from `s_far`, so EVERY `t ≥ s`
      --   satisfies
      --     `normSq (evalGeom.sample t - evalGeom.sample s) ≤ (M_lw / 4)^2`?
      --   HOLD ON! If `s_far` is ALSO chosen so `quarterRadius evalGeom.errorScale s_far ≤ (M_lw / 8)^2`, then:
      --   - At `s := s_far + N0 + N1`: `normSq (evalGeom.sample s) ≥ (5 * M_lw / 8)^2`!
      --   - For EVERY `t ≥ s ≥ s_far`: `normSq (evalGeom.sample t - evalGeom.sample s) ≤ quarterRadius
      --   evalGeom.errorScale s_far ≤ (M_lw / 8)^2`!
      --   - Therefore for EVERY `t ≥ s`: `normSq (evalGeom.sample t) ≥ (M_lw / 2)^2 = lwMarginSq P Q / 4 = 16 *
      --   margin`!!
      let δ_lip : Rational := (M_lw / 6) / L_P
      have hMlw6Pos : 0 < M_lw / 6 := rat_div_pos hMlwPos (by decide +kernel)
      have hδlipPos : 0 < δ_lip := rat_div_pos hMlw6Pos hLPpos
      -- Bound `(u^(2^k) - v^(2^k))` for `normSq u, normSq v ≤ 10` (`10 ≤ 4^2` -> `R = 4`):
      -- `normSq (u^(2^k) - v^(2^k)) ≤ ((2^k : Rational) * 4^(2^k))^2 * normSq (u - v)`,
      -- and `normSq (T_{s+1}(w_s) - T_{s+1}(w_{s_far})) ≤ 16 * normSq (w_s - w_{s_far})` (by
      -- `Horner.Sample.sample_input_close`!)!
      let C_pow : Rational := ((2 ^ k : Nat) : Rational) * (4 : Rational) ^ (2 ^ k) * 4
      have hCpowPos : 0 < C_pow := Arithmetic.mul_pos_direct
        (Arithmetic.mul_pos_direct (natCast_pos (Nat.pow_pos (by decide : 0 < 2))) (rat_pow_pos (by decide +kernel) _))
        (by decide +kernel)
      let δ_w : Rational := δ_lip / C_pow
      have hδwPos : 0 < δ_w := rat_div_pos hδlipPos hCpowPos
      -- Find `s_w` so `quarterRadius 4 s_w < δ_w^2`, and `s_g` so `quarterRadius evalGeom.errorScale s_g < (M_lw /
      -- 6)^2`!
      have hδwSqPos : 0 < δ_w ^ 2 := by
        have : δ_w ^ 2 = δ_w * δ_w := (show ∀ a : Rational, a ^ 2 = a * a from fun _ => by ring0) δ_w
        rw [this]; exact Arithmetic.mul_pos_direct hδwPos hδwPos
      have hMlw6SqPos : 0 < (M_lw / 6) ^ 2 := by
        have : (M_lw / 6) ^ 2 = (M_lw / 6) * (M_lw / 6) := by ring0
        rw [this]; exact Arithmetic.mul_pos_direct hMlw6Pos hMlw6Pos
      let s_w := Geometric.Search.firstQuarterBelow 4 0 (δ_w ^ 2)
      let s_g := Geometric.Search.firstQuarterBelow evalGeom.errorScale 0 ((M_lw / 6) ^ 2)
      obtain ⟨s_far, hsFar1, hsFar2, hsFar3⟩ :
          ∃ s_far : Nat, cmpQZ.leftIndex ≤ s_far ∧ s_w ≤ s_far ∧ s_g ≤ s_far :=
        ⟨cmpQZ.leftIndex + s_w + s_g, by omega0, by omega0, by omega0⟩
      -- Evaluate `Q` at `z0 := scale2k * w_{s_far}`:
      let w0 : Canonical := Name.Sampling.Exp.inputSample uName s_far
      let z0 : Canonical := scale2k * w0
      have hz0Q : normSq (eval Q z0) ≤ δ_root ^ 2 := by
        have hcl := cmpQZ.close hsFar1 (Nat.le_refl cmpQZ.rightIndex)
        have hright : (Name.Sampling.approximation (Named.exact 0)).sample cmpQZ.rightIndex = 0 :=
          Process.Sampling.witnessAt_possible_start (Named.exact 0).process (Named.exact 0).state cmpQZ.rightIndex
        rw [hright] at hcl
        have hsub0 : evalQZ.toApproximation.sample s_far - 0 = eval Q z0 := by
          change (toDenseGaussian Q).eval (gZ.sample s_far) - 0 = eval Q z0
          rw [eval_toDenseGaussian]
          change eval Q z0 - 0 = eval Q z0
          ring0
        rw [hsub0] at hcl; exact hcl.le
      obtain ⟨N0, hN0⟩ := hLW z0 hz0Q
      obtain ⟨N1, hN1⟩ := exists_truncatedExp_natPow_close w0 (2 ^ k) δ_lip hδlipPos
      obtain ⟨s_anchor, hsA1, hsA2, hsA3⟩ :
          ∃ s_anchor : Nat, s_far ≤ s_anchor ∧ N0 ≤ s_anchor + 1 ∧ N1 ≤ s_anchor + 1 :=
        ⟨s_far + N0 + N1, by omega0, by omega0, by omega0⟩
      refine ⟨s_anchor, fun t ht => ?_⟩
      have h16 : 16 * margin = (M_lw / 2) ^ 2 := by
        dsimp only [margin, M_lw]
        unfold lwMarginSq
        rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
        have hc : (16 : Rational) * (64 : Rational)⁻¹ = ((2 : Rational)⁻¹) ^ 2 := by decide +kernel
        have hre : 16 * (lwMargin P Q ^ 2 * (64 : Rational)⁻¹) = (16 * (64 : Rational)⁻¹) * lwMargin P Q ^ 2 := by ring0
        rw [hre, hc]; ring0
      rw [h16]
      -- Step 1: Bound `normSq (evalGeom.sample s_anchor) ≥ (2 * M_lw / 3)^2`!
      have hsAnchorGe : (2 * M_lw / 3) ^ 2 ≤ normSq (evalGeom.sample s_anchor) := by
        let wS := Name.Sampling.Exp.inputSample uName s_anchor
        have hsEq : evalGeom.sample s_anchor = eval P ((truncatedExp wS (s_anchor + 1)) ^ (2 ^ k)) := by
          change (toDenseGaussian P).eval ((squareIterateGeom k gLocal).sample s_anchor) = _
          rw [eval_toDenseGaussian, squareIterateGeom_sample gLocal s_anchor k]
          exact congrArg (fun x => eval P (x ^ (2 ^ k))) (Taylor.sample_eq_truncatedExp wS s_anchor)
        rw [hsEq]
        have hw0Unit : normSq w0 ≤ 1 := Progressive.Local.Sampling.inputSample_unit uDom s_far
        have hwSUnit : normSq wS ≤ 1 := Progressive.Local.Sampling.inputSample_unit uDom s_anchor
        have hTwS10 : normSq (truncatedExp wS (s_anchor + 1)) ≤ (4 : Rational) ^ 2 := by
          have h10 : normSq (Horner.Sample.sample wS s_anchor) ≤ 10 :=
            Progressive.Local.Name.sample_bounded uDom s_anchor
          rw [Taylor.sample_eq_truncatedExp] at h10
          exact h10.trans (by decide +kernel)
        have hTw010 : normSq (truncatedExp w0 (s_anchor + 1)) ≤ (4 : Rational) ^ 2 := by
          have h10 : normSq (Horner.Sample.sample w0 s_anchor) ≤ 10 :=
            Exponential.Horner.Sample.sample_bounded w0 hw0Unit s_anchor
          rw [Taylor.sample_eq_truncatedExp] at h10
          exact h10.trans (by decide +kernel)
        have hTwS10raw : normSq (truncatedExp wS (s_anchor + 1)) ≤ 10 := by
          have h10 := Progressive.Local.Name.sample_bounded uDom s_anchor
          rw [show Progressive.Local.Name.domainSample uName uDom s_anchor =
            Horner.Sample.sample wS s_anchor from rfl, Taylor.sample_eq_truncatedExp] at h10
          exact h10
        have hTwSpowB : normSq ((truncatedExp wS (s_anchor + 1)) ^ (2 ^ k)) ≤ B_base ^ 2 := by
          rw [normSq_pow_eq]
          have h1 : (normSq (truncatedExp wS (s_anchor + 1))) ^ (2 ^ k) ≤ (10 : Rational) ^ (2 ^ k) :=
            Arithmetic.pow_le_pow_direct (Norm.Basic.normSq_nonneg _) hTwS10raw (2 ^ k)
          have h2 : (10 : Rational) ^ (2 ^ k) ≤ B_base := by
            unfold B_base
            have := Arithmetic.add_le_add_direct (Basic.le_refl ((10 : Rational) ^ (2 ^ k))) (expBound_pos (2 ^ k)).le
            have h0 : (10 : Rational) ^ (2 ^ k) + 0 = (10 : Rational) ^ (2 ^ k) := by
              generalize (10 : Rational) ^ (2 ^ k) = p10; ring0
            rw [h0] at this; exact this
          have h3 : B_base ≤ B_base ^ 2 := by
            have := rat_mul_le_mul_left_direct hBbaseGe1 hBbasePos.le
            have hL : B_base * 1 = B_base := (show ∀ a : Rational, a * 1 = a from fun _ => by ring0) B_base
            have hR : B_base * B_base = B_base ^ 2 :=
              (show ∀ a : Rational, a * a = a ^ 2 from fun _ => by ring0) B_base
            rw [hL, hR] at this; exact this
          exact (h1.trans h2).trans h3
        have hTz0B : normSq (truncatedExp z0 (s_anchor + 1)) ≤ B_base ^ 2 := by
          have hz0Norm : normSq z0 ≤ ((2 ^ k : Nat) : Rational) ^ 2 := by
            unfold z0 scale2k
            rw [Norm.Basic.normSq_mul]
            have h2kN : normSq ((2 ^ k : Nat) : Canonical) = ((2 ^ k : Nat) : Rational) ^ 2 := by
              have : ((2 ^ k : Nat) : Canonical) = (((2 ^ k : Nat) : Int) : Canonical) := rfl
              rw [this, normSq_intCast_eq]; rfl
            rw [h2kN]
            have hm := rat_mul_le_mul_left_direct hw0Unit (Arithmetic.sq_nonneg_direct ((2 ^ k : Nat) : Rational))
            have hR : ((2 ^ k : Nat) : Rational) ^ 2 * 1 = ((2 ^ k : Nat) : Rational) ^ 2 :=
              (show ∀ a : Rational, a ^ 2 * 1 = a ^ 2 from fun _ => by ring0) _
            rw [hR] at hm; exact hm
          have h1 := truncatedExp_normSq_le_expBound hz0Norm (s_anchor + 1)
          have h2 : expBound (2 ^ k) ≤ B_base := by
            unfold B_base
            have := Arithmetic.add_le_add_direct (rat_pow_nonneg (by decide +kernel : (0 : Rational) ≤ 10) (2 ^ k))
              (Basic.le_refl (expBound (2 ^ k)))
            have h0 : (0 : Rational) + expBound (2 ^ k) = expBound (2 ^ k) :=
              (show ∀ a : Rational, 0 + a = a from fun _ => by ring0) _
            rw [h0] at this; exact this
          exact h1.trans (Arithmetic.pow_le_pow_direct (expBound_pos (2 ^ k)).le h2 2)
        -- Distance `wS - w0`:
        have hwDiff : normSq (wS - w0) ≤ δ_w ^ 2 := by
          have hclose := Process.Sampling.witnessAt_later_close uName.process uName.state hsA1
          have hmono := quarterRadius_antitone
            (by decide +kernel : (0 : Rational) ≤ 4) hsFar2
          have hacc := Geometric.Search.firstQuarterBelow_accurate 4
            (by decide +kernel) 0 (δ_w ^ 2) hδwSqPos
          exact (hclose.trans hmono).trans hacc.le
        have hTdiff : normSq (truncatedExp wS (s_anchor + 1) - truncatedExp w0 (s_anchor + 1)) ≤
            (4 * δ_w) ^ 2 := by
          have h1 := Exponential.Horner.Sample.sample_input_close wS w0 hwSUnit hw0Unit s_anchor
          rw [Taylor.sample_eq_truncatedExp, Taylor.sample_eq_truncatedExp] at h1
          have h2 := h1.trans (rat_mul_le_mul_left_direct hwDiff (by decide +kernel : (0 : Rational) ≤ 16))
          have hR : (16 : Rational) * δ_w ^ 2 = (4 * δ_w) ^ 2 :=
            (show ∀ a : Rational, (16 : Rational) * a ^ 2 = (4 * a) ^ 2 from fun _ => by ring0) δ_w
          rw [hR] at h2; exact h2
        have hPowDiff1 : normSq ((truncatedExp wS (s_anchor + 1)) ^ (2 ^ k) -
            (truncatedExp w0 (s_anchor + 1)) ^ (2 ^ k)) ≤ δ_lip ^ 2 := by
          have h1 := normSq_pow_sub_pow_le (by decide +kernel : (1 : Rational) ≤ 4) hTwS10 hTw010 (2 ^ k)
          have h2 := h1.trans (rat_mul_le_mul_left_direct hTdiff (Arithmetic.sq_nonneg_direct _))
          have hR : (((2 ^ k : Nat) : Rational) * (4 : Rational) ^ (2 ^ k)) ^ 2 * (4 * δ_w) ^ 2 =
              (C_pow * δ_w) ^ 2 := by
            unfold C_pow
            exact (show ∀ a b c : Rational, (a * b) ^ 2 * (4 * c) ^ 2 = (a * b * 4 * c) ^ 2 from
              fun _ _ _ => by ring0) _ _ δ_w
          have hcan : C_pow * δ_w = δ_lip := by
            unfold δ_w; rw [Fraction.Field.div_eq_mul_inv_direct]
            have hre : C_pow * (δ_lip * C_pow⁻¹) = δ_lip * (C_pow * C_pow⁻¹) :=
              (show ∀ a b : Rational, a * (b * a⁻¹) = b * (a * a⁻¹) from fun _ _ => by ring0) C_pow δ_lip
            rw [hre, Fraction.Field.mul_inv_cancel _ (pos_ne_zero hCpowPos)]
            exact (show ∀ a : Rational, a * 1 = a from fun _ => by ring0) δ_lip
          rw [hR, hcan] at h2; exact h2
        have hPowDiff2 : normSq ((truncatedExp w0 (s_anchor + 1)) ^ (2 ^ k) -
            truncatedExp z0 (s_anchor + 1)) ≤ δ_lip ^ 2 := hN1 (s_anchor + 1) hsA3
        have hPowDiff : normSq ((truncatedExp wS (s_anchor + 1)) ^ (2 ^ k) -
            truncatedExp z0 (s_anchor + 1)) ≤ (2 * δ_lip) ^ 2 := by
          have hsp : (truncatedExp wS (s_anchor + 1)) ^ (2 ^ k) - truncatedExp z0 (s_anchor + 1) =
              ((truncatedExp wS (s_anchor + 1)) ^ (2 ^ k) - (truncatedExp w0 (s_anchor + 1)) ^ (2 ^ k)) +
              ((truncatedExp w0 (s_anchor + 1)) ^ (2 ^ k) - truncatedExp z0 (s_anchor + 1)) :=
            (show ∀ a b c : Canonical, a - c = (a - b) + (b - c) from fun _ _ _ => by ring0) _ _ _
          rw [hsp]
          have hadd := normSq_add_le_sq_nonneg hδlipPos.le hδlipPos.le hPowDiff1 hPowDiff2
          have h2 : δ_lip + δ_lip = 2 * δ_lip :=
            (show ∀ a : Rational, a + a = 2 * a from fun _ => by ring0) δ_lip
          rw [h2] at hadd; exact hadd
        have hPdiff : normSq (eval P ((truncatedExp wS (s_anchor + 1)) ^ (2 ^ k)) -
            eval P (truncatedExp z0 (s_anchor + 1))) ≤ (M_lw / 3) ^ 2 := by
          have h1 := normSq_eval_sub_le P hBbaseGe1 hTwSpowB hTz0B
          have h2 := h1.trans (rat_mul_le_mul_left_direct hPowDiff (Arithmetic.sq_nonneg_direct L_P))
          have hR : L_P ^ 2 * (2 * δ_lip) ^ 2 = (2 * (L_P * δ_lip)) ^ 2 :=
            (show ∀ a b : Rational, a ^ 2 * (2 * b) ^ 2 = (2 * (a * b)) ^ 2 from fun _ _ => by ring0) L_P δ_lip
          have hcan : L_P * δ_lip = M_lw / 6 := by
            unfold δ_lip; rw [Fraction.Field.div_eq_mul_inv_direct]
            have hre : L_P * ((M_lw / 6) * L_P⁻¹) = (M_lw / 6) * (L_P * L_P⁻¹) :=
              (show ∀ a b : Rational, a * (b * a⁻¹) = b * (a * a⁻¹) from fun _ _ => by ring0) L_P (M_lw / 6)
            rw [hre, Fraction.Field.mul_inv_cancel _ (pos_ne_zero hLPpos)]
            exact (show ∀ a : Rational, a * 1 = a from fun _ => by ring0) (M_lw / 6)
          have h26 : 2 * (M_lw / 6) = M_lw / 3 := by
            rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
            have hc : (2 : Rational) * (6 : Rational)⁻¹ = (3 : Rational)⁻¹ := by decide +kernel
            have hre : 2 * (M_lw * (6 : Rational)⁻¹) = M_lw * (2 * (6 : Rational)⁻¹) := by ring0
            rw [hre, hc]
          rw [hR, hcan, h26] at h2; exact h2
        have hPz0Ge : M_lw ^ 2 ≤ normSq (eval P (truncatedExp z0 (s_anchor + 1))) := by
          have h := hN0 (s_anchor + 1) hsA2
          rw [lwMarginSq_eq] at h; exact h
        cases Basic.le_total ((2 * M_lw / 3) ^ 2) (normSq (eval P ((truncatedExp wS (s_anchor + 1)) ^ (2 ^ k)))) with
        | inl h => exact h
        | inr hle =>
            -- Strict case gives contradiction; eq case gives `hge` directly!
            cases rat_lt_or_eq_of_le hle with
            | inr heq => rw [heq]
            | inl hlt =>
                exfalso
                exact False.elim (by
                  have hsub := normSq_add_sub_sq_local
                    (eval P ((truncatedExp wS (s_anchor + 1)) ^ (2 ^ k)))
                    (-(eval P ((truncatedExp wS (s_anchor + 1)) ^ (2 ^ k)) - eval P (truncatedExp z0 (s_anchor + 1))))
                  have hsp : eval P (truncatedExp z0 (s_anchor + 1)) =
                      eval P ((truncatedExp wS (s_anchor + 1)) ^ (2 ^ k)) +
                      (-(eval P ((truncatedExp wS (s_anchor + 1)) ^ (2 ^ k)) - eval P (truncatedExp z0 (s_anchor +
                        1)))) :=
                    (show ∀ a b : Canonical, b = a + -(a - b) from fun _ _ => by ring0) _ _
                  have hneg : normSq (-(eval P ((truncatedExp wS (s_anchor +
                    1)) ^ (2 ^ k)) - eval P (truncatedExp z0 (s_anchor + 1)))) ≤
                      (M_lw / 3) ^ 2 := by rw [Norm.Basic.normSq_neg]; exact hPdiff
                  have h23nn : 0 ≤ 2 * M_lw / 3 :=
                    (rat_div_pos (Arithmetic.mul_pos_direct (by decide +kernel) hMlwPos) (by decide +kernel)).le
                  have h13nn : 0 ≤ M_lw / 3 := (rat_div_pos hMlwPos (by decide +kernel)).le
                  have hcross : normSq (eval P (truncatedExp z0 (s_anchor + 1))) -
                        normSq (eval P ((truncatedExp wS (s_anchor + 1)) ^ (2 ^ k))) -
                        normSq (-(eval P ((truncatedExp wS (s_anchor +
                          1)) ^ (2 ^ k)) - eval P (truncatedExp z0 (s_anchor + 1)))) ≤
                      2 * (2 * M_lw / 3) * (M_lw / 3) := by
                    have h4 : (normSq (eval P (truncatedExp z0 (s_anchor + 1))) -
                        normSq (eval P ((truncatedExp wS (s_anchor + 1)) ^ (2 ^ k))) -
                        normSq (-(eval P ((truncatedExp wS (s_anchor +
                          1)) ^ (2 ^ k)) - eval P (truncatedExp z0 (s_anchor + 1))))) ^ 2 ≤
                        (2 * (2 * M_lw / 3) * (M_lw / 3)) ^ 2 := by
                      have hm := Arithmetic.mul_le_mul_direct hle hneg (Norm.Basic.normSq_nonneg _)
                        (Arithmetic.sq_nonneg_direct _)
                      have h4m := rat_mul_le_mul_left_direct hm (by decide +kernel : (0 : Rational) ≤ 4)
                      have hR : (4 : Rational) * ((2 * M_lw / 3) ^ 2 * (M_lw / 3) ^ 2) =
                        (2 * (2 * M_lw / 3) * (M_lw / 3)) ^ 2 := by ring0
                      rw [hR] at h4m; rw [← hsp] at hsub; exact hsub.trans h4m
                    exact rat_le_of_sq_le_sq_of_nonneg h4
                      (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide +kernel) h23nn) h13nn)
                  have hsum1 := rat_add_lt_add_of_lt_of_le hlt hneg
                  have hsum2 := rat_add_lt_add_of_lt_of_le hsum1 hcross
                  have hL : normSq (eval P ((truncatedExp wS (s_anchor + 1)) ^ (2 ^ k))) +
                      normSq (-(eval P ((truncatedExp wS (s_anchor +
                        1)) ^ (2 ^ k)) - eval P (truncatedExp z0 (s_anchor + 1)))) +
                      (normSq (eval P (truncatedExp z0 (s_anchor + 1))) -
                        normSq (eval P ((truncatedExp wS (s_anchor + 1)) ^ (2 ^ k))) -
                        normSq (-(eval P ((truncatedExp wS (s_anchor +
                          1)) ^ (2 ^ k)) - eval P (truncatedExp z0 (s_anchor + 1))))) =
                      normSq (eval P (truncatedExp z0 (s_anchor + 1))) :=
                    (show ∀ a b c : Rational, a + b + (c - a - b) = c from fun _ _ _ => by ring0) _ _ _
                  have hR : (2 * M_lw / 3) ^ 2 + (M_lw / 3) ^ 2 + 2 * (2 * M_lw / 3) * (M_lw / 3) = M_lw ^ 2 := by
                    rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
                    have hc : (2 * (3 : Rational)⁻¹ + (3 : Rational)⁻¹) ^ 2 = 1 := by decide +kernel
                    have hre : (2 * M_lw * (3 : Rational)⁻¹) ^ 2 + (M_lw * (3 : Rational)⁻¹) ^ 2 +
                        2 * (2 * M_lw * (3 : Rational)⁻¹) * (M_lw * (3 : Rational)⁻¹) =
                        (2 * (3 : Rational)⁻¹ + (3 : Rational)⁻¹) ^ 2 * M_lw ^ 2 := by ring0
                    rw [hre, hc]; ring0
                  rw [hL, hR] at hsum2
                  exact rat_not_lt_of_ge hPz0Ge hsum2)
      -- Step 2: By `evalGeom.later_close`, `normSq (evalGeom.sample t - evalGeom.sample s_anchor) ≤ (M_lw / 6)^2`!
      have hcauchy : normSq (evalGeom.sample t - evalGeom.sample s_anchor) ≤ (M_lw / 6) ^ 2 := by
        have h1 := evalGeom.later_close ht
        have h2 := quarterRadius_antitone
          evalGeom.errorScale_nonneg (hsFar3.trans hsA1)
        have h3 := Geometric.Search.firstQuarterBelow_accurate
          evalGeom.errorScale evalGeom.errorScale_nonneg 0 ((M_lw / 6) ^ 2) hMlw6SqPos
        exact (h1.trans h2).trans h3.le
      -- Step 3: Reverse triangle gives `(M_lw / 2)^2 ≤ normSq (evalGeom.sample t)`!
      cases Basic.le_total ((M_lw / 2) ^ 2) (normSq (evalGeom.sample t)) with
      | inl h => exact h
      | inr hle =>
          cases rat_lt_or_eq_of_le hle with
          | inr heq => rw [heq]
          | inl hlt =>
              exfalso
              have hsub := normSq_add_sub_sq_local (evalGeom.sample t) (-(evalGeom.sample t - evalGeom.sample s_anchor))
              have hneg : normSq (-(evalGeom.sample t - evalGeom.sample s_anchor)) ≤ (M_lw / 6) ^ 2 := by
                rw [Norm.Basic.normSq_neg]; exact hcauchy
              have h12nn : 0 ≤ M_lw / 2 := (rat_div_pos hMlwPos (by decide +kernel)).le
              have hcross : normSq (evalGeom.sample s_anchor) - normSq (evalGeom.sample t) -
                    normSq (-(evalGeom.sample t - evalGeom.sample s_anchor)) ≤
                  2 * (M_lw / 2) * (M_lw / 6) := by
                have h4 : (normSq (evalGeom.sample s_anchor) - normSq (evalGeom.sample t) -
                    normSq (-(evalGeom.sample t - evalGeom.sample s_anchor))) ^ 2 ≤
                    (2 * (M_lw / 2) * (M_lw / 6)) ^ 2 := by
                  have hm := Arithmetic.mul_le_mul_direct hle hneg (Norm.Basic.normSq_nonneg _)
                    (Arithmetic.sq_nonneg_direct _)
                  have h4m := rat_mul_le_mul_left_direct hm (by decide +kernel : (0 : Rational) ≤ 4)
                  have hR : (4 : Rational) * ((M_lw / 2) ^ 2 * (M_lw / 6) ^ 2) = (2 * (M_lw / 2) * (M_lw / 6)) ^ 2 :=
                    by ring0
                  rw [hR] at h4m
                  have hsp2 : evalGeom.sample s_anchor =
                    evalGeom.sample t + (-(evalGeom.sample t - evalGeom.sample s_anchor)) := by ring0
                  rw [← hsp2] at hsub; exact hsub.trans h4m
                exact rat_le_of_sq_le_sq_of_nonneg h4
                  (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide +kernel) h12nn) hMlw6Pos.le)
              have hsum1 := rat_add_lt_add_of_lt_of_le hlt hneg
              have hsum2 := rat_add_lt_add_of_lt_of_le hsum1 hcross
              have hL : normSq (evalGeom.sample t) + normSq (-(evalGeom.sample t - evalGeom.sample s_anchor)) +
                  (normSq (evalGeom.sample s_anchor) - normSq (evalGeom.sample t) -
                    normSq (-(evalGeom.sample t - evalGeom.sample s_anchor))) =
                  normSq (evalGeom.sample s_anchor) := by ring0
              have hR : (M_lw / 2) ^ 2 + (M_lw / 6) ^ 2 + 2 * (M_lw / 2) * (M_lw / 6) = (2 * M_lw / 3) ^ 2 := by
                rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
                  Fraction.Field.div_eq_mul_inv_direct]
                have hc : ((2 : Rational)⁻¹ + (6 : Rational)⁻¹) ^ 2 = (2 * (3 : Rational)⁻¹) ^ 2 := by decide +kernel
                have hre : (M_lw * (2 : Rational)⁻¹) ^ 2 + (M_lw * (6 : Rational)⁻¹) ^ 2 +
                    2 * (M_lw * (2 : Rational)⁻¹) * (M_lw * (6 : Rational)⁻¹) =
                    ((2 : Rational)⁻¹ + (6 : Rational)⁻¹) ^ 2 * M_lw ^ 2 := by ring0
                rw [hre, hc]; ring0
              rw [hL, hR] at hsum2
              exact rat_not_lt_of_ge hsAnchorGe hsum2)
  exact Division.Prepared.transport hprepGeom
    (CoherentEvaluation.evaluate_agrees poly (Progressive.Range.Coherent.exp α.name) gExp hExpAgrees).symm

end

end Purelib.NumberTheory.Transcendence.LindemannWeierstrass
