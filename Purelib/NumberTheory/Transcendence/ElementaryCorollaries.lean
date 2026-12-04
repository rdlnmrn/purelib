module

public import Purelib.Approximation.Gaussian.Division.Prepared.Basic
public import Purelib.Approximation.Gaussian.Equivalence
public import Purelib.Approximation.Gaussian.Logarithm.Chart.Anchored
public import Purelib.Approximation.Gaussian.Logarithm.Chart.Anchored.Output
public import Purelib.Approximation.Gaussian.Name.Basic
public import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
public import Purelib.Approximation.Gaussian.Trigonometric.Name
public import Purelib.NumberTheory.Transcendence.HermiteDivisibility
public import Purelib.NumberTheory.Transcendence.TranscendenceE
public import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner
public import Purelib.Polynomial.Ascending.Integer.Basic
import Purelib.Algebra.FiniteSum.Prefix
import Purelib.Algebra.NatCast
import Purelib.Algebra.Ring.IntCast
import Purelib.Approximation.ElementaryFunction.Exponential.Operational.Inverse
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Approximation.Gaussian.Division.Prepared.Equivalence
import Purelib.Approximation.Gaussian.Division.Prepared.Product
import Purelib.Approximation.Gaussian.Exponential.Horner.Sample
import Purelib.Approximation.Gaussian.Exponential.Horner.Taylor
import Purelib.Approximation.Gaussian.Exponential.Taylor.Basic
import Purelib.Approximation.Gaussian.Exponential.Progressive.Local.Budget
import Purelib.Approximation.Gaussian.Exponential.Progressive.Local.Coherent
import Purelib.Approximation.Gaussian.Exponential.Progressive.Local.Name
import Purelib.Approximation.Gaussian.Exponential.Progressive.Local.Sampling
import Purelib.Approximation.Gaussian.Exponential.Progressive.Range.Name
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Logarithm.Chart.Anchored.Inverse
import Purelib.Approximation.Gaussian.Name.Arithmetic
import Purelib.Approximation.Gaussian.Name.Arithmetic.Power
import Purelib.Approximation.Gaussian.Name.Arithmetic.Power.Coherent
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Power
import Purelib.Approximation.Gaussian.Name.DyadicReduction
import Purelib.Approximation.Gaussian.Name.Sampling
import Purelib.Approximation.Gaussian.Process.Sampling
import Purelib.Approximation.Gaussian.Sequence.Equivalence
import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Constants
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Scale
import Purelib.Data.Int.Arithmetic
import Purelib.Data.Nat.Factorial.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.NumberTheory.Transcendence.HermiteOrbitBound
import Purelib.NumberTheory.Transcendence.LindemannPi
import Purelib.NumberTheory.Transcendence.LindemannWeierstrass
import Purelib.NumberTheory.Transcendence.TruncatedExpBounds
import Purelib.Polynomial.Approximation.CoherentEvaluation
import Purelib.Polynomial.Approximation.Evaluation
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Transcendence of `cos(α)`, `sin(α)`, and `log(α)` for algebraic `α`

Derives certified `Division.Prepared` transcendence witnesses for `P(cos α)`,
`P(sin α)`, and `P(log α)` directly on the repository's executable CCL channels
(`Trigonometric.Name.{cosine, sine}` and `Logarithm.Chart.Anchored.AnchoredChart`)
from the quantitative Lindemann-Weierstrass theorem.
-/

namespace Purelib.NumberTheory.Transcendence.ElementaryCorollaries

open Purelib.Algebra
open Purelib.Algebra.FiniteSum
open Purelib.Algebra.Ring
open Purelib.Approximation.ElementaryFunction.Exponential.Operational
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Division
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Exponential
open Purelib.Approximation.Gaussian.Exponential.Horner
open Purelib.Approximation.Gaussian.Exponential.Progressive
open Purelib.Approximation.Gaussian.Exponential.Taylor.Basic (truncatedExp)
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Logarithm.Chart.Anchored
open Purelib.Approximation.Gaussian.Name
open Purelib.Approximation.Gaussian.Name.Basic
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product
open Purelib.Approximation.Gaussian.Sequence.Name.Equivalence (approximationEquivalent_toNamed)
open Purelib.Approximation.Rational
open Purelib.Data
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Constants (imaginaryUnit)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.NumberTheory.Transcendence.HermiteDivisibility
open Purelib.NumberTheory.Transcendence.HermiteOrbitBound
open Purelib.NumberTheory.Transcendence.LindemannPi
open Purelib.NumberTheory.Transcendence.LindemannWeierstrass
open Purelib.NumberTheory.Transcendence.TranscendenceE
open Purelib.NumberTheory.Transcendence.TruncatedExpBounds
open Purelib.Polynomial.Approximation
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Polynomial.Ascending.Integer.Basic

/-! ## Compact rational and squared-norm helpers -/

private theorem natCast_le {a b : Nat} (h : a ≤ b) : (a : Rational) ≤ (b : Rational) :=
  Fraction.Cast.Order.natCast_le_direct h

private theorem natCast_pos {a : Nat} (h : 0 < a) : (0 : Rational) < (a : Rational) :=
  Fraction.Cast.Order.natCast_pos_direct h

private theorem natCast_nonneg (a : Nat) : (0 : Rational) ≤ (a : Rational) :=
  natCast_le (Nat.zero_le a)

private theorem pos_ne_zero {x : Rational} (h : 0 < x) : x ≠ 0 :=
  fun h0 => h.2 (by rw [h0])

private theorem rat_div_pos {a b : Rational} (ha : 0 < a) (hb : 0 < b) : 0 < a / b :=
  Field.div_pos_direct ha hb

private theorem rat_lt_of_le_of_lt {a b c : Rational} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  ⟨h1.trans h2.1, fun hca => h2.2 (hca.trans h1)⟩

private theorem rat_lt_of_lt_of_le {a b c : Rational} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  ⟨h1.1.trans h2, fun hca => h1.2 (h2.trans hca)⟩

private theorem rat_not_lt_of_ge {a b : Rational} (h1 : a ≤ b) (h2 : b < a) : False :=
  h2.2 h1

private theorem rat_lt_or_eq_of_le {a b : Rational} (h : a ≤ b) : a < b ∨ a = b := by
  by_cases hba : b ≤ a
  · exact Or.inr (Basic.le_antisymm a b h hba)
  · exact Or.inl ⟨h, hba⟩

private theorem rat_add_nonneg {a b : Rational} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := Arithmetic.add_le_add_direct ha hb
  have h0 : (0 : Rational) + 0 = 0 := by ring0
  rw [h0] at h; exact h

private theorem rat_add_pos_of_pos_of_nonneg {a b : Rational} (ha : 0 < a) (hb : 0 ≤ b) :
    0 < a + b := by
  have h := Arithmetic.add_lt_add_right_direct ha 0
  have h2 := Arithmetic.add_le_add_direct (Basic.le_refl a) hb
  have h0 : (0 : Rational) + 0 = 0 := by ring0
  rw [h0] at h
  exact rat_lt_of_lt_of_le h h2

private theorem rat_mul_le_mul_left_direct {a b c : Rational} (hab : a ≤ b) (hc : 0 ≤ c) :
    c * a ≤ c * b := by
  have h := Arithmetic.mul_le_mul_direct (Basic.le_refl c) hab
  cases Basic.le_total 0 a with
  | inl ha => exact h ha hc
  | inr ha =>
      have hd : 0 ≤ b - a := by
        have := Arithmetic.add_le_add_right_direct hab (-a)
        have hL : a + -a = 0 := by ring0
        have hR : b + -a = b - a := by ring0
        rw [hL, hR] at this; exact this
      have hm := Arithmetic.mul_nonneg_direct hc hd
      have h2 := Arithmetic.add_le_add_right_direct hm (c * a)
      have hL : (0 : Rational) + c * a = c * a := by ring0
      have hR : c * (b - a) + c * a = c * b := by ring0
      rw [hL, hR] at h2; exact h2

private theorem rat_mul_le_mul_right_direct {a b c : Rational} (hab : a ≤ b) (hc : 0 ≤ c) :
    a * c ≤ b * c := by
  have h := rat_mul_le_mul_left_direct hab hc
  have hL : c * a = a * c := by ring0
  have hR : c * b = b * c := by ring0
  rw [hL, hR] at h; exact h

private theorem rat_add_lt_add_of_lt_of_le {a b c d : Rational} (h1 : a < b) (h2 : c ≤ d) :
    a + c < b + d :=
  rat_lt_of_lt_of_le (Arithmetic.add_lt_add_right_direct h1 c)
    (Arithmetic.add_le_add_direct (Basic.le_refl b) h2)

private theorem rat_pow_pos {x : Rational} (hx : 0 < x) : ∀ n : Nat, 0 < x ^ n
  | 0 => by rw [pow_zero]; decide +kernel
  | n + 1 => by rw [pow_succ]; exact Arithmetic.mul_pos_direct (rat_pow_pos hx n) hx

private theorem rat_pow_nonneg {x : Rational} (hx : 0 ≤ x) : ∀ n : Nat, 0 ≤ x ^ n
  | 0 => by rw [pow_zero]; decide +kernel
  | n + 1 => by rw [pow_succ]; exact Arithmetic.mul_nonneg_direct (rat_pow_nonneg hx n) hx

private theorem rat_pow_ge_one {x : Rational} (hx : 1 ≤ x) : ∀ n : Nat, 1 ≤ x ^ n
  | 0 => by rw [pow_zero]
  | n + 1 => by
      rw [pow_succ]
      have h1 := Arithmetic.mul_le_mul_direct (rat_pow_ge_one hx n) hx
        (by decide +kernel : (0 : Rational) ≤ 1)
        ((by decide +kernel : (0 : Rational) ≤ 1).trans (rat_pow_ge_one hx n))
      have hL : (1 : Rational) * 1 = 1 := by ring0
      rw [hL] at h1; exact h1

private theorem rat_pow_mono {x : Rational} (hx : 1 ≤ x) {a b : Nat} (hab : a ≤ b) :
    x ^ a ≤ x ^ b := by
  have hstep : ∀ d : Nat, x ^ a ≤ x ^ (a + d) := by
    intro d; induction d with
    | zero => rw [Nat.add_zero]
    | succ d ihd =>
        rw [Nat.add_succ, pow_succ]
        have h0 : 0 ≤ x ^ (a + d) :=
          rat_pow_nonneg ((by decide +kernel : (0 : Rational) ≤ 1).trans hx) (a + d)
        have hm := rat_mul_le_mul_left_direct hx h0
        have hL : x ^ (a + d) * 1 = x ^ (a + d) :=
          (show ∀ u : Rational, u * 1 = u from fun _ => by ring0) _
        rw [hL] at hm
        exact ihd.trans hm
  have heq : a + (b - a) = b := by omega0
  rw [← heq]; exact hstep (b - a)

private theorem rat_le_of_sq_le_sq_of_nonneg {a b : Rational} (hsq : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) :
    a ≤ b := by
  cases Basic.le_total a b with
  | inl h => exact h
  | inr hba =>
      cases rat_lt_or_eq_of_le hba with
      | inr heq => rw [heq]
      | inl hlt =>
          exfalso
          have haPos : 0 < a := rat_lt_of_le_of_lt hb hlt
          have h1 := Arithmetic.mul_lt_mul_of_pos_right_direct hlt haPos
          have h2 := rat_mul_le_mul_left_direct hlt.le hb
          have hL : b * b = b ^ 2 := by ring0
          have hR : a * a = a ^ 2 := by ring0
          rw [hL] at h2; rw [hR] at h1
          exact rat_not_lt_of_ge hsq (rat_lt_of_le_of_lt h2 h1)

private theorem normSq_intCast_eq (n : Int) :
    normSq (n : Canonical) = (n.natAbs : Rational) ^ 2 := by
  have hofNatC : ∀ k : Nat, ((Int.ofNat k : Int) : Canonical) = (k : Canonical) := fun _ => rfl
  have hofNatR : ∀ k : Nat, ((Int.ofNat k : Int) : Rational) = (k : Rational) := fun _ => rfl
  have hnatRe : ∀ k : Nat, (k : Canonical).re = (k : Rational) := by
    intro k; induction k with
    | zero => rfl
    | succ k ihk => rw [Nat.cast_succ, Nat.cast_succ, Basic.add_re, Basic.one_re, ihk]
  have hnatIm : ∀ k : Nat, (k : Canonical).im = 0 := by
    intro k; induction k with
    | zero => rfl
    | succ k ihk => rw [Nat.cast_succ, Basic.add_im, Basic.one_im, ihk]; ring0
  cases n with
  | ofNat k =>
      rw [hofNatC k]
      change (k : Canonical).re ^ 2 + (k : Canonical).im ^ 2 = (k : Rational) ^ 2
      rw [hnatRe k, hnatIm k]; ring0
  | negSucc k =>
      have hneg : (Int.negSucc k : Canonical) = -((k + 1 : Nat) : Canonical) := rfl
      rw [hneg, Norm.Basic.normSq_neg]
      change ((k + 1 : Nat) : Canonical).re ^ 2 + ((k + 1 : Nat) : Canonical).im ^ 2 =
        ((k + 1 : Nat) : Rational) ^ 2
      rw [hnatRe (k + 1), hnatIm (k + 1)]; ring0

private theorem normSq_pow_eq (z : Canonical) : ∀ n : Nat, normSq (z ^ n) = (normSq z) ^ n
  | 0 => by rw [pow_zero, pow_zero, Norm.Basic.normSq_one]
  | n + 1 => by rw [pow_succ, pow_succ, Norm.Basic.normSq_mul, normSq_pow_eq z n]

private theorem rat_sq_pow (x : Rational) : ∀ n : Nat, (x ^ 2) ^ n = (x ^ n) ^ 2
  | 0 => by rw [pow_zero, pow_zero]; ring0
  | n + 1 => by
      rw [pow_succ (x ^ 2) n, pow_succ x n, rat_sq_pow x n]
      exact (show ∀ a b : Rational, a ^ 2 * b ^ 2 = (a * b) ^ 2 from fun _ _ => by ring0) (x ^ n) x

private theorem normSq_mul_le_sq {z w : Canonical} {A B : Rational}
    (hz : normSq z ≤ A ^ 2) (hw : normSq w ≤ B ^ 2) :
    normSq (z * w) ≤ (A * B) ^ 2 := by
  rw [Norm.Basic.normSq_mul]
  have h := Arithmetic.mul_le_mul_direct hz hw (Norm.Basic.normSq_nonneg w)
    (Arithmetic.sq_nonneg_direct A)
  have hR : A ^ 2 * B ^ 2 = (A * B) ^ 2 := by ring0
  rw [hR] at h; exact h

private theorem normSq_add_sub_sq_local (z w : Canonical) :
    (normSq (z + w) - normSq z - normSq w) ^ 2 ≤ 4 * (normSq z * normSq w) := by
  have hnn : (0 : Rational) ≤ (2 * (z.re * w.im - z.im * w.re)) ^ 2 :=
    Arithmetic.sq_nonneg_direct _
  have h := Arithmetic.add_le_add_right_direct hnn ((normSq (z + w) - normSq z - normSq w) ^ 2)
  have hL : 0 + (normSq (z + w) - normSq z - normSq w) ^ 2 =
      (normSq (z + w) - normSq z - normSq w) ^ 2 := by ring0
  have hR : (2 * (z.re * w.im - z.im * w.re)) ^ 2 + (normSq (z + w) - normSq z - normSq w) ^ 2 =
      4 * (normSq z * normSq w) := by
    unfold normSq; change _ + (((z.re + w.re) ^ 2 + (z.im + w.im) ^ 2) - _ - _) ^ 2 = _; ring0
  rw [hL, hR] at h; exact h

private theorem normSq_add_le_sq_nonneg {z w : Canonical} {A B : Rational}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hz : normSq z ≤ A ^ 2) (hw : normSq w ≤ B ^ 2) :
    normSq (z + w) ≤ (A + B) ^ 2 := by
  have hsub := normSq_add_sub_sq_local z w
  have hm := Arithmetic.mul_le_mul_direct hz hw (Norm.Basic.normSq_nonneg w)
    (Arithmetic.sq_nonneg_direct A)
  have h4 := rat_mul_le_mul_left_direct hm (by decide +kernel : (0 : Rational) ≤ 4)
  have hR : (4 : Rational) * (A ^ 2 * B ^ 2) = (2 * A * B) ^ 2 := by ring0
  rw [hR] at h4
  have hcross : normSq (z + w) - normSq z - normSq w ≤ 2 * A * B :=
    rat_le_of_sq_le_sq_of_nonneg (hsub.trans h4)
      (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide +kernel) hA) hB)
  have h1 := Arithmetic.add_le_add_direct hz hw
  have h2 := Arithmetic.add_le_add_direct h1 hcross
  have hL : normSq z + normSq w + (normSq (z + w) - normSq z - normSq w) = normSq (z + w) := by
    ring0
  have hR2 : A ^ 2 + B ^ 2 + 2 * A * B = (A + B) ^ 2 := by ring0
  rw [hL, hR2] at h2; exact h2

private theorem normSq_add_le_two_local (z w : Canonical) :
    normSq (z + w) ≤ 2 * normSq z + 2 * normSq w := by
  have hnn : (0 : Rational) ≤ normSq (z - w) := Norm.Basic.normSq_nonneg (z - w)
  have h := Arithmetic.add_le_add_right_direct hnn (normSq (z + w))
  have hL : (0 : Rational) + normSq (z + w) = normSq (z + w) := by ring0
  have hR : normSq (z - w) + normSq (z + w) = 2 * normSq z + 2 * normSq w := by
    unfold normSq
    change ((z.re - w.re) ^ 2 + (z.im - w.im) ^ 2) + ((z.re + w.re) ^ 2 + (z.im + w.im) ^ 2) = _
    ring0
  rw [hL, hR] at h; exact h

private theorem normSq_add3_le_three_local (a b c : Canonical) :
    normSq (a + b + c) ≤ 3 * normSq a + 3 * normSq b + 3 * normSq c := by
  have hnn : (0 : Rational) ≤ normSq (a - b) + normSq (b - c) + normSq (c - a) :=
    rat_add_nonneg (rat_add_nonneg (Norm.Basic.normSq_nonneg _) (Norm.Basic.normSq_nonneg _))
      (Norm.Basic.normSq_nonneg _)
  have h := Arithmetic.add_le_add_right_direct hnn (normSq (a + b + c))
  have hL : (0 : Rational) + normSq (a + b + c) = normSq (a + b + c) := by ring0
  have hR : (normSq (a - b) + normSq (b - c) + normSq (c - a)) + normSq (a + b + c) =
      3 * normSq a + 3 * normSq b + 3 * normSq c := by
    unfold normSq
    change (((a.re - b.re) ^ 2 + (a.im - b.im) ^ 2) + ((b.re - c.re) ^ 2 + (b.im - c.im) ^ 2) +
        ((c.re - a.re) ^ 2 + (c.im - a.im) ^ 2)) +
        (((a.re + b.re) + c.re) ^ 2 + ((a.im + b.im) + c.im) ^ 2) = _
    ring0
  rw [hL, hR] at h; exact h

private theorem normSq_pow_sub_pow_le {z w : Canonical} {R : Rational} (hR1 : 1 ≤ R)
    (hz : normSq z ≤ R ^ 2) (hw : normSq w ≤ R ^ 2) :
    ∀ k : Nat, normSq (z ^ k - w ^ k) ≤ ((k : Rational) * R ^ k) ^ 2 * normSq (z - w)
  | 0 => by
      rw [pow_zero, pow_zero]
      have h0 : (1 : Canonical) - 1 = 0 := by ring0
      rw [h0, Norm.Basic.normSq_zero]
      exact Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct _)
        (Norm.Basic.normSq_nonneg _)
  | k + 1 => by
      have hR0 : 0 ≤ R := (by decide +kernel : (0 : Rational) ≤ 1).trans hR1
      have hsp : z ^ (k + 1) - w ^ (k + 1) = (z ^ k - w ^ k) * z + w ^ k * (z - w) := by
        rw [pow_succ, pow_succ]
        exact (show ∀ a b c d : Canonical, a * c - b * d = (a - b) * c + b * (c - d) from
          fun _ _ _ _ => by ring0) (z ^ k) (w ^ k) z w
      rw [hsp]
      have hih := normSq_pow_sub_pow_le hR1 hz hw k
      have ht1 : normSq ((z ^ k - w ^ k) * z) ≤
          ((k : Rational) * R ^ (k + 1)) ^ 2 * normSq (z - w) := by
        rw [Norm.Basic.normSq_mul]
        have h1 := Arithmetic.mul_le_mul_direct hih hz (Norm.Basic.normSq_nonneg z)
          (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct _)
            (Norm.Basic.normSq_nonneg _))
        have hR2 : ((k : Rational) * R ^ k) ^ 2 * normSq (z - w) * R ^ 2 =
            ((k : Rational) * R ^ (k + 1)) ^ 2 * normSq (z - w) := by
          rw [pow_succ]
          exact (show ∀ a b c d : Rational, (a * b) ^ 2 * d * c ^ 2 = (a * (b * c)) ^ 2 * d from
            fun _ _ _ _ => by ring0) (k : Rational) (R ^ k) R (normSq (z - w))
        rw [hR2] at h1; exact h1
      have ht2 : normSq (w ^ k * (z - w)) ≤ (R ^ (k + 1)) ^ 2 * normSq (z - w) := by
        rw [Norm.Basic.normSq_mul]
        have hwk : normSq (w ^ k) ≤ (R ^ (k + 1)) ^ 2 := by
          rw [normSq_pow_eq]
          have h1 := Arithmetic.pow_le_pow_direct (Norm.Basic.normSq_nonneg w) hw k
          rw [rat_sq_pow] at h1
          have hle : R ^ k ≤ R ^ (k + 1) := rat_pow_mono hR1 (Nat.le_succ k)
          exact h1.trans (Arithmetic.pow_le_pow_direct (rat_pow_nonneg hR0 k) hle 2)
        exact rat_mul_le_mul_right_direct hwk (Norm.Basic.normSq_nonneg (z - w))
      have hsub := normSq_add_sub_sq_local ((z ^ k - w ^ k) * z) (w ^ k * (z - w))
      have hA : 0 ≤ (k : Rational) * R ^ (k + 1) :=
        Arithmetic.mul_nonneg_direct (natCast_nonneg k) (rat_pow_nonneg hR0 (k + 1))
      have hB : 0 ≤ R ^ (k + 1) := rat_pow_nonneg hR0 (k + 1)
      have hmul := Arithmetic.mul_le_mul_direct ht1 ht2 (Norm.Basic.normSq_nonneg _)
        (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct _)
          (Norm.Basic.normSq_nonneg _))
      have h4 := rat_mul_le_mul_left_direct hmul (by decide +kernel : (0 : Rational) ≤ 4)
      have hR4 : (4 : Rational) * (((k : Rational) * R ^ (k + 1)) ^ 2 * normSq (z - w) *
            ((R ^ (k + 1)) ^ 2 * normSq (z - w))) =
          (2 * ((k : Rational) * R ^ (k + 1)) * R ^ (k + 1) * normSq (z - w)) ^ 2 :=
        (show ∀ a b d : Rational, 4 * (a ^ 2 * d * (b ^ 2 * d)) = (2 * a * b * d) ^ 2 from
          fun _ _ _ => by ring0) _ _ _
      rw [hR4] at h4
      have hcross : normSq ((z ^ k - w ^ k) * z + w ^ k * (z - w)) -
            normSq ((z ^ k - w ^ k) * z) - normSq (w ^ k * (z - w)) ≤
          2 * ((k : Rational) * R ^ (k + 1)) * R ^ (k + 1) * normSq (z - w) :=
        rat_le_of_sq_le_sq_of_nonneg (hsub.trans h4)
          (Arithmetic.mul_nonneg_direct
            (Arithmetic.mul_nonneg_direct
              (Arithmetic.mul_nonneg_direct (by decide +kernel) hA) hB)
            (Norm.Basic.normSq_nonneg _))
      have h12 := Arithmetic.add_le_add_direct ht1 ht2
      have h123 := Arithmetic.add_le_add_direct h12 hcross
      have hL : normSq ((z ^ k - w ^ k) * z) + normSq (w ^ k * (z - w)) +
          (normSq ((z ^ k - w ^ k) * z + w ^ k * (z - w)) -
            normSq ((z ^ k - w ^ k) * z) - normSq (w ^ k * (z - w))) =
          normSq ((z ^ k - w ^ k) * z + w ^ k * (z - w)) :=
        (show ∀ a b c : Rational, a + b + (c - a - b) = c from fun _ _ _ => by ring0) _ _ _
      have hRfin : ((k : Rational) * R ^ (k + 1)) ^ 2 * normSq (z - w) +
            (R ^ (k + 1)) ^ 2 * normSq (z - w) +
            2 * ((k : Rational) * R ^ (k + 1)) * R ^ (k + 1) * normSq (z - w) =
          (((k + 1 : Nat) : Rational) * R ^ (k + 1)) ^ 2 * normSq (z - w) := by
        rw [Nat.cast_succ]
        exact (show ∀ a b d : Rational,
            (a * b) ^ 2 * d + b ^ 2 * d + 2 * (a * b) * b * d = ((a + 1) * b) ^ 2 * d from
          fun _ _ _ => by ring0) (k : Rational) (R ^ (k + 1)) (normSq (z - w))
      rw [hL, hRfin] at h123; exact h123

private def polyLipBound (P : List Int) (R : Rational) : Rational :=
  (coeffSumAbs P : Rational) * (P.length : Rational) * R ^ P.length + 1

private theorem polyLipBound_pos (P : List Int) {R : Rational} (hR : 0 ≤ R) :
    0 < polyLipBound P R := by
  unfold polyLipBound
  have hnn : 0 ≤ (coeffSumAbs P : Rational) * (P.length : Rational) * R ^ P.length :=
    Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct (natCast_nonneg _) (natCast_nonneg _))
      (rat_pow_nonneg hR _)
  have hcomm : (coeffSumAbs P : Rational) * (P.length : Rational) * R ^ P.length + 1 =
      1 + (coeffSumAbs P : Rational) * (P.length : Rational) * R ^ P.length :=
    (show ∀ a : Rational, a + 1 = 1 + a from fun _ => by ring0) _
  rw [hcomm]; exact rat_add_pos_of_pos_of_nonneg (by decide +kernel) hnn

private theorem normSq_eval_sub_le (P : List Int) {R : Rational} (hR1 : 1 ≤ R)
    {z w : Canonical} (hz : normSq z ≤ R ^ 2) (hw : normSq w ≤ R ^ 2) :
    normSq (eval P z - eval P w) ≤ (polyLipBound P R) ^ 2 * normSq (z - w) := by
  have hR0 : 0 ≤ R := (by decide +kernel : (0 : Rational) ≤ 1).trans hR1
  have hstep : ∀ Q : List Int,
      normSq (eval Q z - eval Q w) ≤
        ((coeffSumAbs Q : Rational) * (Q.length : Rational) * R ^ Q.length) ^ 2 * normSq (z - w) := by
    intro Q; induction Q with
    | nil =>
        change normSq ((0 : Canonical) - 0) ≤ _
        have h0 : (0 : Canonical) - 0 = 0 := by ring0
        rw [h0, Norm.Basic.normSq_zero]
        exact Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct _)
          (Norm.Basic.normSq_nonneg _)
    | cons a rest ih =>
        rw [eval_cons, eval_cons]
        have hsp : ((a : Canonical) + z * eval rest z) - ((a : Canonical) + w * eval rest w) =
            (z - w) * eval rest z + w * (eval rest z - eval rest w) := by ring0
        rw [hsp]
        have hRz : normSq (eval rest z) ≤ ((coeffSumAbs rest : Rational) * R ^ rest.length) ^ 2 :=
          normSq_eval_int_le hR1 rest z hz
        have ht1 : normSq ((z - w) * eval rest z) ≤
            ((coeffSumAbs rest : Rational) * R ^ rest.length) ^ 2 * normSq (z - w) := by
          rw [Norm.Basic.normSq_mul]
          have h1 := rat_mul_le_mul_left_direct hRz (Norm.Basic.normSq_nonneg (z - w))
          have hcomm : normSq (z - w) * ((coeffSumAbs rest : Rational) * R ^ rest.length) ^ 2 =
              ((coeffSumAbs rest : Rational) * R ^ rest.length) ^ 2 * normSq (z - w) :=
            (show ∀ u v : Rational, u * v = v * u from fun _ _ => by ring0) _ _
          rw [hcomm] at h1; exact h1
        have ht2 : normSq (w * (eval rest z - eval rest w)) ≤
            ((coeffSumAbs rest : Rational) * (rest.length : Rational) * R ^ (rest.length + 1)) ^ 2 *
              normSq (z - w) := by
          rw [Norm.Basic.normSq_mul]
          have h1 := Arithmetic.mul_le_mul_direct hw ih (Norm.Basic.normSq_nonneg _)
            (Arithmetic.sq_nonneg_direct R)
          have hR2 : R ^ 2 * (((coeffSumAbs rest : Rational) * (rest.length : Rational) *
                R ^ rest.length) ^ 2 * normSq (z - w)) =
              ((coeffSumAbs rest : Rational) * (rest.length : Rational) *
                R ^ (rest.length + 1)) ^ 2 * normSq (z - w) := by
            rw [pow_succ]
            exact (show ∀ c l p r d : Rational,
                r ^ 2 * ((c * l * p) ^ 2 * d) = (c * l * (p * r)) ^ 2 * d from
              fun _ _ _ _ _ => by ring0) _ _ _ _ _
          rw [hR2] at h1; exact h1
        let A1 : Rational := (coeffSumAbs rest : Rational) * R ^ rest.length
        let A2 : Rational := (coeffSumAbs rest : Rational) * (rest.length : Rational) *
          R ^ (rest.length + 1)
        have hA1 : 0 ≤ A1 :=
          Arithmetic.mul_nonneg_direct (natCast_nonneg _) (rat_pow_nonneg hR0 _)
        have hA2 : 0 ≤ A2 :=
          Arithmetic.mul_nonneg_direct
            (Arithmetic.mul_nonneg_direct (natCast_nonneg _) (natCast_nonneg _))
            (rat_pow_nonneg hR0 _)
        have hsub := normSq_add_sub_sq_local ((z - w) * eval rest z) (w * (eval rest z - eval rest w))
        have hmul := Arithmetic.mul_le_mul_direct ht1 ht2 (Norm.Basic.normSq_nonneg _)
          (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct A1)
            (Norm.Basic.normSq_nonneg _))
        have h4 := rat_mul_le_mul_left_direct hmul (by decide +kernel : (0 : Rational) ≤ 4)
        have hR4 : (4 : Rational) * (A1 ^ 2 * normSq (z - w) * (A2 ^ 2 * normSq (z - w))) =
            (2 * A1 * A2 * normSq (z - w)) ^ 2 :=
          (show ∀ u v d : Rational, 4 * (u ^ 2 * d * (v ^ 2 * d)) = (2 * u * v * d) ^ 2 from
            fun _ _ _ => by ring0) A1 A2 (normSq (z - w))
        rw [hR4] at h4
        have hcross : normSq ((z - w) * eval rest z + w * (eval rest z - eval rest w)) -
              normSq ((z - w) * eval rest z) - normSq (w * (eval rest z - eval rest w)) ≤
            2 * A1 * A2 * normSq (z - w) :=
          rat_le_of_sq_le_sq_of_nonneg (hsub.trans h4)
            (Arithmetic.mul_nonneg_direct
              (Arithmetic.mul_nonneg_direct
                (Arithmetic.mul_nonneg_direct (by decide +kernel) hA1) hA2)
              (Norm.Basic.normSq_nonneg _))
        have h12 := Arithmetic.add_le_add_direct ht1 ht2
        have h123 := Arithmetic.add_le_add_direct h12 hcross
        have hL : normSq ((z - w) * eval rest z) + normSq (w * (eval rest z - eval rest w)) +
            (normSq ((z - w) * eval rest z + w * (eval rest z - eval rest w)) -
              normSq ((z - w) * eval rest z) - normSq (w * (eval rest z - eval rest w))) =
            normSq ((z - w) * eval rest z + w * (eval rest z - eval rest w)) :=
          (show ∀ u v s : Rational, u + v + (s - u - v) = s from fun _ _ _ => by ring0) _ _ _
        have hRs : A1 ^ 2 * normSq (z - w) + A2 ^ 2 * normSq (z - w) +
            2 * A1 * A2 * normSq (z - w) = (A1 + A2) ^ 2 * normSq (z - w) :=
          (show ∀ u v d : Rational, u ^ 2 * d + v ^ 2 * d + 2 * u * v * d = (u + v) ^ 2 * d from
            fun _ _ _ => by ring0) A1 A2 (normSq (z - w))
        rw [hL, hRs] at h123
        have hle : A1 + A2 ≤ (coeffSumAbs (a :: rest) : Rational) *
            ((a :: rest).length : Rational) * R ^ (a :: rest).length := by
          have hA1le : A1 ≤ (coeffSumAbs rest : Rational) * R ^ (rest.length + 1) :=
            rat_mul_le_mul_left_direct (rat_pow_mono hR1 (Nat.le_succ rest.length)) (natCast_nonneg _)
          have hsum : A1 + A2 ≤ (coeffSumAbs rest : Rational) *
              ((rest.length + 1 : Nat) : Rational) * R ^ (rest.length + 1) := by
            have h1 := Arithmetic.add_le_add_right_direct hA1le A2
            have hEq : (coeffSumAbs rest : Rational) * R ^ (rest.length + 1) + A2 =
                (coeffSumAbs rest : Rational) * ((rest.length + 1 : Nat) : Rational) *
                  R ^ (rest.length + 1) := by
              unfold A2; rw [Nat.cast_succ]
              exact (show ∀ c l p : Rational, c * p + c * l * p = c * (l + 1) * p from
                fun _ _ _ => by ring0) _ _ _
            rw [hEq] at h1; exact h1
          have hcs : (coeffSumAbs rest : Rational) ≤ (coeffSumAbs (a :: rest) : Rational) :=
            natCast_le (Nat.le_add_left (coeffSumAbs rest) a.natAbs)
          have hm1 := rat_mul_le_mul_right_direct hcs (natCast_nonneg (rest.length + 1))
          have hm2 := rat_mul_le_mul_right_direct hm1 (rat_pow_nonneg hR0 (rest.length + 1))
          exact hsum.trans hm2
        exact h123.trans (rat_mul_le_mul_right_direct
          (Arithmetic.pow_le_pow_direct (rat_add_nonneg hA1 hA2) hle 2)
          (Norm.Basic.normSq_nonneg (z - w)))
  have h1 := hstep P
  have hle : (coeffSumAbs P : Rational) * (P.length : Rational) * R ^ P.length ≤ polyLipBound P R := by
    unfold polyLipBound
    have h2 := Arithmetic.add_le_add_direct
      (Basic.le_refl ((coeffSumAbs P : Rational) * (P.length : Rational) * R ^ P.length))
      (by decide +kernel : (0 : Rational) ≤ 1)
    have h0 : (coeffSumAbs P : Rational) * (P.length : Rational) * R ^ P.length + 0 =
        (coeffSumAbs P : Rational) * (P.length : Rational) * R ^ P.length :=
      (show ∀ u : Rational, u + 0 = u from fun _ => by ring0) _
    rw [h0] at h2; exact h2
  have hnn : 0 ≤ (coeffSumAbs P : Rational) * (P.length : Rational) * R ^ P.length :=
    Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct (natCast_nonneg _) (natCast_nonneg _))
      (rat_pow_nonneg hR0 _)
  exact h1.trans (rat_mul_le_mul_right_direct (Arithmetic.pow_le_pow_direct hnn hle 2)
    (Norm.Basic.normSq_nonneg (z - w)))

/-! ## Product cancellation for `Division.Prepared` and pointwise equivalence bridge -/

/-- If a product `A * B` of coherent channels is prepared for division, then the factor `B`
is also prepared for division. -/
public def prepared_of_mul_prepared {A B : CoherentNamed}
    (hAB : Division.Prepared (CoherentNamed.mul A B)) :
    Division.Prepared B := by
  let gA := GeometricApproximation.ofNamed A.name
  let gB := GeometricApproximation.ofNamed B.name
  let gAB := gA.mul gB
  have hAg : NamedEquivalent (CoherentNamed.mul A B).name gAB.toApproximation.toNamed :=
    CoherentEvaluation.mul_agrees A B gA gB
      (CoherentEvaluation.named_agrees A) (CoherentEvaluation.named_agrees B)
  have heqNamed : NamedEquivalent gAB.toApproximation.toNamed hAB.denominator.name :=
    hAg.symm.trans hAB.equivalent
  have heqApp : Equivalent gAB.toApproximation (Name.Sampling.approximation hAB.denominator.name) :=
    (Equivalent.toNamed_sampling gAB.toApproximation).symm.trans heqNamed
  let c : Rational := hAB.apart.certificate.lowerSq
  have hcPos : 0 < c := hAB.apart.certificate.positive
  let M : Rational := gA.centerBound + 1
  have hMpos : 0 < M := by
    have hcomm : gA.centerBound + 1 = 1 + gA.centerBound := by ring0
    unfold M; rw [hcomm]
    exact rat_add_pos_of_pos_of_nonneg (by decide +kernel) gA.centerBound_nonneg
  let margin : Rational := (3 * c / 128) / M
  have hmarginPos : 0 < margin :=
    rat_div_pos (rat_div_pos (Arithmetic.mul_pos_direct (by decide +kernel) hcPos)
      (by decide +kernel)) hMpos
  have hprepB : Division.Prepared (CoherentNamed.ofApproximation gB.toApproximation) :=
    prepared_of_geometric_eventually_apart gB margin hmarginPos (by
      have hc8Pos : 0 < c / 8 := rat_div_pos hcPos (by decide +kernel)
      let cmp := heqApp.compare 0 0 (c / 8) hc8Pos
      refine ⟨cmp.leftIndex, fun n hn => ?_⟩
      have hcl := cmp.close hn (Nat.le_refl cmp.rightIndex)
      let dSample : Canonical :=
        (Name.Sampling.approximation hAB.denominator.name).sample cmp.rightIndex
      have hdLow : c ≤ normSq dSample :=
        hAB.apart.certificate.lower _
          (hAB.denominator.name.process.possible_inside
            (Process.Sampling.witnessAt_possible_start hAB.denominator.name.process
              hAB.denominator.name.state cmp.rightIndex))
      have htri : normSq dSample ≤
          2 * normSq (gAB.sample n) + 2 * normSq (gAB.sample n - dSample) := by
        have hsp : dSample = gAB.sample n + -(gAB.sample n - dSample) := by ring0
        have h1 := normSq_add_le_two_local (gAB.sample n) (-(gAB.sample n - dSample))
        rw [← hsp, Norm.Basic.normSq_neg] at h1; exact h1
      have h2cl : 2 * normSq (gAB.sample n - dSample) ≤ c / 4 := by
        have hm := rat_mul_le_mul_left_direct hcl.le (by decide +kernel : (0 : Rational) ≤ 2)
        have hR : (2 : Rational) * (c / 8) = c / 4 := by
          rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
          have hc : (2 : Rational) * (8 : Rational)⁻¹ = (4 : Rational)⁻¹ := by decide +kernel
          have hre : (2 : Rational) * (c * (8 : Rational)⁻¹) = c * (2 * (8 : Rational)⁻¹) := by
            ring0
          rw [hre, hc]
        rw [hR] at hm; exact hm
      have h2AB : 3 * c / 4 ≤ 2 * normSq (gAB.sample n) := by
        have hsum := hdLow.trans (htri.trans
          (Arithmetic.add_le_add_direct (Basic.le_refl _) h2cl))
        have hsub := Arithmetic.add_le_add_right_direct hsum (-(c / 4))
        have hL : c + -(c / 4) = 3 * c / 4 := by
          rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
          have hc : (1 : Rational) - (4 : Rational)⁻¹ = 3 * (4 : Rational)⁻¹ := by decide +kernel
          have hre : c + -(c * (4 : Rational)⁻¹) = (1 - (4 : Rational)⁻¹) * c := by ring0
          rw [hre, hc]; ring0
        have hR : 2 * normSq (gAB.sample n) + c / 4 + -(c / 4) = 2 * normSq (gAB.sample n) := by
          ring0
        rw [hL, hR] at hsub; exact hsub
      have hABge : 3 * c / 8 ≤ normSq (gA.sample n) * normSq (gB.sample n) := by
        have hm := rat_mul_le_mul_left_direct h2AB (by decide +kernel : (0 : Rational) ≤ (2 : Rational)⁻¹)
        have hL : (2 : Rational)⁻¹ * (3 * c / 4) = 3 * c / 8 := by
          rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
          have hc : (2 : Rational)⁻¹ * (3 * (4 : Rational)⁻¹) = 3 * (8 : Rational)⁻¹ := by
            decide +kernel
          have hre : (2 : Rational)⁻¹ * (3 * c * (4 : Rational)⁻¹) =
              ((2 : Rational)⁻¹ * (3 * (4 : Rational)⁻¹)) * c := by ring0
          rw [hre, hc]; ring0
        have hR : (2 : Rational)⁻¹ * (2 * normSq (gAB.sample n)) =
            normSq (gA.sample n) * normSq (gB.sample n) := by
          have hc : (2 : Rational)⁻¹ * 2 = 1 := by decide +kernel
          have hre : (2 : Rational)⁻¹ * (2 * normSq (gAB.sample n)) =
              ((2 : Rational)⁻¹ * 2) * normSq (gAB.sample n) := by ring0
          rw [hre, hc]; change 1 * normSq (gA.sample n * gB.sample n) = _
          rw [Norm.Basic.normSq_mul]; ring0
        rw [hL, hR] at hm; exact hm
      have hAle : normSq (gA.sample n) ≤ M := by
        have h1 := gA.sample_bounded n
        have h2 := Arithmetic.add_le_add_direct h1 (by decide +kernel : (0 : Rational) ≤ 1)
        have h0 : normSq (gA.sample n) + 0 = normSq (gA.sample n) := by ring0
        have h3 := Arithmetic.add_le_add_direct (Basic.le_refl (normSq (gA.sample n)))
          (by decide +kernel : (0 : Rational) ≤ 1)
        exact h1.trans (by
          have h4 := Arithmetic.add_le_add_direct (Basic.le_refl gA.centerBound)
            (by decide +kernel : (0 : Rational) ≤ 1)
          have h0' : gA.centerBound + 0 = gA.centerBound := by ring0
          rw [h0'] at h4; exact h4)
      have hprodLe : normSq (gA.sample n) * normSq (gB.sample n) ≤ M * normSq (gB.sample n) :=
        rat_mul_le_mul_right_direct hAle (Norm.Basic.normSq_nonneg _)
      have hMge := hABge.trans hprodLe
      have hdiv := rat_mul_le_mul_left_direct hMge (Field.inv_pos_direct hMpos).le
      have hL : M⁻¹ * (3 * c / 8) = 16 * margin := by
        unfold margin
        rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
          Fraction.Field.div_eq_mul_inv_direct]
        have hc : (16 : Rational) * (3 * (128 : Rational)⁻¹) = 3 * (8 : Rational)⁻¹ := by
          decide +kernel
        have hre1 : M⁻¹ * (3 * c * (8 : Rational)⁻¹) = (3 * (8 : Rational)⁻¹) * (c * M⁻¹) := by
          ring0
        have hre2 : 16 * (3 * c * (128 : Rational)⁻¹ * M⁻¹) =
            (16 * (3 * (128 : Rational)⁻¹)) * (c * M⁻¹) := by ring0
        rw [hre1, hre2, hc]
      have hR : M⁻¹ * (M * normSq (gB.sample n)) = normSq (gB.sample n) := by
        have hre : M⁻¹ * (M * normSq (gB.sample n)) = (M⁻¹ * M) * normSq (gB.sample n) := by ring0
        rw [hre, Fraction.Field.inv_mul_cancel M (pos_ne_zero hMpos)]; ring0
      rw [hL, hR] at hdiv; exact hdiv)
  exact Division.Prepared.transport hprepB (CoherentEvaluation.named_agrees B).symm

/-- Constructive equivalence of two `GeometricApproximation`s whose samples agree within any
positive tolerance beyond a computable index. -/
private def equivalent_of_pointwise_close (g1 g2 : GeometricApproximation)
    (hclose : ∀ target : Rational, 0 < target →
      { n0 : Nat // ∀ n : Nat, n0 ≤ n → normSq (g1.sample n - g2.sample n) < target }) :
    Equivalent g1.toApproximation g2.toApproximation where
  compare leftStart rightStart target htarget := by
    have ht9 : 0 < target / 9 := rat_div_pos htarget (by decide +kernel)
    let n1 := Geometric.Search.firstQuarterBelow g1.errorScale leftStart (target / 9)
    let n2 := Geometric.Search.firstQuarterBelow g2.errorScale rightStart (target / 9)
    let ⟨n3, hn3⟩ := hclose (target / 9) ht9
    let n := n1 + n2 + n3
    refine
      { leftIndex := n
        rightIndex := n
        left_ge := (Geometric.Search.firstQuarterBelow_ge g1.errorScale leftStart (target / 9)).trans
          (by omega0)
        right_ge := (Geometric.Search.firstQuarterBelow_ge g2.errorScale rightStart (target / 9)).trans
          (by omega0)
        close := fun {l r} hl hr => ?_ }
    have hsp : g1.sample l - g2.sample r =
        (g1.sample l - g1.sample n) + (g1.sample n - g2.sample n) + (g2.sample n - g2.sample r) := by
      ring0
    change normSq (g1.sample l - g2.sample r) < target
    rw [hsp]
    have htri := normSq_add3_le_three_local
      (g1.sample l - g1.sample n) (g1.sample n - g2.sample n) (g2.sample n - g2.sample r)
    have h1 : normSq (g1.sample l - g1.sample n) < target / 9 :=
      rat_lt_of_le_of_lt ((g1.later_close hl).trans
        (quarterRadius_antitone g1.errorScale_nonneg (by omega0 : n1 ≤ n)))
        (Geometric.Search.firstQuarterBelow_accurate g1.errorScale g1.errorScale_nonneg
          leftStart (target / 9) ht9)
    have h2 : normSq (g1.sample n - g2.sample n) < target / 9 := hn3 n (by omega0)
    have h3 : normSq (g2.sample n - g2.sample r) < target / 9 := by
      have hneg : g2.sample n - g2.sample r = -(g2.sample r - g2.sample n) := by ring0
      rw [hneg, Norm.Basic.normSq_neg]
      exact rat_lt_of_le_of_lt ((g2.later_close hr).trans
        (quarterRadius_antitone g2.errorScale_nonneg (by omega0 : n2 ≤ n)))
        (Geometric.Search.firstQuarterBelow_accurate g2.errorScale g2.errorScale_nonneg
          rightStart (target / 9) ht9)
    have hm1 := Arithmetic.mul_lt_mul_of_pos_left_direct (by decide +kernel : (0 : Rational) < 3) h1
    have hm2 := Arithmetic.mul_lt_mul_of_pos_left_direct (by decide +kernel : (0 : Rational) < 3) h2
    have hm3 := Arithmetic.mul_lt_mul_of_pos_left_direct (by decide +kernel : (0 : Rational) < 3) h3
    have hsum12 := rat_add_lt_add_of_lt_of_le hm1 hm2.le
    have hsum123 := rat_add_lt_add_of_lt_of_le hsum12 hm3.le
    have hR : 3 * (target / 9) + 3 * (target / 9) + 3 * (target / 9) = target := by
      rw [Fraction.Field.div_eq_mul_inv_direct]
      have hc : (9 : Rational) * (9 : Rational)⁻¹ = 1 := by decide +kernel
      have hre : 3 * (target * (9 : Rational)⁻¹) + 3 * (target * (9 : Rational)⁻¹) +
          3 * (target * (9 : Rational)⁻¹) = target * (9 * (9 : Rational)⁻¹) := by ring0
      rw [hre, hc]; ring0
    rw [hR] at hsum123
    exact rat_lt_of_le_of_lt htri hsum123

/-! ## Shared algebraic annihilator of `i * α` via `quadImagPoly Q` -/

private def quadImagPoly_annihilates_rotate (Q : List Int) (α : CoherentNamed)
    (hQzero : NamedEquivalent (Horner.polynomialEval (toDenseGaussian Q) α).name (Named.exact 0)) :
    NamedEquivalent
      (Horner.polynomialEval (toDenseGaussian (quadImagPoly Q)) (CoherentNamed.rotate α)).name
      (Named.exact 0) := by
  let gα := GeometricApproximation.ofNamed α.name
  let gi := GeometricApproximation.exact imaginaryUnit
  let gRot := gi.mul gα
  have hRotAg : NamedEquivalent (CoherentNamed.rotate α).name gRot.toApproximation.toNamed :=
    CoherentEvaluation.mul_agrees (CoherentNamed.Coherence.exact imaginaryUnit) α gi gα
      (CoherentEvaluation.exact_agrees imaginaryUnit) (CoherentEvaluation.named_agrees α)
  let evalRotG := Evaluation.evaluate (toDenseGaussian (quadImagPoly Q)) gRot
  let evalPosG := Evaluation.evaluate (toDenseGaussian Q) gα
  let evalNegG := Evaluation.evaluate (toDenseGaussian Q) gα.neg
  let prodG := evalNegG.mul evalPosG
  have hsamplesEq : ∀ n : Nat, evalRotG.sample n = prodG.sample n := by
    intro n
    change (toDenseGaussian (quadImagPoly Q)).eval (imaginaryUnit * gα.sample n) =
      (toDenseGaussian Q).eval (-(gα.sample n)) * (toDenseGaussian Q).eval (gα.sample n)
    rw [eval_toDenseGaussian, eval_toDenseGaussian, eval_toDenseGaussian, eval_quadImagPoly]
    have hii1 : imaginaryUnit * (imaginaryUnit * gα.sample n) = -(gα.sample n) := by
      have hii : imaginaryUnit * imaginaryUnit = (-1 : Canonical) := by decide +kernel
      have hre : imaginaryUnit * (imaginaryUnit * gα.sample n) =
          (imaginaryUnit * imaginaryUnit) * gα.sample n := by ring0
      rw [hre, hii]; ring0
    have hii2 : -imaginaryUnit * (imaginaryUnit * gα.sample n) = gα.sample n := by
      have hii : (-imaginaryUnit) * imaginaryUnit = (1 : Canonical) := by decide +kernel
      have hre : -imaginaryUnit * (imaginaryUnit * gα.sample n) =
          ((-imaginaryUnit) * imaginaryUnit) * gα.sample n := by ring0
      rw [hre, hii]; ring0
    rw [hii1, hii2]
  have hAg1 := CoherentEvaluation.evaluate_agrees (toDenseGaussian (quadImagPoly Q))
    (CoherentNamed.rotate α) gRot hRotAg
  have hEqProd : NamedEquivalent evalRotG.toApproximation.toNamed prodG.toApproximation.toNamed :=
    approximationEquivalent_toNamed
      (Sequence.Equivalence.approximationEquivalentOfSamplesEq
        evalRotG.toApproximation prodG.toApproximation hsamplesEq)
  let evalNegC := Horner.polynomialEval (toDenseGaussian Q) (CoherentNamed.neg α)
  let evalPosC := Horner.polynomialEval (toDenseGaussian Q) α
  have hNegAg := CoherentEvaluation.evaluate_agrees (toDenseGaussian Q) (CoherentNamed.neg α) gα.neg
    (CoherentEvaluation.neg_agrees α gα (CoherentEvaluation.named_agrees α))
  have hPosAg := CoherentEvaluation.evaluate_agrees (toDenseGaussian Q) α gα
    (CoherentEvaluation.named_agrees α)
  have hMulAg := CoherentEvaluation.mul_agrees evalNegC evalPosC evalNegG evalPosG hNegAg hPosAg
  have hMulZero : NamedEquivalent (CoherentNamed.mul evalNegC evalPosC).name (Named.exact 0) :=
    (Congruence.coherentMul_respects evalNegC evalNegC evalPosC (CoherentNamed.Coherence.exact 0)
      (NamedEquivalent.refl _) hQzero).trans
      (Approximation.Gaussian.Arithmetic.Mul.coherentMul_zero_right evalNegC)
  exact hAg1.trans (hEqProd.trans (hMulAg.symm.trans hMulZero))

/-! ## Polynomial degree/leading-coefficient helpers for `cos` and `sin` lifts -/

private def ipow (p : List Int) : Nat → List Int
  | 0 => [1]
  | n + 1 => imul p (ipow p n)

private theorem eval_ipow (p : List Int) (z : Canonical) :
    ∀ n : Nat, eval (ipow p n) z = (eval p z) ^ n
  | 0 => by
      change ((1 : Int) : Canonical) + z * 0 = 1
      have h1 : ((1 : Int) : Canonical) = 1 := rfl
      rw [h1]; ring0
  | n + 1 => by
      change eval (imul p (ipow p n)) z = (eval p z) ^ (n + 1)
      rw [eval_imul, eval_ipow p z n, pow_succ]
      exact (show ∀ a b : Canonical, a * b = b * a from fun _ _ => by ring0) _ _

private theorem coeff_imul_vanish (p q : List Int) (a b : Nat)
    (hp : ∀ i : Nat, a < i → coeff p i = 0)
    (hq : ∀ j : Nat, b < j → coeff q j = 0) :
    (∀ k : Nat, a + b < k → coeff (imul p q) k = 0) ∧
    coeff (imul p q) (a + b) = coeff p a * coeff q b := by
  constructor
  · intro k hk
    rw [coeff_imul]
    refine (Prefix.prefixSum_congr (k + 1) _ (fun _ => 0) (fun i hi => ?_)).trans
      (Prefix.prefixSum_zero_values _)
    cases Nat.decLt a i with
    | isTrue hgt => rw [hp i hgt]; ring0
    | isFalse hle =>
        have hgt2 : b < k - i := by omega0
        rw [hq (k - i) hgt2]; ring0
  · rw [coeff_imul]
    have hsingle : ∀ (n idx : Nat) (f : Nat → Int), idx < n →
        (∀ i : Nat, i < n → i ≠ idx → f i = 0) → Prefix.prefixSum n f = f idx := by
      intro n; induction n with
      | zero => intro idx _ h; omega0
      | succ n ihn =>
          intro idx f hlt hzero
          cases idx with
          | zero =>
              rw [Prefix.prefixSum_succ]
              have hrest : Prefix.prefixSum n (fun k => f (k + 1)) = 0 :=
                (Prefix.prefixSum_congr n _ (fun _ => 0)
                  (fun k hk => hzero (k + 1) (by omega0) (by omega0))).trans
                  (Prefix.prefixSum_zero_values _)
              rw [hrest]; ring0
          | succ j =>
              rw [Prefix.prefixSum_succ, hzero 0 (by omega0) (by omega0),
                ihn j (fun k => f (k + 1)) (by omega0)
                  (fun k hk hne => hzero (k + 1) (by omega0) (by omega0))]
              ring0
    have hres := hsingle (a + b + 1) a (fun i => coeff p i * coeff q (a + b - i)) (by omega0) (by
      intro i hi hne
      cases Nat.decLt a i with
      | isTrue hgt => rw [hp i hgt]; ring0
      | isFalse hle =>
          have hgt2 : b < a + b - i := by omega0
          rw [hq (a + b - i) hgt2]; ring0)
    have hsub : a + b - a = b := by omega0
    rw [hres, hsub]

private def intPow (a : Int) : Nat → Int
  | 0 => 1
  | n + 1 => a * intPow a n

private theorem coeff_ipow_spec (p : List Int) (deg : Nat)
    (hp : ∀ i : Nat, deg < i → coeff p i = 0) :
    ∀ n : Nat,
      (∀ k : Nat, n * deg < k → coeff (ipow p n) k = 0) ∧
      coeff (ipow p n) (n * deg) = intPow (coeff p deg) n
  | 0 => by
      constructor
      · intro k hk
        cases k with
        | zero => omega0
        | succ k' => rfl
      · have h0 : 0 * deg = 0 := Nat.zero_mul deg
        rw [h0]; rfl
  | n + 1 => by
      have ih := coeff_ipow_spec p deg hp n
      have hmul := coeff_imul_vanish p (ipow p n) deg (n * deg) hp ih.1
      have hdeg : deg + n * deg = (n + 1) * deg := by
        rw [Nat.succ_mul]; omega0
      constructor
      · intro k hk
        change coeff (imul p (ipow p n)) k = 0
        exact hmul.1 k (by omega0)
      · change coeff (imul p (ipow p n)) ((n + 1) * deg) =
          coeff p deg * intPow (coeff p deg) n
        rw [← hdeg, hmul.2, ih.2]

private theorem coeff_const_poly_vanish (c : Int) :
    ∀ i : Nat, 0 < i → coeff [c] i = 0
  | 0, h => by omega0
  | _ + 1, _ => rfl

private theorem coeff_twoX_vanish : ∀ i : Nat, 1 < i → coeff ([0, 2] : List Int) i = 0
  | 0, h => by omega0
  | 1, h => by omega0
  | _ + 2, _ => rfl

private theorem coeff_xSqAddOne_vanish : ∀ i : Nat, 2 < i → coeff ([1, 0, 1] : List Int) i = 0
  | 0, h => by omega0
  | 1, h => by omega0
  | 2, h => by omega0
  | _ + 3, _ => rfl

private theorem coeff_fourXSq_vanish : ∀ i : Nat, 2 < i → coeff ([0, 0, 4] : List Int) i = 0
  | 0, h => by omega0
  | 1, h => by omega0
  | 2, h => by omega0
  | _ + 3, _ => rfl

private theorem coeff_negXSqSubOneSq_vanish :
    ∀ i : Nat, 4 < i → coeff ([-1, 0, 2, 0, -1] : List Int) i = 0
  | 0, h => by omega0
  | 1, h => by omega0
  | 2, h => by omega0
  | 3, h => by omega0
  | 4, h => by omega0
  | _ + 5, _ => rfl

private theorem prefixSum_can_add (n : Nat) (f g : Nat → Canonical) :
    Prefix.prefixSum n (fun k => f k + g k) = Prefix.prefixSum n f + Prefix.prefixSum n g := by
  induction n generalizing f g with
  | zero => change (0 : Canonical) = 0 + 0; ring0
  | succ n ihn =>
      rw [Prefix.prefixSum_succ, Prefix.prefixSum_succ, Prefix.prefixSum_succ, ihn]
      ring0

private theorem prefixSum_can_sub (n : Nat) (f g : Nat → Canonical) :
    Prefix.prefixSum n (fun k => f k - g k) = Prefix.prefixSum n f - Prefix.prefixSum n g := by
  induction n generalizing f g with
  | zero => change (0 : Canonical) = 0 - 0; ring0
  | succ n ihn =>
      rw [Prefix.prefixSum_succ, Prefix.prefixSum_succ, Prefix.prefixSum_succ, ihn]
      ring0

private theorem prefixSum_can_mul_left (c : Canonical) (n : Nat) (f : Nat → Canonical) :
    c * Prefix.prefixSum n f = Prefix.prefixSum n (fun k => c * f k) := by
  induction n generalizing f with
  | zero => change c * 0 = 0; ring0
  | succ n ihn =>
      rw [Prefix.prefixSum_succ, Prefix.prefixSum_succ, ← ihn]; ring0

private theorem prefixSum_snoc_can (f : Nat → Canonical) :
    ∀ n : Nat, Prefix.prefixSum (n + 1) f = Prefix.prefixSum n f + f n
  | 0 => by
      rw [Prefix.prefixSum_succ, Prefix.prefixSum_zero, Prefix.prefixSum_zero]; ring0
  | n + 1 => by
      have h1 := Prefix.prefixSum_succ (n + 1) f
      have h2 := Prefix.prefixSum_succ n f
      have h3 := prefixSum_snoc_can (fun k => f (k + 1)) n
      rw [h1, h3, h2]; ring0

private theorem normSq_prefixSum_le (n : Nat) (f : Nat → Canonical) (B : Rational) (hB : 0 ≤ B)
    (hf : ∀ k : Nat, k < n → normSq (f k) ≤ B ^ 2) :
    normSq (Prefix.prefixSum n f) ≤ ((n : Rational) * B) ^ 2 := by
  induction n generalizing f with
  | zero =>
      rw [Prefix.prefixSum_zero, Norm.Basic.normSq_zero]
      exact Arithmetic.sq_nonneg_direct _
  | succ n ihn =>
      rw [Prefix.prefixSum_succ]
      have h1 := hf 0 (Nat.zero_lt_succ n)
      have h2 := ihn (fun k => f (k + 1)) (fun k hk => hf (k + 1) (Nat.succ_lt_succ hk))
      have hadd := normSq_add_le_sq_nonneg hB
        (Arithmetic.mul_nonneg_direct (natCast_nonneg n) hB) h1 h2
      have hre : B + (n : Rational) * B = ((n + 1 : Nat) : Rational) * B := by
        rw [Nat.cast_succ]; ring0
      rw [hre] at hadd; exact hadd

private theorem normSq_prefixSum_scale_le (n : Nat) (f : Nat → Canonical) (B : Rational)
    (hB : 0 ≤ B) (D : Rational) (hD : 0 ≤ D)
    (hf : ∀ k : Nat, k < n → normSq (f k) ≤ B ^ 2 * D) :
    normSq (Prefix.prefixSum n f) ≤ ((n : Rational) * B) ^ 2 * D := by
  induction n generalizing f with
  | zero =>
      rw [Prefix.prefixSum_zero, Norm.Basic.normSq_zero]
      exact Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct _) hD
  | succ n ihn =>
      rw [Prefix.prefixSum_succ]
      have h1 := hf 0 (Nat.zero_lt_succ n)
      have h2 := ihn (fun k => f (k + 1)) (fun k hk => hf (k + 1) (Nat.succ_lt_succ hk))
      have hsub := normSq_add_sub_sq_local (f 0) (Prefix.prefixSum n (fun k => f (k + 1)))
      have hm := Arithmetic.mul_le_mul_direct h1 h2 (Norm.Basic.normSq_nonneg _)
        (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct B) hD)
      have h4 := rat_mul_le_mul_left_direct hm (by decide +kernel : (0 : Rational) ≤ 4)
      have hR4 : (4 : Rational) * (B ^ 2 * D * (((n : Rational) * B) ^ 2 * D)) =
          (2 * B * ((n : Rational) * B) * D) ^ 2 :=
        (show ∀ a b d : Rational, 4 * (a ^ 2 * d * (b ^ 2 * d)) = (2 * a * b * d) ^ 2 from
          fun _ _ _ => by ring0) B ((n : Rational) * B) D
      rw [hR4] at h4
      have hcross : normSq (f 0 + Prefix.prefixSum n (fun k => f (k + 1))) -
            normSq (f 0) - normSq (Prefix.prefixSum n (fun k => f (k + 1))) ≤
          2 * B * ((n : Rational) * B) * D :=
        rat_le_of_sq_le_sq_of_nonneg (hsub.trans h4)
          (Arithmetic.mul_nonneg_direct
            (Arithmetic.mul_nonneg_direct
              (Arithmetic.mul_nonneg_direct (by decide +kernel) hB)
              (Arithmetic.mul_nonneg_direct (natCast_nonneg n) hB))
            hD)
      have h12 := Arithmetic.add_le_add_direct h1 h2
      have h123 := Arithmetic.add_le_add_direct h12 hcross
      have hL : normSq (f 0) + normSq (Prefix.prefixSum n (fun k => f (k + 1))) +
          (normSq (f 0 + Prefix.prefixSum n (fun k => f (k + 1))) -
            normSq (f 0) - normSq (Prefix.prefixSum n (fun k => f (k + 1)))) =
          normSq (f 0 + Prefix.prefixSum n (fun k => f (k + 1))) :=
        (show ∀ u v s : Rational, u + v + (s - u - v) = s from fun _ _ _ => by ring0) _ _ _
      have hR : B ^ 2 * D + ((n : Rational) * B) ^ 2 * D +
          2 * B * ((n : Rational) * B) * D = (((n + 1 : Nat) : Rational) * B) ^ 2 * D := by
        rw [Nat.cast_succ]
        exact (show ∀ a b d : Rational,
            b ^ 2 * d + (a * b) ^ 2 * d + 2 * b * (a * b) * d = ((a + 1) * b) ^ 2 * d from
          fun _ _ _ => by ring0) (n : Rational) B D
      rw [hL, hR] at h123; exact h123

private theorem coeff_natAbs_le_coeffSumAbs : ∀ (P : List Int) (k : Nat),
    (coeff P k).natAbs ≤ coeffSumAbs P
  | [], _ => Nat.zero_le 0
  | _ :: _, 0 => Nat.le_add_right _ _
  | _ :: rest, k + 1 => (coeff_natAbs_le_coeffSumAbs rest k).trans (Nat.le_add_left _ _)

private theorem coeff_eq_zero_of_length_le : ∀ (P : List Int) (k : Nat), P.length ≤ k → coeff P k = 0
  | [], _, _ => rfl
  | _ :: _, 0, h => False.elim (by change _ + 1 ≤ 0 at h; omega0)
  | _ :: rest, k + 1, h =>
      coeff_eq_zero_of_length_le rest k (by change rest.length + 1 ≤ k + 1 at h; omega0)

private def ineg : List Int → List Int
  | [] => []
  | a :: rest => (-a) :: ineg rest

private theorem eval_ineg (p : List Int) (z : Canonical) :
    eval (ineg p) z = -(eval p z) := by
  induction p with
  | nil => change (0 : Canonical) = -0; ring0
  | cons a rest ih =>
      change eval ((-a) :: ineg rest) z = -(eval (a :: rest) z)
      have hneg : ((-a : Int) : Canonical) = -(a : Canonical) := by
        have h0 : (0 : Int) - a = -a := by ring0
        rw [← h0, IntCast.sub, IntCast.cast_zero]; ring0
      rw [eval_cons, eval_cons, ih, hneg]; ring0

private theorem coeff_ineg : ∀ (p : List Int) (k : Nat), coeff (ineg p) k = -(coeff p k)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: rest, k + 1 => coeff_ineg rest k

private def isub (p q : List Int) : List Int := iadd p (ineg q)

private theorem eval_isub (p q : List Int) (z : Canonical) :
    eval (isub p q) z = eval p z - eval q z := by
  unfold isub; rw [eval_iadd, eval_ineg]; ring0

private theorem coeff_isub (p q : List Int) (k : Nat) :
    coeff (isub p q) k = coeff p k - coeff q k := by
  unfold isub; rw [coeff_iadd, coeff_ineg]; ring0

private theorem pow_add_can (z : Canonical) (a : Nat) : ∀ b : Nat, z ^ (a + b) = z ^ a * z ^ b
  | 0 => by rw [Nat.add_zero, pow_zero]; ring0
  | b + 1 => by
      rw [Nat.add_succ, pow_succ, pow_succ, pow_add_can z a b]
      exact (show ∀ u v w : Canonical, u * v * w = u * (v * w) from fun _ _ _ => by ring0) _ _ _

private theorem mul_pow_can (z w : Canonical) : ∀ k : Nat, (z * w) ^ k = z ^ k * w ^ k
  | 0 => by rw [pow_zero, pow_zero, pow_zero]; ring0
  | k + 1 => by
      rw [pow_succ, pow_succ, pow_succ, mul_pow_can z w k]
      exact (show ∀ a b c d : Canonical, a * b * (c * d) = a * c * (b * d) from
        fun _ _ _ _ => by ring0) _ _ _ _

private theorem eval_eq_prefixSum_of_length (P : List Int) (z : Canonical) :
    ∀ d : Nat, P.length ≤ d + 1 →
      eval P z = Prefix.prefixSum (d + 1) (fun j : Nat => (coeff P j : Canonical) * z ^ j) := by
  intro d; induction d generalizing P with
  | zero =>
      intro hlen
      rw [Prefix.prefixSum_succ, Prefix.prefixSum_zero, pow_zero]
      cases P with
      | nil => change (0 : Canonical) = ((0 : Int) : Canonical) * 1 + 0; rw [IntCast.cast_zero]; ring0
      | cons a rest =>
          cases rest with
          | nil =>
              rw [eval_cons]; change (a : Canonical) + z * 0 = (a : Canonical) * 1 + 0; ring0
          | cons _ _ => exact False.elim (by change _ + 2 ≤ 1 at hlen; omega0)
  | succ d ihd =>
      intro hlen
      rw [Prefix.prefixSum_succ, pow_zero]
      cases P with
      | nil =>
          have h0 : Prefix.prefixSum (d + 1) (fun k : Nat => (coeff [] (k + 1) : Canonical) * z ^ (k + 1)) = 0 :=
            (Prefix.prefixSum_congr (d + 1) _ (fun _ => 0) (fun k _ => by
              change ((0 : Int) : Canonical) * z ^ (k + 1) = 0
              rw [IntCast.cast_zero]; ring0)).trans (Prefix.prefixSum_zero_values _)
          rw [h0]; change (0 : Canonical) = ((0 : Int) : Canonical) * 1 + 0
          rw [IntCast.cast_zero]; ring0
      | cons a rest =>
          rw [eval_cons, ihd rest (by change rest.length + 1 ≤ d + 2 at hlen; omega0),
            prefixSum_can_mul_left]
          have hcong : Prefix.prefixSum (d + 1) (fun j : Nat => z * ((coeff rest j : Canonical) * z ^ j)) =
              Prefix.prefixSum (d + 1) (fun k : Nat => (coeff (a :: rest) (k + 1) : Canonical) * z ^ (k + 1)) := by
            apply Prefix.prefixSum_congr
            intro k _
            change z * ((coeff rest k : Canonical) * z ^ k) = (coeff rest k : Canonical) * z ^ (k + 1)
            rw [pow_succ]
            exact (show ∀ u v w : Canonical, u * (v * w) = v * (w * u) from
              fun _ _ _ => by ring0) _ _ _
          rw [hcong]; change (a : Canonical) + _ = (a : Canonical) * 1 + _; ring0

/-! ## Cosine transcendence lift: `cosLiftPoly` and `prepared_poly_cos_algebraic` -/

private def cosLiftAux (P2 : List Int) (d : Nat) : Nat → List Int
  | 0 => []
  | k + 1 =>
      let term := imul [coeff P2 k] (imul (ipow [0, 2] (d - k)) (ipow [1, 0, 1] k))
      iadd (cosLiftAux P2 d k) term

/-- Integer polynomial `∑_{k=0}^d c_k (2 X)^{d - k} (X^2 + 1)^k` such that
`(2 u)^d P2((u + u⁻¹) / 2) = cosLiftPoly P2 d (u)`. -/
private def cosLiftPoly (P2 : List Int) (d : Nat) : List Int :=
  cosLiftAux P2 d (d + 1)

private theorem eval_cosLiftAux (P2 : List Int) (d : Nat) (u : Canonical) :
    ∀ n : Nat,
      eval (cosLiftAux P2 d n) u =
        Prefix.prefixSum n (fun k : Nat =>
          (coeff P2 k : Canonical) * (2 * u) ^ (d - k) * (u ^ 2 + 1) ^ k)
  | 0 => rfl
  | n + 1 => by
      change eval (iadd (cosLiftAux P2 d n)
        (imul [coeff P2 n] (imul (ipow [0, 2] (d - n)) (ipow [1, 0, 1] n)))) u = _
      rw [eval_iadd, eval_cosLiftAux P2 d u n, prefixSum_snoc_can, eval_imul, eval_imul,
        eval_ipow, eval_ipow]
      have hc : eval [coeff P2 n] u = (coeff P2 n : Canonical) := by
        rw [eval_cons]; change (coeff P2 n : Canonical) + u * 0 = _; ring0
      have h2u : eval ([0, 2] : List Int) u = 2 * u := by
        rw [eval_cons, eval_cons, IntCast.cast_zero]
        change (0 : Canonical) + u * (((2 : Int) : Canonical) + u * 0) = 2 * u
        have h2 : ((2 : Int) : Canonical) = 2 := rfl
        rw [h2]; ring0
      have hsq : eval ([1, 0, 1] : List Int) u = u ^ 2 + 1 := by
        rw [eval_cons, eval_cons, eval_cons, IntCast.cast_zero]
        change ((1 : Int) : Canonical) + u * (0 + u * (((1 : Int) : Canonical) + u * 0)) = u ^ 2 + 1
        have h1 : ((1 : Int) : Canonical) = 1 := rfl
        rw [h1]; ring0
      rw [hc, h2u, hsq]
      exact (show ∀ s a b c : Canonical, s + a * (b * c) = s + a * b * c from
        fun _ _ _ _ => by ring0) _ _ _ _

private theorem coeff_cosLiftAux_vanish (P2 : List Int) (d : Nat) :
    ∀ n : Nat, n ≤ d → coeff (cosLiftAux P2 d n) (2 * d) = 0
  | 0, _ => rfl
  | n + 1, hn => by
      change coeff (iadd (cosLiftAux P2 d n)
        (imul [coeff P2 n] (imul (ipow [0, 2] (d - n)) (ipow [1, 0, 1] n)))) (2 * d) = 0
      rw [coeff_iadd, coeff_cosLiftAux_vanish P2 d n (by omega0)]
      have h1 := coeff_ipow_spec [0, 2] 1 coeff_twoX_vanish (d - n)
      have h2 := coeff_ipow_spec [1, 0, 1] 2 coeff_xSqAddOne_vanish n
      have h12 := coeff_imul_vanish _ _ ((d - n) * 1) (n * 2) h1.1 h2.1
      have h012 := coeff_imul_vanish [coeff P2 n] _ 0 ((d - n) * 1 + n * 2)
        (coeff_const_poly_vanish _) h12.1
      rw [h012.1 (2 * d) (by omega0)]; ring0

private theorem coeff_cosLiftPoly_top (P2 : List Int) (d : Nat) :
    coeff (cosLiftPoly P2 d) (2 * d) = coeff P2 d := by
  unfold cosLiftPoly
  change coeff (iadd (cosLiftAux P2 d d)
    (imul [coeff P2 d] (imul (ipow [0, 2] (d - d)) (ipow [1, 0, 1] d)))) (2 * d) = coeff P2 d
  rw [coeff_iadd, coeff_cosLiftAux_vanish P2 d d (Nat.le_refl d)]
  have hdd : d - d = 0 := Nat.sub_self d
  rw [hdd]
  have h1 : ∀ i : Nat, 0 < i → coeff (ipow [0, 2] 0) i = 0 :=
    coeff_const_poly_vanish 1
  have h2 := coeff_ipow_spec [1, 0, 1] 2 coeff_xSqAddOne_vanish d
  have h12 := coeff_imul_vanish (ipow [0, 2] 0) (ipow [1, 0, 1] d) 0 (d * 2) h1 h2.1
  have h012 := coeff_imul_vanish [coeff P2 d] _ 0 (0 + d * 2) (coeff_const_poly_vanish _) h12.1
  have hdeg : 0 + (0 + d * 2) = 2 * d := by omega0
  rw [← hdeg, h012.2, h12.2, h2.2]
  have hone : ∀ k : Nat, intPow 1 k = 1 := by
    intro k; induction k with
    | zero => rfl
    | succ k ihk =>
        change (1 : Int) * intPow 1 k = 1
        rw [ihk]; ring0
  change 0 + coeff P2 d * ((1 : Int) * intPow 1 d) = coeff P2 d
  rw [hone d]; ring0

private theorem normSq_cosLift_diff_le (P2 : List Int) (d : Nat) (hP2len : P2.length = d + 1)
    {R : Rational} (hR1 : 1 ≤ R) {u v : Canonical}
    (hu : normSq u ≤ R ^ 2) (hv : normSq v ≤ R ^ 2) :
    let B2 : Rational := 2 * R ^ 2
    normSq ((2 * u) ^ d * eval P2 ((u + v) * Constants.half) - eval (cosLiftPoly P2 d) u) ≤
      (((d + 1 : Nat) : Rational) *
        ((coeffSumAbs P2 : Rational) * (d : Rational) * B2 ^ (2 * d))) ^ 2 *
        normSq (u * v - 1) := by
  intro B2
  have hR0 : 0 ≤ R := (by decide +kernel : (0 : Rational) ≤ 1).trans hR1
  have hRsqGe1 : (1 : Rational) ≤ R ^ 2 := rat_pow_ge_one hR1 2
  have hB2ge1 : (1 : Rational) ≤ B2 := by
    unfold B2
    have h1 := rat_mul_le_mul_left_direct hRsqGe1 (by decide +kernel : (0 : Rational) ≤ 2)
    exact (by decide +kernel : (1 : Rational) ≤ 2 * 1).trans h1
  have hB2pos : 0 ≤ B2 := (by decide +kernel : (0 : Rational) ≤ 1).trans hB2ge1
  have h2RleB2 : 2 * R ≤ B2 := by
    unfold B2
    have h1 := rat_mul_le_mul_left_direct hR1 hR0
    have hL : R * 1 = R := by ring0
    have hR : R * R = R ^ 2 := by ring0
    rw [hL, hR] at h1
    exact rat_mul_le_mul_left_direct h1 (by decide +kernel : (0 : Rational) ≤ 2)
  have h2uNorm : normSq (2 * u) ≤ B2 ^ 2 := by
    have h2 : normSq (2 : Canonical) ≤ (2 : Rational) ^ 2 := by
      have : (2 : Canonical) = ((2 : Int) : Canonical) := rfl
      rw [this, normSq_intCast_eq]; rfl
    exact (normSq_mul_le_sq h2 hu).trans
      (Arithmetic.pow_le_pow_direct
        (Arithmetic.mul_nonneg_direct (by decide +kernel) hR0) h2RleB2 2)
  have hA1Norm : normSq (u ^ 2 + u * v) ≤ B2 ^ 2 := by
    have hu2 : normSq (u ^ 2) ≤ (R ^ 2) ^ 2 := by
      rw [normSq_pow_eq]; exact Arithmetic.pow_le_pow_direct (Norm.Basic.normSq_nonneg u) hu 2
    have huv : normSq (u * v) ≤ (R ^ 2) ^ 2 := by
      have h := normSq_mul_le_sq hu hv
      have hR : R * R = R ^ 2 := by ring0
      rw [hR] at h; exact h
    have hadd := normSq_add_le_sq_nonneg (Arithmetic.sq_nonneg_direct R)
      (Arithmetic.sq_nonneg_direct R) hu2 huv
    have hsum : R ^ 2 + R ^ 2 = B2 := by unfold B2; ring0
    rw [hsum] at hadd; exact hadd
  have hA2Norm : normSq (u ^ 2 + 1) ≤ B2 ^ 2 := by
    have hu2 : normSq (u ^ 2) ≤ (R ^ 2) ^ 2 := by
      rw [normSq_pow_eq]; exact Arithmetic.pow_le_pow_direct (Norm.Basic.normSq_nonneg u) hu 2
    have h1 : normSq (1 : Canonical) ≤ (R ^ 2) ^ 2 := by
      rw [Norm.Basic.normSq_one]
      have hsq := Arithmetic.pow_le_pow_direct (by decide +kernel : (0 : Rational) ≤ 1) hRsqGe1 2
      have h12 : (1 : Rational) ^ 2 = 1 := by ring0
      rw [h12] at hsq; exact hsq
    have hadd := normSq_add_le_sq_nonneg (Arithmetic.sq_nonneg_direct R)
      (Arithmetic.sq_nonneg_direct R) hu2 h1
    have hsum : R ^ 2 + R ^ 2 = B2 := by unfold B2; ring0
    rw [hsum] at hadd; exact hadd
  have hLHS : (2 * u) ^ d * eval P2 ((u + v) * Constants.half) =
      Prefix.prefixSum (d + 1) (fun k : Nat =>
        (coeff P2 k : Canonical) * (2 * u) ^ (d - k) * (u ^ 2 + u * v) ^ k) := by
    rw [eval_eq_prefixSum_of_length P2 _ d hP2len.le, prefixSum_can_mul_left]
    apply Prefix.prefixSum_congr
    intro k hk
    have h2h : (2 : Canonical) * Constants.half = 1 := by decide +kernel
    have harg : (2 * u) * ((u + v) * Constants.half) = u ^ 2 + u * v := by
      have hre : (2 * u) * ((u + v) * Constants.half) =
          ((2 : Canonical) * Constants.half) * (u * (u + v)) := by ring0
      rw [hre, h2h]; ring0
    have hdSplit : d = (d - k) + k := by omega0
    conv_lhs => rw [hdSplit, pow_add_can]
    have hre : (2 * u) ^ (d - k) * (2 * u) ^ k *
          ((coeff P2 k : Canonical) * ((u + v) * Constants.half) ^ k) =
        (coeff P2 k : Canonical) * (2 * u) ^ (d - k) *
          ((2 * u) ^ k * ((u + v) * Constants.half) ^ k) :=
      (show ∀ a b c e : Canonical, a * b * (c * e) = c * a * (b * e) from
        fun _ _ _ _ => by ring0) _ _ _ _
    rw [hre, ← mul_pow_can, harg]
  rw [hLHS, show eval (cosLiftPoly P2 d) u = _ from eval_cosLiftAux P2 d u (d + 1),
    ← prefixSum_can_sub]
  apply normSq_prefixSum_scale_le (d + 1) _ _
    (Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct (natCast_nonneg _) (natCast_nonneg _))
      (rat_pow_nonneg hB2pos (2 * d)))
    (normSq (u * v - 1)) (Norm.Basic.normSq_nonneg _)
  intro k hk
  have hfac : (coeff P2 k : Canonical) * (2 * u) ^ (d - k) * (u ^ 2 + u * v) ^ k -
        (coeff P2 k : Canonical) * (2 * u) ^ (d - k) * (u ^ 2 + 1) ^ k =
      ((coeff P2 k : Canonical) * (2 * u) ^ (d - k)) *
        ((u ^ 2 + u * v) ^ k - (u ^ 2 + 1) ^ k) :=
    (show ∀ a b c e : Canonical, a * b * c - a * b * e = (a * b) * (c - e) from
      fun _ _ _ _ => by ring0) _ _ _ _
  rw [hfac, Norm.Basic.normSq_mul]
  have hcB : normSq (coeff P2 k : Canonical) ≤ (coeffSumAbs P2 : Rational) ^ 2 := by
    rw [normSq_intCast_eq]
    exact Arithmetic.pow_le_pow_direct (natCast_nonneg _)
      (natCast_le (coeff_natAbs_le_coeffSumAbs P2 k)) 2
  have hpowB : normSq ((2 * u) ^ (d - k)) ≤ (B2 ^ d) ^ 2 := by
    rw [normSq_pow_eq]
    have h1 := Arithmetic.pow_le_pow_direct (Norm.Basic.normSq_nonneg _) h2uNorm (d - k)
    rw [rat_sq_pow] at h1
    exact h1.trans (Arithmetic.pow_le_pow_direct (rat_pow_nonneg hB2pos _)
      (rat_pow_mono hB2ge1 (Nat.sub_le d k)) 2)
  have hpre := normSq_mul_le_sq hcB hpowB
  have hdiff := normSq_pow_sub_pow_le hB2ge1 hA1Norm hA2Norm k
  have hargDiff : (u ^ 2 + u * v) - (u ^ 2 + 1) = u * v - 1 := by ring0
  rw [hargDiff] at hdiff
  have hkLe : (k : Rational) * B2 ^ k ≤ (d : Rational) * B2 ^ d :=
    Arithmetic.mul_le_mul_direct (natCast_le (by omega0))
      (rat_pow_mono hB2ge1 (by omega0)) (rat_pow_nonneg hB2pos k) (natCast_nonneg d)
  have hdiff2 : normSq ((u ^ 2 + u * v) ^ k - (u ^ 2 + 1) ^ k) ≤
      ((d : Rational) * B2 ^ d) ^ 2 * normSq (u * v - 1) :=
    hdiff.trans (rat_mul_le_mul_right_direct
      (Arithmetic.pow_le_pow_direct
        (Arithmetic.mul_nonneg_direct (natCast_nonneg k) (rat_pow_nonneg hB2pos k)) hkLe 2)
      (Norm.Basic.normSq_nonneg _))
  have hm := Arithmetic.mul_le_mul_direct hpre hdiff2 (Norm.Basic.normSq_nonneg _)
    (Arithmetic.sq_nonneg_direct _)
  have hR : ((coeffSumAbs P2 : Rational) * B2 ^ d) ^ 2 *
        (((d : Rational) * B2 ^ d) ^ 2 * normSq (u * v - 1)) =
      ((coeffSumAbs P2 : Rational) * (d : Rational) * B2 ^ (2 * d)) ^ 2 * normSq (u * v - 1) := by
    have h2d : 2 * d = d + d := by omega0
    have hpow2 : B2 ^ (2 * d) = B2 ^ d * B2 ^ d := by
      rw [h2d]
      have hpa : ∀ a b : Nat, B2 ^ (a + b) = B2 ^ a * B2 ^ b := by
        intro a b; induction b with
        | zero => rw [Nat.add_zero, pow_zero]; ring0
        | succ b ihb =>
            rw [Nat.add_succ, pow_succ, pow_succ, ihb]
            exact (show ∀ x y z : Rational, x * y * z = x * (y * z) from
              fun _ _ _ => by ring0) _ _ _
      exact hpa d d
    rw [hpow2]
    exact (show ∀ c p e s : Rational,
        (c * p) ^ 2 * ((e * p) ^ 2 * s) = (c * e * (p * p)) ^ 2 * s from
      fun _ _ _ _ => by ring0) _ _ _ _
  rw [hR] at hm; exact hm

private def powGeom (g : GeometricApproximation) : Nat → GeometricApproximation
  | 0 => GeometricApproximation.exact 1
  | n + 1 => (powGeom g n).mul g

private theorem powGeom_sample (g : GeometricApproximation) (idx : Nat) :
    ∀ n : Nat, (powGeom g n).sample idx = (g.sample idx) ^ n
  | 0 => by rw [pow_zero]; rfl
  | n + 1 => by
      change (powGeom g n).sample idx * g.sample idx = (g.sample idx) ^ (n + 1)
      rw [powGeom_sample g idx n, pow_succ]

private def powGeom_agrees (x : CoherentNamed) (g : GeometricApproximation)
    (hx : NamedEquivalent x.name g.toApproximation.toNamed) :
    ∀ n : Nat,
      NamedEquivalent (Power.namedPower x n).name (powGeom g n).toApproximation.toNamed
  | 0 => CoherentEvaluation.exact_agrees 1
  | n + 1 =>
      CoherentEvaluation.mul_agrees (Power.namedPower x n) x (powGeom g n) g
        (powGeom_agrees x g hx n) hx

private theorem sq_add_one_pos (x : Rational) : 0 < x ^ 2 + 1 := by
  have hcomm : x ^ 2 + 1 = 1 + x ^ 2 := by ring0
  rw [hcomm]
  exact rat_add_pos_of_pos_of_nonneg (by decide +kernel) (Arithmetic.sq_nonneg_direct x)

private theorem cos_pointwise_bound (P : List Int) (d : Nat)
    (hP2len : (trimTrailingZeros P).length = d + 1)
    (gu gv : GeometricApproximation)
    (huvApp : Equivalent (gu.mul gv).toApproximation (Name.Sampling.approximation (Named.exact 1)))
    (target : Rational) (ht : 0 < target) :
    let P2 := trimTrailingZeros P
    let gCos := (gu.add gv).mul (GeometricApproximation.exact Constants.half)
    let gScale := powGeom ((GeometricApproximation.exact 2).mul gu) d
    let gLHS := gScale.mul (Evaluation.evaluate (toDenseGaussian P) gCos)
    let gRHS := Evaluation.evaluate (toDenseGaussian (cosLiftPoly P2 d)) gu
    let R : Rational := gu.centerBound + gv.centerBound + 1
    let B2 : Rational := 2 * R ^ 2
    let C : Rational := (((d + 1 : Nat) : Rational) *
      ((coeffSumAbs P2 : Rational) * (d : Rational) * B2 ^ (2 * d))) ^ 2 + 1
    let cmp := huvApp.compare 0 0 (target / C) (rat_div_pos ht (sq_add_one_pos _))
    ∀ n : Nat, cmp.leftIndex ≤ n → normSq (gLHS.sample n - gRHS.sample n) < target := by
  intro P2 gCos gScale gLHS gRHS R B2 C cmp n hn
  let Pcos := cosLiftPoly P2 d
  have hCpos : 0 < C := sq_add_one_pos _
  have hR1 : (1 : Rational) ≤ R := by
    unfold R
    have hnn := rat_add_nonneg gu.centerBound_nonneg gv.centerBound_nonneg
    have h := Arithmetic.add_le_add_direct hnn (Basic.le_refl (1 : Rational))
    have h0 : (0 : Rational) + 1 = 1 := by ring0
    rw [h0] at h; exact h
  have hRsq : ∀ x : Rational, 0 ≤ x → x ≤ R → x ≤ R ^ 2 := fun x _ hle => by
    have hR0 : 0 ≤ R := (by decide +kernel : (0 : Rational) ≤ 1).trans hR1
    have h1 := rat_mul_le_mul_left_direct hR1 hR0
    have hL : R * 1 = R := by ring0
    have hR2 : R * R = R ^ 2 := by ring0
    rw [hL, hR2] at h1; exact hle.trans h1
  have hcl := cmp.close hn (Nat.le_refl cmp.rightIndex)
  have hright : (Name.Sampling.approximation (Named.exact 1)).sample cmp.rightIndex = 1 :=
    Process.Sampling.witnessAt_possible_start (Named.exact 1).process (Named.exact 1).state
      cmp.rightIndex
  rw [hright] at hcl
  have huR : normSq (gu.sample n) ≤ R ^ 2 := by
    apply hRsq _ (Norm.Basic.normSq_nonneg _)
    have h1 := gu.sample_bounded n
    have h2 := Arithmetic.add_le_add_direct h1 gv.centerBound_nonneg
    have h3 := Arithmetic.add_le_add_direct h2 (by decide +kernel : (0 : Rational) ≤ 1)
    have h0 : normSq (gu.sample n) + 0 + 0 = normSq (gu.sample n) := by ring0
    rw [h0] at h3; exact h3
  have hvR : normSq (gv.sample n) ≤ R ^ 2 := by
    apply hRsq _ (Norm.Basic.normSq_nonneg _)
    have h1 := gv.sample_bounded n
    have h2 := Arithmetic.add_le_add_direct gu.centerBound_nonneg h1
    have h3 := Arithmetic.add_le_add_direct h2 (by decide +kernel : (0 : Rational) ≤ 1)
    have h0 : (0 : Rational) + normSq (gv.sample n) + 0 = normSq (gv.sample n) := by ring0
    rw [h0] at h3; exact h3
  have hdiff := normSq_cosLift_diff_le P2 d hP2len hR1 huR hvR
  have hsEq : gLHS.sample n - gRHS.sample n =
      (2 * gu.sample n) ^ d * eval P2 ((gu.sample n + gv.sample n) * Constants.half) -
        eval (cosLiftPoly P2 d) (gu.sample n) := by
    change (powGeom ((GeometricApproximation.exact 2).mul gu) d).sample n *
        (toDenseGaussian P).eval ((gu.sample n + gv.sample n) * Constants.half) -
        (toDenseGaussian Pcos).eval (gu.sample n) = _
    rw [powGeom_sample, eval_toDenseGaussian, eval_toDenseGaussian,
      ← eval_trimTrailingZeros _ P]
    rfl
  rw [hsEq]
  have hCle : (((d + 1 : Nat) : Rational) *
      ((coeffSumAbs P2 : Rational) * (d : Rational) * B2 ^ (2 * d))) ^ 2 ≤ C := by
    unfold C
    have h := Arithmetic.add_le_add_direct
      (Basic.le_refl ((((d + 1 : Nat) : Rational) *
        ((coeffSumAbs P2 : Rational) * (d : Rational) * B2 ^ (2 * d))) ^ 2))
      (by decide +kernel : (0 : Rational) ≤ 1)
    have h0 : (((d + 1 : Nat) : Rational) *
        ((coeffSumAbs P2 : Rational) * (d : Rational) * B2 ^ (2 * d))) ^ 2 + 0 =
        (((d + 1 : Nat) : Rational) *
          ((coeffSumAbs P2 : Rational) * (d : Rational) * B2 ^ (2 * d))) ^ 2 :=
      (show ∀ a : Rational, a + 0 = a from fun _ => by ring0) _
    rw [h0] at h; exact h
  have h1 := hdiff.trans (rat_mul_le_mul_right_direct hCle (Norm.Basic.normSq_nonneg _))
  have h2 := Arithmetic.mul_lt_mul_of_pos_left_direct hCpos hcl
  have hcan : C * (target / C) = target := by
    rw [Fraction.Field.div_eq_mul_inv_direct]
    have hre : C * (target * C⁻¹) = target * (C * C⁻¹) :=
      (show ∀ a b : Rational, a * (b * a⁻¹) = b * (a * a⁻¹) from fun _ _ => by ring0) C target
    rw [hre, Fraction.Field.mul_inv_cancel C (pos_ne_zero hCpos)]
    exact (show ∀ b : Rational, b * 1 = b from fun _ => by ring0) target
  rw [hcan] at h2
  exact rat_lt_of_le_of_lt h1 h2

private def cos_geom_equiv (P : List Int) (d : Nat)
    (hP2len : (trimTrailingZeros P).length = d + 1)
    (gu gv : GeometricApproximation)
    (huvApp : Equivalent (gu.mul gv).toApproximation (Name.Sampling.approximation (Named.exact 1))) :
    let gCos := (gu.add gv).mul (GeometricApproximation.exact Constants.half)
    let gScale := powGeom ((GeometricApproximation.exact 2).mul gu) d
    let gLHS := gScale.mul (Evaluation.evaluate (toDenseGaussian P) gCos)
    let gRHS := Evaluation.evaluate (toDenseGaussian (cosLiftPoly (trimTrailingZeros P) d)) gu
    Equivalent gLHS.toApproximation gRHS.toApproximation :=
  let P2 := trimTrailingZeros P
  let gCos := (gu.add gv).mul (GeometricApproximation.exact Constants.half)
  let gScale := powGeom ((GeometricApproximation.exact 2).mul gu) d
  let gLHS := gScale.mul (Evaluation.evaluate (toDenseGaussian P) gCos)
  let gRHS := Evaluation.evaluate (toDenseGaussian (cosLiftPoly P2 d)) gu
  let R : Rational := gu.centerBound + gv.centerBound + 1
  let B2 : Rational := 2 * R ^ 2
  let C : Rational := (((d + 1 : Nat) : Rational) *
    ((coeffSumAbs P2 : Rational) * (d : Rational) * B2 ^ (2 * d))) ^ 2 + 1
  equivalent_of_pointwise_close gLHS gRHS (fun target ht =>
    let cmp := huvApp.compare 0 0 (target / C) (rat_div_pos ht (sq_add_one_pos _))
    ⟨cmp.leftIndex, cos_pointwise_bound P d hP2len gu gv huvApp target ht⟩)

private theorem trim_length_and_lead (P : List Int) (hP : ∃ k : Nat, coeff P k ≠ 0) :
    let P2 := trimTrailingZeros P
    let d := P2.length - 1
    P2.length = d + 1 ∧ coeff P2 d ≠ 0 := by
  intro P2 d
  have hP2ne : P2 ≠ [] := by
    obtain ⟨k, hk⟩ := hP
    intro hnil; apply hk
    have h := coeff_trimTrailingZeros P k
    rw [show trimTrailingZeros P = [] from hnil] at h
    exact h.symm
  have hP2len : P2.length = d + 1 := by
    dsimp only [d]
    cases h : P2 with
    | nil => exact False.elim (hP2ne h)
    | cons _ rest => change rest.length + 1 = (rest.length + 1 - 1) + 1; omega0
  exact ⟨hP2len, trimTrailingZeros_lead_ne_zero P hP2ne⟩

private theorem coeff_quadImagPoly_zero_ne_zero (Q : List Int) (hQ0 : coeff Q 0 ≠ 0) :
    coeff (quadImagPoly Q) 0 ≠ 0 := by
  rw [coeff_quadImagPoly_zero]
  intro h0
  have hna := congrArg Int.natAbs h0
  rw [Data.Int.Arithmetic.natAbs_mul] at hna
  have hpos := Nat.mul_pos (Data.Int.Arithmetic.natAbs_pos_of_ne_zero hQ0)
    (Data.Int.Arithmetic.natAbs_pos_of_ne_zero hQ0)
  exact Nat.ne_of_gt hpos hna

attribute [local irreducible] Progressive.Range.Name.named Named.mul Named.neg in
private def positivePhase_mul_negativePhase (α : CoherentNamed) :
    NamedEquivalent
      (CoherentNamed.mul (Trigonometric.Name.positivePhase α)
        (Trigonometric.Name.negativePhase α)).name
      (Named.exact 1) :=
  Inverse.automaticExp_mul_neg (CoherentNamed.rotate α)

attribute [local irreducible] Progressive.Range.Name.named Named.mul Named.neg Named.add in
/-- **Transcendence of `cos(α)` on `Trigonometric.Name.cosine`:**
for every nonzero algebraic `α` (`Q(α) = 0`, `deg Q = m ≥ 1`, `lead Q ≠ 0`, `Q(0) ≠ 0`) and
every nonzero `P ∈ ℤ[X]`, `P(cos α)` is constructively prepared for division. -/
public def prepared_poly_cos_algebraic (P Q : List Int) (m : Nat)
    (hP : ∃ k : Nat, coeff P k ≠ 0)
    (hQlen : Q.length = m + 1) (hm1 : 1 ≤ m) (hQlead : coeff Q m ≠ 0) (hQ0 : coeff Q 0 ≠ 0)
    (α : CoherentNamed)
    (hQzero : NamedEquivalent (Horner.polynomialEval (toDenseGaussian Q) α).name (Named.exact 0)) :
    Division.Prepared (Horner.polynomialEval (toDenseGaussian P) (Trigonometric.Name.cosine α)) :=
  let P2 := trimTrailingZeros P
  let d := P2.length - 1
  let hTrim := trim_length_and_lead P hP
  let Qrot := quadImagPoly Q
  let mrot := Qrot.length - 1
  let hQrotSpec := quadImagPoly_spec Q m hQlen hm1 hQlead
  let Pcos := cosLiftPoly P2 d
  let hPcosNZ : ∃ k : Nat, coeff Pcos k ≠ 0 :=
    ⟨2 * d, by rw [show coeff Pcos (2 * d) = coeff P2 d from coeff_cosLiftPoly_top P2 d]; exact hTrim.2⟩
  let u := Trigonometric.Name.positivePhase α
  let v := Trigonometric.Name.negativePhase α
  let hPrepCos : Division.Prepared (Horner.polynomialEval (toDenseGaussian Pcos) u) :=
    prepared_poly_exp_algebraic Pcos Qrot mrot hPcosNZ hQrotSpec.1 hQrotSpec.2.1 hQrotSpec.2.2
      (coeff_quadImagPoly_zero_ne_zero Q hQ0) (CoherentNamed.rotate α)
      (quadImagPoly_annihilates_rotate Q α hQzero)
  let gu := GeometricApproximation.ofNamed u.name
  let gv := GeometricApproximation.ofNamed v.name
  let huv : NamedEquivalent (CoherentNamed.mul u v).name (Named.exact 1) :=
    positivePhase_mul_negativePhase α
  let huvApp : Equivalent (gu.mul gv).toApproximation (Name.Sampling.approximation (Named.exact 1)) :=
    (Equivalent.toNamed_sampling (gu.mul gv).toApproximation).symm.trans
      ((CoherentEvaluation.mul_agrees u v gu gv
        (CoherentEvaluation.named_agrees u) (CoherentEvaluation.named_agrees v)).symm.trans huv)
  let gCos := (gu.add gv).mul (GeometricApproximation.exact Constants.half)
  let hCosAg : NamedEquivalent (Trigonometric.Name.cosine α).name gCos.toApproximation.toNamed :=
    CoherentEvaluation.mul_agrees (CoherentNamed.add u v)
      (CoherentNamed.Coherence.exact Constants.half)
      (gu.add gv) (GeometricApproximation.exact Constants.half)
      (CoherentEvaluation.add_agrees u v gu gv
        (CoherentEvaluation.named_agrees u) (CoherentEvaluation.named_agrees v))
      (CoherentEvaluation.exact_agrees Constants.half)
  let scaleC := Power.namedPower (CoherentNamed.mul (CoherentNamed.Coherence.exact 2) u) d
  let gScale := powGeom ((GeometricApproximation.exact 2).mul gu) d
  let hScaleAg : NamedEquivalent scaleC.name gScale.toApproximation.toNamed :=
    powGeom_agrees (CoherentNamed.mul (CoherentNamed.Coherence.exact 2) u)
      ((GeometricApproximation.exact 2).mul gu)
      (CoherentEvaluation.mul_agrees (CoherentNamed.Coherence.exact 2) u
        (GeometricApproximation.exact 2) gu
        (CoherentEvaluation.exact_agrees 2) (CoherentEvaluation.named_agrees u)) d
  let gLHS := gScale.mul (Evaluation.evaluate (toDenseGaussian P) gCos)
  let gRHS := Evaluation.evaluate (toDenseGaussian Pcos) gu
  let hLHSAg : NamedEquivalent
      (CoherentNamed.mul scaleC (Horner.polynomialEval (toDenseGaussian P)
        (Trigonometric.Name.cosine α))).name
      gLHS.toApproximation.toNamed :=
    CoherentEvaluation.mul_agrees scaleC
      (Horner.polynomialEval (toDenseGaussian P) (Trigonometric.Name.cosine α))
      gScale (Evaluation.evaluate (toDenseGaussian P) gCos) hScaleAg
      (CoherentEvaluation.evaluate_agrees (toDenseGaussian P) (Trigonometric.Name.cosine α) gCos
        hCosAg)
  let hRHSAg : NamedEquivalent
      (Horner.polynomialEval (toDenseGaussian Pcos) u).name gRHS.toApproximation.toNamed :=
    CoherentEvaluation.evaluate_agrees (toDenseGaussian Pcos) u gu (CoherentEvaluation.named_agrees u)
  let hEqGeom : Equivalent gLHS.toApproximation gRHS.toApproximation :=
    cos_geom_equiv P d hTrim.1 gu gv huvApp
  let hProdEq : NamedEquivalent
      (CoherentNamed.mul scaleC
        (Horner.polynomialEval (toDenseGaussian P) (Trigonometric.Name.cosine α))).name
      (Horner.polynomialEval (toDenseGaussian Pcos) u).name :=
    hLHSAg.trans ((approximationEquivalent_toNamed hEqGeom).trans hRHSAg.symm)
  prepared_of_mul_prepared (Division.Prepared.transport hPrepCos hProdEq.symm)

/-! ## Sine transcendence lift: `evenPolySquare`, `sinLiftPoly`, and `prepared_poly_sin_algebraic` -/

private def evenCoeffs : List Int → List Int
  | [] => []
  | [a] => [a]
  | a :: _ :: rest => a :: evenCoeffs rest

private def oddCoeffs : List Int → List Int
  | [] => []
  | [_] => []
  | _ :: b :: rest => b :: oddCoeffs rest

private theorem coeff_evenCoeffs : ∀ (P : List Int) (j : Nat),
    coeff (evenCoeffs P) j = coeff P (2 * j)
  | [], _ => rfl
  | [a], 0 => rfl
  | [_], _ + 1 => rfl
  | a :: _ :: _, 0 => rfl
  | _ :: _ :: rest, j + 1 => by
      change coeff (evenCoeffs rest) j = coeff rest (2 * j)
      exact coeff_evenCoeffs rest j

private theorem coeff_oddCoeffs : ∀ (P : List Int) (j : Nat),
    coeff (oddCoeffs P) j = coeff P (2 * j + 1)
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: b :: _, 0 => rfl
  | _ :: _ :: rest, j + 1 => by
      change coeff (oddCoeffs rest) j = coeff rest (2 * j + 1)
      exact coeff_oddCoeffs rest j

private theorem eval_even_odd_sq (y : Canonical) :
    ∀ P : List Int,
      eval P y = eval (evenCoeffs P) (y ^ 2) + y * eval (oddCoeffs P) (y ^ 2) ∧
      eval P (-y) = eval (evenCoeffs P) (y ^ 2) - y * eval (oddCoeffs P) (y ^ 2)
  | [] => by
      constructor
      · change (0 : Canonical) = 0 + y * 0; ring0
      · change (0 : Canonical) = 0 - y * 0; ring0
  | [a] => by
      constructor
      · change eval [a] y = eval [a] (y ^ 2) + y * eval [] (y ^ 2)
        rw [eval_cons, eval_cons]
        change (a : Canonical) + y * 0 = ((a : Canonical) + y ^ 2 * 0) + y * 0; ring0
      · change eval [a] (-y) = eval [a] (y ^ 2) - y * eval [] (y ^ 2)
        rw [eval_cons, eval_cons]
        change (a : Canonical) + (-y) * 0 = ((a : Canonical) + y ^ 2 * 0) - y * 0; ring0
  | a :: b :: rest => by
      have ih := eval_even_odd_sq y rest
      constructor
      · rw [eval_cons, eval_cons, ih.1]
        change (a : Canonical) + y * ((b : Canonical) + y * (eval (evenCoeffs rest) (y ^ 2) +
            y * eval (oddCoeffs rest) (y ^ 2))) =
          eval (a :: evenCoeffs rest) (y ^ 2) + y * eval (b :: oddCoeffs rest) (y ^ 2)
        rw [eval_cons, eval_cons]; ring0
      · rw [eval_cons, eval_cons, ih.2]
        change (a : Canonical) + (-y) * ((b : Canonical) + (-y) * (eval (evenCoeffs rest) (y ^ 2) -
            y * eval (oddCoeffs rest) (y ^ 2))) =
          eval (a :: evenCoeffs rest) (y ^ 2) - y * eval (b :: oddCoeffs rest) (y ^ 2)
        rw [eval_cons, eval_cons]; ring0

/-- Integer polynomial `R` with `eval R (y^2) = eval P y * eval P (-y)`. -/
private def evenPolySquare (P : List Int) : List Int :=
  let E := evenCoeffs P
  let O := oddCoeffs P
  isub (imul E E) (ishift 1 (imul O O))

private theorem eval_evenPolySquare (P : List Int) (y : Canonical) :
    eval (evenPolySquare P) (y ^ 2) = eval P y * eval P (-y) := by
  unfold evenPolySquare
  rw [eval_isub, eval_imul, eval_ishift, eval_imul]
  have h := eval_even_odd_sq y P
  rw [h.1, h.2, pow_succ (y ^ 2) 0, pow_zero]
  exact (show ∀ e o s : Canonical,
      e * e - (1 * s ^ 2) * (o * o) = (e + s * o) * (e - s * o) from
    fun _ _ _ => by ring0) _ _ y

private theorem evenPolySquare_degree_and_lead (P2 : List Int) (d : Nat)
    (hlen : P2.length = d + 1) :
    (∀ k : Nat, d < k → coeff (evenPolySquare P2) k = 0) ∧
    coeff (evenPolySquare P2) d = intPow (-1) d * (coeff P2 d * coeff P2 d) := by
  have hPzero : ∀ k : Nat, d < k → coeff P2 k = 0 := fun k hk =>
    coeff_eq_zero_of_length_le P2 k (by omega0)
  have hEzero : ∀ j : Nat, d / 2 < j → coeff (evenCoeffs P2) j = 0 := fun j hj => by
    rw [coeff_evenCoeffs]; exact hPzero (2 * j) (by omega0)
  have hOzero : ∀ j : Nat, (d + 1) / 2 ≤ j → coeff (oddCoeffs P2) j = 0 := fun j hj => by
    rw [coeff_oddCoeffs]; exact hPzero (2 * j + 1) (by omega0)
  have hSignEven : ∀ j : Nat, intPow (-1) (2 * j) = 1 := by
    intro j; induction j with
    | zero => rfl
    | succ j ihj =>
        have h2 : 2 * (j + 1) = (2 * j) + 1 + 1 := by omega0
        rw [h2]; change (-1 : Int) * ((-1 : Int) * intPow (-1) (2 * j)) = 1
        rw [ihj]; ring0
  have hSignOdd : ∀ j : Nat, intPow (-1) (2 * j + 1) = -1 := by
    intro j; change (-1 : Int) * intPow (-1) (2 * j) = -1; rw [hSignEven j]; ring0
  cases Nat.decEq (d % 2) 0 with
  | isTrue heven =>
      obtain ⟨j, hdEq⟩ : ∃ j : Nat, d = 2 * j := ⟨d / 2, by omega0⟩
      have hEE := coeff_imul_vanish (evenCoeffs P2) (evenCoeffs P2) j j
        (fun i hi => hEzero i (by omega0)) (fun i hi => hEzero i (by omega0))
      have hOOvan : ∀ k : Nat, 2 * j ≤ k →
          coeff (ishift 1 (imul (oddCoeffs P2) (oddCoeffs P2))) k = 0 := by
        intro k hk
        rw [coeff_ishift]
        cases Nat.decLt k 1 with
        | isTrue hlt => rw [ite_eq_left hlt]
        | isFalse hge =>
            rw [ite_eq_right hge]
            cases j with
            | zero =>
                rw [coeff_imul]
                refine (Prefix.prefixSum_congr (k - 1 + 1) _ (fun _ => 0) (fun i _ => ?_)).trans
                  (Prefix.prefixSum_zero_values _)
                rw [hOzero i (by omega0)]; ring0
            | succ j' =>
                have hO1 := coeff_imul_vanish (oddCoeffs P2) (oddCoeffs P2) j' j'
                  (fun i hi => hOzero i (by omega0)) (fun i hi => hOzero i (by omega0))
                exact hO1.1 (k - 1) (by omega0)
      constructor
      · intro k hk
        unfold evenPolySquare
        rw [coeff_isub, hEE.1 k (by omega0), hOOvan k (by omega0)]; ring0
      · unfold evenPolySquare
        rw [coeff_isub, hdEq, hOOvan (2 * j) (Nat.le_refl _)]
        have hjj : j + j = 2 * j := by omega0
        rw [← hjj, hEE.2, hjj, coeff_evenCoeffs, hSignEven j]; ring0
  | isFalse hodd =>
      obtain ⟨j, hdEq⟩ : ∃ j : Nat, d = 2 * j + 1 := ⟨d / 2, by omega0⟩
      have hEE := coeff_imul_vanish (evenCoeffs P2) (evenCoeffs P2) j j
        (fun i hi => hEzero i (by omega0)) (fun i hi => hEzero i (by omega0))
      have hOO := coeff_imul_vanish (oddCoeffs P2) (oddCoeffs P2) j j
        (fun i hi => hOzero i (by omega0)) (fun i hi => hOzero i (by omega0))
      constructor
      · intro k hk
        unfold evenPolySquare
        rw [coeff_isub, hEE.1 k (by omega0), coeff_ishift]
        have hge : ¬ k < 1 := by omega0
        rw [ite_eq_right hge, hOO.1 (k - 1) (by omega0)]; ring0
      · unfold evenPolySquare
        rw [coeff_isub, hdEq, hEE.1 (2 * j + 1) (by omega0), coeff_ishift]
        have hge : ¬ (2 * j + 1) < 1 := by omega0
        rw [ite_eq_right hge]
        have hjj : 2 * j + 1 - 1 = j + j := by omega0
        rw [hjj, hOO.2, coeff_oddCoeffs, hSignOdd j]; ring0

private def sinLiftAux (R : List Int) (d : Nat) : Nat → List Int
  | 0 => []
  | k + 1 =>
      let term := imul [coeff R k]
        (imul (ipow [0, 0, 4] (d - k)) (ipow [-1, 0, 2, 0, -1] k))
      iadd (sinLiftAux R d k) term

/-- Integer polynomial `∑_{k=0}^d R_k (4 X^2)^{d - k} (-(X^2 - 1)^2)^k` such that
`(4 u^2)^d R(-(u - u⁻¹)^2 / 4) = sinLiftPoly R d (u)`. -/
private def sinLiftPoly (R : List Int) (d : Nat) : List Int :=
  sinLiftAux R d (d + 1)

private theorem eval_sinLiftAux (R : List Int) (d : Nat) (u : Canonical) :
    ∀ n : Nat,
      eval (sinLiftAux R d n) u =
        Prefix.prefixSum n (fun k : Nat =>
          (coeff R k : Canonical) * (4 * u ^ 2) ^ (d - k) * (-(u ^ 2 - 1) ^ 2) ^ k)
  | 0 => rfl
  | n + 1 => by
      change eval (iadd (sinLiftAux R d n)
        (imul [coeff R n] (imul (ipow [0, 0, 4] (d - n)) (ipow [-1, 0, 2, 0, -1] n)))) u = _
      rw [eval_iadd, eval_sinLiftAux R d u n, prefixSum_snoc_can, eval_imul, eval_imul,
        eval_ipow, eval_ipow]
      have hc : eval [coeff R n] u = (coeff R n : Canonical) := by
        rw [eval_cons]; change (coeff R n : Canonical) + u * 0 = _; ring0
      have h4u : eval ([0, 0, 4] : List Int) u = 4 * u ^ 2 := by
        rw [eval_cons, eval_cons, eval_cons, IntCast.cast_zero]
        change (0 : Canonical) + u * (0 + u * (((4 : Int) : Canonical) + u * 0)) = 4 * u ^ 2
        have h4 : ((4 : Int) : Canonical) = 4 := rfl
        rw [h4]; ring0
      have hq : eval ([-1, 0, 2, 0, -1] : List Int) u = -(u ^ 2 - 1) ^ 2 := by
        rw [eval_cons, eval_cons, eval_cons, eval_cons, eval_cons, IntCast.cast_zero]
        have hm1 : ((-1 : Int) : Canonical) = -1 := by decide +kernel
        have h2 : ((2 : Int) : Canonical) = 2 := rfl
        change ((-1 : Int) : Canonical) + u * (0 + u * (((2 : Int) : Canonical) +
          u * (0 + u * (((-1 : Int) : Canonical) + u * 0)))) = -(u ^ 2 - 1) ^ 2
        rw [hm1, h2]; ring0
      rw [hc, h4u, hq]
      exact (show ∀ s a b c : Canonical, s + a * (b * c) = s + a * b * c from
        fun _ _ _ _ => by ring0) _ _ _ _

private theorem coeff_sinLiftAux_vanish (R : List Int) (d : Nat) :
    ∀ n : Nat, n ≤ d → coeff (sinLiftAux R d n) (4 * d) = 0
  | 0, _ => rfl
  | n + 1, hn => by
      change coeff (iadd (sinLiftAux R d n)
        (imul [coeff R n] (imul (ipow [0, 0, 4] (d - n)) (ipow [-1, 0, 2, 0, -1] n)))) (4 * d) = 0
      rw [coeff_iadd, coeff_sinLiftAux_vanish R d n (by omega0)]
      have h1 := coeff_ipow_spec [0, 0, 4] 2 coeff_fourXSq_vanish (d - n)
      have h2 := coeff_ipow_spec [-1, 0, 2, 0, -1] 4 coeff_negXSqSubOneSq_vanish n
      have h12 := coeff_imul_vanish _ _ ((d - n) * 2) (n * 4) h1.1 h2.1
      have h012 := coeff_imul_vanish [coeff R n] _ 0 ((d - n) * 2 + n * 4)
        (coeff_const_poly_vanish _) h12.1
      rw [h012.1 (4 * d) (by omega0)]; ring0

private theorem coeff_sinLiftPoly_top (R : List Int) (d : Nat) :
    coeff (sinLiftPoly R d) (4 * d) = coeff R d * intPow (-1) d := by
  unfold sinLiftPoly
  change coeff (iadd (sinLiftAux R d d)
    (imul [coeff R d] (imul (ipow [0, 0, 4] (d - d)) (ipow [-1, 0, 2, 0, -1] d)))) (4 * d) = _
  rw [coeff_iadd, coeff_sinLiftAux_vanish R d d (Nat.le_refl d)]
  have hdd : d - d = 0 := Nat.sub_self d
  rw [hdd]
  have h1 : ∀ i : Nat, 0 < i → coeff (ipow [0, 0, 4] 0) i = 0 := coeff_const_poly_vanish 1
  have h2 := coeff_ipow_spec [-1, 0, 2, 0, -1] 4 coeff_negXSqSubOneSq_vanish d
  have h12 := coeff_imul_vanish (ipow [0, 0, 4] 0) (ipow [-1, 0, 2, 0, -1] d) 0 (d * 4) h1 h2.1
  have h012 := coeff_imul_vanish [coeff R d] _ 0 (0 + d * 4) (coeff_const_poly_vanish _) h12.1
  have hdeg : 0 + (0 + d * 4) = 4 * d := by omega0
  rw [← hdeg, h012.2, h12.2, h2.2]
  change 0 + coeff R d * ((1 : Int) * intPow (-1) d) = coeff R d * intPow (-1) d
  exact (show ∀ a b : Int, 0 + a * (1 * b) = a * b from fun _ _ => by ring0) _ _

private theorem normSq_sinLift_diff_le (P2 : List Int) (d : Nat) (hP2len : P2.length = d + 1)
    {R : Rational} (hR1 : 1 ≤ R) {u v : Canonical}
    (hu : normSq u ≤ R ^ 2) (hv : normSq v ≤ R ^ 2) :
    let Rp := evenPolySquare P2
    let B4 : Rational := 4 * R ^ 4
    let y : Canonical := (u - v) * Constants.inverseTwoI
    normSq ((4 * u ^ 2) ^ d * (eval P2 y * eval P2 (-y)) - eval (sinLiftPoly Rp d) u) ≤
      (((d + 1 : Nat) : Rational) *
        ((coeffSumAbs Rp : Rational) * (d : Rational) * B4 ^ (2 * d) * (4 * R ^ 2))) ^ 2 *
        normSq (u * v - 1) := by
  intro Rp B4 y
  have hR0 : 0 ≤ R := (by decide +kernel : (0 : Rational) ≤ 1).trans hR1
  have hRsqGe1 : (1 : Rational) ≤ R ^ 2 := rat_pow_ge_one hR1 2
  have hR4Ge1 : (1 : Rational) ≤ R ^ 4 := rat_pow_ge_one hR1 4
  have hB4ge1 : (1 : Rational) ≤ B4 := by
    unfold B4
    have h1 := rat_mul_le_mul_left_direct hR4Ge1 (by decide +kernel : (0 : Rational) ≤ 4)
    exact (by decide +kernel : (1 : Rational) ≤ 4 * 1).trans h1
  have hB4pos : 0 ≤ B4 := (by decide +kernel : (0 : Rational) ≤ 1).trans hB4ge1
  have h4R2leB4 : 4 * R ^ 2 ≤ B4 := by
    unfold B4
    have h1 : R ^ 2 ≤ R ^ 4 := rat_pow_mono hR1 (by decide)
    exact rat_mul_le_mul_left_direct h1 (by decide +kernel : (0 : Rational) ≤ 4)
  have h4u2Norm : normSq (4 * u ^ 2) ≤ B4 ^ 2 := by
    have h4 : normSq (4 : Canonical) ≤ (4 : Rational) ^ 2 := by
      have : (4 : Canonical) = ((4 : Int) : Canonical) := rfl
      rw [this, normSq_intCast_eq]; rfl
    have hu2 : normSq (u ^ 2) ≤ (R ^ 2) ^ 2 := by
      rw [normSq_pow_eq]; exact Arithmetic.pow_le_pow_direct (Norm.Basic.normSq_nonneg u) hu 2
    exact (normSq_mul_le_sq h4 hu2).trans
      (Arithmetic.pow_le_pow_direct
        (Arithmetic.mul_nonneg_direct (by decide +kernel) (Arithmetic.sq_nonneg_direct R))
        h4R2leB4 2)
  have hBase1 : normSq (-(u ^ 2 - u * v) ^ 2) ≤ B4 ^ 2 := by
    rw [Norm.Basic.normSq_neg, normSq_pow_eq]
    have hu2 : normSq (u ^ 2) ≤ (R ^ 2) ^ 2 := by
      rw [normSq_pow_eq]; exact Arithmetic.pow_le_pow_direct (Norm.Basic.normSq_nonneg u) hu 2
    have huv : normSq (-(u * v)) ≤ (R ^ 2) ^ 2 := by
      rw [Norm.Basic.normSq_neg]
      have h := normSq_mul_le_sq hu hv
      have hR : R * R = R ^ 2 := by ring0
      rw [hR] at h; exact h
    have hsub : normSq (u ^ 2 - u * v) ≤ (2 * R ^ 2) ^ 2 := by
      have hsp : u ^ 2 - u * v = u ^ 2 + -(u * v) := by ring0
      rw [hsp]
      have hadd := normSq_add_le_sq_nonneg (Arithmetic.sq_nonneg_direct R)
        (Arithmetic.sq_nonneg_direct R) hu2 huv
      have hsum : R ^ 2 + R ^ 2 = 2 * R ^ 2 := by ring0
      rw [hsum] at hadd; exact hadd
    have hsq := Arithmetic.pow_le_pow_direct (Norm.Basic.normSq_nonneg _) hsub 2
    have hR4 : ((2 * R ^ 2) ^ 2) ^ 2 = B4 ^ 2 := by unfold B4; ring0
    rw [hR4] at hsq; exact hsq
  have hBase2 : normSq (-(u ^ 2 - 1) ^ 2) ≤ B4 ^ 2 := by
    rw [Norm.Basic.normSq_neg, normSq_pow_eq]
    have hu2 : normSq (u ^ 2) ≤ (R ^ 2) ^ 2 := by
      rw [normSq_pow_eq]; exact Arithmetic.pow_le_pow_direct (Norm.Basic.normSq_nonneg u) hu 2
    have h1 : normSq (-1 : Canonical) ≤ (R ^ 2) ^ 2 := by
      rw [Norm.Basic.normSq_neg, Norm.Basic.normSq_one]
      have hsq := Arithmetic.pow_le_pow_direct (by decide +kernel : (0 : Rational) ≤ 1) hRsqGe1 2
      have h12 : (1 : Rational) ^ 2 = 1 := by ring0
      rw [h12] at hsq; exact hsq
    have hsub : normSq (u ^ 2 - 1) ≤ (2 * R ^ 2) ^ 2 := by
      have hsp : u ^ 2 - 1 = u ^ 2 + (-1 : Canonical) := by ring0
      rw [hsp]
      have hadd := normSq_add_le_sq_nonneg (Arithmetic.sq_nonneg_direct R)
        (Arithmetic.sq_nonneg_direct R) hu2 h1
      have hsum : R ^ 2 + R ^ 2 = 2 * R ^ 2 := by ring0
      rw [hsum] at hadd; exact hadd
    have hsq := Arithmetic.pow_le_pow_direct (Norm.Basic.normSq_nonneg _) hsub 2
    have hR4 : ((2 * R ^ 2) ^ 2) ^ 2 = B4 ^ 2 := by unfold B4; ring0
    rw [hR4] at hsq; exact hsq
  have hBaseDiff : normSq (-(u ^ 2 - u * v) ^ 2 - -(u ^ 2 - 1) ^ 2) ≤
      (4 * R ^ 2) ^ 2 * normSq (u * v - 1) := by
    have hfac : -(u ^ 2 - u * v) ^ 2 - -(u ^ 2 - 1) ^ 2 =
        ((u ^ 2 - 1) + (u ^ 2 - u * v)) * (u * v - 1) := by ring0
    rw [hfac, Norm.Basic.normSq_mul]
    have h1 : normSq (u ^ 2 - 1) ≤ (2 * R ^ 2) ^ 2 := by
      have hu2 : normSq (u ^ 2) ≤ (R ^ 2) ^ 2 := by
        rw [normSq_pow_eq]; exact Arithmetic.pow_le_pow_direct (Norm.Basic.normSq_nonneg u) hu 2
      have hm1 : normSq (-1 : Canonical) ≤ (R ^ 2) ^ 2 := by
        rw [Norm.Basic.normSq_neg, Norm.Basic.normSq_one]
        have hsq := Arithmetic.pow_le_pow_direct (by decide +kernel : (0 : Rational) ≤ 1) hRsqGe1 2
        have h12 : (1 : Rational) ^ 2 = 1 := by ring0
        rw [h12] at hsq; exact hsq
      have hsp : u ^ 2 - 1 = u ^ 2 + (-1 : Canonical) := by ring0
      rw [hsp]
      have hadd := normSq_add_le_sq_nonneg (Arithmetic.sq_nonneg_direct R)
        (Arithmetic.sq_nonneg_direct R) hu2 hm1
      have hsum : R ^ 2 + R ^ 2 = 2 * R ^ 2 := by ring0
      rw [hsum] at hadd; exact hadd
    have h2 : normSq (u ^ 2 - u * v) ≤ (2 * R ^ 2) ^ 2 := by
      have hu2 : normSq (u ^ 2) ≤ (R ^ 2) ^ 2 := by
        rw [normSq_pow_eq]; exact Arithmetic.pow_le_pow_direct (Norm.Basic.normSq_nonneg u) hu 2
      have huv : normSq (-(u * v)) ≤ (R ^ 2) ^ 2 := by
        rw [Norm.Basic.normSq_neg]
        have h := normSq_mul_le_sq hu hv
        have hR : R * R = R ^ 2 := by ring0
        rw [hR] at h; exact h
      have hsp : u ^ 2 - u * v = u ^ 2 + -(u * v) := by ring0
      rw [hsp]
      have hadd := normSq_add_le_sq_nonneg (Arithmetic.sq_nonneg_direct R)
        (Arithmetic.sq_nonneg_direct R) hu2 huv
      have hsum : R ^ 2 + R ^ 2 = 2 * R ^ 2 := by ring0
      rw [hsum] at hadd; exact hadd
    have hsum := normSq_add_le_sq_nonneg
      (Arithmetic.mul_nonneg_direct (by decide +kernel) (Arithmetic.sq_nonneg_direct R))
      (Arithmetic.mul_nonneg_direct (by decide +kernel) (Arithmetic.sq_nonneg_direct R)) h1 h2
    have h4 : 2 * R ^ 2 + 2 * R ^ 2 = 4 * R ^ 2 := by ring0
    rw [h4] at hsum
    exact rat_mul_le_mul_right_direct hsum (Norm.Basic.normSq_nonneg _)
  have hRpEval : eval Rp (y ^ 2) =
      Prefix.prefixSum (d + 1) (fun k : Nat => (coeff Rp k : Canonical) * (y ^ 2) ^ k) := by
    have hvan := (evenPolySquare_degree_and_lead P2 d hP2len).1
    have htrim : (trimTrailingZeros Rp).length ≤ d + 1 := by
      cases Nat.decLe (trimTrailingZeros Rp).length (d + 1) with
      | isTrue h => exact h
      | isFalse hgt =>
          exfalso
          have hne : trimTrailingZeros Rp ≠ [] := by
            intro hnil; rw [hnil] at hgt; exact hgt (Nat.zero_le _)
          have hlead := trimTrailingZeros_lead_ne_zero Rp hne
          rw [coeff_trimTrailingZeros] at hlead
          exact hlead (hvan ((trimTrailingZeros Rp).length - 1) (by omega0))
    rw [← eval_trimTrailingZeros (y ^ 2) Rp,
      eval_eq_prefixSum_of_length (trimTrailingZeros Rp) (y ^ 2) d htrim]
    apply Prefix.prefixSum_congr
    intro k _; rw [coeff_trimTrailingZeros]
  have hLHS : (4 * u ^ 2) ^ d * (eval P2 y * eval P2 (-y)) =
      Prefix.prefixSum (d + 1) (fun k : Nat =>
        (coeff Rp k : Canonical) * (4 * u ^ 2) ^ (d - k) * (-(u ^ 2 - u * v) ^ 2) ^ k) := by
    rw [← eval_evenPolySquare P2 y, hRpEval, prefixSum_can_mul_left]
    apply Prefix.prefixSum_congr
    intro k hk
    have h4y : (4 * u ^ 2) * y ^ 2 = -(u ^ 2 - u * v) ^ 2 := by
      unfold y
      have hc : (4 : Canonical) * (Constants.inverseTwoI ^ 2) = (-1 : Canonical) := by
        decide +kernel
      have hre : (4 * u ^ 2) * ((u - v) * Constants.inverseTwoI) ^ 2 =
          ((4 : Canonical) * (Constants.inverseTwoI ^ 2)) * (u ^ 2 - u * v) ^ 2 := by ring0
      rw [hre, hc]; ring0
    have hdSplit : d = (d - k) + k := by omega0
    conv_lhs => rw [hdSplit, pow_add_can]
    have hre : (4 * u ^ 2) ^ (d - k) * (4 * u ^ 2) ^ k *
          ((coeff Rp k : Canonical) * (y ^ 2) ^ k) =
        (coeff Rp k : Canonical) * (4 * u ^ 2) ^ (d - k) *
          ((4 * u ^ 2) ^ k * (y ^ 2) ^ k) :=
      (show ∀ a b c e : Canonical, a * b * (c * e) = c * a * (b * e) from
        fun _ _ _ _ => by ring0) _ _ _ _
    rw [hre, ← mul_pow_can, h4y]
  rw [hLHS, show eval (sinLiftPoly Rp d) u = _ from eval_sinLiftAux Rp d u (d + 1),
    ← prefixSum_can_sub]
  apply normSq_prefixSum_scale_le (d + 1) _ _
    (Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct
        (Arithmetic.mul_nonneg_direct (natCast_nonneg _) (natCast_nonneg _))
        (rat_pow_nonneg hB4pos (2 * d)))
      (Arithmetic.mul_nonneg_direct (by decide +kernel) (Arithmetic.sq_nonneg_direct R)))
    (normSq (u * v - 1)) (Norm.Basic.normSq_nonneg _)
  intro k hk
  have hfac : (coeff Rp k : Canonical) * (4 * u ^ 2) ^ (d - k) * (-(u ^ 2 - u * v) ^ 2) ^ k -
        (coeff Rp k : Canonical) * (4 * u ^ 2) ^ (d - k) * (-(u ^ 2 - 1) ^ 2) ^ k =
      ((coeff Rp k : Canonical) * (4 * u ^ 2) ^ (d - k)) *
        ((-(u ^ 2 - u * v) ^ 2) ^ k - (-(u ^ 2 - 1) ^ 2) ^ k) :=
    (show ∀ a b c e : Canonical, a * b * c - a * b * e = (a * b) * (c - e) from
      fun _ _ _ _ => by ring0) _ _ _ _
  rw [hfac, Norm.Basic.normSq_mul]
  have hcB : normSq (coeff Rp k : Canonical) ≤ (coeffSumAbs Rp : Rational) ^ 2 := by
    rw [normSq_intCast_eq]
    exact Arithmetic.pow_le_pow_direct (natCast_nonneg _)
      (natCast_le (coeff_natAbs_le_coeffSumAbs Rp k)) 2
  have hpowB : normSq ((4 * u ^ 2) ^ (d - k)) ≤ (B4 ^ d) ^ 2 := by
    rw [normSq_pow_eq]
    have h1 := Arithmetic.pow_le_pow_direct (Norm.Basic.normSq_nonneg _) h4u2Norm (d - k)
    rw [rat_sq_pow] at h1
    exact h1.trans (Arithmetic.pow_le_pow_direct (rat_pow_nonneg hB4pos _)
      (rat_pow_mono hB4ge1 (Nat.sub_le d k)) 2)
  have hpre := normSq_mul_le_sq hcB hpowB
  have hdiff := normSq_pow_sub_pow_le hB4ge1 hBase1 hBase2 k
  have hkLe : (k : Rational) * B4 ^ k ≤ (d : Rational) * B4 ^ d :=
    Arithmetic.mul_le_mul_direct (natCast_le (by omega0))
      (rat_pow_mono hB4ge1 (by omega0)) (rat_pow_nonneg hB4pos k) (natCast_nonneg d)
  have hdiff2 : normSq ((-(u ^ 2 - u * v) ^ 2) ^ k - (-(u ^ 2 - 1) ^ 2) ^ k) ≤
      ((d : Rational) * B4 ^ d) ^ 2 * ((4 * R ^ 2) ^ 2 * normSq (u * v - 1)) :=
    (hdiff.trans (rat_mul_le_mul_right_direct
      (Arithmetic.pow_le_pow_direct
        (Arithmetic.mul_nonneg_direct (natCast_nonneg k) (rat_pow_nonneg hB4pos k)) hkLe 2)
      (Norm.Basic.normSq_nonneg _))).trans
      (rat_mul_le_mul_left_direct hBaseDiff (Arithmetic.sq_nonneg_direct _))
  have hm := Arithmetic.mul_le_mul_direct hpre hdiff2 (Norm.Basic.normSq_nonneg _)
    (Arithmetic.sq_nonneg_direct _)
  have hR : ((coeffSumAbs Rp : Rational) * B4 ^ d) ^ 2 *
        (((d : Rational) * B4 ^ d) ^ 2 * ((4 * R ^ 2) ^ 2 * normSq (u * v - 1))) =
      ((coeffSumAbs Rp : Rational) * (d : Rational) * B4 ^ (2 * d) * (4 * R ^ 2)) ^ 2 *
        normSq (u * v - 1) := by
    have h2d : 2 * d = d + d := by omega0
    have hpow2 : B4 ^ (2 * d) = B4 ^ d * B4 ^ d := by
      rw [h2d]
      have hpa : ∀ a b : Nat, B4 ^ (a + b) = B4 ^ a * B4 ^ b := by
        intro a b; induction b with
        | zero => rw [Nat.add_zero, pow_zero]; ring0
        | succ b ihb =>
            rw [Nat.add_succ, pow_succ, pow_succ, ihb]
            exact (show ∀ x y z : Rational, x * y * z = x * (y * z) from
              fun _ _ _ => by ring0) _ _ _
      exact hpa d d
    rw [hpow2]
    exact (show ∀ c p e q s : Rational,
        (c * p) ^ 2 * ((e * p) ^ 2 * (q ^ 2 * s)) = (c * e * (p * p) * q) ^ 2 * s from
      fun _ _ _ _ _ => by ring0) _ _ _ _ _
  rw [hR] at hm; exact hm

private theorem sinLift_nonzero (P2 : List Int) (d : Nat)
    (hP2len : P2.length = d + 1) (hP2lead : coeff P2 d ≠ 0) :
    ∃ k : Nat, coeff (sinLiftPoly (evenPolySquare P2) d) k ≠ 0 := by
  refine ⟨4 * d, ?_⟩
  rw [coeff_sinLiftPoly_top (evenPolySquare P2) d,
    (evenPolySquare_degree_and_lead P2 d hP2len).2]
  have hsignSq : ∀ n : Nat, intPow (-1) n * intPow (-1) n = 1 := by
    intro n; induction n with
    | zero => rfl
    | succ n ihn =>
        change ((-1 : Int) * intPow (-1) n) * ((-1 : Int) * intPow (-1) n) = 1
        have hre : ((-1 : Int) * intPow (-1) n) * ((-1 : Int) * intPow (-1) n) =
            (intPow (-1) n * intPow (-1) n) * ((-1) * (-1)) :=
          (show ∀ a : Int, ((-1) * a) * ((-1) * a) = (a * a) * ((-1) * (-1)) from
            fun _ => by ring0) _
        rw [hre, ihn]; ring0
  have hre : (intPow (-1) d * (coeff P2 d * coeff P2 d)) * intPow (-1) d =
      (intPow (-1) d * intPow (-1) d) * (coeff P2 d * coeff P2 d) :=
    (show ∀ s a : Int, (s * a) * s = (s * s) * a from fun _ _ => by ring0) _ _
  rw [hre, hsignSq d]
  intro h0
  have h1 : coeff P2 d * coeff P2 d = 0 := by
    have ha : (1 : Int) * (coeff P2 d * coeff P2 d) = coeff P2 d * coeff P2 d := by ring0
    rw [ha] at h0; exact h0
  have hna := congrArg Int.natAbs h1
  rw [Data.Int.Arithmetic.natAbs_mul] at hna
  have hpos := Nat.mul_pos (Data.Int.Arithmetic.natAbs_pos_of_ne_zero hP2lead)
    (Data.Int.Arithmetic.natAbs_pos_of_ne_zero hP2lead)
  exact Nat.ne_of_gt hpos hna

private theorem sin_pointwise_bound (P : List Int) (d : Nat)
    (hP2len : (trimTrailingZeros P).length = d + 1)
    (gu gv : GeometricApproximation)
    (huvApp : Equivalent (gu.mul gv).toApproximation (Name.Sampling.approximation (Named.exact 1)))
    (target : Rational) (ht : 0 < target) :
    let P2 := trimTrailingZeros P
    let Rp := evenPolySquare P2
    let gSin := (gu.add gv.neg).mul (GeometricApproximation.exact Constants.inverseTwoI)
    let guSq := (GeometricApproximation.exact 4).mul (gu.mul gu)
    let gScale := powGeom guSq d
    let gLHS := (gScale.mul (Evaluation.evaluate (toDenseGaussian P) gSin.neg)).mul
      (Evaluation.evaluate (toDenseGaussian P) gSin)
    let gRHS := Evaluation.evaluate (toDenseGaussian (sinLiftPoly Rp d)) gu
    let R : Rational := gu.centerBound + gv.centerBound + 1
    let B4 : Rational := 4 * R ^ 4
    let C : Rational := (((d + 1 : Nat) : Rational) *
      ((coeffSumAbs Rp : Rational) * (d : Rational) * B4 ^ (2 * d) * (4 * R ^ 2))) ^ 2 + 1
    let cmp := huvApp.compare 0 0 (target / C) (rat_div_pos ht (sq_add_one_pos _))
    ∀ n : Nat, cmp.leftIndex ≤ n → normSq (gLHS.sample n - gRHS.sample n) < target := by
  intro P2 Rp gSin guSq gScale gLHS gRHS R B4 C cmp n hn
  let Psin := sinLiftPoly Rp d
  have hCpos : 0 < C := sq_add_one_pos _
  have hR1 : (1 : Rational) ≤ R := by
    unfold R
    have hnn := rat_add_nonneg gu.centerBound_nonneg gv.centerBound_nonneg
    have h := Arithmetic.add_le_add_direct hnn (Basic.le_refl (1 : Rational))
    have h0 : (0 : Rational) + 1 = 1 := by ring0
    rw [h0] at h; exact h
  have hRsq : ∀ x : Rational, 0 ≤ x → x ≤ R → x ≤ R ^ 2 := fun x _ hle => by
    have hR0 : 0 ≤ R := (by decide +kernel : (0 : Rational) ≤ 1).trans hR1
    have h1 := rat_mul_le_mul_left_direct hR1 hR0
    have hL : R * 1 = R := by ring0
    have hR2 : R * R = R ^ 2 := by ring0
    rw [hL, hR2] at h1; exact hle.trans h1
  have hcl := cmp.close hn (Nat.le_refl cmp.rightIndex)
  have hright : (Name.Sampling.approximation (Named.exact 1)).sample cmp.rightIndex = 1 :=
    Process.Sampling.witnessAt_possible_start (Named.exact 1).process (Named.exact 1).state
      cmp.rightIndex
  rw [hright] at hcl
  have huR : normSq (gu.sample n) ≤ R ^ 2 := by
    apply hRsq _ (Norm.Basic.normSq_nonneg _)
    have h1 := gu.sample_bounded n
    have h2 := Arithmetic.add_le_add_direct h1 gv.centerBound_nonneg
    have h3 := Arithmetic.add_le_add_direct h2 (by decide +kernel : (0 : Rational) ≤ 1)
    have h0 : normSq (gu.sample n) + 0 + 0 = normSq (gu.sample n) := by ring0
    rw [h0] at h3; exact h3
  have hvR : normSq (gv.sample n) ≤ R ^ 2 := by
    apply hRsq _ (Norm.Basic.normSq_nonneg _)
    have h1 := gv.sample_bounded n
    have h2 := Arithmetic.add_le_add_direct gu.centerBound_nonneg h1
    have h3 := Arithmetic.add_le_add_direct h2 (by decide +kernel : (0 : Rational) ≤ 1)
    have h0 : (0 : Rational) + normSq (gv.sample n) + 0 = normSq (gv.sample n) := by ring0
    rw [h0] at h3; exact h3
  have hdiff := normSq_sinLift_diff_le P2 d hP2len hR1 huR hvR
  have hsEq : gLHS.sample n - gRHS.sample n =
      (4 * (gu.sample n) ^ 2) ^ d *
          (eval P2 ((gu.sample n - gv.sample n) * Constants.inverseTwoI) *
            eval P2 (-((gu.sample n - gv.sample n) * Constants.inverseTwoI))) -
        eval (sinLiftPoly Rp d) (gu.sample n) := by
    change (powGeom guSq d).sample n *
        (toDenseGaussian P).eval (-((gu.sample n + -(gv.sample n)) * Constants.inverseTwoI)) *
        (toDenseGaussian P).eval ((gu.sample n + -(gv.sample n)) * Constants.inverseTwoI) -
        (toDenseGaussian Psin).eval (gu.sample n) = _
    rw [powGeom_sample, eval_toDenseGaussian, eval_toDenseGaussian, eval_toDenseGaussian,
      ← eval_trimTrailingZeros _ P, ← eval_trimTrailingZeros _ P]
    have hsq : guSq.sample n = 4 * (gu.sample n) ^ 2 := by
      change (4 : Canonical) * (gu.sample n * gu.sample n) = 4 * (gu.sample n) ^ 2; ring0
    have hsub : gu.sample n + -(gv.sample n) = gu.sample n - gv.sample n := by ring0
    rw [hsq, hsub]
    exact (show ∀ a b c e : Canonical, a * b * c - e = a * (c * b) - e from
      fun _ _ _ _ => by ring0) _ _ _ _
  rw [hsEq]
  have hCle : (((d + 1 : Nat) : Rational) *
      ((coeffSumAbs Rp : Rational) * (d : Rational) * B4 ^ (2 * d) * (4 * R ^ 2))) ^ 2 ≤ C := by
    unfold C
    have h := Arithmetic.add_le_add_direct
      (Basic.le_refl ((((d + 1 : Nat) : Rational) *
        ((coeffSumAbs Rp : Rational) * (d : Rational) * B4 ^ (2 * d) * (4 * R ^ 2))) ^ 2))
      (by decide +kernel : (0 : Rational) ≤ 1)
    have h0 : (((d + 1 : Nat) : Rational) *
        ((coeffSumAbs Rp : Rational) * (d : Rational) * B4 ^ (2 * d) * (4 * R ^ 2))) ^ 2 + 0 =
        (((d + 1 : Nat) : Rational) *
          ((coeffSumAbs Rp : Rational) * (d : Rational) * B4 ^ (2 * d) * (4 * R ^ 2))) ^ 2 :=
      (show ∀ a : Rational, a + 0 = a from fun _ => by ring0) _
    rw [h0] at h; exact h
  have h1 := hdiff.trans (rat_mul_le_mul_right_direct hCle (Norm.Basic.normSq_nonneg _))
  have h2 := Arithmetic.mul_lt_mul_of_pos_left_direct hCpos hcl
  have hcan : C * (target / C) = target := by
    rw [Fraction.Field.div_eq_mul_inv_direct]
    have hre : C * (target * C⁻¹) = target * (C * C⁻¹) :=
      (show ∀ a b : Rational, a * (b * a⁻¹) = b * (a * a⁻¹) from fun _ _ => by ring0) C target
    rw [hre, Fraction.Field.mul_inv_cancel C (pos_ne_zero hCpos)]
    exact (show ∀ b : Rational, b * 1 = b from fun _ => by ring0) target
  rw [hcan] at h2
  exact rat_lt_of_le_of_lt h1 h2

private def sin_geom_equiv (P : List Int) (d : Nat)
    (hP2len : (trimTrailingZeros P).length = d + 1)
    (gu gv : GeometricApproximation)
    (huvApp : Equivalent (gu.mul gv).toApproximation (Name.Sampling.approximation (Named.exact 1))) :
    let P2 := trimTrailingZeros P
    let Rp := evenPolySquare P2
    let gSin := (gu.add gv.neg).mul (GeometricApproximation.exact Constants.inverseTwoI)
    let guSq := (GeometricApproximation.exact 4).mul (gu.mul gu)
    let gScale := powGeom guSq d
    let gLHS := (gScale.mul (Evaluation.evaluate (toDenseGaussian P) gSin.neg)).mul
      (Evaluation.evaluate (toDenseGaussian P) gSin)
    let gRHS := Evaluation.evaluate (toDenseGaussian (sinLiftPoly Rp d)) gu
    Equivalent gLHS.toApproximation gRHS.toApproximation :=
  let P2 := trimTrailingZeros P
  let Rp := evenPolySquare P2
  let gSin := (gu.add gv.neg).mul (GeometricApproximation.exact Constants.inverseTwoI)
  let guSq := (GeometricApproximation.exact 4).mul (gu.mul gu)
  let gScale := powGeom guSq d
  let gLHS := (gScale.mul (Evaluation.evaluate (toDenseGaussian P) gSin.neg)).mul
    (Evaluation.evaluate (toDenseGaussian P) gSin)
  let gRHS := Evaluation.evaluate (toDenseGaussian (sinLiftPoly Rp d)) gu
  let R : Rational := gu.centerBound + gv.centerBound + 1
  let B4 : Rational := 4 * R ^ 4
  let C : Rational := (((d + 1 : Nat) : Rational) *
    ((coeffSumAbs Rp : Rational) * (d : Rational) * B4 ^ (2 * d) * (4 * R ^ 2))) ^ 2 + 1
  equivalent_of_pointwise_close gLHS gRHS (fun target ht =>
    let cmp := huvApp.compare 0 0 (target / C) (rat_div_pos ht (sq_add_one_pos _))
    ⟨cmp.leftIndex, sin_pointwise_bound P d hP2len gu gv huvApp target ht⟩)

private def coherentSub_agrees (a b : CoherentNamed) (ga gb : GeometricApproximation)
    (ha : NamedEquivalent a.name ga.toApproximation.toNamed)
    (hb : NamedEquivalent b.name gb.toApproximation.toNamed) :
    NamedEquivalent (CoherentNamed.sub a b).name (ga.add gb.neg).toApproximation.toNamed :=
  CoherentEvaluation.add_agrees a (CoherentNamed.neg b) ga gb.neg ha
    (CoherentEvaluation.neg_agrees b gb hb)

attribute [local irreducible] Progressive.Range.Name.named Named.mul Named.sub in
/-- **Transcendence of `sin(α)` on `Trigonometric.Name.sine`:**
for every nonzero algebraic `α` (`Q(α) = 0`, `deg Q = m ≥ 1`, `lead Q ≠ 0`, `Q(0) ≠ 0`) and
every nonzero `P ∈ ℤ[X]`, `P(sin α)` is constructively prepared for division. -/
public def prepared_poly_sin_algebraic (P Q : List Int) (m : Nat)
    (hP : ∃ k : Nat, coeff P k ≠ 0)
    (hQlen : Q.length = m + 1) (hm1 : 1 ≤ m) (hQlead : coeff Q m ≠ 0) (hQ0 : coeff Q 0 ≠ 0)
    (α : CoherentNamed)
    (hQzero : NamedEquivalent (Horner.polynomialEval (toDenseGaussian Q) α).name (Named.exact 0)) :
    Division.Prepared (Horner.polynomialEval (toDenseGaussian P) (Trigonometric.Name.sine α)) :=
  let P2 := trimTrailingZeros P
  let d := P2.length - 1
  let hTrim := trim_length_and_lead P hP
  let Qrot := quadImagPoly Q
  let mrot := Qrot.length - 1
  let hQrotSpec := quadImagPoly_spec Q m hQlen hm1 hQlead
  let Rp := evenPolySquare P2
  let Psin := sinLiftPoly Rp d
  let u := Trigonometric.Name.positivePhase α
  let v := Trigonometric.Name.negativePhase α
  let hPrepSin : Division.Prepared (Horner.polynomialEval (toDenseGaussian Psin) u) :=
    prepared_poly_exp_algebraic Psin Qrot mrot (sinLift_nonzero P2 d hTrim.1 hTrim.2)
      hQrotSpec.1 hQrotSpec.2.1 hQrotSpec.2.2 (coeff_quadImagPoly_zero_ne_zero Q hQ0)
      (CoherentNamed.rotate α) (quadImagPoly_annihilates_rotate Q α hQzero)
  let gu := GeometricApproximation.ofNamed u.name
  let gv := GeometricApproximation.ofNamed v.name
  let huv : NamedEquivalent (CoherentNamed.mul u v).name (Named.exact 1) :=
    positivePhase_mul_negativePhase α
  let huvApp : Equivalent (gu.mul gv).toApproximation (Name.Sampling.approximation (Named.exact 1)) :=
    (Equivalent.toNamed_sampling (gu.mul gv).toApproximation).symm.trans
      ((CoherentEvaluation.mul_agrees u v gu gv
        (CoherentEvaluation.named_agrees u) (CoherentEvaluation.named_agrees v)).symm.trans huv)
  let gSin := (gu.add gv.neg).mul (GeometricApproximation.exact Constants.inverseTwoI)
  let hSubAg : NamedEquivalent (CoherentNamed.sub u v).name (gu.add gv.neg).toApproximation.toNamed :=
    coherentSub_agrees u v gu gv (CoherentEvaluation.named_agrees u)
      (CoherentEvaluation.named_agrees v)
  let hSinAg : NamedEquivalent (Trigonometric.Name.sine α).name gSin.toApproximation.toNamed :=
    CoherentEvaluation.mul_agrees (CoherentNamed.sub u v)
      (CoherentNamed.Coherence.exact Constants.inverseTwoI)
      (gu.add gv.neg) (GeometricApproximation.exact Constants.inverseTwoI)
      hSubAg (CoherentEvaluation.exact_agrees Constants.inverseTwoI)
  let uSqC := CoherentNamed.mul (CoherentNamed.Coherence.exact 4) (CoherentNamed.mul u u)
  let guSq := (GeometricApproximation.exact 4).mul (gu.mul gu)
  let huSqAg : NamedEquivalent uSqC.name guSq.toApproximation.toNamed :=
    CoherentEvaluation.mul_agrees (CoherentNamed.Coherence.exact 4) (CoherentNamed.mul u u)
      (GeometricApproximation.exact 4) (gu.mul gu)
      (CoherentEvaluation.exact_agrees 4)
      (CoherentEvaluation.mul_agrees u u gu gu
        (CoherentEvaluation.named_agrees u) (CoherentEvaluation.named_agrees u))
  let scaleC := Power.namedPower uSqC d
  let gScale := powGeom guSq d
  let hScaleAg := powGeom_agrees uSqC guSq huSqAg d
  let negSinP := Horner.polynomialEval (toDenseGaussian P)
    (CoherentNamed.neg (Trigonometric.Name.sine α))
  let posSinP := Horner.polynomialEval (toDenseGaussian P) (Trigonometric.Name.sine α)
  let gNegSinP := Evaluation.evaluate (toDenseGaussian P) gSin.neg
  let gPosSinP := Evaluation.evaluate (toDenseGaussian P) gSin
  let hNegSinPAg := CoherentEvaluation.evaluate_agrees (toDenseGaussian P)
    (CoherentNamed.neg (Trigonometric.Name.sine α)) gSin.neg
    (CoherentEvaluation.neg_agrees (Trigonometric.Name.sine α) gSin hSinAg)
  let hPosSinPAg := CoherentEvaluation.evaluate_agrees (toDenseGaussian P)
    (Trigonometric.Name.sine α) gSin hSinAg
  let leftFactor := CoherentNamed.mul scaleC negSinP
  let gLeft := gScale.mul gNegSinP
  let gLHS := gLeft.mul gPosSinP
  let gRHS := Evaluation.evaluate (toDenseGaussian Psin) gu
  let hLHSAg : NamedEquivalent (CoherentNamed.mul leftFactor posSinP).name
      gLHS.toApproximation.toNamed :=
    CoherentEvaluation.mul_agrees leftFactor posSinP gLeft gPosSinP
      (CoherentEvaluation.mul_agrees scaleC negSinP gScale gNegSinP hScaleAg hNegSinPAg)
      hPosSinPAg
  let hRHSAg := CoherentEvaluation.evaluate_agrees (toDenseGaussian Psin) u gu
    (CoherentEvaluation.named_agrees u)
  let hEqGeom : Equivalent gLHS.toApproximation gRHS.toApproximation :=
    sin_geom_equiv P d hTrim.1 gu gv huvApp
  let hProdEq : NamedEquivalent (CoherentNamed.mul leftFactor posSinP).name
      (Horner.polynomialEval (toDenseGaussian Psin) u).name :=
    hLHSAg.trans ((approximationEquivalent_toNamed hEqGeom).trans hRHSAg.symm)
  prepared_of_mul_prepared (Division.Prepared.transport hPrepSin hProdEq.symm)

/-! ## Logarithm transcendence on `Logarithm.Chart.Anchored.AnchoredChart` -/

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
  approximationEquivalent_toNamed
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
      change (squareIterateGeom k g).sample n * (squareIterateGeom k g).sample n =
        (g.sample n) ^ (2 ^ (k + 1))
      rw [squareIterateGeom_sample g n k]
      have h2k : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega0
      rw [h2k, pow_add_can]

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
      exact CoherentEvaluation.mul_agrees prevC prevC (squareIterateGeom k g)
        (squareIterateGeom k g) (squareIterate_agrees u g hu k) (squareIterate_agrees u g hu k)

private def coeffSumInt : List Int → Int
  | [] => 0
  | a :: rest => a + coeffSumInt rest

private theorem eval_one_eq_coeffSumInt : ∀ Q : List Int,
    eval Q 1 = (coeffSumInt Q : Canonical)
  | [] => by change (0 : Canonical) = ((0 : Int) : Canonical); rw [IntCast.cast_zero]
  | a :: rest => by
      rw [eval_cons, eval_one_eq_coeffSumInt rest]
      change (a : Canonical) + 1 * (coeffSumInt rest : Canonical) =
        ((a + coeffSumInt rest : Int) : Canonical)
      rw [IntCast.add]; ring0

private theorem normSq_eval_one_ge_one (Q : List Int) (hQ1 : eval Q (1 : Canonical) ≠ 0) :
    (1 : Rational) ≤ normSq (eval Q (1 : Canonical)) := by
  rw [eval_one_eq_coeffSumInt] at hQ1 ⊢
  have hne : coeffSumInt Q ≠ 0 := by
    intro h0; rw [h0, IntCast.cast_zero] at hQ1; exact hQ1 rfl
  rw [normSq_intCast_eq]
  have hpos : 1 ≤ (coeffSumInt Q).natAbs := Data.Int.Arithmetic.natAbs_pos_of_ne_zero hne
  have h1 : (1 : Rational) ≤ ((coeffSumInt Q).natAbs : Rational) := by
    change ((1 : Nat) : Rational) ≤ _; exact natCast_le hpos
  have hsq := Arithmetic.pow_le_pow_direct (by decide +kernel : (0 : Rational) ≤ 1) h1 2
  have h12 : (1 : Rational) ^ 2 = 1 := by ring0
  rw [h12] at hsq; exact hsq

private theorem truncatedExp_zero_arg : ∀ N : Nat, truncatedExp 0 N = 1
  | 0 => rfl
  | N + 1 => by
      change truncatedExp 0 N +
        Scale.scale (1 / (Data.Nat.Factorial.Basic.factorial (N + 1) : Rational))
          ((0 : Canonical) ^ (N + 1)) = 1
      rw [truncatedExp_zero_arg N, pow_succ, Basic.mul_zero]
      apply Basic.Canonical.ext
      · change (1 : Rational) +
            (1 / (Data.Nat.Factorial.Basic.factorial (N + 1) : Rational)) * 0 = 1
        ring0
      · change (0 : Rational) +
            (1 / (Data.Nat.Factorial.Basic.factorial (N + 1) : Rational)) * 0 = 0
        ring0

private def logExpGeom (β : CoherentNamed) : GeometricApproximation :=
  squareIterateGeom (DyadicReduction.rangeExponent β.name)
    (localExpGeom (DyadicReduction.scaledInput β.name) (DyadicReduction.scaledDomain β.name))

private def logExp_agrees (β : CoherentNamed) :
    NamedEquivalent (Progressive.Range.Name.named β.name)
      (logExpGeom β).toApproximation.toNamed :=
  let uName := DyadicReduction.scaledInput β.name
  let uDom := DyadicReduction.scaledDomain β.name
  let localC : CoherentNamed :=
    { name := Progressive.Local.Name.named uName uDom
      coherent := Progressive.Local.Coherent.localExpCoherent uName uDom }
  squareIterate_agrees localC (localExpGeom uName uDom) (localExp_agrees uName uDom)
    (DyadicReduction.rangeExponent β.name)

private def logScaleGeom (β : CoherentNamed) : GeometricApproximation :=
  let scale2k : Canonical := ((2 ^ DyadicReduction.rangeExponent β.name : Nat) : Canonical)
  (GeometricApproximation.exact scale2k).mul
    (GeometricApproximation.ofNamed (DyadicReduction.scaledInput β.name))

private theorem log_scale_mul_samples_eq (β : CoherentNamed) (n : Nat) :
    let scale2k : Canonical := ((2 ^ DyadicReduction.rangeExponent β.name : Nat) : Canonical)
    let gβ := GeometricApproximation.ofNamed β.name
    let gInv := GeometricApproximation.exact (DyadicReduction.inverseDyadic β.name)
    let g2k := GeometricApproximation.exact scale2k
    (g2k.mul (gInv.mul gβ)).sample n = gβ.sample n := by
  let k := DyadicReduction.rangeExponent β.name
  let scale2k : Canonical := ((2 ^ k : Nat) : Canonical)
  let gβ := GeometricApproximation.ofNamed β.name
  change scale2k * (DyadicReduction.inverseDyadic β.name * gβ.sample n) = gβ.sample n
  have hprod1 : scale2k * DyadicReduction.inverseDyadic β.name = 1 := by
    have h2kEq : scale2k = ⟨DyadicReduction.dyadicDenominator β.name, 0⟩ := by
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
    · change DyadicReduction.dyadicDenominator β.name *
          (1 / DyadicReduction.dyadicDenominator β.name) - 0 * 0 = 1
      rw [Fraction.Field.div_eq_mul_inv_direct]
      have hre : DyadicReduction.dyadicDenominator β.name *
          (1 * (DyadicReduction.dyadicDenominator β.name)⁻¹) - 0 * 0 =
          DyadicReduction.dyadicDenominator β.name *
            (DyadicReduction.dyadicDenominator β.name)⁻¹ :=
        (show ∀ a : Rational, a * (1 * a⁻¹) - 0 * 0 = a * a⁻¹ from fun _ => by ring0) _
      rw [hre, Fraction.Field.mul_inv_cancel _
        (pos_ne_zero (DyadicReduction.dyadicDenominator_pos β.name))]
    · change DyadicReduction.dyadicDenominator β.name * 0 +
          0 * (1 / DyadicReduction.dyadicDenominator β.name) = 0
      exact (show ∀ a b : Rational, a * 0 + 0 * b = 0 from fun _ _ => by ring0) _ _
  have hre : scale2k * (DyadicReduction.inverseDyadic β.name * gβ.sample n) =
      (scale2k * DyadicReduction.inverseDyadic β.name) * gβ.sample n :=
    (show ∀ a b c : Canonical, a * (b * c) = (a * b) * c from fun _ _ _ => by ring0) _ _ _
  rw [hre, hprod1]
  exact (show ∀ c : Canonical, 1 * c = c from fun _ => by ring0) _

private def logScale_agrees (β : CoherentNamed) :
    NamedEquivalent β.name (logScaleGeom β).toApproximation.toNamed :=
  let scale2k : Canonical := ((2 ^ DyadicReduction.rangeExponent β.name : Nat) : Canonical)
  let gβ := GeometricApproximation.ofNamed β.name
  let gInv := GeometricApproximation.exact (DyadicReduction.inverseDyadic β.name)
  let g2k := GeometricApproximation.exact scale2k
  let uCoherent : CoherentNamed :=
    CoherentNamed.mul (CoherentNamed.Coherence.exact (DyadicReduction.inverseDyadic β.name)) β
  let huAg : NamedEquivalent (DyadicReduction.scaledInput β.name)
      (gInv.mul gβ).toApproximation.toNamed :=
    CoherentEvaluation.mul_agrees
      (CoherentNamed.Coherence.exact (DyadicReduction.inverseDyadic β.name)) β
      gInv gβ (CoherentEvaluation.exact_agrees _) (CoherentEvaluation.named_agrees β)
  let h2uAg : NamedEquivalent (Named.mul (Named.exact scale2k) (DyadicReduction.scaledInput β.name))
      (g2k.mul (gInv.mul gβ)).toApproximation.toNamed :=
    CoherentEvaluation.mul_agrees (CoherentNamed.Coherence.exact scale2k) uCoherent
      g2k (gInv.mul gβ) (CoherentEvaluation.exact_agrees scale2k) huAg
  let hscaleAgrees : NamedEquivalent
      (Named.mul (Named.exact scale2k) (DyadicReduction.scaledInput β.name)) β.name :=
    h2uAg.trans
      ((approximationEquivalent_toNamed
        (Sequence.Equivalence.approximationEquivalentOfSamplesEq
          (g2k.mul (gInv.mul gβ)).toApproximation gβ.toApproximation
          (log_scale_mul_samples_eq β))).trans
        (CoherentEvaluation.named_agrees β).symm)
  let h1 : NamedEquivalent
      (Named.mul (Named.exact scale2k) (DyadicReduction.scaledInput β.name))
      (logScaleGeom β).toApproximation.toNamed :=
    CoherentEvaluation.mul_agrees (CoherentNamed.Coherence.exact scale2k) uCoherent
      g2k (GeometricApproximation.ofNamed (DyadicReduction.scaledInput β.name))
      (CoherentEvaluation.exact_agrees scale2k) (CoherentEvaluation.named_agrees uCoherent)
  hscaleAgrees.symm.trans h1

private def logZeroMargin (Q : List Int) (k : Nat) : Rational :=
  let B_base : Rational := (10 : Rational) ^ (2 ^ k) + expBound (2 ^ k)
  let L_Q : Rational := polyLipBound Q B_base
  let C_pow : Rational := ((2 ^ k : Nat) : Rational) * (4 : Rational) ^ (2 ^ k) * 4
  let δ0 : Rational := ((1 : Rational) / 2) / (L_Q * C_pow)
  ((((2 ^ k : Nat) : Rational) * δ0) ^ 2) / 16

private theorem logZeroMargin_pos (Q : List Int) (k : Nat) : 0 < logZeroMargin Q k := by
  unfold logZeroMargin
  dsimp only
  have hBbaseGe1 : (1 : Rational) ≤ (10 : Rational) ^ (2 ^ k) + expBound (2 ^ k) := by
    have h1 := rat_pow_ge_one (by decide +kernel : (1 : Rational) ≤ 10) (2 ^ k)
    have h2 := Arithmetic.add_le_add_direct h1 (expBound_pos (2 ^ k)).le
    have h0 : (1 : Rational) + 0 = 1 := by ring0
    rw [h0] at h2; exact h2
  have hBbasePos : 0 < (10 : Rational) ^ (2 ^ k) + expBound (2 ^ k) :=
    rat_lt_of_lt_of_le (by decide +kernel) hBbaseGe1
  have hLQpos : 0 < polyLipBound Q ((10 : Rational) ^ (2 ^ k) + expBound (2 ^ k)) :=
    polyLipBound_pos Q hBbasePos.le
  have hCpowPos : 0 < ((2 ^ k : Nat) : Rational) * (4 : Rational) ^ (2 ^ k) * 4 :=
    Arithmetic.mul_pos_direct
      (Arithmetic.mul_pos_direct (natCast_pos (Nat.pow_pos (by decide : 0 < 2)))
        (rat_pow_pos (by decide +kernel) _))
      (by decide +kernel)
  have hδ0Pos : 0 < ((1 : Rational) / 2) /
      (polyLipBound Q ((10 : Rational) ^ (2 ^ k) + expBound (2 ^ k)) *
        (((2 ^ k : Nat) : Rational) * (4 : Rational) ^ (2 ^ k) * 4)) :=
    rat_div_pos (by decide +kernel) (Arithmetic.mul_pos_direct hLQpos hCpowPos)
  have hpos := Arithmetic.mul_pos_direct (natCast_pos (Nat.pow_pos (a := 2) (n := k) (by decide))) hδ0Pos
  have hsq : 0 < (((2 ^ k : Nat) : Rational) * (((1 : Rational) / 2) /
      (polyLipBound Q ((10 : Rational) ^ (2 ^ k) + expBound (2 ^ k)) *
        (((2 ^ k : Nat) : Rational) * (4 : Rational) ^ (2 ^ k) * 4)))) ^ 2 := by
    have h : ∀ a : Rational, a ^ 2 = a * a := fun _ => by ring0
    rw [h]; exact Arithmetic.mul_pos_direct hpos hpos
  exact rat_div_pos hsq (by decide +kernel)

private theorem log_zero_apart_eventually (Q : List Int) (hQ1 : eval Q (1 : Canonical) ≠ 0)
    (β : CoherentNamed)
    (heqAppQExp : Equivalent (Evaluation.evaluate (toDenseGaussian Q) (logExpGeom β)).toApproximation
      (Name.Sampling.approximation (Named.exact 0))) :
    ∃ N : Nat, ∀ s : Nat, N ≤ s →
      16 * logZeroMargin Q (DyadicReduction.rangeExponent β.name) ≤
        normSq ((logScaleGeom β).sample s) := by
  let k := DyadicReduction.rangeExponent β.name
  let uName := DyadicReduction.scaledInput β.name
  let uDom := DyadicReduction.scaledDomain β.name
  let gLocal := localExpGeom uName uDom
  let evalQExp := Evaluation.evaluate (toDenseGaussian Q) (logExpGeom β)
  let scale2k : Canonical := ((2 ^ k : Nat) : Canonical)
  let B_base : Rational := (10 : Rational) ^ (2 ^ k) + expBound (2 ^ k)
  have hBbaseGe1 : (1 : Rational) ≤ B_base := by
    unfold B_base
    have h1 := rat_pow_ge_one (by decide +kernel : (1 : Rational) ≤ 10) (2 ^ k)
    have h2 := Arithmetic.add_le_add_direct h1 (expBound_pos (2 ^ k)).le
    have h0 : (1 : Rational) + 0 = 1 := by ring0
    rw [h0] at h2; exact h2
  have hBbasePos : 0 < B_base := rat_lt_of_lt_of_le (by decide +kernel) hBbaseGe1
  let L_Q : Rational := polyLipBound Q B_base
  have hLQpos : 0 < L_Q := polyLipBound_pos Q hBbasePos.le
  let C_pow : Rational := ((2 ^ k : Nat) : Rational) * (4 : Rational) ^ (2 ^ k) * 4
  have hCpowPos : 0 < C_pow := Arithmetic.mul_pos_direct
    (Arithmetic.mul_pos_direct (natCast_pos (Nat.pow_pos (by decide : 0 < 2)))
      (rat_pow_pos (by decide +kernel) _))
    (by decide +kernel)
  let δ0 : Rational := ((1 : Rational) / 2) / (L_Q * C_pow)
  let cmp := heqAppQExp.compare 0 0 ((1 : Rational) / 8) (by decide +kernel)
  refine ⟨cmp.leftIndex, fun s hs => ?_⟩
  have h16 : 16 * logZeroMargin Q k = (((2 ^ k : Nat) : Rational) * δ0) ^ 2 := by
    unfold logZeroMargin; dsimp only
    rw [Fraction.Field.div_eq_mul_inv_direct]
    have hc : (16 : Rational) * (16 : Rational)⁻¹ = 1 := by decide +kernel
    have hre : (16 : Rational) * ((((2 ^ k : Nat) : Rational) * δ0) ^ 2 * (16 : Rational)⁻¹) =
        (((2 ^ k : Nat) : Rational) * δ0) ^ 2 * (16 * (16 : Rational)⁻¹) :=
      (show ∀ a : Rational, 16 * (a * (16 : Rational)⁻¹) = a * (16 * (16 : Rational)⁻¹) from
        fun _ => by ring0) _
    change (16 : Rational) * ((((2 ^ k : Nat) : Rational) * δ0) ^ 2 * (16 : Rational)⁻¹) = _
    rw [hre, hc]
    exact (show ∀ a : Rational, a * 1 = a from fun _ => by ring0) _
  change 16 * logZeroMargin Q k ≤ _
  rw [h16]
  let wS := Name.Sampling.Exp.inputSample uName s
  have hsampleEq : normSq ((logScaleGeom β).sample s) =
      ((2 ^ k : Nat) : Rational) ^ 2 * normSq wS := by
    change normSq (scale2k * wS) = _
    rw [Norm.Basic.normSq_mul]
    have h2kN : normSq scale2k = ((2 ^ k : Nat) : Rational) ^ 2 := by
      have : scale2k = (((2 ^ k : Nat) : Int) : Canonical) := rfl
      rw [this, normSq_intCast_eq]; rfl
    rw [h2kN]
  rw [hsampleEq]
  have hGoal : (((2 ^ k : Nat) : Rational) * δ0) ^ 2 =
      ((2 ^ k : Nat) : Rational) ^ 2 * δ0 ^ 2 :=
    (show ∀ a b : Rational, (a * b) ^ 2 = a ^ 2 * b ^ 2 from fun _ _ => by ring0) _ _
  rw [hGoal]
  apply rat_mul_le_mul_left_direct _ (Arithmetic.sq_nonneg_direct _)
  cases Basic.le_total (δ0 ^ 2) (normSq wS) with
  | inl h => exact h
  | inr hle =>
      exfalso
      have hwSUnit : normSq wS ≤ 1 := Progressive.Local.Sampling.inputSample_unit uDom s
      have h0Unit : normSq (0 : Canonical) ≤ 1 := by
        rw [Norm.Basic.normSq_zero]; decide +kernel
      have hTdiff : normSq (truncatedExp wS (s + 1) - 1) ≤ (4 * δ0) ^ 2 := by
        have h1 := Exponential.Horner.Sample.sample_input_close wS 0 hwSUnit h0Unit s
        rw [Taylor.sample_eq_truncatedExp, Taylor.sample_eq_truncatedExp,
          truncatedExp_zero_arg] at h1
        have hsub0 : wS - 0 = wS := by ring0
        rw [hsub0] at h1
        have h2 := h1.trans (rat_mul_le_mul_left_direct hle
          (by decide +kernel : (0 : Rational) ≤ 16))
        have hR : (16 : Rational) * δ0 ^ 2 = (4 * δ0) ^ 2 :=
          (show ∀ a : Rational, 16 * a ^ 2 = (4 * a) ^ 2 from fun _ => by ring0) δ0
        rw [hR] at h2; exact h2
      have hTwS10raw : normSq (truncatedExp wS (s + 1)) ≤ 10 := by
        have h10 := Progressive.Local.Name.sample_bounded uDom s
        rw [show Progressive.Local.Name.domainSample uName uDom s =
          Horner.Sample.sample wS s from rfl, Taylor.sample_eq_truncatedExp] at h10
        exact h10
      have hTwS4 : normSq (truncatedExp wS (s + 1)) ≤ (4 : Rational) ^ 2 :=
        hTwS10raw.trans (by decide +kernel)
      have h1_4 : normSq (1 : Canonical) ≤ (4 : Rational) ^ 2 := by
        rw [Norm.Basic.normSq_one]; decide +kernel
      have hPowDiff : normSq ((truncatedExp wS (s + 1)) ^ (2 ^ k) - 1) ≤ (C_pow * δ0) ^ 2 := by
        have h1pow : (1 : Canonical) ^ (2 ^ k) = 1 := by
          have hp1 : ∀ n : Nat, (1 : Canonical) ^ n = 1 := by
            intro n; induction n with
            | zero => rw [pow_zero]
            | succ n ihn => rw [pow_succ, ihn]; ring0
          exact hp1 (2 ^ k)
        have h1 := normSq_pow_sub_pow_le (by decide +kernel : (1 : Rational) ≤ 4)
          hTwS4 h1_4 (2 ^ k)
        rw [h1pow] at h1
        have h2 := h1.trans (rat_mul_le_mul_left_direct hTdiff (Arithmetic.sq_nonneg_direct _))
        have hR : (((2 ^ k : Nat) : Rational) * (4 : Rational) ^ (2 ^ k)) ^ 2 *
            (4 * δ0) ^ 2 = (C_pow * δ0) ^ 2 := by
          unfold C_pow
          exact (show ∀ a b c : Rational, (a * b) ^ 2 * (4 * c) ^ 2 = (a * b * 4 * c) ^ 2 from
            fun _ _ _ => by ring0) _ _ δ0
        rw [hR] at h2; exact h2
      have hTwSpowB : normSq ((truncatedExp wS (s + 1)) ^ (2 ^ k)) ≤ B_base ^ 2 := by
        rw [normSq_pow_eq]
        have h1 := Arithmetic.pow_le_pow_direct (Norm.Basic.normSq_nonneg _) hTwS10raw (2 ^ k)
        have h2 : (10 : Rational) ^ (2 ^ k) ≤ B_base := by
          unfold B_base
          have h := Arithmetic.add_le_add_direct (Basic.le_refl ((10 : Rational) ^ (2 ^ k)))
            (expBound_pos (2 ^ k)).le
          have h0 : (10 : Rational) ^ (2 ^ k) + 0 = (10 : Rational) ^ (2 ^ k) :=
            (show ∀ a : Rational, a + 0 = a from fun _ => by ring0) _
          rw [h0] at h; exact h
        have h3 : B_base ≤ B_base ^ 2 := by
          have h := rat_mul_le_mul_left_direct hBbaseGe1 hBbasePos.le
          have hL : B_base * 1 = B_base :=
            (show ∀ a : Rational, a * 1 = a from fun _ => by ring0) B_base
          have hR : B_base * B_base = B_base ^ 2 :=
            (show ∀ a : Rational, a * a = a ^ 2 from fun _ => by ring0) B_base
          rw [hL, hR] at h; exact h
        exact (h1.trans h2).trans h3
      have h1B : normSq (1 : Canonical) ≤ B_base ^ 2 := by
        rw [Norm.Basic.normSq_one]
        have h := Arithmetic.pow_le_pow_direct (by decide +kernel : (0 : Rational) ≤ 1)
          hBbaseGe1 2
        have h12 : (1 : Rational) ^ 2 = 1 := by ring0
        rw [h12] at h; exact h
      have hQdiff : normSq (eval Q ((truncatedExp wS (s + 1)) ^ (2 ^ k)) - eval Q 1) ≤
          ((1 : Rational) / 2) ^ 2 := by
        have h1 := normSq_eval_sub_le Q hBbaseGe1 hTwSpowB h1B
        have h2 := h1.trans (rat_mul_le_mul_left_direct hPowDiff (Arithmetic.sq_nonneg_direct L_Q))
        have hR : L_Q ^ 2 * (C_pow * δ0) ^ 2 = (L_Q * C_pow * δ0) ^ 2 :=
          (show ∀ a b c : Rational, a ^ 2 * (b * c) ^ 2 = (a * b * c) ^ 2 from
            fun _ _ _ => by ring0) L_Q C_pow δ0
        have hcan : L_Q * C_pow * δ0 = (1 : Rational) / 2 := by
          unfold δ0
          rw [Fraction.Field.div_eq_mul_inv_direct]
          have hre : L_Q * C_pow * ((1 : Rational) / 2 * (L_Q * C_pow)⁻¹) =
              (1 : Rational) / 2 * ((L_Q * C_pow) * (L_Q * C_pow)⁻¹) :=
            (show ∀ a b : Rational, a * (b * a⁻¹) = b * (a * a⁻¹) from
              fun _ _ => by ring0) (L_Q * C_pow) ((1 : Rational) / 2)
          rw [hre, Fraction.Field.mul_inv_cancel _
            (pos_ne_zero (Arithmetic.mul_pos_direct hLQpos hCpowPos))]
          exact (show ∀ b : Rational, b * 1 = b from fun _ => by ring0) _
        rw [hR, hcan] at h2; exact h2
      have hQsmall : normSq (eval Q ((truncatedExp wS (s + 1)) ^ (2 ^ k))) <
          (1 : Rational) / 8 := by
        have hcl := cmp.close hs (Nat.le_refl cmp.rightIndex)
        have hright : (Name.Sampling.approximation (Named.exact 0)).sample cmp.rightIndex = 0 :=
          Process.Sampling.witnessAt_possible_start (Named.exact 0).process
            (Named.exact 0).state cmp.rightIndex
        rw [hright] at hcl
        have hsEq : evalQExp.toApproximation.sample s - 0 =
            eval Q ((truncatedExp wS (s + 1)) ^ (2 ^ k)) := by
          change (toDenseGaussian Q).eval ((squareIterateGeom k gLocal).sample s) - 0 = _
          rw [eval_toDenseGaussian, squareIterateGeom_sample gLocal s k]
          have ht := congrArg (fun x => eval Q (x ^ (2 ^ k)))
            (Taylor.sample_eq_truncatedExp wS s)
          change eval Q ((Horner.Sample.sample wS s) ^ (2 ^ k)) - 0 = _
          rw [ht]
          exact (show ∀ a : Canonical, a - 0 = a from fun _ => by ring0) _
        rw [hsEq] at hcl; exact hcl
      have hQ1ge : (1 : Rational) ≤ normSq (eval Q 1) := normSq_eval_one_ge_one Q hQ1
      have htri : normSq (eval Q 1) ≤
          2 * normSq (eval Q ((truncatedExp wS (s + 1)) ^ (2 ^ k))) +
          2 * normSq (eval Q ((truncatedExp wS (s + 1)) ^ (2 ^ k)) - eval Q 1) := by
        have hsp : eval Q 1 = eval Q ((truncatedExp wS (s + 1)) ^ (2 ^ k)) +
            -(eval Q ((truncatedExp wS (s + 1)) ^ (2 ^ k)) - eval Q 1) :=
          (show ∀ a b : Canonical, b = a + -(a - b) from fun _ _ => by ring0) _ _
        have h1 := normSq_add_le_two_local
          (eval Q ((truncatedExp wS (s + 1)) ^ (2 ^ k)))
          (-(eval Q ((truncatedExp wS (s + 1)) ^ (2 ^ k)) - eval Q 1))
        rw [← hsp, Norm.Basic.normSq_neg] at h1; exact h1
      have hm1 := Arithmetic.mul_lt_mul_of_pos_left_direct
        (by decide +kernel : (0 : Rational) < 2) hQsmall
      have hm2 := rat_mul_le_mul_left_direct hQdiff (by decide +kernel : (0 : Rational) ≤ 2)
      have hsum := rat_add_lt_add_of_lt_of_le hm1 hm2
      have hlt1 : (2 : Rational) * ((1 : Rational) / 8) +
          2 * ((1 : Rational) / 2) ^ 2 < 1 := by decide +kernel
      exact rat_not_lt_of_ge (hQ1ge.trans htri) (rat_lt_of_lt_of_le hsum hlt1.le)

private theorem log_p2_props (P : List Int) (hP : ∃ k : Nat, coeff P k ≠ 0) :
    let P2 := trimTrailingZeros (stripLeadingZeros P).2
    coeff P2 0 ≠ 0 ∧ P2 ≠ [] ∧ P2.length = (P2.length - 1) + 1 ∧
      coeff P2 (P2.length - 1) ≠ 0 := by
  let P_nz := (stripLeadingZeros P).2
  let P2 := trimTrailingZeros P_nz
  have hPnz0 : coeff P_nz 0 ≠ 0 := stripLeadingZeros_const_ne_zero P hP
  have hP20 : coeff P2 0 ≠ 0 := by
    change coeff (trimTrailingZeros P_nz) 0 ≠ 0
    rw [coeff_trimTrailingZeros]; exact hPnz0
  have hP2ne : P2 ≠ [] := fun hnil => hP20 (by rw [hnil]; rfl)
  have hP2len : P2.length = (P2.length - 1) + 1 := by
    cases h : P2 with
    | nil => exact False.elim (hP2ne h)
    | cons _ rest => change rest.length + 1 = (rest.length + 1 - 1) + 1; omega0
  exact ⟨hP20, hP2ne, hP2len, trimTrailingZeros_lead_ne_zero P_nz hP2ne⟩

private theorem log_poly_const_eventually (P2 : List Int) (hP2ne : P2 ≠ [])
    (hP2len : P2.length = 1) (hP20 : coeff P2 0 ≠ 0) (gZ : GeometricApproximation) :
    ∃ N : Nat, ∀ s : Nat, N ≤ s →
      16 * ((1 : Rational) / 16) ≤ normSq ((Evaluation.evaluate (toDenseGaussian P2) gZ).sample s) := by
  have hP2c : P2 = [coeff P2 0] := by
    cases h : P2 with
    | nil => exact False.elim (hP2ne h)
    | cons c rest =>
        cases rest with
        | nil => rfl
        | cons _ _ =>
            exfalso; rw [h] at hP2len; change _ + 2 = 1 at hP2len; omega0
  refine ⟨0, fun s _ => ?_⟩
  have h16 : (16 : Rational) * ((1 : Rational) / 16) = 1 := by decide +kernel
  rw [h16]
  change 1 ≤ normSq ((toDenseGaussian P2).eval (gZ.sample s))
  rw [eval_toDenseGaussian, hP2c, eval_cons]
  have hz : (coeff P2 0 : Canonical) + gZ.sample s * 0 = (coeff P2 0 : Canonical) := by ring0
  change 1 ≤ normSq ((coeff P2 0 : Canonical) + gZ.sample s * 0)
  rw [hz, normSq_intCast_eq]
  have h1 : (1 : Rational) ≤ ((coeff P2 0).natAbs : Rational) := by
    change ((1 : Nat) : Rational) ≤ _
    exact natCast_le (Data.Int.Arithmetic.natAbs_pos_of_ne_zero hP20)
  have hsq := Arithmetic.pow_le_pow_direct (by decide +kernel : (0 : Rational) ≤ 1) h1 2
  have h12 : (1 : Rational) ^ 2 = 1 := by ring0
  rw [h12] at hsq; exact hsq

private theorem log_marginP2_pos (Q P2 : List Int) :
    0 < (lwRootThreshold Q P2 / 2) ^ 2 / 16 := by
  have hδHalfPos : 0 < lwRootThreshold Q P2 / 2 :=
    rat_div_pos (lwRootThreshold_pos Q P2) (by decide +kernel)
  have hsq : 0 < (lwRootThreshold Q P2 / 2) ^ 2 := by
    have h : ∀ a : Rational, a ^ 2 = a * a := fun _ => by ring0
    rw [h]; exact Arithmetic.mul_pos_direct hδHalfPos hδHalfPos
  exact rat_div_pos hsq (by decide +kernel)

attribute [local irreducible] lwMargin lwMarginSq in
private theorem log_poly_deg_eventually (Q P2 : List Int) (m d : Nat)
    (hQlead : coeff Q m ≠ 0) (hP2len : P2.length = d + 1) (hd1 : 1 ≤ d)
    (hP2lead : coeff P2 d ≠ 0) (hP20 : coeff P2 0 ≠ 0) (β : CoherentNamed)
    (heqAppQExp : Equivalent (Evaluation.evaluate (toDenseGaussian Q) (logExpGeom β)).toApproximation
      (Name.Sampling.approximation (Named.exact 0))) :
    ∃ N : Nat, ∀ s : Nat, N ≤ s →
      16 * ((lwRootThreshold Q P2 / 2) ^ 2 / 16) ≤
        normSq ((Evaluation.evaluate (toDenseGaussian P2) (logScaleGeom β)).sample s) := by
  let k := DyadicReduction.rangeExponent β.name
  let uName := DyadicReduction.scaledInput β.name
  let uDom := DyadicReduction.scaledDomain β.name
  let gLocal := localExpGeom uName uDom
  let evalQExp := Evaluation.evaluate (toDenseGaussian Q) (logExpGeom β)
  let scale2k : Canonical := ((2 ^ k : Nat) : Canonical)
  let gZ := logScaleGeom β
  let gP2 := Evaluation.evaluate (toDenseGaussian P2) gZ
  let B_base : Rational := (10 : Rational) ^ (2 ^ k) + expBound (2 ^ k)
  have hBbaseGe1 : (1 : Rational) ≤ B_base := by
    unfold B_base
    have h1 := rat_pow_ge_one (by decide +kernel : (1 : Rational) ≤ 10) (2 ^ k)
    have h2 := Arithmetic.add_le_add_direct h1 (expBound_pos (2 ^ k)).le
    have h0 : (1 : Rational) + 0 = 1 := by ring0
    rw [h0] at h2; exact h2
  have hBbasePos : 0 < B_base := rat_lt_of_lt_of_le (by decide +kernel) hBbaseGe1
  let L_Q : Rational := polyLipBound Q B_base
  have hLQpos : 0 < L_Q := polyLipBound_pos Q hBbasePos.le
  let C_pow : Rational := ((2 ^ k : Nat) : Rational) * (4 : Rational) ^ (2 ^ k) * 4
  have hCpowPos : 0 < C_pow := Arithmetic.mul_pos_direct
    (Arithmetic.mul_pos_direct (natCast_pos (Nat.pow_pos (by decide : 0 < 2)))
      (rat_pow_pos (by decide +kernel) _))
    (by decide +kernel)
  let δ_root : Rational := lwRootThreshold Q P2
  have hδrootPos : 0 < δ_root := lwRootThreshold_pos Q P2
  have hLW := lw_root_or_exp_lower_at Q P2 d ⟨m, hQlead⟩ hP2len hd1 hP2lead hP20
  let M_lw : Rational := lwMargin Q P2
  have hMlwPos : 0 < M_lw := lwMargin_pos Q P2
  have hδHalfPos : 0 < δ_root / 2 := rat_div_pos hδrootPos (by decide +kernel)
  have hMlw4Pos : 0 < M_lw / 4 := rat_div_pos hMlwPos (by decide +kernel)
  have hMlw4SqPos : 0 < (M_lw / 4) ^ 2 := by
    have h : (M_lw / 4) ^ 2 = (M_lw / 4) * (M_lw / 4) := by ring0
    rw [h]; exact Arithmetic.mul_pos_direct hMlw4Pos hMlw4Pos
  let δ_lip : Rational := (M_lw / 4) / L_Q
  have hδlipPos : 0 < δ_lip := rat_div_pos hMlw4Pos hLQpos
  let δ_w : Rational := δ_lip / C_pow
  have hδwPos : 0 < δ_w := rat_div_pos hδlipPos hCpowPos
  have hδwSqPos : 0 < δ_w ^ 2 := by
    have h : δ_w ^ 2 = δ_w * δ_w :=
      (show ∀ a : Rational, a ^ 2 = a * a from fun _ => by ring0) δ_w
    rw [h]; exact Arithmetic.mul_pos_direct hδwPos hδwPos
  have hδ3Pos : 0 < δ_root / 3 := rat_div_pos hδrootPos (by decide +kernel)
  have hδ3SqPos : 0 < (δ_root / 3) ^ 2 := by
    have h : (δ_root / 3) ^ 2 = (δ_root / 3) * (δ_root / 3) := by ring0
    rw [h]; exact Arithmetic.mul_pos_direct hδ3Pos hδ3Pos
  let cmpQ := heqAppQExp.compare 0 0 ((M_lw / 4) ^ 2) hMlw4SqPos
  let s_w := Geometric.Search.firstQuarterBelow 4 0 (δ_w ^ 2)
  let s_p := Geometric.Search.firstQuarterBelow gP2.errorScale 0 ((δ_root / 3) ^ 2)
  obtain ⟨s_far, hsFar1, hsFar2, hsFar3⟩ :
      ∃ s_far : Nat, cmpQ.leftIndex ≤ s_far ∧ s_w ≤ s_far ∧ s_p ≤ s_far :=
    ⟨cmpQ.leftIndex + s_w + s_p, by omega0, by omega0, by omega0⟩
  let w0 : Canonical := Name.Sampling.Exp.inputSample uName s_far
  let z0 : Canonical := scale2k * w0
  have hz0Ge : δ_root ^ 2 ≤ normSq (eval P2 z0) := by
    cases Basic.le_total (δ_root ^ 2) (normSq (eval P2 z0)) with
    | inl h => exact h
    | inr hle =>
        exfalso
        obtain ⟨N0, hN0⟩ := hLW z0 hle
        have hδlipSqPos : 0 < δ_lip ^ 2 := by
          have h : δ_lip ^ 2 = δ_lip * δ_lip :=
            (show ∀ a : Rational, a ^ 2 = a * a from fun _ => by ring0) δ_lip
          rw [h]; exact Arithmetic.mul_pos_direct hδlipPos hδlipPos
        obtain ⟨N1, hN1⟩ := exists_truncatedExp_pow_close w0 (2 ^ k) (δ_lip ^ 2) hδlipSqPos
        obtain ⟨s, hs1, hs2, hs3⟩ :
            ∃ s : Nat, s_far ≤ s ∧ N0 ≤ s + 1 ∧ N1 ≤ s + 1 :=
          ⟨s_far + N0 + N1, by omega0, by omega0, by omega0⟩
        let wS : Canonical := Name.Sampling.Exp.inputSample uName s
        have hw0Unit : normSq w0 ≤ 1 := Progressive.Local.Sampling.inputSample_unit uDom s_far
        have hwSUnit : normSq wS ≤ 1 := Progressive.Local.Sampling.inputSample_unit uDom s
        have hTwS10raw : normSq (truncatedExp wS (s + 1)) ≤ 10 := by
          have h10 := Progressive.Local.Name.sample_bounded uDom s
          rw [show Progressive.Local.Name.domainSample uName uDom s =
            Horner.Sample.sample wS s from rfl, Taylor.sample_eq_truncatedExp] at h10
          exact h10
        have hTwS4 : normSq (truncatedExp wS (s + 1)) ≤ (4 : Rational) ^ 2 :=
          hTwS10raw.trans (by decide +kernel)
        have hTw04 : normSq (truncatedExp w0 (s + 1)) ≤ (4 : Rational) ^ 2 := by
          have h10 := Exponential.Horner.Sample.sample_bounded w0 hw0Unit s
          rw [Taylor.sample_eq_truncatedExp] at h10
          exact h10.trans (by decide +kernel)
        have hTwSpowB : normSq ((truncatedExp wS (s + 1)) ^ (2 ^ k)) ≤ B_base ^ 2 := by
          rw [normSq_pow_eq]
          have h1 := Arithmetic.pow_le_pow_direct (Norm.Basic.normSq_nonneg _)
            hTwS10raw (2 ^ k)
          have h2 : (10 : Rational) ^ (2 ^ k) ≤ B_base := by
            unfold B_base
            have h := Arithmetic.add_le_add_direct
              (Basic.le_refl ((10 : Rational) ^ (2 ^ k))) (expBound_pos (2 ^ k)).le
            have h0 : (10 : Rational) ^ (2 ^ k) + 0 = (10 : Rational) ^ (2 ^ k) :=
              (show ∀ a : Rational, a + 0 = a from fun _ => by ring0) _
            rw [h0] at h; exact h
          have h3 : B_base ≤ B_base ^ 2 := by
            have h := rat_mul_le_mul_left_direct hBbaseGe1 hBbasePos.le
            have hL : B_base * 1 = B_base :=
              (show ∀ a : Rational, a * 1 = a from fun _ => by ring0) B_base
            have hR : B_base * B_base = B_base ^ 2 :=
              (show ∀ a : Rational, a * a = a ^ 2 from fun _ => by ring0) B_base
            rw [hL, hR] at h; exact h
          exact (h1.trans h2).trans h3
        have hTz0B : normSq (truncatedExp z0 (s + 1)) ≤ B_base ^ 2 := by
          have hz0Norm : normSq z0 ≤ ((2 ^ k : Nat) : Rational) ^ 2 := by
            unfold z0 scale2k
            rw [Norm.Basic.normSq_mul]
            have h2kN : normSq ((2 ^ k : Nat) : Canonical) =
                ((2 ^ k : Nat) : Rational) ^ 2 := by
              have : ((2 ^ k : Nat) : Canonical) = (((2 ^ k : Nat) : Int) : Canonical) := rfl
              rw [this, normSq_intCast_eq]; rfl
            rw [h2kN]
            have hm := rat_mul_le_mul_left_direct hw0Unit
              (Arithmetic.sq_nonneg_direct ((2 ^ k : Nat) : Rational))
            have hR : ((2 ^ k : Nat) : Rational) ^ 2 * 1 =
                ((2 ^ k : Nat) : Rational) ^ 2 :=
              (show ∀ a : Rational, a ^ 2 * 1 = a ^ 2 from fun _ => by ring0) _
            rw [hR] at hm; exact hm
          have h1 := truncatedExp_normSq_le_expBound hz0Norm (s + 1)
          have h2 : expBound (2 ^ k) ≤ B_base := by
            unfold B_base
            have h := Arithmetic.add_le_add_direct
              (rat_pow_nonneg (by decide +kernel : (0 : Rational) ≤ 10) (2 ^ k))
              (Basic.le_refl (expBound (2 ^ k)))
            have h0 : (0 : Rational) + expBound (2 ^ k) = expBound (2 ^ k) :=
              (show ∀ a : Rational, 0 + a = a from fun _ => by ring0) _
            rw [h0] at h; exact h
          exact h1.trans (Arithmetic.pow_le_pow_direct (expBound_pos (2 ^ k)).le h2 2)
        have hwDiff : normSq (wS - w0) ≤ δ_w ^ 2 := by
          have hclose := Process.Sampling.witnessAt_later_close uName.process uName.state hs1
          have hmono := quarterRadius_antitone
            (by decide +kernel : (0 : Rational) ≤ 4) hsFar2
          have hacc := Geometric.Search.firstQuarterBelow_accurate 4
            (by decide +kernel) 0 (δ_w ^ 2) hδwSqPos
          exact (hclose.trans hmono).trans hacc.le
        have hTdiff : normSq (truncatedExp wS (s + 1) - truncatedExp w0 (s + 1)) ≤
            (4 * δ_w) ^ 2 := by
          have h1 := Exponential.Horner.Sample.sample_input_close wS w0 hwSUnit hw0Unit s
          rw [Taylor.sample_eq_truncatedExp, Taylor.sample_eq_truncatedExp] at h1
          have h2 := h1.trans (rat_mul_le_mul_left_direct hwDiff
            (by decide +kernel : (0 : Rational) ≤ 16))
          have hR : (16 : Rational) * δ_w ^ 2 = (4 * δ_w) ^ 2 :=
            (show ∀ a : Rational, 16 * a ^ 2 = (4 * a) ^ 2 from fun _ => by ring0) δ_w
          rw [hR] at h2; exact h2
        have hPowDiff1 : normSq ((truncatedExp wS (s + 1)) ^ (2 ^ k) -
            (truncatedExp w0 (s + 1)) ^ (2 ^ k)) ≤ δ_lip ^ 2 := by
          have h1 := normSq_pow_sub_pow_le (by decide +kernel : (1 : Rational) ≤ 4)
            hTwS4 hTw04 (2 ^ k)
          have h2 := h1.trans (rat_mul_le_mul_left_direct hTdiff
            (Arithmetic.sq_nonneg_direct _))
          have hR : (((2 ^ k : Nat) : Rational) * (4 : Rational) ^ (2 ^ k)) ^ 2 *
              (4 * δ_w) ^ 2 = (C_pow * δ_w) ^ 2 := by
            unfold C_pow
            exact (show ∀ a b c : Rational,
                (a * b) ^ 2 * (4 * c) ^ 2 = (a * b * 4 * c) ^ 2 from
              fun _ _ _ => by ring0) _ _ δ_w
          have hcan : C_pow * δ_w = δ_lip := by
            unfold δ_w; rw [Fraction.Field.div_eq_mul_inv_direct]
            have hre : C_pow * (δ_lip * C_pow⁻¹) = δ_lip * (C_pow * C_pow⁻¹) :=
              (show ∀ a b : Rational, a * (b * a⁻¹) = b * (a * a⁻¹) from
                fun _ _ => by ring0) C_pow δ_lip
            rw [hre, Fraction.Field.mul_inv_cancel _ (pos_ne_zero hCpowPos)]
            exact (show ∀ a : Rational, a * 1 = a from fun _ => by ring0) δ_lip
          rw [hR, hcan] at h2; exact h2
        have hPowDiff2 : normSq ((truncatedExp w0 (s + 1)) ^ (2 ^ k) -
            truncatedExp z0 (s + 1)) ≤ δ_lip ^ 2 := hN1 (s + 1) hs3
        have hPowDiff : normSq ((truncatedExp wS (s + 1)) ^ (2 ^ k) -
            truncatedExp z0 (s + 1)) ≤ (2 * δ_lip) ^ 2 := by
          have hsp : (truncatedExp wS (s + 1)) ^ (2 ^ k) - truncatedExp z0 (s + 1) =
              ((truncatedExp wS (s + 1)) ^ (2 ^ k) - (truncatedExp w0 (s + 1)) ^ (2 ^ k)) +
              ((truncatedExp w0 (s + 1)) ^ (2 ^ k) - truncatedExp z0 (s + 1)) :=
            (show ∀ a b c : Canonical, a - c = (a - b) + (b - c) from
              fun _ _ _ => by ring0) _ _ _
          rw [hsp]
          have hadd := normSq_add_le_sq_nonneg hδlipPos.le hδlipPos.le hPowDiff1 hPowDiff2
          have h2 : δ_lip + δ_lip = 2 * δ_lip :=
            (show ∀ a : Rational, a + a = 2 * a from fun _ => by ring0) δ_lip
          rw [h2] at hadd; exact hadd
        have hQdiff : normSq (eval Q ((truncatedExp wS (s + 1)) ^ (2 ^ k)) -
            eval Q (truncatedExp z0 (s + 1))) ≤ (M_lw / 2) ^ 2 := by
          have h1 := normSq_eval_sub_le Q hBbaseGe1 hTwSpowB hTz0B
          have h2 := h1.trans (rat_mul_le_mul_left_direct hPowDiff
            (Arithmetic.sq_nonneg_direct L_Q))
          have hR : L_Q ^ 2 * (2 * δ_lip) ^ 2 = (2 * (L_Q * δ_lip)) ^ 2 :=
            (show ∀ a b : Rational, a ^ 2 * (2 * b) ^ 2 = (2 * (a * b)) ^ 2 from
              fun _ _ => by ring0) L_Q δ_lip
          have hcan : L_Q * δ_lip = M_lw / 4 := by
            unfold δ_lip; rw [Fraction.Field.div_eq_mul_inv_direct]
            have hre : L_Q * ((M_lw / 4) * L_Q⁻¹) = (M_lw / 4) * (L_Q * L_Q⁻¹) :=
              (show ∀ a b : Rational, a * (b * a⁻¹) = b * (a * a⁻¹) from
                fun _ _ => by ring0) L_Q (M_lw / 4)
            rw [hre, Fraction.Field.mul_inv_cancel _ (pos_ne_zero hLQpos)]
            exact (show ∀ a : Rational, a * 1 = a from fun _ => by ring0) (M_lw / 4)
          have h24 : 2 * (M_lw / 4) = M_lw / 2 := by
            rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
            have hc : (2 : Rational) * (4 : Rational)⁻¹ = (2 : Rational)⁻¹ := by decide +kernel
            have hre : 2 * (M_lw * (4 : Rational)⁻¹) = M_lw * (2 * (4 : Rational)⁻¹) := by ring0
            rw [hre, hc]
          rw [hR, hcan, h24] at h2; exact h2
        have hQsmall : normSq (eval Q ((truncatedExp wS (s + 1)) ^ (2 ^ k))) ≤
            (M_lw / 4) ^ 2 := by
          have hcl := cmpQ.close (hsFar1.trans hs1) (Nat.le_refl cmpQ.rightIndex)
          have hright : (Name.Sampling.approximation (Named.exact 0)).sample cmpQ.rightIndex = 0 :=
            Process.Sampling.witnessAt_possible_start (Named.exact 0).process
              (Named.exact 0).state cmpQ.rightIndex
          rw [hright] at hcl
          have hsEq : evalQExp.toApproximation.sample s - 0 =
              eval Q ((truncatedExp wS (s + 1)) ^ (2 ^ k)) := by
            change (toDenseGaussian Q).eval ((squareIterateGeom k gLocal).sample s) - 0 = _
            rw [eval_toDenseGaussian, squareIterateGeom_sample gLocal s k]
            have ht := congrArg (fun x => eval Q (x ^ (2 ^ k)))
              (Taylor.sample_eq_truncatedExp wS s)
            change eval Q ((Horner.Sample.sample wS s) ^ (2 ^ k)) - 0 = _
            rw [ht]
            exact (show ∀ a : Canonical, a - 0 = a from fun _ => by ring0) _
          rw [hsEq] at hcl; exact hcl.le
        have hQz0Upper : normSq (eval Q (truncatedExp z0 (s + 1))) ≤
            (3 * M_lw / 4) ^ 2 := by
          have hsp : eval Q (truncatedExp z0 (s + 1)) =
              eval Q ((truncatedExp wS (s + 1)) ^ (2 ^ k)) +
              -(eval Q ((truncatedExp wS (s + 1)) ^ (2 ^ k)) -
                eval Q (truncatedExp z0 (s + 1))) :=
            (show ∀ a b : Canonical, b = a + -(a - b) from fun _ _ => by ring0) _ _
          rw [hsp]
          have hneg : normSq (-(eval Q ((truncatedExp wS (s + 1)) ^ (2 ^ k)) -
              eval Q (truncatedExp z0 (s + 1)))) ≤ (M_lw / 2) ^ 2 := by
            rw [Norm.Basic.normSq_neg]; exact hQdiff
          have hadd := normSq_add_le_sq_nonneg hMlw4Pos.le
            (rat_div_pos hMlwPos (by decide +kernel)).le hQsmall hneg
          have hsum : M_lw / 4 + M_lw / 2 = 3 * M_lw / 4 := by
            rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
              Fraction.Field.div_eq_mul_inv_direct]
            have hc : (4 : Rational)⁻¹ + (2 : Rational)⁻¹ = 3 * (4 : Rational)⁻¹ := by
              decide +kernel
            have hre : M_lw * (4 : Rational)⁻¹ + M_lw * (2 : Rational)⁻¹ =
                ((4 : Rational)⁻¹ + (2 : Rational)⁻¹) * M_lw := by ring0
            rw [hre, hc]; ring0
          rw [hsum] at hadd; exact hadd
        have hQz0Lower : M_lw ^ 2 ≤ normSq (eval Q (truncatedExp z0 (s + 1))) := by
          have h := hN0 (s + 1) hs2
          rw [lwMarginSq_eq] at h; exact h
        have hlt : (3 * M_lw / 4) ^ 2 < M_lw ^ 2 := by
          have h34 : 3 * M_lw / 4 < M_lw := by
            rw [Fraction.Field.div_eq_mul_inv_direct]
            have hre : 3 * M_lw * (4 : Rational)⁻¹ = (3 * (4 : Rational)⁻¹) * M_lw := by ring0
            have h1 : M_lw = 1 * M_lw := by ring0
            rw [hre]; conv_rhs => rw [h1]
            exact Arithmetic.mul_lt_mul_of_pos_right_direct
              (by decide +kernel : (3 : Rational) * (4 : Rational)⁻¹ < 1) hMlwPos
          have h34nn : 0 ≤ 3 * M_lw / 4 :=
            (rat_div_pos (Arithmetic.mul_pos_direct (by decide +kernel) hMlwPos)
              (by decide +kernel)).le
          have hm1 := Arithmetic.mul_lt_mul_of_pos_right_direct h34 hMlwPos
          have hm2 := rat_mul_le_mul_left_direct h34.le h34nn
          have hL : (3 * M_lw / 4) * (3 * M_lw / 4) = (3 * M_lw / 4) ^ 2 := by ring0
          have hR : M_lw * M_lw = M_lw ^ 2 := by ring0
          rw [hL] at hm2; rw [hR] at hm1
          exact rat_lt_of_le_of_lt hm2 hm1
        exact rat_not_lt_of_ge (hQz0Lower.trans hQz0Upper) hlt
  refine ⟨s_far, fun t ht => ?_⟩
  have h16 : 16 * ((δ_root / 2) ^ 2 / 16) = (δ_root / 2) ^ 2 := by
    rw [Fraction.Field.div_eq_mul_inv_direct]
    have hc : (16 : Rational) * (16 : Rational)⁻¹ = 1 := by decide +kernel
    have hre : 16 * ((δ_root / 2) ^ 2 * (16 : Rational)⁻¹) =
        (δ_root / 2) ^ 2 * (16 * (16 : Rational)⁻¹) := by ring0
    rw [hre, hc]; ring0
  change 16 * ((δ_root / 2) ^ 2 / 16) ≤ normSq (gP2.sample t)
  rw [h16]
  have hFarGe : δ_root ^ 2 ≤ normSq (gP2.sample s_far) := by
    change δ_root ^ 2 ≤ normSq ((toDenseGaussian P2).eval (gZ.sample s_far))
    rw [eval_toDenseGaussian]; exact hz0Ge
  have hcauchy : normSq (gP2.sample t - gP2.sample s_far) ≤ (δ_root / 3) ^ 2 := by
    have h1 := gP2.later_close ht
    have h2 := quarterRadius_antitone gP2.errorScale_nonneg hsFar3
    have h3 := Geometric.Search.firstQuarterBelow_accurate
      gP2.errorScale gP2.errorScale_nonneg 0 ((δ_root / 3) ^ 2) hδ3SqPos
    exact (h1.trans h2).trans h3.le
  cases Basic.le_total ((δ_root / 2) ^ 2) (normSq (gP2.sample t)) with
  | inl h => exact h
  | inr hle =>
      exfalso
      have hsp : gP2.sample s_far =
          gP2.sample t + -(gP2.sample t - gP2.sample s_far) := by ring0
      have hneg : normSq (-(gP2.sample t - gP2.sample s_far)) ≤ (δ_root / 3) ^ 2 := by
        rw [Norm.Basic.normSq_neg]; exact hcauchy
      have hadd := normSq_add_le_sq_nonneg hδHalfPos.le hδ3Pos.le hle hneg
      rw [← hsp] at hadd
      have hsum : δ_root / 2 + δ_root / 3 = 5 * δ_root / 6 := by
        rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
          Fraction.Field.div_eq_mul_inv_direct]
        have hc : (2 : Rational)⁻¹ + (3 : Rational)⁻¹ = 5 * (6 : Rational)⁻¹ := by decide +kernel
        have hre : δ_root * (2 : Rational)⁻¹ + δ_root * (3 : Rational)⁻¹ =
            ((2 : Rational)⁻¹ + (3 : Rational)⁻¹) * δ_root := by ring0
        rw [hre, hc]; ring0
      rw [hsum] at hadd
      have hlt : (5 * δ_root / 6) ^ 2 < δ_root ^ 2 := by
        have h56 : 5 * δ_root / 6 < δ_root := by
          rw [Fraction.Field.div_eq_mul_inv_direct]
          have hre : 5 * δ_root * (6 : Rational)⁻¹ = (5 * (6 : Rational)⁻¹) * δ_root := by ring0
          have h1 : δ_root = 1 * δ_root := by ring0
          rw [hre]; conv_rhs => rw [h1]
          exact Arithmetic.mul_lt_mul_of_pos_right_direct
            (by decide +kernel : (5 : Rational) * (6 : Rational)⁻¹ < 1) hδrootPos
        have h56nn : 0 ≤ 5 * δ_root / 6 :=
          (rat_div_pos (Arithmetic.mul_pos_direct (by decide +kernel) hδrootPos)
            (by decide +kernel)).le
        have hm1 := Arithmetic.mul_lt_mul_of_pos_right_direct h56 hδrootPos
        have hm2 := rat_mul_le_mul_left_direct h56.le h56nn
        have hL : (5 * δ_root / 6) * (5 * δ_root / 6) = (5 * δ_root / 6) ^ 2 := by ring0
        have hR : δ_root * δ_root = δ_root ^ 2 := by ring0
        rw [hL] at hm2; rw [hR] at hm1
        exact rat_lt_of_le_of_lt hm2 hm1
      exact rat_not_lt_of_ge (hFarGe.trans hadd) hlt

private theorem log_strip_samples_eq (P : List Int) (gβ : GeometricApproximation) (n : Nat) :
    ((powGeom gβ (stripLeadingZeros P).1).mul
      (Evaluation.evaluate (toDenseGaussian (trimTrailingZeros (stripLeadingZeros P).2)) gβ)).sample n =
      (Evaluation.evaluate (toDenseGaussian P) gβ).sample n := by
  change (powGeom gβ (stripLeadingZeros P).1).sample n *
      (toDenseGaussian (trimTrailingZeros (stripLeadingZeros P).2)).eval (gβ.sample n) =
    (toDenseGaussian P).eval (gβ.sample n)
  rw [powGeom_sample, eval_toDenseGaussian, eval_toDenseGaussian]
  rw [eval_trimTrailingZeros]
  exact (eval_stripLeadingZeros (gβ.sample n) P).symm

attribute [local irreducible] Progressive.Range.Name.named Named.mul Named.neg logScaleGeom logExpGeom logZeroMargin in
/-- **Transcendence of `log(α)` on any anchored logarithm branch `AnchoredChart α`:**
for every algebraic `α` (`Q(α) = 0`, `deg Q = m ≥ 1`, `lead Q ≠ 0`, `Q(0) ≠ 0`, `Q(1) ≠ 0`),
every anchored logarithm branch `branch : AnchoredChart α`, and every nonzero `P ∈ ℤ[X]`,
`P(branch.output)` is constructively prepared for division. -/
public def prepared_poly_log_algebraic (P Q : List Int) (m : Nat)
    (hP : ∃ k : Nat, coeff P k ≠ 0)
    (_hQlen : Q.length = m + 1) (_hm1 : 1 ≤ m) (hQlead : coeff Q m ≠ 0) (_hQ0 : coeff Q 0 ≠ 0)
    (hQ1 : eval Q (1 : Canonical) ≠ 0)
    (α : CoherentNamed)
    (hQzero : NamedEquivalent (Horner.polynomialEval (toDenseGaussian Q) α).name (Named.exact 0))
    (branch : AnchoredChart α) :
    Division.Prepared (Horner.polynomialEval (toDenseGaussian P) branch.output) :=
  let β := branch.output
  let hInv := AnchoredChart.exponential_inverse branch
  let gExp := logExpGeom β
  let evalQExp := Evaluation.evaluate (toDenseGaussian Q) gExp
  let hevalQExp0 : NamedEquivalent evalQExp.toApproximation.toNamed (Named.exact 0) :=
    (CoherentEvaluation.evaluate_agrees (toDenseGaussian Q) α gExp
      (hInv.symm.trans (logExp_agrees β))).symm.trans hQzero
  let heqAppQExp : Equivalent evalQExp.toApproximation
      (Name.Sampling.approximation (Named.exact 0)) :=
    (Equivalent.toNamed_sampling evalQExp.toApproximation).symm.trans hevalQExp0
  let gZ := logScaleGeom β
  let hgZAg := logScale_agrees β
  let hβPrep : Division.Prepared β :=
    Division.Prepared.transport
      (prepared_of_geometric_eventually_apart gZ
        (logZeroMargin Q (DyadicReduction.rangeExponent β.name))
        (logZeroMargin_pos Q (DyadicReduction.rangeExponent β.name))
        (log_zero_apart_eventually Q hQ1 β heqAppQExp))
      hgZAg.symm
  let k_lead := (stripLeadingZeros P).1
  let P2 := trimTrailingZeros (stripLeadingZeros P).2
  let d := P2.length - 1
  let hProps := log_p2_props P hP
  let gP2 := Evaluation.evaluate (toDenseGaussian P2) gZ
  let hP2Prep : Division.Prepared (Horner.polynomialEval (toDenseGaussian P2) β) :=
    match hd : Nat.decEq d 0 with
    | isTrue hd0 =>
        let hlen1 : P2.length = 1 := hProps.2.2.1.trans (congrArg (· + 1) hd0)
        Division.Prepared.transport
          (prepared_of_geometric_eventually_apart gP2 ((1 : Rational) / 16) (by decide +kernel)
            (log_poly_const_eventually P2 hProps.2.1 hlen1 hProps.1 gZ))
          (CoherentEvaluation.evaluate_agrees (toDenseGaussian P2) β gZ hgZAg).symm
    | isFalse hdne0 =>
        let hd1 : 1 ≤ d := Nat.pos_of_ne_zero hdne0
        Division.Prepared.transport
          (prepared_of_geometric_eventually_apart gP2 ((lwRootThreshold Q P2 / 2) ^ 2 / 16)
            (log_marginP2_pos Q P2)
            (log_poly_deg_eventually Q P2 m d hQlead hProps.2.2.1 hd1 hProps.2.2.2 hProps.1 β
              heqAppQExp))
          (CoherentEvaluation.evaluate_agrees (toDenseGaussian P2) β gZ hgZAg).symm
  let hProdPrep : Division.Prepared
      (CoherentNamed.mul (Power.namedPower β k_lead)
        (Horner.polynomialEval (toDenseGaussian P2) β)) :=
    Division.Prepared.mul (Division.Prepared.pow hβPrep k_lead) hP2Prep
  let gβ := GeometricApproximation.ofNamed β.name
  let gProd := (powGeom gβ k_lead).mul (Evaluation.evaluate (toDenseGaussian P2) gβ)
  let gP := Evaluation.evaluate (toDenseGaussian P) gβ
  let hProdAg : NamedEquivalent
      (CoherentNamed.mul (Power.namedPower β k_lead)
        (Horner.polynomialEval (toDenseGaussian P2) β)).name
      gProd.toApproximation.toNamed :=
    CoherentEvaluation.mul_agrees (Power.namedPower β k_lead)
      (Horner.polynomialEval (toDenseGaussian P2) β)
      (powGeom gβ k_lead) (Evaluation.evaluate (toDenseGaussian P2) gβ)
      (powGeom_agrees β gβ (CoherentEvaluation.named_agrees β) k_lead)
      (CoherentEvaluation.evaluate_agrees (toDenseGaussian P2) β gβ
        (CoherentEvaluation.named_agrees β))
  let hPAg := CoherentEvaluation.evaluate_agrees (toDenseGaussian P) β gβ
    (CoherentEvaluation.named_agrees β)
  let hFinalEq : NamedEquivalent
      (CoherentNamed.mul (Power.namedPower β k_lead)
        (Horner.polynomialEval (toDenseGaussian P2) β)).name
      (Horner.polynomialEval (toDenseGaussian P) β).name :=
    hProdAg.trans
      ((approximationEquivalent_toNamed
        (Sequence.Equivalence.approximationEquivalentOfSamplesEq
          gProd.toApproximation gP.toApproximation (log_strip_samples_eq P gβ))).trans hPAg.symm)
  Division.Prepared.transport hProdPrep hFinalEq

end Purelib.NumberTheory.Transcendence.ElementaryCorollaries
