module

public import Purelib.Approximation.Gaussian.Division.Prepared.Basic
public import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Approximation.Gaussian.Pi.Integral
public import Purelib.Approximation.Gaussian.Pi.Polygon
public import Purelib.Approximation.Rational.Pi.Polygon
public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Data.Gaussian.RationalEmbedding
public import Purelib.Data.Rat.Fraction
public import Purelib.Geometry.Gaussian.UnitCircle.Polygon
public import Purelib.NumberTheory.Transcendence.HermiteDivisibility
public import Purelib.NumberTheory.Transcendence.HermiteOrbitBound
public import Purelib.NumberTheory.Transcendence.TranscendenceE
public import Purelib.NumberTheory.Transcendence.TruncatedExpBounds
public import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner
public import Purelib.Polynomial.Ascending.Integer.Basic
public import Purelib.Polynomial.Dense.Gaussian.Basic
public import Purelib.Polynomial.Symmetric.OrbitPolynomial
import Purelib.Algebra.FiniteSum.Prefix
import Purelib.Algebra.Ring.IntCast
import Purelib.Approximation.Gaussian.Division.Prepared.Equivalence
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Exponential.Taylor.Basic
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Pi.Comparison
import Purelib.Approximation.Gaussian.Sequence.Equivalence
import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence
import Purelib.Approximation.Gaussian.Trigonometric.Euler
import Purelib.Data.Gaussian.Constants
import Purelib.Data.Gaussian.Scale
import Purelib.Data.Int.Arithmetic
import Purelib.Data.Nat.Factorial.Basic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Literal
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

/-!
# Quantitative transcendence of `π` (Lindemann's theorem)

Proves an explicit computable positive rational lower bound `transcendencePiMarginSq P > 0`
for `|P(π)|²` for every nonzero ascending integer polynomial `P`, directly on the
repository's dyadic inscribed-polygon areas, and bridges it into certified
`Division.Prepared` witnesses on both `Pi.Polygon.named` and `Pi.Integral.named`.
-/

namespace Purelib.NumberTheory.Transcendence.LindemannPi

open Purelib.Algebra
open Purelib.Algebra.FiniteSum
open Purelib.Algebra.Ring
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Division
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Exponential.Taylor.Basic (truncatedExp)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Pi
open Purelib.Approximation.Gaussian.Trigonometric
open Purelib.Approximation.Rational
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Constants (imaginaryUnit)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.RationalEmbedding (realPoint)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Literal (rationalLiteral)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Gaussian
open Purelib.NumberTheory.Transcendence.HermiteDivisibility
open Purelib.NumberTheory.Transcendence.HermiteOrbitBound
open Purelib.NumberTheory.Transcendence.TranscendenceE
open Purelib.NumberTheory.Transcendence.TruncatedExpBounds
open Purelib.Polynomial.Approximation
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Polynomial.Ascending.Integer.Basic (eval eval_cons)
open Purelib.Polynomial.Symmetric.ApproximateRoots
open Purelib.Polynomial.Symmetric.Basic
open Purelib.Polynomial.Symmetric.OrbitPolynomial
open Purelib.Polynomial.Symmetric.Vieta

/-! ## Elementary axiom-free arithmetic and norm helpers -/

private theorem natCast_pos {n : Nat} (hn : 0 < n) : (0 : Rational) < (n : Rational) :=
  Fraction.Cast.Order.natCast_pos_direct hn

private theorem natCast_nonneg (n : Nat) : (0 : Rational) ≤ (n : Rational) :=
  Fraction.Cast.Order.natCast_le_direct (Nat.zero_le n)

private theorem natCast_le {a b : Nat} (h : a ≤ b) : (a : Rational) ≤ (b : Rational) :=
  Fraction.Cast.Order.natCast_le_direct h

private theorem pos_ne_zero {x : Rational} (hx : 0 < x) : x ≠ 0 :=
  fun h0 => hx.2 (by rw [h0])

private theorem rat_not_lt_of_ge {a b : Rational} (h : b ≤ a) (hlt : a < b) : False :=
  hlt.2 h

private theorem rat_lt_of_le_of_lt {a b c : Rational} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  ⟨h1.trans h2.1, fun hca => h2.2 (hca.trans h1)⟩

private theorem rat_lt_of_lt_of_le {a b c : Rational} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  ⟨h1.1.trans h2, fun hca => h1.2 (h2.trans hca)⟩

private theorem rat_add_nonneg {a b : Rational} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := Arithmetic.add_le_add_direct ha hb
  have h0 : (0 : Rational) + 0 = 0 := by ring0
  rw [h0] at h; exact h

private theorem rat_add_pos_of_pos_of_nonneg {a b : Rational} (ha : 0 < a) (hb : 0 ≤ b) :
    0 < a + b := by
  have h := Arithmetic.add_le_add_direct (Basic.le_refl a) hb
  have h0 : a + 0 = a := by ring0
  rw [h0] at h
  exact rat_lt_of_lt_of_le ha h

private theorem rat_div_pos {a b : Rational} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Fraction.Field.div_eq_mul_inv_direct]
  exact Arithmetic.mul_pos_direct ha (Fraction.Order.Field.inv_pos_direct hb)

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
      generalize x ^ n = xn; ring0

private theorem normSq_mul_le_sq {u v : Canonical} {A B : Rational}
    (hu : normSq u ≤ A ^ 2) (hv : normSq v ≤ B ^ 2) :
    normSq (u * v) ≤ (A * B) ^ 2 := by
  rw [Norm.Basic.normSq_mul]
  have h := Arithmetic.mul_le_mul_direct hu hv (Norm.Basic.normSq_nonneg v) (Arithmetic.sq_nonneg_direct A)
  have heq : A ^ 2 * B ^ 2 = (A * B) ^ 2 := by ring0
  rw [← heq]; exact h

private theorem normSq_sub_le_sq_nonneg {u v : Canonical} {A B : Rational}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu : normSq u ≤ A ^ 2) (hv : normSq v ≤ B ^ 2) :
    normSq (u - v) ≤ (A + B) ^ 2 := by
  have hsub : u - v = u + (-v) := by ring0
  rw [hsub]
  exact normSq_add_le_sq_nonneg hA hB hu (by rw [Norm.Basic.normSq_neg]; exact hv)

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
  have hnatIm : ∀ n : Nat, (n : Canonical).im = 0 := by
    intro n; induction n with
    | zero => rfl
    | succ k ihk =>
        rw [Nat.cast_succ]
        change (k : Canonical).im + (0 : Rational) = 0
        rw [ihk]; ring0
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

private theorem min_pos_rat {a b : Rational} (ha : 0 < a) (hb : 0 < b) :
    ∃ c : Rational, 0 < c ∧ c ≤ a ∧ c ≤ b := by
  cases Basic.le_total a b with
  | inl h => exact ⟨a, ha, Basic.le_refl a, h⟩
  | inr h => exact ⟨b, hb, h, Basic.le_refl b⟩

/-- If the product of `m` nonnegative squared norms is at most `η^(2m)` for `0 < η`,
at least one factor is at most `η^2`. -/
private theorem exists_factor_le_of_finProd_le :
    ∀ {m : Nat}, 1 ≤ m → ∀ (f : Fin m → Canonical) {η : Rational}, 0 < η →
      normSq (finProd f) ≤ (η ^ m) ^ 2 → ∃ i : Fin m, normSq (f i) ≤ η ^ 2
  | 0, hm, _, _, _, _ => False.elim (by omega0)
  | 1, _, f, η, _, hle => by
      refine ⟨0, ?_⟩
      change normSq (f 0 * 1) ≤ (η ^ 1) ^ 2 at hle
      have h1 : f 0 * 1 = f 0 := by ring0
      have h2 : η ^ 1 = η := by rw [pow_succ, pow_zero]; ring0
      rw [h1, h2] at hle
      exact hle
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
            have h1 : η ^ 2 * normSq (finProd (fun j : Fin (m' + 1) => f j.succ)) ≤
                normSq (f 0) * normSq (finProd (fun j : Fin (m' + 1) => f j.succ)) :=
              rat_mul_le_mul_right_direct h0ge (Norm.Basic.normSq_nonneg _)
            have h2 := h1.trans hle
            have hrhs : (η ^ (m' + 2)) ^ 2 = η ^ 2 * (η ^ (m' + 1)) ^ 2 := by
              rw [pow_succ η (m' + 1)]
              generalize η ^ (m' + 1) = P; ring0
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

/-- Bound `normSq (finProd f)` when one distinguished factor `i*` is bounded by `B0^2`
and all other factors are bounded by `B^2` (`1 ≤ B`). -/
private theorem normSq_finProd_le_distinguished :
    ∀ {m : Nat} (f : Fin m → Canonical) (iStar : Fin m) {B0 B : Rational},
      0 ≤ B0 → (1 : Rational) ≤ B →
      normSq (f iStar) ≤ B0 ^ 2 →
      (∀ i : Fin m, normSq (f i) ≤ B ^ 2) →
      normSq (finProd f) ≤ (B0 * B ^ m) ^ 2
  | 0, _, iStar, _, _, _, _, _, _ => Fin.elim0 iStar
  | m + 1, f, iStar, B0, B, hB0, hB1, hStar, hAll => by
      have hBnn : 0 ≤ B := (by decide +kernel : (0 : Rational) ≤ 1).trans hB1
      have hBpowGe1 : ∀ k : Nat, (1 : Rational) ≤ B ^ k := by
        intro k; induction k with
        | zero => rw [pow_zero]
        | succ k ihk =>
            rw [pow_succ]
            have h01 : (0 : Rational) ≤ 1 := by decide +kernel
            have h := Arithmetic.mul_le_mul_direct ihk hB1 h01 (h01.trans ihk)
            have h1 : (1 : Rational) * 1 = 1 := by ring0
            rw [h1] at h; exact h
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
        have htail := hProdAll (fun j => f j.succ) (fun j => hAll j.succ)
        have hm := normSq_mul_le_sq h0 htail
        have hle : B0 * B ^ m ≤ B0 * B ^ (m + 1) := by
          rw [pow_succ]
          have h1 : B ^ m ≤ B ^ m * B := by
            have := rat_mul_le_mul_left_direct hB1 (rat_pow_nonneg hBnn m)
            have hL : B ^ m * 1 = B ^ m := by generalize B ^ m = bm; ring0
            rw [hL] at this; exact this
          exact rat_mul_le_mul_left_direct h1 hB0
        exact hm.trans (Arithmetic.pow_le_pow_direct
          (Arithmetic.mul_nonneg_direct hB0 (rat_pow_nonneg hBnn m)) hle 2)
      · intro j hj
        change normSq (f 0 * finProd (fun k => f k.succ)) ≤ _
        have htail := normSq_finProd_le_distinguished (fun k => f k.succ) j hB0 hB1 hj (fun k => hAll k.succ)
        have hm := normSq_mul_le_sq (hAll 0) htail
        have hre : B * (B0 * B ^ m) = B0 * B ^ (m + 1) := by
          rw [pow_succ]; generalize B ^ m = bm; ring0
        rw [hre] at hm; exact hm

/-! ## Conjugate-imaginary quadratic polynomial `Q(z) = P(i z) P(-i z)` -/

public section

/-- Even-degree part of `P(i z)`: `eval (evenImag P) z = (eval P (i z) + eval P (-i z)) / 2`. -/
@[expose] def evenImag : List Int → List Int
  | [] => []
  | [a] => [a]
  | a :: _ :: rest => a :: 0 :: iscale (-1) (evenImag rest)

/-- Odd-degree part of `P(i z)`: `i z * eval (oddImag P) z = (eval P (i z) - eval P (-i z)) / 2`. -/
@[expose] def oddImag : List Int → List Int
  | [] => []
  | [_] => []
  | _ :: b :: rest => b :: 0 :: iscale (-1) (oddImag rest)

/-- Raw integer polynomial `E(z)^2 + z^2 O(z)^2 = P(i z) P(-i z)`. -/
@[expose] def quadImagPolyRaw (P : List Int) : List Int :=
  let E := evenImag P
  let O := oddImag P
  iadd (imul E E) (ishift 2 (imul O O))

/-- Trimmed integer polynomial `Q(z) = P(i z) P(-i z)` with nonzero leading coefficient. -/
@[expose] def quadImagPoly (P : List Int) : List Int :=
  trimTrailingZeros (quadImagPolyRaw P)

end

private theorem eval_even_odd_imag (z : Canonical) :
    ∀ P : List Int,
      eval P (imaginaryUnit * z) =
        eval (evenImag P) z + imaginaryUnit * z * eval (oddImag P) z ∧
      eval P (-imaginaryUnit * z) =
        eval (evenImag P) z - imaginaryUnit * z * eval (oddImag P) z
  | [] => by
      constructor
      · change (0 : Canonical) = 0 + imaginaryUnit * z * 0; ring0
      · change (0 : Canonical) = 0 - imaginaryUnit * z * 0; ring0
  | [a] => by
      constructor
      · rw [eval_cons]
        change (a : Canonical) + imaginaryUnit * z * 0 = ((a : Canonical) + z * 0) + imaginaryUnit * z * 0
        ring0
      · rw [eval_cons]
        change (a : Canonical) + (-imaginaryUnit * z) * 0 = ((a : Canonical) + z * 0) - imaginaryUnit * z * 0
        ring0
  | a :: b :: rest => by
      have ih := eval_even_odd_imag z rest
      have hii : imaginaryUnit * imaginaryUnit = (-1 : Canonical) := by decide +kernel
      have hm1 : ((-1 : Int) : Canonical) = -1 := by decide +kernel
      constructor
      · rw [eval_cons, eval_cons, ih.1]
        change (a : Canonical) + imaginaryUnit * z * ((b : Canonical) +
            imaginaryUnit * z * (eval (evenImag rest) z + imaginaryUnit * z * eval (oddImag rest) z)) =
          ((a : Canonical) + z * (((0 : Int) : Canonical) + z * eval (iscale (-1) (evenImag rest)) z)) +
          imaginaryUnit * z *
            ((b : Canonical) + z * (((0 : Int) : Canonical) + z * eval (iscale (-1) (oddImag rest)) z))
        rw [eval_iscale, eval_iscale, IntCast.cast_zero, hm1]
        have hre : ∀ A B E O : Canonical,
            A + imaginaryUnit * z * (B + imaginaryUnit * z * (E + imaginaryUnit * z * O)) =
              A + (imaginaryUnit * imaginaryUnit) * z * z * E +
              imaginaryUnit * z * (B + (imaginaryUnit * imaginaryUnit) * z * z * O) :=
          fun A B E O => by ring0
        rw [hre, hii]; ring0
      · rw [eval_cons, eval_cons, ih.2]
        change (a : Canonical) + (-imaginaryUnit * z) * ((b : Canonical) +
            (-imaginaryUnit * z) * (eval (evenImag rest) z - imaginaryUnit * z * eval (oddImag rest) z)) =
          ((a : Canonical) + z * (((0 : Int) : Canonical) + z * eval (iscale (-1) (evenImag rest)) z)) -
          imaginaryUnit * z *
            ((b : Canonical) + z * (((0 : Int) : Canonical) + z * eval (iscale (-1) (oddImag rest)) z))
        rw [eval_iscale, eval_iscale, IntCast.cast_zero, hm1]
        have hre : ∀ A B E O : Canonical,
            A + (-imaginaryUnit * z) * (B + (-imaginaryUnit * z) * (E - imaginaryUnit * z * O)) =
              A + (imaginaryUnit * imaginaryUnit) * z * z * E -
              imaginaryUnit * z * (B + (imaginaryUnit * imaginaryUnit) * z * z * O) :=
          fun A B E O => by ring0
        rw [hre, hii]; ring0

public theorem eval_quadImagPoly (P : List Int) (z : Canonical) :
    eval (quadImagPoly P) z = eval P (imaginaryUnit * z) * eval P (-imaginaryUnit * z) := by
  unfold quadImagPoly quadImagPolyRaw
  rw [eval_trimTrailingZeros, eval_iadd, eval_imul, eval_ishift, eval_imul]
  have h := eval_even_odd_imag z P
  rw [h.1, h.2]
  have hii : imaginaryUnit * imaginaryUnit = (-1 : Canonical) := by decide +kernel
  have hre : ∀ E O : Canonical,
      (E + imaginaryUnit * z * O) * (E - imaginaryUnit * z * O) =
        E * E - (imaginaryUnit * imaginaryUnit) * (z ^ 2 * (O * O)) :=
    fun E O => by ring0
  rw [hre, hii]; ring0

private theorem coeff_evenImag_odd : ∀ (P : List Int) (j : Nat), coeff (evenImag P) (2 * j + 1) = 0
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: _ :: rest, 0 => rfl
  | _ :: _ :: rest, j + 1 => by
      change coeff (iscale (-1) (evenImag rest)) (2 * j + 1) = 0
      rw [coeff_iscale, coeff_evenImag_odd rest j]; ring0

private theorem coeff_oddImag_odd : ∀ (P : List Int) (j : Nat), coeff (oddImag P) (2 * j + 1) = 0
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: _ :: rest, 0 => rfl
  | _ :: _ :: rest, j + 1 => by
      change coeff (iscale (-1) (oddImag rest)) (2 * j + 1) = 0
      rw [coeff_iscale, coeff_oddImag_odd rest j]; ring0

private theorem coeff_evenImag_even :
    ∀ (P : List Int) (j : Nat), coeff (evenImag P) (2 * j) = Int.pow (-1) j * coeff P (2 * j)
  | [], j => by
      change (0 : Int) = Int.pow (-1) j * 0
      generalize Int.pow (-1) j = s; ring0
  | [a], 0 => by change a = 1 * a; ring0
  | [_], j + 1 => by
      change (0 : Int) = Int.pow (-1) (j + 1) * 0
      generalize Int.pow (-1) (j + 1) = s; ring0
  | a :: _ :: _, 0 => by change a = 1 * a; ring0
  | _ :: _ :: rest, j + 1 => by
      change coeff (iscale (-1) (evenImag rest)) (2 * j) = Int.pow (-1) (j + 1) * coeff rest (2 * j)
      rw [coeff_iscale, coeff_evenImag_even rest j]
      have hsucc : Int.pow (-1) (j + 1) = (-1 : Int) * Int.pow (-1) j := by
        have h : ∀ k : Nat, Int.pow (-1) (k + 1) = (-1 : Int) * Int.pow (-1) k := by
          intro k
          have h1 : ∀ u : Nat, Int.negOfNat u = -((u : Int)) := fun u => by cases u <;> rfl
          have hpow1 : ∀ t : Nat, (1 : Nat) ^ t = 1 := by
            intro t; induction t with | zero => rfl | succ t iht => rw [Nat.pow_succ, iht]
          change (if (k + 1) % 2 = 0 then Int.ofNat (1 ^ (k + 1)) else Int.negOfNat (1 ^ (k + 1))) =
            (-1 : Int) * (if k % 2 = 0 then Int.ofNat (1 ^ k) else Int.negOfNat (1 ^ k))
          rw [hpow1 (k + 1), hpow1 k]
          cases Nat.decEq (k % 2) 0 with
          | isTrue h0 =>
              have hne : ¬ ((k + 1) % 2 = 0) := by omega0
              rw [ite_eq_right hne, ite_eq_left h0]; rfl
          | isFalse h0 =>
              have heq : (k + 1) % 2 = 0 := by omega0
              rw [ite_eq_left heq, ite_eq_right h0]; rfl
        exact h j
      rw [hsucc]
      generalize Int.pow (-1) j = s; ring0

private theorem coeff_oddImag_even :
    ∀ (P : List Int) (j : Nat), coeff (oddImag P) (2 * j) = Int.pow (-1) j * coeff P (2 * j + 1)
  | [], j => by
      change (0 : Int) = Int.pow (-1) j * 0
      generalize Int.pow (-1) j = s; ring0
  | [_], j => by
      change (0 : Int) = Int.pow (-1) j * 0
      generalize Int.pow (-1) j = s; ring0
  | _ :: b :: _, 0 => by change b = 1 * b; ring0
  | _ :: _ :: rest, j + 1 => by
      change coeff (iscale (-1) (oddImag rest)) (2 * j) = Int.pow (-1) (j + 1) * coeff rest (2 * j + 1)
      rw [coeff_iscale, coeff_oddImag_even rest j]
      have hsucc : Int.pow (-1) (j + 1) = (-1 : Int) * Int.pow (-1) j := by
        have hpow1 : ∀ t : Nat, (1 : Nat) ^ t = 1 := by
          intro t; induction t with | zero => rfl | succ t iht => rw [Nat.pow_succ, iht]
        change (if (j + 1) % 2 = 0 then Int.ofNat (1 ^ (j + 1)) else Int.negOfNat (1 ^ (j + 1))) =
          (-1 : Int) * (if j % 2 = 0 then Int.ofNat (1 ^ j) else Int.negOfNat (1 ^ j))
        rw [hpow1 (j + 1), hpow1 j]
        cases Nat.decEq (j % 2) 0 with
        | isTrue h0 =>
            have hne : ¬ ((j + 1) % 2 = 0) := by omega0
            rw [ite_eq_right hne, ite_eq_left h0]; rfl
        | isFalse h0 =>
            have heq : (j + 1) % 2 = 0 := by omega0
            rw [ite_eq_left heq, ite_eq_right h0]; rfl
      rw [hsucc]
      generalize Int.pow (-1) j = s; ring0

private theorem coeff_eq_zero_of_length_le :
    ∀ (l : List Int) (k : Nat), l.length ≤ k → coeff l k = 0
  | [], _, _ => rfl
  | _ :: rest, 0, hk => False.elim (by change rest.length + 1 ≤ 0 at hk; omega0)
  | _ :: rest, k + 1, hk => coeff_eq_zero_of_length_le rest k (Nat.le_of_succ_le_succ hk)

private theorem prefixSum_eq_single :
    ∀ (n idx : Nat) (_ : idx < n) (f : Nat → Int),
      (∀ i : Nat, i < n → i ≠ idx → f i = 0) →
      Prefix.prefixSum n f = f idx
  | 0, _, hidx, _, _ => False.elim (Nat.not_lt_zero _ hidx)
  | n + 1, 0, _, f, hzero => by
      rw [Prefix.prefixSum_succ]
      have hrest : Prefix.prefixSum n (fun i => f (i + 1)) = 0 :=
        (Prefix.prefixSum_congr n (fun i => f (i + 1)) (fun _ => 0) (fun i hi =>
          hzero (i + 1) (Nat.succ_lt_succ hi) (by omega0))).trans
          (Prefix.prefixSum_zero_values n)
      rw [hrest]; ring0
  | n + 1, k + 1, hidx, f, hzero => by
      rw [Prefix.prefixSum_succ, hzero 0 (Nat.zero_lt_succ n) (by omega0)]
      have htail := prefixSum_eq_single n k (by omega0) (fun i => f (i + 1))
        (fun i hi hne => hzero (i + 1) (Nat.succ_lt_succ hi) (by omega0))
      rw [htail]; ring0

private theorem coeff_quadImagPolyRaw_top (P : List Int) (d : Nat)
    (hlen : P.length = d + 1) :
    coeff (quadImagPolyRaw P) (2 * d) = coeff P d * coeff P d := by
  have hPzero : ∀ k : Nat, d < k → coeff P k = 0 := fun k hk =>
    coeff_eq_zero_of_length_le P k (by omega0)
  have hEzero : ∀ k : Nat, d < k → coeff (evenImag P) k = 0 := by
    intro k hk
    cases Nat.decEq (k % 2) 0 with
    | isTrue h0 =>
        have hk2 : k = 2 * (k / 2) := by omega0
        rw [hk2, coeff_evenImag_even, hPzero _ (by omega0)]
        generalize Int.pow (-1) (k / 2) = s; ring0
    | isFalse h0 =>
        have hk2 : k = 2 * (k / 2) + 1 := by omega0
        rw [hk2, coeff_evenImag_odd]
  have hOzero : ∀ k : Nat, d ≤ k → coeff (oddImag P) k = 0 := by
    intro k hk
    cases Nat.decEq (k % 2) 0 with
    | isTrue h0 =>
        have hk2 : k = 2 * (k / 2) := by omega0
        rw [hk2, coeff_oddImag_even, hPzero _ (by omega0)]
        generalize Int.pow (-1) (k / 2) = s; ring0
    | isFalse h0 =>
        have hk2 : k = 2 * (k / 2) + 1 := by omega0
        rw [hk2, coeff_oddImag_odd]
  have hsqSign : ∀ j : Nat, Int.pow (-1) j * Int.pow (-1) j = 1 := by
    intro j
    have hpow1 : ∀ t : Nat, (1 : Nat) ^ t = 1 := by
      intro t; induction t with | zero => rfl | succ t iht => rw [Nat.pow_succ, iht]
    change (if j % 2 = 0 then Int.ofNat (1 ^ j) else Int.negOfNat (1 ^ j)) *
        (if j % 2 = 0 then Int.ofNat (1 ^ j) else Int.negOfNat (1 ^ j)) = 1
    rw [hpow1 j]
    cases Nat.decEq (j % 2) 0 with
    | isTrue h0 => rw [ite_eq_left h0]; rfl
    | isFalse h0 => rw [ite_eq_right h0]; rfl
  unfold quadImagPolyRaw
  rw [coeff_iadd, coeff_imul, coeff_ishift]
  cases Nat.decEq (d % 2) 0 with
  | isTrue heven =>
      let j := d / 2
      have hdEq : d = 2 * j := by omega0
      have hEE : Prefix.prefixSum (2 * d + 1) (fun i => coeff (evenImag P) i * coeff (evenImag P) (2 * d - i)) =
          coeff P d * coeff P d := by
        rw [prefixSum_eq_single (2 * d + 1) d (by omega0) _ (by
          intro i hi hne
          cases Nat.decLe i d with
          | isTrue hle =>
              have hgt : d < 2 * d - i := by omega0
              rw [hEzero (2 * d - i) hgt]; ring0
          | isFalse hgt =>
              rw [hEzero i (by omega0)]; ring0)]
        have hsub : 2 * d - d = d := by omega0
        rw [hsub, hdEq, coeff_evenImag_even]
        have hre : ∀ s c : Int, (s * c) * (s * c) = (s * s) * (c * c) := fun s c => by ring0
        rw [hre, hsqSign j]; ring0
      have hOO : (if 2 * d < 2 then (0 : Int) else coeff (imul (oddImag P) (oddImag P)) (2 * d - 2)) = 0 := by
        cases Nat.decLt (2 * d) 2 with
        | isTrue hlt => rw [ite_eq_left hlt]
        | isFalse hge =>
            rw [ite_eq_right hge, coeff_imul]
            refine (Prefix.prefixSum_congr (2 * d - 2 + 1) _ (fun _ => 0) (fun i hi => ?_)).trans
              (Prefix.prefixSum_zero_values _)
            cases Nat.decEq (i % 2) 0 with
            | isFalse hodd =>
                have hi2 : i = 2 * (i / 2) + 1 := by omega0
                rw [hi2, coeff_oddImag_odd]; ring0
            | isTrue hiEven =>
                cases Nat.decLe d i with
                | isTrue hdi => rw [hOzero i hdi]; ring0
                | isFalse hilt =>
                    have hother : d ≤ 2 * d - 2 - i := by omega0
                    rw [hOzero (2 * d - 2 - i) hother]; ring0
      rw [hEE, hOO]; ring0
  | isFalse hodd =>
      let j := d / 2
      have hdEq : d = 2 * j + 1 := by omega0
      have hEE : Prefix.prefixSum (2 * d + 1) (fun i => coeff (evenImag P) i * coeff (evenImag P) (2 * d - i)) = 0 := by
        refine (Prefix.prefixSum_congr (2 * d + 1) _ (fun _ => 0) (fun i hi => ?_)).trans
          (Prefix.prefixSum_zero_values _)
        cases Nat.decEq (i % 2) 0 with
        | isFalse hio =>
            have hi2 : i = 2 * (i / 2) + 1 := by omega0
            rw [hi2, coeff_evenImag_odd]; ring0
        | isTrue hiEven =>
            cases Nat.decLt d i with
            | isTrue hgt => rw [hEzero i hgt]; ring0
            | isFalse hle =>
                have hother : d < 2 * d - i := by omega0
                rw [hEzero (2 * d - i) hother]; ring0
      have hge2 : ¬ (2 * d < 2) := by omega0
      rw [hEE, ite_eq_right hge2, coeff_imul]
      have hOO : Prefix.prefixSum (2 * d - 2 + 1)
            (fun i => coeff (oddImag P) i * coeff (oddImag P) (2 * d - 2 - i)) =
          coeff P d * coeff P d := by
        rw [prefixSum_eq_single (2 * d - 2 + 1) (2 * j) (by omega0) _ (by
          intro i hi hne
          cases Nat.decLt (2 * j) i with
          | isTrue hgt => rw [hOzero i (by omega0)]; ring0
          | isFalse hle =>
              have hother : d ≤ 2 * d - 2 - i := by omega0
              rw [hOzero (2 * d - 2 - i) hother]; ring0)]
        have hsub : 2 * d - 2 - 2 * j = 2 * j := by omega0
        rw [hsub, coeff_oddImag_even, ← hdEq]
        have hre : ∀ s c : Int, (s * c) * (s * c) = (s * s) * (c * c) := fun s c => by ring0
        rw [hre, hsqSign j]; ring0
      rw [hOO]; ring0

/-- Degree, positivity, and leading-coefficient nonvanishing of `quadImagPoly P` for `P` of degree `d ≥ 1`. -/
public theorem quadImagPoly_spec (P : List Int) (d : Nat)
    (hlen : P.length = d + 1) (hd : 1 ≤ d) (hlead : coeff P d ≠ 0) :
    let Q := quadImagPoly P
    let m := Q.length - 1
    Q.length = m + 1 ∧ 1 ≤ m ∧ coeff Q m ≠ 0 := by
  intro Q m
  have htop : coeff Q (2 * d) ≠ 0 := by
    unfold Q quadImagPoly
    rw [coeff_trimTrailingZeros, coeff_quadImagPolyRaw_top P d hlen]
    intro h0
    have hna := congrArg Int.natAbs h0
    rw [Data.Int.Arithmetic.natAbs_mul] at hna
    have hpos := Nat.mul_pos (Data.Int.Arithmetic.natAbs_pos_of_ne_zero hlead)
      (Data.Int.Arithmetic.natAbs_pos_of_ne_zero hlead)
    have hneq0 : ∀ a : Nat, 0 < a → a = 0 → False := fun _ hp h => by omega0
    exact hneq0 _ hpos hna
  have hQne : Q ≠ [] := by
    intro hnil
    apply htop
    rw [hnil]; rfl
  have hQlen : 2 * d + 1 ≤ Q.length := by
    cases Nat.decLe (2 * d + 1) Q.length with
    | isTrue h => exact h
    | isFalse hlt =>
        exfalso; apply htop
        exact coeff_eq_zero_of_length_le Q (2 * d) (by omega0)
  have hm1 : 1 ≤ m := by unfold m; omega0
  have hlenEq : Q.length = m + 1 := by unfold m; omega0
  have hQlead : coeff Q m ≠ 0 := trimTrailingZeros_lead_ne_zero (quadImagPolyRaw P) hQne
  exact ⟨hlenEq, hm1, hQlead⟩

/-- Constant term of `quadImagPoly P` equals `(coeff P 0) ^ 2`. -/
public theorem coeff_quadImagPoly_zero (P : List Int) :
    coeff (quadImagPoly P) 0 = coeff P 0 * coeff P 0 := by
  unfold quadImagPoly quadImagPolyRaw
  rw [coeff_trimTrailingZeros, coeff_iadd, coeff_imul, coeff_ishift]
  have hlt : 0 < 2 := by decide
  rw [ite_eq_left hlt]
  have h0 : coeff (evenImag P) 0 = coeff P 0 := by
    have h := coeff_evenImag_even P 0
    change coeff (evenImag P) 0 = (1 : Int) * coeff P 0 at h
    rw [h]; ring0
  change coeff (evenImag P) 0 * coeff (evenImag P) 0 + 0 + 0 = _
  rw [h0]; ring0

/-! ## Nonvanishing of `blocksKtot` for `[(1, subsetVecs m)]` and exponential product bridge -/

private theorem blocksKtot_subsetVecs_ne_zero (Q : List Int) (m : Nat) :
    blocksKtot Q m [(1, subsetVecs m)] ≠ 0 := by
  change (1 : Int) * ((stripLeadingZeros (orbitIntPoly Q m (subsetVecs m))).1 : Int) + 0 ≠ 0
  have hlen : (orbitIntPoly Q m (subsetVecs m)).length = (subsetVecs m).length + 1 :=
    length_orbitIntPoly Q m (subsetVecs m)
  have hc0 : coeff (orbitIntPoly Q m (subsetVecs m)) 0 = 0 :=
    coeff_zero_orbitIntPoly_of_mem_zero Q m (subsetVecs m) (zero_mem_subsetVecs m)
  have hKpos : 1 ≤ (stripLeadingZeros (orbitIntPoly Q m (subsetVecs m))).1 := by
    cases hR : orbitIntPoly Q m (subsetVecs m) with
    | nil =>
        rw [hR] at hlen
        exact False.elim (by change 0 = (subsetVecs m).length + 1 at hlen; omega0)
    | cons c rest =>
        rw [hR] at hc0
        have hc : c = Int.ofNat 0 := hc0
        subst hc
        change 1 ≤ (stripLeadingZeros rest).1 + 1
        omega0
  intro h0
  have h1 : (1 : Int) * ((stripLeadingZeros (orbitIntPoly Q m (subsetVecs m))).1 : Int) + 0 =
      ((stripLeadingZeros (orbitIntPoly Q m (subsetVecs m))).1 : Int) := by ring0
  rw [h1] at h0
  have hna := congrArg Int.natAbs h0
  change (stripLeadingZeros (orbitIntPoly Q m (subsetVecs m))).1 = 0 at hna
  omega0

/-- Auxiliary sum `∑_{w ∈ O} truncatedExp (∑_r w_r α_r) N` defined structurally on `O`. -/
private def listExpSum {m : Nat} (α : Fin m → Canonical) (N : Nat) : List (IntVec m) → Canonical
  | [] => 0
  | w :: rest =>
      truncatedExp (finSum (fun r : Fin m => (w.get r : Canonical) * α r)) N + listExpSum α N rest

private theorem finSum_eq_listExpSum {m : Nat} (α : Fin m → Canonical) (N : Nat) :
    ∀ O : List (IntVec m),
      finSum (fun i : Fin O.length =>
        truncatedExp (finSum (fun r : Fin m => ((listGetFin O i).get r : Canonical) * α r)) N) =
      listExpSum α N O
  | [] => rfl
  | w :: rest => by
      change truncatedExp (finSum (fun r : Fin m => (w.get r : Canonical) * α r)) N +
          finSum (fun j : Fin rest.length =>
            truncatedExp (finSum (fun r : Fin m => ((listGetFin rest j).get r : Canonical) * α r)) N) =
        truncatedExp (finSum (fun r : Fin m => (w.get r : Canonical) * α r)) N + listExpSum α N rest
      rw [finSum_eq_listExpSum α N rest]

private theorem listExpSum_append {m : Nat} (α : Fin m → Canonical) (N : Nat) :
    ∀ O₁ O₂ : List (IntVec m),
      listExpSum α N (O₁ ++ O₂) = listExpSum α N O₁ + listExpSum α N O₂
  | [], O₂ => by change listExpSum α N O₂ = 0 + listExpSum α N O₂; ring0
  | w :: rest, O₂ => by
      change truncatedExp _ N + listExpSum α N (rest ++ O₂) =
        (truncatedExp _ N + listExpSum α N rest) + listExpSum α N O₂
      rw [listExpSum_append α N rest O₂]; ring0

private theorem listExpSum_map_cons_zero {m : Nat} (α : Fin (m + 1) → Canonical) (N : Nat) :
    ∀ O : List (IntVec m),
      listExpSum α N (O.map (IntVec.cons 0)) = listExpSum (fun j => α j.succ) N O
  | [] => rfl
  | w :: rest => by
      change truncatedExp ((0 : Int) * α 0 + finSum (fun j : Fin m => (w.get j : Canonical) * α j.succ)) N +
          listExpSum α N (rest.map (IntVec.cons 0)) =
        truncatedExp (finSum (fun j : Fin m => (w.get j : Canonical) * α j.succ)) N +
          listExpSum (fun j => α j.succ) N rest
      rw [IntCast.cast_zero, listExpSum_map_cons_zero α N rest]
      have h0 : (0 : Canonical) * α 0 + finSum (fun j : Fin m => (w.get j : Canonical) * α j.succ) =
          finSum (fun j : Fin m => (w.get j : Canonical) * α j.succ) := by ring0
      rw [h0]

private theorem exists_listExpSum_map_cons_one_close {m : Nat} (α : Fin (m + 1) → Canonical) :
    ∀ (O : List (IntVec m)) (δ : Rational), 0 < δ →
      ∃ N0 : Nat, ∀ N : Nat, N0 ≤ N →
        normSq (listExpSum α N (O.map (IntVec.cons 1)) -
          truncatedExp (α 0) N * listExpSum (fun j => α j.succ) N O) ≤ δ ^ 2
  | [], δ, _ => by
      refine ⟨0, fun N _ => ?_⟩
      change normSq ((0 : Canonical) - truncatedExp (α 0) N * 0) ≤ δ ^ 2
      have h0 : (0 : Canonical) - truncatedExp (α 0) N * 0 = 0 := by ring0
      rw [h0, Norm.Basic.normSq_zero]; exact Arithmetic.sq_nonneg_direct δ
  | w :: rest, δ, hδ => by
      have hδ2 : 0 < δ / 2 := rat_div_pos hδ (by decide +kernel)
      have hδ2sq : 0 < (δ / 2) ^ 2 := by
        have hsq : (δ / 2) ^ 2 = (δ / 2) * (δ / 2) := by ring0
        rw [hsq]; exact Arithmetic.mul_pos_direct hδ2 hδ2
      let γ := finSum (fun j : Fin m => (w.get j : Canonical) * α j.succ)
      obtain ⟨N1, hN1⟩ := exists_truncatedExp_mul_close (α 0) γ ((δ / 2) ^ 2) hδ2sq
      obtain ⟨N2, hN2⟩ := exists_listExpSum_map_cons_one_close α rest (δ / 2) hδ2
      refine ⟨N1 + N2, fun N hN => ?_⟩
      have h1 := hN1 N (Nat.le_trans (Nat.le_add_right N1 N2) hN)
      have h2 := hN2 N (Nat.le_trans (Nat.le_add_left N2 N1) hN)
      have h1c : ((1 : Int) : Canonical) = 1 := by decide +kernel
      have harg : finSum (fun r : Fin (m + 1) => ((IntVec.cons 1 w).get r : Canonical) * α r) = α 0 + γ := by
        change ((1 : Int) : Canonical) * α 0 + γ = α 0 + γ
        rw [h1c]; ring0
      have hsplit : listExpSum α N ((w :: rest).map (IntVec.cons 1)) -
            truncatedExp (α 0) N * listExpSum (fun j => α j.succ) N (w :: rest) =
          -(truncatedExp (α 0) N * truncatedExp γ N - truncatedExp (α 0 + γ) N) +
            (listExpSum α N (rest.map (IntVec.cons 1)) -
              truncatedExp (α 0) N * listExpSum (fun j => α j.succ) N rest) := by
        change (truncatedExp (finSum (fun r : Fin (m + 1) => ((IntVec.cons 1 w).get r : Canonical) * α r)) N +
              listExpSum α N (rest.map (IntVec.cons 1))) -
            truncatedExp (α 0) N * (truncatedExp γ N + listExpSum (fun j => α j.succ) N rest) = _
        rw [harg]; ring0
      rw [hsplit]
      have h1neg : normSq (-(truncatedExp (α 0) N * truncatedExp γ N - truncatedExp (α 0 + γ) N)) ≤
          (δ / 2) ^ 2 := by
        rw [Norm.Basic.normSq_neg]; exact h1
      have hadd := normSq_add_le_sq_nonneg hδ2.le hδ2.le h1neg h2
      have hhalf : δ / 2 + δ / 2 = δ := by
        rw [Fraction.Field.div_eq_mul_inv_direct]
        have hre : δ * (2 : Rational)⁻¹ + δ * (2 : Rational)⁻¹ = δ * (2 * (2 : Rational)⁻¹) := by ring0
        rw [hre, Fraction.Field.mul_inv_cancel _ (by decide +kernel)]; ring0
      rw [hhalf] at hadd; exact hadd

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

/-- For fixed `α : Fin m → Canonical` and `δ > 0`, eventually `weightedOrbitExpSum [(1, subsetVecs m)] α N`
agrees with `∏_r (1 + truncatedExp (α r) N)` within `δ`. -/
private theorem exists_subsetVecs_exp_sum_close :
    ∀ {m : Nat} (α : Fin m → Canonical) (δ : Rational), 0 < δ →
      ∃ N0 : Nat, ∀ N : Nat, N0 ≤ N →
        normSq (weightedOrbitExpSum [((1 : Int), subsetVecs m)] α N -
          finProd (fun r : Fin m => 1 + truncatedExp (α r) N)) ≤ δ ^ 2
  | 0, α, δ, _ => by
      refine ⟨0, fun N _ => ?_⟩
      change normSq (((1 : Int) : Canonical) * (truncatedExp 0 N + 0) + 0 - 1) ≤ δ ^ 2
      have h1c : ((1 : Int) : Canonical) = 1 := by decide +kernel
      rw [h1c, truncatedExp_zero_arg N]
      have h0 : (1 : Canonical) * (1 + 0) + 0 - 1 = 0 := by ring0
      rw [h0, Norm.Basic.normSq_zero]; exact Arithmetic.sq_nonneg_direct δ
  | m + 1, α, δ, hδ => by
      have hδ2 : 0 < δ / 2 := rat_div_pos hδ (by decide +kernel)
      let K0 : Nat := Rounding.Floor.ceilNat (normSq (α 0)) + 1
      have hα0 : normSq (α 0) ≤ (K0 : Rational) ^ 2 := by
        have h1 := Rounding.Floor.le_natCast_ceilNat_of_nonneg (Norm.Basic.normSq_nonneg (α 0))
        have h2 : (Rounding.Floor.ceilNat (normSq (α 0)) : Rational) ≤ (K0 : Rational) :=
          natCast_le (Nat.le_succ _)
        have hK1 : (1 : Rational) ≤ (K0 : Rational) := natCast_le (Nat.succ_le_succ (Nat.zero_le _))
        have hsq : (K0 : Rational) ≤ (K0 : Rational) ^ 2 := by
          have := rat_mul_le_mul_left_direct hK1 (natCast_nonneg K0)
          have hL : (K0 : Rational) * 1 = (K0 : Rational) := by ring0
          have hR : (K0 : Rational) * (K0 : Rational) = (K0 : Rational) ^ 2 := by ring0
          rw [hL, hR] at this; exact this
        exact (h1.trans h2).trans hsq
      let B0 : Rational := 1 + expBound K0
      have hB0pos : 0 < B0 := rat_add_pos_of_pos_of_nonneg (by decide +kernel) (expBound_pos K0).le
      have hδtailPos : 0 < (δ / 2) / B0 := rat_div_pos hδ2 hB0pos
      obtain ⟨N1, hN1⟩ := exists_listExpSum_map_cons_one_close α (subsetVecs m) (δ / 2) hδ2
      obtain ⟨N2, hN2⟩ := exists_subsetVecs_exp_sum_close (fun j : Fin m => α j.succ) ((δ / 2) / B0) hδtailPos
      refine ⟨N1 + N2, fun N hN => ?_⟩
      have h1 := hN1 N (Nat.le_trans (Nat.le_add_right N1 N2) hN)
      have h2 := hN2 N (Nat.le_trans (Nat.le_add_left N2 N1) hN)
      have h1c : ((1 : Int) : Canonical) = 1 := by decide +kernel
      have hWeq : ∀ {k : Nat} (β : Fin k → Canonical),
          weightedOrbitExpSum [(1, subsetVecs k)] β N = listExpSum β N (subsetVecs k) := by
        intro k β
        change ((1 : Int) : Canonical) * finSum _ + 0 = listExpSum β N (subsetVecs k)
        rw [h1c, finSum_eq_listExpSum]; ring0
      rw [hWeq α]
      rw [hWeq (fun j : Fin m => α j.succ)] at h2
      have hsubStep : listExpSum α N (subsetVecs (m + 1)) =
          listExpSum (fun j : Fin m => α j.succ) N (subsetVecs m) +
            listExpSum α N ((subsetVecs m).map (IntVec.cons 1)) := by
        change listExpSum α N (((subsetVecs m).map (IntVec.cons 0)) ++
          (((subsetVecs m).map (IntVec.cons 1)) ++ [])) = _
        rw [listExpSum_append, listExpSum_append, listExpSum_map_cons_zero]
        change listExpSum (fun j : Fin m => α j.succ) N (subsetVecs m) +
          (listExpSum α N ((subsetVecs m).map (IntVec.cons 1)) + 0) = _
        ring0
      rw [hsubStep]
      have hprodStep : finProd (fun r : Fin (m + 1) => 1 + truncatedExp (α r) N) =
          (1 + truncatedExp (α 0) N) * finProd (fun j : Fin m => 1 + truncatedExp (α j.succ) N) := rfl
      rw [hprodStep]
      have hsplit : (listExpSum (fun j : Fin m => α j.succ) N (subsetVecs m) +
              listExpSum α N ((subsetVecs m).map (IntVec.cons 1))) -
            (1 + truncatedExp (α 0) N) * finProd (fun j : Fin m => 1 + truncatedExp (α j.succ) N) =
          (listExpSum α N ((subsetVecs m).map (IntVec.cons 1)) -
              truncatedExp (α 0) N * listExpSum (fun j : Fin m => α j.succ) N (subsetVecs m)) +
          (1 + truncatedExp (α 0) N) *
            (listExpSum (fun j : Fin m => α j.succ) N (subsetVecs m) -
              finProd (fun j : Fin m => 1 + truncatedExp (α j.succ) N)) := by ring0
      rw [hsplit]
      have h1exp : normSq (1 + truncatedExp (α 0) N) ≤ B0 ^ 2 :=
        normSq_add_le_sq_nonneg (by decide +kernel) (expBound_pos K0).le
          (by rw [Norm.Basic.normSq_one]; decide +kernel) (truncatedExp_normSq_le_expBound hα0 N)
      have hmul2 := normSq_mul_le_sq h1exp h2
      have hcan : B0 * ((δ / 2) / B0) = δ / 2 := by
        rw [Fraction.Field.div_eq_mul_inv_direct]
        have hre : ∀ a b : Rational, a * (b * a⁻¹) = b * (a * a⁻¹) := fun a b => by ring0
        rw [hre B0 (δ / 2), Fraction.Field.mul_inv_cancel _ (pos_ne_zero hB0pos)]
        ring0
      rw [hcan] at hmul2
      have hadd := normSq_add_le_sq_nonneg hδ2.le hδ2.le h1 hmul2
      have hhalf : δ / 2 + δ / 2 = δ := by
        rw [Fraction.Field.div_eq_mul_inv_direct]
        have hre : δ * (2 : Rational)⁻¹ + δ * (2 : Rational)⁻¹ = δ * (2 * (2 : Rational)⁻¹) := by ring0
        rw [hre, Fraction.Field.mul_inv_cancel _ (by decide +kernel)]; ring0
      rw [hhalf] at hadd; exact hadd

/-! ## Computable transcendence margin for `π` and main theorem -/

public section

/-- Explicit computable positive rational lower bound `M_pi(P) > 0` on `|P(π)|`. -/
@[expose] def transcendencePiMargin (P : List Int) : Rational :=
  let P1 := trimTrailingZeros P
  let d := P1.length - 1
  if d = 0 then 1
  else
    let Q := quadImagPoly P1
    let m := Q.length - 1
    let μ := orbitExpMargin Q m [(1, subsetVecs m)]
    let K_Q := cauchyRadius Q
    let M_prod := (1 + expBound K_Q) ^ m
    let L_exp := expBound (4 + K_Q)
    let η := μ / (4 * M_prod * L_exp)
    let M_other : Rational := (coeffSumAbs P1 : Rational) * (4 : Rational) ^ P1.length + 1
    (η ^ m) / (2 * M_other)

/-- Explicit computable positive rational squared lower bound `|P(π)|² ≥ transcendencePiMarginSq P > 0`. -/
@[expose] def transcendencePiMarginSq (P : List Int) : Rational :=
  (transcendencePiMargin P) ^ 2

theorem transcendencePiMargin_pos (P : List Int) : 0 < transcendencePiMargin P := by
  unfold transcendencePiMargin
  dsimp only
  cases Nat.decEq ((trimTrailingZeros P).length - 1) 0 with
  | isTrue h =>
      rw [ite_eq_left h]; decide +kernel
  | isFalse h =>
      rw [ite_eq_right h]
      let P1 := trimTrailingZeros P
      let Q := quadImagPoly P1
      let m := Q.length - 1
      let μ := orbitExpMargin Q m [(1, subsetVecs m)]
      let K_Q := cauchyRadius Q
      let M_prod := (1 + expBound K_Q) ^ m
      let L_exp := expBound (4 + K_Q)
      let η := μ / (4 * M_prod * L_exp)
      let M_other : Rational := (coeffSumAbs P1 : Rational) * (4 : Rational) ^ P1.length + 1
      have hμ : 0 < μ := orbitExpMargin_pos Q m [(1, subsetVecs m)]
      have h1exp : 0 < 1 + expBound K_Q :=
        rat_add_pos_of_pos_of_nonneg (by decide +kernel) (expBound_pos K_Q).le
      have hMprod : 0 < M_prod := rat_pow_pos h1exp m
      have hLexp : 0 < L_exp := expBound_pos (4 + K_Q)
      have hη : 0 < η := rat_div_pos hμ
        (Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct (by decide +kernel) hMprod) hLexp)
      have hMotherComm : (coeffSumAbs P1 : Rational) * (4 : Rational) ^ P1.length + 1 =
          1 + (coeffSumAbs P1 : Rational) * (4 : Rational) ^ P1.length := by
        generalize (4 : Rational) ^ P1.length = p4; ring0
      have hMotherPos : 0 < M_other := by
        unfold M_other; rw [hMotherComm]
        exact rat_add_pos_of_pos_of_nonneg (by decide +kernel)
          (Arithmetic.mul_nonneg_direct (natCast_nonneg _) (rat_pow_nonneg (by decide +kernel) _))
      exact rat_div_pos (rat_pow_pos hη m) (Arithmetic.mul_pos_direct (by decide +kernel) hMotherPos)

theorem transcendencePiMarginSq_pos (P : List Int) : 0 < transcendencePiMarginSq P := by
  unfold transcendencePiMarginSq
  have h := transcendencePiMargin_pos P
  have hsq : transcendencePiMargin P ^ 2 = transcendencePiMargin P * transcendencePiMargin P := by ring0
  rw [hsq]
  exact Arithmetic.mul_pos_direct h h

end

private theorem two_pow_ge_self : ∀ n : Nat, n ≤ 2 ^ n
  | 0 => Nat.zero_le 1
  | n + 1 => by
      have ih := two_pow_ge_self n
      have hpos : 1 ≤ 2 ^ n := Nat.pow_pos (by decide : 0 < 2)
      rw [Nat.pow_succ]; omega0

private theorem four_mul_quarter_imag (x : Rational) :
    ((4 : Nat) : Canonical) * (imaginaryUnit * realPoint (x / 4)) = imaginaryUnit * realPoint x := by
  apply Basic.Canonical.ext
  · change (4 : Rational) * (0 * (x / 4) - 1 * 0) - 0 * (0 * 0 + 1 * (x / 4)) = 0 * x - 1 * 0
    ring0
  · change (4 : Rational) * (0 * 0 + 1 * (x / 4)) + 0 * (0 * (x / 4) - 1 * 0) = 0 * 0 + 1 * x
    rw [Fraction.Field.div_eq_mul_inv_direct]
    have hre : ∀ a : Rational, 4 * (0 * 0 + 1 * (a * (4 : Rational)⁻¹)) + 0 * (0 * (a * (4 : Rational)⁻¹) - 1 * 0) =
        a * (4 * (4 : Rational)⁻¹) := fun a => by ring0
    rw [hre, Fraction.Field.mul_inv_cancel _ (by decide +kernel)]; ring0

attribute [local irreducible] orbitExpMargin quadImagPoly vietaSymInt orbitIntPoly in
/-- **Quantitative transcendence of `π` on dyadic inscribed-polygon areas:**
for every nonzero ascending integer polynomial `P`, eventually for all `stage ≥ stage0`,
`transcendencePiMarginSq P ≤ ‖P(area(stage))‖²`. -/
public theorem eval_polygon_area_eventually_ge (P : List Int) (hP : ∃ k : Nat, coeff P k ≠ 0) :
    ∃ stage0 : Nat, ∀ stage : Nat, stage0 ≤ stage →
      transcendencePiMarginSq P ≤
        normSq (eval P (realPoint (UnitCircle.Polygon.area
          (Purelib.Approximation.Rational.Pi.Polygon.dyadicExtra stage)))) := by
  let P1 := trimTrailingZeros P
  let d := P1.length - 1
  have hP1ne : P1 ≠ [] := trimTrailingZeros_ne_nil_of_exists_ne_zero P hP
  have hP1lead : coeff P1 d ≠ 0 := trimTrailingZeros_lead_ne_zero P hP1ne
  have hP1len : P1.length = d + 1 := by
    dsimp only [d]
    cases h : P1 with
    | nil => exact False.elim (hP1ne h)
    | cons _ rest => change rest.length + 1 = (rest.length + 1 - 1) + 1; omega0
  cases Nat.decEq d 0 with
  | isTrue hd0 =>
      refine ⟨0, fun stage _ => ?_⟩
      have hmargin : transcendencePiMarginSq P = 1 := by
        unfold transcendencePiMarginSq transcendencePiMargin
        change (if d = 0 then (1 : Rational) else _) ^ 2 = 1
        rw [ite_eq_left hd0]; decide +kernel
      rw [hmargin, ← eval_trimTrailingZeros]
      cases h : P1 with
      | nil => exact False.elim (hP1ne h)
      | cons c0 rest =>
          have hnil : rest = [] := by
            rw [h, hd0] at hP1len
            cases rest with
            | nil => rfl
            | cons _ r => exact False.elim (by change r.length + 2 = 1 at hP1len; omega0)
          subst hnil
          rw [show trimTrailingZeros P = [c0] from h, eval_cons]
          change (1 : Rational) ≤ normSq ((c0 : Canonical) + _ * 0)
          have hz : ∀ x y : Canonical, x + y * 0 = x := fun x y => by ring0
          rw [hz, normSq_intCast_eq]
          rw [h, hd0] at hP1lead
          have hc1 : (1 : Rational) ≤ (c0.natAbs : Rational) :=
            natCast_le (Data.Int.Arithmetic.natAbs_pos_of_ne_zero hP1lead)
          have hsq := Arithmetic.pow_le_pow_direct (by decide +kernel : (0 : Rational) ≤ 1) hc1 2
          have h1 : (1 : Rational) ^ 2 = 1 := by ring0
          rw [h1] at hsq; exact hsq
  | isFalse hdne =>
      have hd1 : 1 ≤ d := by omega0
      let Q := quadImagPoly P1
      let m := Q.length - 1
      obtain ⟨hQlen, hm1, hQlead⟩ := quadImagPoly_spec P1 d hP1len hd1 hP1lead
      let μ := orbitExpMargin Q m [(1, subsetVecs m)]
      have hμ : 0 < μ := orbitExpMargin_pos Q m [(1, subsetVecs m)]
      let K_Q := cauchyRadius Q
      let M_prod := (1 + expBound K_Q) ^ m
      let L_exp := expBound (4 + K_Q)
      let η := μ / (4 * M_prod * L_exp)
      let M_other : Rational := (coeffSumAbs P1 : Rational) * (4 : Rational) ^ P1.length + 1
      have h1expGe1 : (1 : Rational) ≤ 1 + expBound K_Q := by
        have h := Arithmetic.add_le_add_direct (Basic.le_refl (1 : Rational)) (expBound_pos K_Q).le
        have h0 : (1 : Rational) + 0 = 1 := by ring0
        rw [h0] at h; exact h
      have h1expPos : 0 < 1 + expBound K_Q := rat_lt_of_lt_of_le (by decide +kernel) h1expGe1
      have hMprodPos : 0 < M_prod := rat_pow_pos h1expPos m
      have hLexpPos : 0 < L_exp := expBound_pos (4 + K_Q)
      have hηPos : 0 < η := rat_div_pos hμ
        (Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct (by decide +kernel) hMprodPos) hLexpPos)
      have hMotherPos : 0 < M_other := by
        unfold M_other
        have hcomm : (coeffSumAbs P1 : Rational) * (4 : Rational) ^ P1.length + 1 =
            1 + (coeffSumAbs P1 : Rational) * (4 : Rational) ^ P1.length := by
          generalize (4 : Rational) ^ P1.length = p4; ring0
        rw [hcomm]
        exact rat_add_pos_of_pos_of_nonneg (by decide +kernel)
          (Arithmetic.mul_nonneg_direct (natCast_nonneg _) (rat_pow_nonneg (by decide +kernel) _))
      let M_pi := (η ^ m) / (2 * M_other)
      have hMpiPos : 0 < M_pi := rat_div_pos (rat_pow_pos hηPos m)
        (Arithmetic.mul_pos_direct (by decide +kernel) hMotherPos)
      have hmarginEq : transcendencePiMarginSq P = M_pi ^ 2 := by
        unfold transcendencePiMarginSq transcendencePiMargin
        change (if d = 0 then (1 : Rational) else M_pi) ^ 2 = M_pi ^ 2
        rw [ite_eq_right hdne]
      -- Step 1: Obtain Hermite tolerance `εH` and Vieta factorization tolerance `εV` on radius `4`.
      have hclosed : ∀ pair ∈ [((1 : Int), subsetVecs m)], OrbitClosed pair.2 := by
        intro pair hp
        cases hp with
        | head => exact orbitClosed_subsetVecs m
        | tail _ ht => cases ht
      obtain ⟨εH, hεHpos, hHerm⟩ := hermite_weighted_orbit_exp_lower Q m hQlen hm1 hQlead
        [((1 : Int), subsetVecs m)] hclosed (blocksKtot_subsetVecs_ne_zero Q m)
      have hηmHalfPos : 0 < (η ^ m) / 2 := rat_div_pos (rat_pow_pos hηPos m) (by decide +kernel)
      obtain ⟨εV, hεVpos, hVietaFac⟩ := exists_eval_close_lead_mul_finProd Q m hQlen.le
        (by decide +kernel : (0 : Rational) ≤ 4) hηmHalfPos
      obtain ⟨R_fta, _, hFTA⟩ := exists_fta_approx_roots Q m hQlen hm1 hQlead
      obtain ⟨ε1, hε1pos, hε1H, hε1V⟩ := min_pos_rat hεHpos hεVpos
      obtain ⟨ε, hεpos, hε1le, hεHalf⟩ := min_pos_rat hε1pos (by decide +kernel : (0 : Rational) < (1 : Rational) / 2)
      -- Step 2: Choose `stage0 ≥ 4` so `1047976 / (2^stage)^2 ≤ (μ / (16 * M_prod))^2`.
      let δ_eul : Rational := μ / (16 * M_prod)
      have hδeulPos : 0 < δ_eul := rat_div_pos hμ (Arithmetic.mul_pos_direct (by decide +kernel) hMprodPos)
      have hδeulSqPos : 0 < δ_eul ^ 2 := by
        have hsq : δ_eul ^ 2 = δ_eul * δ_eul := by ring0
        rw [hsq]; exact Arithmetic.mul_pos_direct hδeulPos hδeulPos
      let C_eul : Rational := rationalLiteral 1047976 1 (by decide)
      have hCeulPos : 0 < C_eul := by decide +kernel
      let stage0 : Nat := Rounding.Floor.ceilNat (C_eul / (δ_eul ^ 2)) + 4
      refine ⟨stage0, fun stage hstage => ?_⟩
      rw [hmarginEq]
      cases Basic.le_total (M_pi ^ 2)
          (normSq (eval P (realPoint (UnitCircle.Polygon.area
            (Purelib.Approximation.Rational.Pi.Polygon.dyadicExtra stage))))) with
      | inl hge => exact hge
      | inr hle =>
          exfalso
          let x_s : Rational := UnitCircle.Polygon.area
            (Purelib.Approximation.Rational.Pi.Polygon.dyadicExtra stage)
          have hxsBounds := Polygon.area_bounds stage
          have hxsNN : 0 ≤ x_s := (by decide +kernel : (0 : Rational) ≤ 2).trans hxsBounds.1
          have hxsLe4 : x_s ≤ 4 := hxsBounds.2
          have hxsNorm : normSq (realPoint x_s) ≤ (4 : Rational) ^ 2 := by
            rw [RationalEmbedding.normSq_realPoint]
            exact Arithmetic.pow_le_pow_direct hxsNN hxsLe4 2
          let z_s : Canonical := imaginaryUnit * realPoint x_s
          have hzsNorm : normSq z_s ≤ (4 : Rational) ^ 2 := by
            unfold z_s
            rw [Norm.Basic.normSq_mul]
            have hi1 : normSq imaginaryUnit = 1 := by decide +kernel
            rw [hi1]
            have h1 : (1 : Rational) * normSq (realPoint x_s) = normSq (realPoint x_s) := by ring0
            rw [h1]; exact hxsNorm
          -- Bound `normSq (eval Q z_s) ≤ (η^m / 2)^2`!
          have hQzs : normSq (eval Q z_s) ≤ ((η ^ m) / 2) ^ 2 := by
            unfold Q
            rw [eval_quadImagPoly]
            have hIz : imaginaryUnit * z_s = -realPoint x_s := by
              unfold z_s
              have hii : imaginaryUnit * imaginaryUnit = (-1 : Canonical) := by decide +kernel
              have hre : imaginaryUnit * (imaginaryUnit * realPoint x_s) =
                  (imaginaryUnit * imaginaryUnit) * realPoint x_s := by ring0
              rw [hre, hii]; ring0
            have hmIz : -imaginaryUnit * z_s = realPoint x_s := by
              unfold z_s
              have hii : imaginaryUnit * imaginaryUnit = (-1 : Canonical) := by decide +kernel
              have hre : -imaginaryUnit * (imaginaryUnit * realPoint x_s) =
                  -(imaginaryUnit * imaginaryUnit) * realPoint x_s := by ring0
              rw [hre, hii]; ring0
            rw [hIz, hmIz]
            have hnegNorm : normSq (-realPoint x_s) ≤ (4 : Rational) ^ 2 := by
              rw [Norm.Basic.normSq_neg]; exact hxsNorm
            have hP1neg : normSq (eval P1 (-realPoint x_s)) ≤ M_other ^ 2 := by
              have h1 := normSq_eval_int_le (by decide +kernel : (1 : Rational) ≤ 4) P1 (-realPoint x_s) hnegNorm
              have hleM : (coeffSumAbs P1 : Rational) * (4 : Rational) ^ P1.length ≤ M_other := by
                unfold M_other
                have h := Arithmetic.add_le_add_direct
                  (Basic.le_refl ((coeffSumAbs P1 : Rational) * (4 : Rational) ^ P1.length))
                  (by decide +kernel : (0 : Rational) ≤ 1)
                have h0 : (coeffSumAbs P1 : Rational) * (4 : Rational) ^ P1.length + 0 =
                    (coeffSumAbs P1 : Rational) * (4 : Rational) ^ P1.length := by
                  generalize (4 : Rational) ^ P1.length = p4; ring0
                rw [h0] at h; exact h
              exact h1.trans (Arithmetic.pow_le_pow_direct
                (Arithmetic.mul_nonneg_direct (natCast_nonneg _) (rat_pow_nonneg (by decide +kernel) _)) hleM 2)
            have hP1pos : normSq (eval P1 (realPoint x_s)) ≤ M_pi ^ 2 := by
              rw [eval_trimTrailingZeros]; exact hle
            have hmul := normSq_mul_le_sq hP1neg hP1pos
            have hcan : M_other * M_pi = (η ^ m) / 2 := by
              unfold M_pi
              rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
                Fraction.Field.inv_mul_direct]
              have hre : ∀ a b : Rational, a * (b * ((2 : Rational)⁻¹ * a⁻¹)) = (b * (2 : Rational)⁻¹) * (a * a⁻¹) :=
                fun a b => by ring0
              rw [hre M_other (η ^ m), Fraction.Field.mul_inv_cancel _ (pos_ne_zero hMotherPos)]
              generalize η ^ m = EM; ring0
            rw [hcan] at hmul; exact hmul
          -- Obtain approximate roots `α : Fin m → Canonical` of `Q` at tolerance `ε`.
          obtain ⟨α, _, hαV, hαE⟩ := hFTA ε hεpos
          have hαV_H : ∀ k : Fin m, normSq ((coeff Q m : Canonical) * evalCast (elemSym m (k.val + 1)) α -
              (vietaSign Q m k : Canonical)) ≤ εH ^ 2 := fun k =>
            (hαV k).trans (Arithmetic.pow_le_pow_direct hεpos.le (hε1le.trans hε1H) 2)
          have hαV_V : ∀ k : Fin m, normSq ((coeff Q m : Canonical) * evalCast (elemSym m (k.val + 1)) α -
              (vietaSign Q m k : Canonical)) ≤ εV ^ 2 := fun k =>
            (hαV k).trans (Arithmetic.pow_le_pow_direct hεpos.le (hε1le.trans hε1V) 2)
          have hαE_H : ∀ i : Fin m, normSq (eval Q (α i)) ≤ εH ^ 2 := fun i =>
            (hαE i).trans (Arithmetic.pow_le_pow_direct hεpos.le (hε1le.trans hε1H) 2)
          -- Every root `α i` lies within `cauchyRadius Q`!
          have hαRad : ∀ i : Fin m, normSq (α i) ≤ (K_Q : Rational) ^ 2 := fun i =>
            normSq_le_cauchyRadius_of_eval_small Q m hQlen hQlead (α i)
              ((hαE i).trans (Arithmetic.pow_le_pow_direct hεpos.le hεHalf 2))
          -- Find a root `α iStar` within `η` of `z_s`!
          have hfacClose := hVietaFac α hαV_V z_s hzsNorm
          have hprodLe : normSq (finProd (fun r : Fin m => z_s - α r)) ≤ (η ^ m) ^ 2 := by
            have hleadProd : normSq ((coeff Q m : Canonical) * finProd (fun r : Fin m => z_s - α r)) ≤
                (η ^ m) ^ 2 := by
              have hsp : (coeff Q m : Canonical) * finProd (fun r : Fin m => z_s - α r) =
                  eval Q z_s - (eval Q z_s - (coeff Q m : Canonical) * finProd (fun r : Fin m => z_s - α r)) := by
                ring0
              rw [hsp]
              have hsub := normSq_sub_le_sq_nonneg hηmHalfPos.le hηmHalfPos.le hQzs hfacClose
              have hhalf : (η ^ m) / 2 + (η ^ m) / 2 = η ^ m := by
                rw [Fraction.Field.div_eq_mul_inv_direct]
                have hre : ∀ a : Rational, a * (2 : Rational)⁻¹ + a * (2 : Rational)⁻¹ = a * (2 * (2 : Rational)⁻¹) :=
                  fun a => by ring0
                rw [hre (η ^ m), Fraction.Field.mul_inv_cancel _ (by decide +kernel)]
                generalize η ^ m = EM; ring0
              rw [hhalf] at hsub; exact hsub
            rw [Norm.Basic.normSq_mul] at hleadProd
            have hleadGe1 : (1 : Rational) ≤ normSq (coeff Q m : Canonical) := by
              rw [normSq_intCast_eq]
              have hc1 : (1 : Rational) ≤ ((coeff Q m).natAbs : Rational) :=
                natCast_le (Data.Int.Arithmetic.natAbs_pos_of_ne_zero hQlead)
              have hsq := Arithmetic.pow_le_pow_direct (by decide +kernel : (0 : Rational) ≤ 1) hc1 2
              have h1 : (1 : Rational) ^ 2 = 1 := by ring0
              rw [h1] at hsq; exact hsq
            have h1 := rat_mul_le_mul_right_direct hleadGe1
              (Norm.Basic.normSq_nonneg (finProd (fun r : Fin m => z_s - α r)))
            have hL : (1 : Rational) * normSq (finProd (fun r : Fin m => z_s - α r)) =
                normSq (finProd (fun r : Fin m => z_s - α r)) := by ring0
            rw [hL] at h1
            exact h1.trans hleadProd
          obtain ⟨iStar, hiStar⟩ := exists_factor_le_of_finProd_le hm1
            (fun r : Fin m => z_s - α r) hηPos hprodLe
          -- Now choose `N` large enough for Hermite, subsetVecs product, and Euler 4th-power!
          obtain ⟨N_H, hN_H⟩ := hHerm α hαV_H hαE_H
          have hμ4pos : 0 < μ / 4 := rat_div_pos hμ (by decide +kernel)
          obtain ⟨N_sub, hN_sub⟩ := exists_subsetVecs_exp_sum_close α (μ / 4) hμ4pos
          let q_s : Canonical := imaginaryUnit * realPoint (x_s / 4)
          obtain ⟨N_pow, hN_pow⟩ := exists_truncatedExp_pow_close q_s 4 (δ_eul ^ 2) hδeulSqPos
          let N : Nat := N_H + N_sub + N_pow + stage + 1
          have hN_H_le : N_H ≤ N := by unfold N; omega0
          have hN_sub_le : N_sub ≤ N := by unfold N; omega0
          have hN_pow_le : N_pow ≤ N := by unfold N; omega0
          have hstage4 : 4 ≤ stage := by unfold stage0 at hstage; omega0
          have hstageD : stage ≤ N_H + N_sub + N_pow + stage := by omega0
          -- 1. Euler identity bound: `normSq (1 + truncatedExp z_s N) ≤ (2 * δ_eul)^2 = (μ / (8 * M_prod))^2`!
          have hEulPow4 : normSq ((truncatedExp q_s N) ^ 4 - (-1 : Canonical)) ≤ δ_eul ^ 2 := by
            have h1 := Euler.truncatedExp_i_quarter_area_pow4_close_neg_one stage
              (N_H + N_sub + N_pow + stage) hstage4 hstageD
            have hMge : C_eul / (δ_eul ^ 2) ≤ ((2 ^ stage : Nat) : Rational) ^ 2 := by
              have hc := Rounding.Floor.le_natCast_ceilNat_of_nonneg
                (Fraction.Order.Field.div_nonneg_direct hCeulPos.le hδeulSqPos.le)
              have hleSt : Rounding.Floor.ceilNat (C_eul / (δ_eul ^ 2)) ≤ stage := by
                unfold stage0 at hstage; omega0
              have hst2 := Nat.le_trans hleSt (two_pow_ge_self stage)
              have h2pos : (1 : Rational) ≤ ((2 ^ stage : Nat) : Rational) :=
                natCast_le (Nat.pow_pos (by decide : 0 < 2))
              have hsq : ((2 ^ stage : Nat) : Rational) ≤ ((2 ^ stage : Nat) : Rational) ^ 2 := by
                have := rat_mul_le_mul_left_direct h2pos (natCast_nonneg (2 ^ stage))
                have hL : ((2 ^ stage : Nat) : Rational) * 1 = ((2 ^ stage : Nat) : Rational) := by ring0
                have hR : ((2 ^ stage : Nat) : Rational) * ((2 ^ stage : Nat) : Rational) =
                    ((2 ^ stage : Nat) : Rational) ^ 2 := by ring0
                rw [hL, hR] at this; exact this
              exact (hc.trans (natCast_le hst2)).trans hsq
            have h2sqPos : (0 : Rational) < ((2 ^ stage : Nat) : Rational) ^ 2 := by
              have hp := natCast_pos (Nat.pow_pos (by decide : 0 < 2) (n := stage))
              have hsq : ((2 ^ stage : Nat) : Rational) ^ 2 =
                  ((2 ^ stage : Nat) : Rational) * ((2 ^ stage : Nat) : Rational) := by ring0
              rw [hsq]; exact Arithmetic.mul_pos_direct hp hp
            have hdivLe : C_eul / (((2 ^ stage : Nat) : Rational) ^ 2) ≤ δ_eul ^ 2 := by
              have hinv := Fraction.Order.Field.inv_le_inv_of_pos_direct (rat_div_pos hCeulPos hδeulSqPos) hMge
              have hmul := rat_mul_le_mul_left_direct hinv hCeulPos.le
              have hinvDiv : (C_eul / (δ_eul ^ 2))⁻¹ = (δ_eul ^ 2) * C_eul⁻¹ := by
                rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
                have hinvInv : ∀ a : Rational, 0 < a → a⁻¹⁻¹ = a := fun a ha => by
                  have h1 : a⁻¹ * a = 1 := Fraction.Field.inv_mul_cancel a (pos_ne_zero ha)
                  have h2 := congrArg (a⁻¹⁻¹ * ·) h1
                  have hL : a⁻¹⁻¹ * (a⁻¹ * a) = (a⁻¹⁻¹ * a⁻¹) * a := by ring0
                  have hinvPos := Fraction.Order.Field.inv_pos_direct ha
                  rw [hL, Fraction.Field.inv_mul_cancel a⁻¹ (pos_ne_zero hinvPos)] at h2
                  have h1a : 1 * a = a := by ring0
                  have ha1 : a⁻¹⁻¹ * 1 = a⁻¹⁻¹ := by ring0
                  rw [h1a, ha1] at h2; exact h2.symm
                rw [hinvInv (δ_eul ^ 2) hδeulSqPos]; ring0
              rw [hinvDiv] at hmul
              have hRcan : C_eul * (δ_eul ^ 2 * C_eul⁻¹) = δ_eul ^ 2 := by
                have hre : C_eul * (δ_eul ^ 2 * C_eul⁻¹) = δ_eul ^ 2 * (C_eul * C_eul⁻¹) := by ring0
                rw [hre, Fraction.Field.mul_inv_cancel _ (pos_ne_zero hCeulPos)]; ring0
              rw [hRcan, ← Fraction.Field.div_eq_mul_inv_direct] at hmul
              exact hmul
            exact h1.trans hdivLe
          have hPow4Close : normSq ((truncatedExp q_s N) ^ 4 - truncatedExp z_s N) ≤ δ_eul ^ 2 := by
            have h1 := hN_pow N hN_pow_le
            rw [four_mul_quarter_imag x_s] at h1
            exact h1
          have h1plusZs : normSq (1 + truncatedExp z_s N) ≤ (2 * δ_eul) ^ 2 := by
            have hsp : (1 : Canonical) + truncatedExp z_s N =
                ((truncatedExp q_s N) ^ 4 - (-1 : Canonical)) -
                  ((truncatedExp q_s N) ^ 4 - truncatedExp z_s N) := by ring0
            rw [hsp]
            have hsub := normSq_sub_le_sq_nonneg hδeulPos.le hδeulPos.le hEulPow4 hPow4Close
            have h2d : δ_eul + δ_eul = 2 * δ_eul := by ring0
            rw [h2d] at hsub; exact hsub
          -- 2. Lipschitz bound on `truncatedExp (α iStar) N - truncatedExp z_s N`:
          have hzsRad4K : normSq z_s ≤ ((4 + K_Q : Nat) : Rational) ^ 2 := by
            have hle : (4 : Rational) ≤ ((4 + K_Q : Nat) : Rational) := natCast_le (Nat.le_add_right 4 K_Q)
            exact hzsNorm.trans (Arithmetic.pow_le_pow_direct (by decide +kernel) hle 2)
          have hαStarRad4K : normSq (α iStar) ≤ ((4 + K_Q : Nat) : Rational) ^ 2 := by
            have hle : (K_Q : Rational) ≤ ((4 + K_Q : Nat) : Rational) := natCast_le (Nat.le_add_left K_Q 4)
            exact (hαRad iStar).trans (Arithmetic.pow_le_pow_direct (natCast_nonneg K_Q) hle 2)
          have hLip : normSq (truncatedExp (α iStar) N - truncatedExp z_s N) ≤ (μ / (4 * M_prod)) ^ 2 := by
            have h1 := truncatedExp_sub_normSq_le hαStarRad4K hzsRad4K N
            have hneg : normSq (α iStar - z_s) ≤ η ^ 2 := by
              have hs : α iStar - z_s = -(z_s - α iStar) := by ring0
              rw [hs, Norm.Basic.normSq_neg]; exact hiStar
            have h2 := h1.trans (rat_mul_le_mul_left_direct hneg (Arithmetic.sq_nonneg_direct L_exp))
            have hre : L_exp ^ 2 * η ^ 2 = (L_exp * η) ^ 2 := by ring0
            have hcan : L_exp * η = μ / (4 * M_prod) := by
              unfold η
              rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
                Fraction.Field.inv_mul_direct]
              have hre2 : ∀ a b c : Rational, a * (b * (c⁻¹ * a⁻¹)) = (b * c⁻¹) * (a * a⁻¹) :=
                fun a b c => by ring0
              rw [hre2 L_exp μ (4 * M_prod), Fraction.Field.mul_inv_cancel _ (pos_ne_zero hLexpPos)]
              ring0
            rw [hre, hcan] at h2; exact h2
          -- 3. Combine to bound `1 + truncatedExp (α iStar) N` by `3 * μ / (8 * M_prod)`!
          have h1plusStar : normSq (1 + truncatedExp (α iStar) N) ≤ (3 * μ / (8 * M_prod)) ^ 2 := by
            have hsp : (1 : Canonical) + truncatedExp (α iStar) N =
                (1 + truncatedExp z_s N) + (truncatedExp (α iStar) N - truncatedExp z_s N) := by ring0
            rw [hsp]
            have hadd := normSq_add_le_sq_nonneg
              (Arithmetic.mul_nonneg_direct (by decide +kernel) hδeulPos.le)
              (rat_div_pos hμ (Arithmetic.mul_pos_direct (by decide +kernel) hMprodPos)).le
              h1plusZs hLip
            have hsumEq : 2 * δ_eul + μ / (4 * M_prod) = 3 * μ / (8 * M_prod) := by
              unfold δ_eul
              rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
                Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct,
                Fraction.Field.inv_mul_direct, Fraction.Field.inv_mul_direct]
              have hc : (2 : Rational) * (16 : Rational)⁻¹ + (4 : Rational)⁻¹ = 3 * (8 : Rational)⁻¹ := by
                decide +kernel
              have hre : ∀ a b : Rational,
                  2 * (a * ((16 : Rational)⁻¹ * b)) + a * ((4 : Rational)⁻¹ * b) =
                    ((2 : Rational) * (16 : Rational)⁻¹ + (4 : Rational)⁻¹) * (a * b) :=
                fun a b => by ring0
              have hre2 : ∀ a b : Rational,
                  (3 * (8 : Rational)⁻¹) * (a * b) = 3 * a * ((8 : Rational)⁻¹ * b) :=
                fun a b => by ring0
              rw [hre μ M_prod⁻¹, hc, hre2 μ M_prod⁻¹]
            rw [hsumEq] at hadd; exact hadd
          -- 4. Multiply by the remaining `m - 1` factors!
          have hAllFactors : ∀ r : Fin m, normSq (1 + truncatedExp (α r) N) ≤ (1 + expBound K_Q) ^ 2 := fun r =>
            normSq_add_le_sq_nonneg (by decide +kernel) (expBound_pos K_Q).le
              (by rw [Norm.Basic.normSq_one]; decide +kernel) (truncatedExp_normSq_le_expBound (hαRad r) N)
          have hProdUpper : normSq (finProd (fun r : Fin m => 1 + truncatedExp (α r) N)) ≤ (3 * μ / 8) ^ 2 := by
            have h1 := normSq_finProd_le_distinguished (fun r : Fin m => 1 + truncatedExp (α r) N) iStar
              (rat_div_pos (Arithmetic.mul_pos_direct (by decide +kernel) hμ)
                (Arithmetic.mul_pos_direct (by decide +kernel) hMprodPos)).le
              h1expGe1 h1plusStar hAllFactors
            have hcan : (3 * μ / (8 * M_prod)) * M_prod = 3 * μ / 8 := by
              rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
                Fraction.Field.inv_mul_direct]
              have hre : ∀ a b : Rational, a * ((8 : Rational)⁻¹ * b⁻¹) * b = (a * (8 : Rational)⁻¹) * (b⁻¹ * b) :=
                fun a b => by ring0
              rw [hre (3 * μ) M_prod, Fraction.Field.inv_mul_cancel _ (pos_ne_zero hMprodPos)]
              ring0
            change normSq _ ≤ ((3 * μ / (8 * M_prod)) * M_prod) ^ 2 at h1
            rw [hcan] at h1; exact h1
          -- 5. Combine with `exists_subsetVecs_exp_sum_close`: `< μ^2`, contradicting `hN_H`!
          have hSubClose := hN_sub N hN_sub_le
          have hOrbitUpper : normSq (weightedOrbitExpSum [(1, subsetVecs m)] α N) ≤ (5 * μ / 8) ^ 2 := by
            have hsp : weightedOrbitExpSum [(1, subsetVecs m)] α N =
                finProd (fun r : Fin m => 1 + truncatedExp (α r) N) +
                  (weightedOrbitExpSum [(1, subsetVecs m)] α N -
                    finProd (fun r : Fin m => 1 + truncatedExp (α r) N)) := by ring0
            rw [hsp]
            have hadd := normSq_add_le_sq_nonneg
              (rat_div_pos (Arithmetic.mul_pos_direct (by decide +kernel) hμ) (by decide +kernel)).le
              hμ4pos.le hProdUpper hSubClose
            have hsumEq : 3 * μ / 8 + μ / 4 = 5 * μ / 8 := by
              rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
                Fraction.Field.div_eq_mul_inv_direct]
              have hc : (3 : Rational) * (8 : Rational)⁻¹ + (4 : Rational)⁻¹ = 5 * (8 : Rational)⁻¹ := by
                decide +kernel
              have hre : ∀ a : Rational, 3 * a * (8 : Rational)⁻¹ + a * (4 : Rational)⁻¹ =
                  (3 * (8 : Rational)⁻¹ + (4 : Rational)⁻¹) * a := fun a => by ring0
              rw [hre, hc]; ring0
            rw [hsumEq] at hadd; exact hadd
          have hOrbitLower : μ ^ 2 ≤ normSq (weightedOrbitExpSum [(1, subsetVecs m)] α N) := hN_H N hN_H_le
          have hlt : (5 * μ / 8) ^ 2 < μ ^ 2 := by
            have h58 : 5 * μ / 8 < μ := by
              rw [Fraction.Field.div_eq_mul_inv_direct]
              have hre : 5 * μ * (8 : Rational)⁻¹ = (5 * (8 : Rational)⁻¹) * μ := by ring0
              have h1 : μ = 1 * μ := by ring0
              rw [hre]
              conv_rhs => rw [h1]
              exact Arithmetic.mul_lt_mul_of_pos_right_direct
                (by decide +kernel : (5 : Rational) * (8 : Rational)⁻¹ < 1) hμ
            have h58nn : 0 ≤ 5 * μ / 8 :=
              (rat_div_pos (Arithmetic.mul_pos_direct (by decide +kernel) hμ) (by decide +kernel)).le
            have hm1 := Arithmetic.mul_lt_mul_of_pos_right_direct h58 hμ
            have hm2 := rat_mul_le_mul_left_direct h58.le h58nn
            have hL : (5 * μ / 8) * (5 * μ / 8) = (5 * μ / 8) ^ 2 := by ring0
            have hR : μ * μ = μ ^ 2 := by ring0
            rw [hL] at hm2; rw [hR] at hm1
            exact rat_lt_of_le_of_lt hm2 hm1
          exact rat_not_lt_of_ge (hOrbitLower.trans hOrbitUpper) hlt

/-! ## Certified `Division.Prepared` bridge on `Pi.Polygon.named` and `Pi.Integral.named` -/

private def piPolygonGeometric : GeometricApproximation where
  sample := Polygon.sample
  errorScale := 4
  errorScale_nonneg := by decide +kernel
  later_close := Polygon.approximation.later_close
  centerBound := 16
  centerBound_nonneg := by decide +kernel
  sample_bounded := Polygon.sample_bounded

private def piPolygon_agrees_geometric :
    NamedEquivalent Polygon.named.name piPolygonGeometric.toApproximation.toNamed :=
  Sequence.Name.Equivalence.approximationEquivalent_toNamed
    (Sequence.Equivalence.approximationEquivalentOfSamplesEq
      Polygon.approximation piPolygonGeometric.toApproximation (fun _ => rfl))

public section

attribute [local irreducible] transcendencePiMarginSq in
/-- Certified `Division.Prepared` witness for `P(Pi.Polygon.named)` for every nonzero `P ∈ ℤ[X]`. -/
def prepared_poly_pi_polygon (P : List Int) (hP : ∃ k : Nat, coeff P k ≠ 0) :
    Division.Prepared (Horner.polynomialEval (toDenseGaussian P) Polygon.named) := by
  let poly := toDenseGaussian P
  let evalGeom := Evaluation.evaluate poly piPolygonGeometric
  let margin : Rational := transcendencePiMarginSq P / 16
  have hmarginPos : 0 < margin :=
    Field.div_pos_direct (transcendencePiMarginSq_pos P) (by decide +kernel)
  have hprepGeom : Division.Prepared (CoherentNamed.ofApproximation evalGeom.toApproximation) :=
    prepared_of_geometric_eventually_apart evalGeom margin hmarginPos (by
      obtain ⟨stage0, hstage0⟩ := eval_polygon_area_eventually_ge P hP
      refine ⟨stage0, ?_⟩
      intro stage hstage
      have h16 : 16 * margin = transcendencePiMarginSq P := by
        dsimp only [margin]
        rw [Fraction.Field.mul_comm]
        exact Fraction.Field.div_mul_cancel_of_ne _ 16 (by decide +kernel)
      rw [h16]
      change transcendencePiMarginSq P ≤ normSq ((toDenseGaussian P).eval (Polygon.sample stage))
      rw [eval_toDenseGaussian, Polygon.sample_eq_area]
      exact hstage0 stage hstage)
  exact Division.Prepared.transport hprepGeom
    (CoherentEvaluation.evaluate_agrees poly Polygon.named piPolygonGeometric piPolygon_agrees_geometric).symm

/-- Certified `Division.Prepared` witness for `P(Pi.Integral.named)` for every nonzero `P ∈ ℤ[X]`. -/
def prepared_poly_pi_integral (P : List Int) (hP : ∃ k : Nat, coeff P k ≠ 0) :
    Division.Prepared (Horner.polynomialEval (toDenseGaussian P) Integral.named) := by
  let poly := toDenseGaussian P
  have h1 := CoherentEvaluation.evaluate_agrees poly Polygon.named piPolygonGeometric piPolygon_agrees_geometric
  have h2 := CoherentEvaluation.evaluate_agrees poly Integral.named piPolygonGeometric
    (Comparison.polygon_equivalent_integral.symm.trans piPolygon_agrees_geometric)
  exact Division.Prepared.transport (prepared_poly_pi_polygon P hP) (h1.trans h2.symm)

end

end Purelib.NumberTheory.Transcendence.LindemannPi
