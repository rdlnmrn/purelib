module

public import Purelib.Approximation.Gaussian.Division.Prepared.Basic
public import Purelib.Approximation.Gaussian.Exponential.E
public import Purelib.Approximation.Gaussian.Exponential.Progressive.Range.Coherent
public import Purelib.Approximation.Gaussian.Exponential.Taylor.Basic
public import Purelib.Approximation.Gaussian.Geometric
public import Purelib.Approximation.Gaussian.Name.Basic
public import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Data.Rat.Fraction
public import Purelib.NumberTheory.Transcendence.HermiteDivisibility
public import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner
public import Purelib.Polynomial.Ascending.Integer.Basic
public import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Algebra.NatCast
import Purelib.Algebra.Ring.IntCast
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Equivalence.Sampling
import Purelib.Approximation.Gaussian.Process.Sampling
import Purelib.Approximation.Gaussian.Sequence.Equivalence
import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Gaussian.Scale
import Purelib.Data.Int.Arithmetic
import Purelib.Data.Nat.Factorial.Basic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Rounding.Floor
import Purelib.NumberTheory.Prime.Above
import Purelib.NumberTheory.Transcendence.Hermite
import Purelib.NumberTheory.Transcendence.PolynomialIntegralBound
import Purelib.NumberTheory.Transcendence.Preparation
import Purelib.NumberTheory.Transcendence.TruncatedExpBounds
import Purelib.Polynomial.Approximation.CoherentEvaluation
import Purelib.Polynomial.Approximation.Evaluation
import Purelib.Polynomial.Ascending.Gaussian.Arithmetic
import Purelib.Polynomial.Ascending.Gaussian.Basic
import Purelib.Polynomial.Ascending.Gaussian.Coefficient
import Purelib.Polynomial.Ascending.Gaussian.Evaluation
import Purelib.Polynomial.Ascending.Gaussian.Integral
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Quantitative transcendence of `e`

Proves Hermite's quantitative transcendence bound `|P(e)|² ≥ transcendenceEMarginSq P > 0`
for every nonzero ascending integer polynomial `P`, directly on finite `truncatedExp 1 N`
samples, and bridges it into productive `Division.Prepared` certificates on `E.factorial`,
`E.horner`, and `Progressive.Range.Coherent.exp (Named.exact 1)`.
-/

namespace Purelib.NumberTheory.Transcendence.TranscendenceE

open Purelib.Algebra
open Purelib.Algebra.Ring
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Division
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Exponential
open Purelib.Approximation.Gaussian.Exponential.Taylor.Basic (truncatedExp taylorTerm)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_antitone)
open Purelib.Approximation.Rational.Geometric.Search (firstQuarterBelow firstQuarterBelow_accurate)
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.RationalEmbedding (realPoint)
open Purelib.Data.Nat.Factorial.Basic (factorial factorial_zero factorial_succ factorial_pos)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.NumberTheory.Prime.Above
open Purelib.NumberTheory.Transcendence.Hermite
open Purelib.NumberTheory.Transcendence.HermiteDivisibility
open Purelib.NumberTheory.Transcendence.PolynomialIntegralBound
open Purelib.NumberTheory.Transcendence.Preparation
open Purelib.NumberTheory.Transcendence.TruncatedExpBounds
open Purelib.Polynomial.Approximation
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Polynomial.Ascending.Gaussian (CoefficientPolynomial)
open Purelib.Polynomial.Ascending.Gaussian
open Purelib.Polynomial.Ascending.Integer.Basic (eval eval_cons)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)

/-! ## Elementary helpers (axiom-free) -/

private theorem natCast_pos {n : Nat} (hn : 0 < n) : (0 : Rational) < (n : Rational) :=
  Fraction.Cast.Order.natCast_pos_direct hn

private theorem natCast_le {a b : Nat} (h : a ≤ b) : (a : Rational) ≤ (b : Rational) :=
  Fraction.Cast.Order.natCast_le_direct h

private theorem natCast_pow_rat (a : Nat) : ∀ n : Nat, ((a ^ n : Nat) : Rational) = (a : Rational) ^ n
  | 0 => rfl
  | n + 1 => by rw [Nat.pow_succ, NatCast.mul, natCast_pow_rat a n, pow_succ]

private theorem nat_le_two_pow : ∀ n : Nat, n ≤ 2 ^ n
  | 0 => by decide
  | n + 1 => by
      have ih := nat_le_two_pow n
      have hpos : 1 ≤ 2 ^ n := Nat.pow_pos (by decide : 0 < 2)
      rw [Nat.pow_succ]
      omega0

private theorem nat_pow_le_pow {a b : Nat} (h : a ≤ b) : ∀ n : Nat, a ^ n ≤ b ^ n
  | 0 => Nat.le_refl 1
  | n + 1 => by
      rw [Nat.pow_succ, Nat.pow_succ]
      exact Nat.mul_le_mul (nat_pow_le_pow h n) h

private theorem pow_mul_nat (a m : Nat) : ∀ n : Nat, (a ^ m) ^ n = a ^ (m * n)
  | 0 => by rw [Nat.mul_zero, Nat.pow_zero, Nat.pow_zero]
  | n + 1 => by
      rw [Nat.pow_succ, pow_mul_nat a m n, ← Nat.pow_add, Nat.mul_succ]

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

private theorem int_natAbs_mul (a b : Int) : (a * b).natAbs = a.natAbs * b.natAbs := by
  cases a with
  | ofNat m =>
      cases b with
      | ofNat n => rfl
      | negSucc n =>
          change (Int.negOfNat (m * (n + 1))).natAbs = m * (n + 1)
          cases m * (n + 1) with
          | zero => rfl
          | succ _ => rfl
  | negSucc m =>
      cases b with
      | ofNat n =>
          change (Int.negOfNat ((m + 1) * n)).natAbs = (m + 1) * n
          cases (m + 1) * n with
          | zero => rfl
          | succ _ => rfl
      | negSucc n => rfl

private theorem int_natAbs_neg (z : Int) : (-z).natAbs = z.natAbs := by
  cases z with
  | ofNat n => cases n <;> rfl
  | negSucc _ => rfl

private theorem realPoint_add (x y : Rational) : realPoint (x + y) = realPoint x + realPoint y := by
  apply Basic.Canonical.ext
  · rfl
  · change (0 : Rational) = 0 + 0; ring1

private theorem realPoint_sub (x y : Rational) : realPoint (x - y) = realPoint x - realPoint y := by
  apply Basic.Canonical.ext
  · rfl
  · change (0 : Rational) = 0 - 0; ring1

private theorem realPoint_mul (x y : Rational) : realPoint (x * y) = realPoint x * realPoint y := by
  apply Basic.Canonical.ext
  · change x * y = x * y - 0 * 0; ring1
  · change (0 : Rational) = x * 0 + 0 * y; ring1

private theorem realPoint_neg (x : Rational) : realPoint (-x) = -realPoint x := by
  apply Basic.Canonical.ext
  · rfl
  · change (0 : Rational) = -0; ring1

private theorem realPoint_natCast : ∀ n : Nat, realPoint (n : Rational) = (n : Canonical)
  | 0 => rfl
  | n + 1 => by
      rw [NatCast.add, NatCast.add, realPoint_add, realPoint_natCast n]
      rfl

private theorem realPoint_intCast (z : Int) : realPoint (z : Rational) = (z : Canonical) := by
  cases z with
  | ofNat n => exact realPoint_natCast n
  | negSucc n =>
      change realPoint (-((n + 1 : Nat) : Rational)) = -((n + 1 : Nat) : Canonical)
      rw [realPoint_neg, realPoint_natCast]

private theorem normSq_intCast (z : Int) : normSq (z : Canonical) = ((z.natAbs : Nat) : Rational) ^ 2 := by
  rw [← realPoint_intCast z, RationalEmbedding.normSq_realPoint]
  cases z with
  | ofNat n => rfl
  | negSucc n =>
      change (-((n + 1 : Nat) : Rational)) ^ 2 = ((n + 1 : Nat) : Rational) ^ 2
      ring1

private theorem normSq_pow (z : Canonical) : ∀ k : Nat, normSq (z ^ k) = (normSq z) ^ k
  | 0 => by rw [pow_zero, pow_zero, Norm.Basic.normSq_one]
  | k + 1 => by rw [pow_succ, pow_succ, Norm.Basic.normSq_mul, normSq_pow z k]

private theorem normSq_sub_le_sq_nonneg {u v : Canonical} {A B : Rational}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu : normSq u ≤ A ^ 2) (hv : normSq v ≤ B ^ 2) :
    normSq (u - v) ≤ (A + B) ^ 2 := by
  have hsub : u - v = u + (-v) := by ring1
  rw [hsub]
  have hv' : normSq (-v) ≤ B ^ 2 := by rw [Norm.Basic.normSq_neg]; exact hv
  exact normSq_add_le_sq_nonneg hA hB hu hv'

private theorem normSq_ge_of_sub_close {x y : Canonical} {A B : Rational}
    (_hA : 0 ≤ A) (hB : 0 ≤ B) (hBA : B ≤ A)
    (hx : A ^ 2 ≤ normSq x) (hdiff : normSq (x - y) ≤ B ^ 2) :
    (A - B) ^ 2 ≤ normSq y := by
  cases Basic.le_total ((A - B) ^ 2) (normSq y) with
  | inl hge => exact hge
  | inr hlt_le =>
      cases decEq (normSq y) ((A - B) ^ 2) with
      | isTrue heq => rw [heq]
      | isFalse hne =>
          exfalso
          have hlt : normSq y < (A - B) ^ 2 :=
            ⟨hlt_le, fun h1 => hne (Basic.le_antisymm _ _ hlt_le h1)⟩
          have hsplit : x = (x - y) + y := by ring1
          have hAB0 : 0 ≤ A - B := Arithmetic.sub_nonneg_direct hBA
          have hcomb := normSq_add_le_sq_nonneg hB hAB0 hdiff hlt.le
          have hsumEq : B + (A - B) = A := by ring1
          rw [← hsplit, hsumEq] at hcomb
          -- Strict version: if `normSq y < (A - B)^2`, we get `normSq x < A^2` when `B < A`!
          -- Wait: if `A = B`, then `(A - B)^2 = 0 ≤ normSq y`, contradicting `hlt`!
          cases decEq A B with
          | isTrue hAB =>
              subst hAB
              have h0 : (A - A) ^ 2 = 0 := by ring1
              rw [h0] at hlt
              exact (not_le_of_gt hlt) (Norm.Basic.normSq_nonneg y)
          | isFalse hABne =>
              have hABpos : 0 < A - B := ⟨hAB0, fun h1 => hABne (by
                have h0 := Basic.le_antisymm _ _ h1 hAB0
                have : A = B + (A - B) := by ring1
                rw [this, h0]; ring1)⟩
              -- Use weighted triangle inequality with `δ = B / (A - B)` if `B > 0`, or direct if `B = 0`!
              cases decEq B 0 with
              | isTrue hB0 =>
                  subst hB0
                  have hdiff0 : normSq (x - y) = 0 := by
                    have h0 : (0 : Rational) ^ 2 = 0 := by decide +kernel
                    rw [h0] at hdiff
                    exact Basic.le_antisymm _ _ hdiff (Norm.Basic.normSq_nonneg _)
                  have hxy : x = y := by
                    have h0 := Norm.Basic.normSq_eq_zero.mp hdiff0
                    calc x = (x - y) + y := by ring1
                      _ = 0 + y := by rw [h0]
                      _ = y := by ring1
                  rw [hxy] at hx
                  have hA0 : (A - 0) ^ 2 = A ^ 2 := by ring1
                  rw [hA0] at hlt
                  exact (not_le_of_gt hlt) hx
              | isFalse hBne =>
                  have hBpos : 0 < B := ⟨hB, fun h1 => hBne (Basic.le_antisymm _ _ h1 hB)⟩
                  let δ : Rational := (A - B) / B
                  have hδpos : 0 < δ := Field.div_pos_direct hABpos hBpos
                  have hw := normSq_add_le_weighted (x - y) y hδpos
                  rw [← hsplit] at hw
                  have hc1 : 0 < 1 + δ :=
                    Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide +kernel) hδpos.le
                  have hc2 : 0 < 1 + 1 / δ :=
                    Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide +kernel)
                      (Field.div_pos_direct (by decide +kernel) hδpos).le
                  have h1 := Arithmetic.mul_le_mul_of_nonneg_left_direct hdiff hc1.le
                  have h2 := Arithmetic.mul_lt_mul_of_pos_left_direct hc2 hlt
                  have hlt_rhs : normSq x < (1 + δ) * B ^ 2 + (1 + 1 / δ) * (A - B) ^ 2 :=
                    lt_of_le_of_lt
                      (hw.trans (Arithmetic.add_le_add_right_direct h1 _))
                      (Arithmetic.add_lt_add_left_direct h2 _)
                  have hδne : δ ≠ 0 := fun h => hδpos.2 (by rw [h])
                  have hδB : δ * B = A - B := by
                    change ((A - B) * B⁻¹) * B = A - B
                    have hmul : ((A - B) * B⁻¹) * B = (A - B) * (B⁻¹ * B) := by ring1
                    rw [hmul, Fraction.Field.inv_mul_cancel B hBne]
                    ring1
                  have hinvδAB : (1 / δ) * (A - B) = B := by
                    rw [← hδB]
                    change (1 * δ⁻¹) * (δ * B) = B
                    have hmul : (1 * δ⁻¹) * (δ * B) = (δ⁻¹ * δ) * B := by ring1
                    rw [hmul, Fraction.Field.inv_mul_cancel δ hδne]
                    ring1
                  have halg : (1 + δ) * B ^ 2 + (1 + 1 / δ) * (A - B) ^ 2 = A ^ 2 := by
                    have hsplit2 :
                        (1 + δ) * B ^ 2 + (1 + 1 / δ) * (A - B) ^ 2 =
                          B ^ 2 + (δ * B) * B + (A - B) ^ 2 + ((1 / δ) * (A - B)) * (A - B) := by
                      ring1
                    rw [hsplit2, hδB, hinvδAB]
                    ring1
                  rw [halg] at hlt_rhs
                  exact (not_le_of_gt hlt_rhs) hx

/-! ## Dense polynomial conversion & leading-zero factoring -/

public section

/-- Convert an ascending integer polynomial `P` into a canonical descending Gaussian polynomial. -/
@[expose] def toDenseGaussian (P : List Int) :
    Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial :=
  ⟨P.reverse.map fun c : Int => (c : Canonical)⟩

/-- Descending evaluation of `toDenseGaussian P` agrees identically with ascending integer evaluation. -/
theorem eval_toDenseGaussian (P : List Int) (z : Canonical) :
    (toDenseGaussian P).eval z = eval P z :=
  DensePolynomial.evalCoeffs_reverse_intCast P z

/-- Factor out leading zero powers of `X` from an ascending integer polynomial:
`P(X) = X^k * P₁(X)` where either `P₁ = []` or `coeff P₁ 0 ≠ 0`. -/
@[expose] def stripLeadingZeros : List Int → Nat × List Int
  | [] => (0, [])
  | Int.ofNat 0 :: rest =>
      let res := stripLeadingZeros rest
      (res.1 + 1, res.2)
  | c :: rest => (0, c :: rest)

end

public theorem eval_stripLeadingZeros (z : Canonical) :
    ∀ P : List Int,
      eval P z =
        z ^ (stripLeadingZeros P).1 *
          eval (stripLeadingZeros P).2 z
  | [] => by
      change (0 : Canonical) = 1 * 0
      ring1
  | Int.ofNat 0 :: rest => by
      change (0 : Canonical) + z * eval rest z =
        z ^ ((stripLeadingZeros rest).1 + 1) *
          eval (stripLeadingZeros rest).2 z
      rw [eval_stripLeadingZeros z rest, pow_succ]
      ring1
  | Int.ofNat (n + 1) :: rest => by
      change eval (Int.ofNat (n + 1) :: rest) z =
        1 * eval (Int.ofNat (n + 1) :: rest) z
      ring1
  | Int.negSucc n :: rest => by
      change eval (Int.negSucc n :: rest) z =
        1 * eval (Int.negSucc n :: rest) z
      ring1

public theorem stripLeadingZeros_const_ne_zero :
    ∀ P : List Int, (∃ k : Nat, coeff P k ≠ 0) → coeff (stripLeadingZeros P).2 0 ≠ 0
  | [], h => by
      obtain ⟨k, hk⟩ := h
      exact False.elim (hk rfl)
  | Int.ofNat 0 :: rest, h => by
      apply stripLeadingZeros_const_ne_zero rest
      obtain ⟨k, hk⟩ := h
      cases k with
      | zero => exact False.elim (hk rfl)
      | succ k => exact ⟨k, hk⟩
  | Int.ofNat (n + 1) :: _, _ => by
      intro h
      cases h
  | Int.negSucc n :: _, _ => by
      intro h
      cases h

/-! ## Hermite auxiliary polynomial `f(t) = t^(p-1) ∏_{r=1}^m (t - r)^p` -/

private def coeffAbsSum : List Int → Nat
  | [] => 0
  | c :: rest => c.natAbs + coeffAbsSum rest

private def shiftLinProd : Nat → List Int
  | 0 => [1]
  | j + 1 => imul (shiftLinProd j) [-((j + 1 : Nat) : Int), 1]

private def hermiteIntPoly (m p : Nat) : List Int :=
  ishift (p - 1) (ipow (shiftLinProd m) p)

private def hermiteIntSum (m p : Nat) : List Int :=
  intHermiteSum (hermiteIntPoly m p).length (hermiteIntPoly m p)

private def hermiteThreshold (P1 : List Int) : Nat :=
  let m := P1.length - 1
  let c0 := (coeff P1 0).natAbs
  let MP := coeffAbsSum P1
  let K := m ^ (m + 1)
  let Em := (2 * m + 3) * (m + 1) ^ (2 * m)
  let s := 2 * MP * m * Em * K + 2 * K * K
  max (max m c0) (2 * K + s + 1)

private def hermitePrime (P1 : List Int) : Nat :=
  (primeAbove (hermiteThreshold P1)).value

public section

/-- Explicit positive rational squared transcendence lower bound for `|P(e)|²`
for any ascending integer polynomial `P`. -/
def transcendenceEMarginSq (P : List Int) : Rational :=
  let P1 := (stripLeadingZeros P).2
  if P1.length ≤ 1 then
    (1 : Rational)
  else
    let m := P1.length - 1
    let p := hermitePrime P1
    let F0 : Nat := (coeff (hermiteIntSum m p) 0).natAbs + 1
    ((factorial (p - 1) : Rational) / ((8 * F0 : Nat) : Rational)) ^ 2

/-- `transcendenceEMarginSq P` is strictly positive for every `P : List Int`. -/
theorem transcendenceEMarginSq_pos (P : List Int) :
    (0 : Rational) < transcendenceEMarginSq P := by
  unfold transcendenceEMarginSq
  cases Nat.decLe (stripLeadingZeros P).2.length 1 with
  | isTrue h =>
      rw [ite_eq_left h]
      decide +kernel
  | isFalse h =>
      rw [ite_eq_right h]
      apply Arithmetic.pow_pos_direct
      apply Field.div_pos_direct
      · exact natCast_pos (factorial_pos _)
      · exact natCast_pos (Nat.mul_pos (by decide : 0 < 8) (Nat.zero_lt_succ _))

end

/-! ## Divisibility of `∑ c_j F_int(j)` -/

private theorem coeff_imul_zero (p q : List Int) : coeff (imul p q) 0 = coeff p 0 * coeff q 0 := by
  cases p with
  | nil =>
      change (0 : Int) = 0 * coeff q 0
      ring1
  | cons a rest =>
      change coeff (iadd (iscale a q) (0 :: imul rest q)) 0 = a * coeff q 0
      rw [coeff_iadd, coeff_iscale]
      change a * coeff q 0 + 0 = a * coeff q 0
      ring1

private theorem int_negOfNat_eq (k : Nat) : Int.negOfNat k = -((k : Int)) := by
  cases k with
  | zero => rfl
  | succ k => rfl

private theorem int_pow_zero (a : Int) : Int.pow a 0 = 1 := by
  cases a with
  | ofNat _ => rfl
  | negSucc _ => rfl

private theorem int_pow_succ (a : Int) (n : Nat) : Int.pow a (n + 1) = Int.pow a n * a := by
  cases a with
  | ofNat m => rfl
  | negSucc m =>
      have hneg : Int.negSucc m = -(((m + 1 : Nat) : Int)) := rfl
      change (if (n + 1) % 2 = 0 then Int.ofNat ((m + 1) ^ (n + 1)) else Int.negOfNat ((m + 1) ^ (n + 1))) =
        (if n % 2 = 0 then Int.ofNat ((m + 1) ^ n) else Int.negOfNat ((m + 1) ^ n)) * Int.negSucc m
      have hpow : (((m + 1) ^ (n + 1) : Nat) : Int) = (((m + 1) ^ n : Nat) : Int) * ((m + 1 : Nat) : Int) := rfl
      cases Nat.decEq (n % 2) 0 with
      | isTrue h0 =>
          have h1 : ¬ ((n + 1) % 2 = 0) := by omega0
          rw [ite_eq_right h1, ite_eq_left h0, int_negOfNat_eq, hneg]
          change -((((m + 1) ^ (n + 1) : Nat) : Int)) = (((m + 1) ^ n : Nat) : Int) * -((m + 1 : Nat) : Int)
          rw [hpow]
          ring1
      | isFalse h0 =>
          have h1 : (n + 1) % 2 = 0 := by omega0
          rw [ite_eq_left h1, ite_eq_right h0, int_negOfNat_eq, hneg]
          change (((m + 1) ^ (n + 1) : Nat) : Int) = -((((m + 1) ^ n : Nat) : Int)) * -((m + 1 : Nat) : Int)
          rw [hpow]
          ring1

private theorem coeff_ipow_zero (p : List Int) :
    ∀ n : Nat, coeff (ipow p n) 0 = Int.pow (coeff p 0) n
  | 0 => (int_pow_zero (coeff p 0)).symm
  | n + 1 => by
      change coeff (imul (ipow p n) p) 0 = Int.pow (coeff p 0) (n + 1)
      rw [coeff_imul_zero, coeff_ipow_zero p n, int_pow_succ]

private theorem coeff_shiftLinProd_zero_natAbs :
    ∀ m : Nat, (coeff (shiftLinProd m) 0).natAbs = factorial m
  | 0 => rfl
  | m + 1 => by
      change (coeff (imul (shiftLinProd m) [-((m + 1 : Nat) : Int), 1]) 0).natAbs =
        factorial (m + 1)
      rw [coeff_imul_zero, int_natAbs_mul, coeff_shiftLinProd_zero_natAbs m]
      change factorial m * (-((m + 1 : Nat) : Int)).natAbs = factorial m * (m + 1)
      rw [int_natAbs_neg]
      rfl

private theorem coeffEq_imul_congr {p1 p2 q1 q2 : List Int}
    (hp : CoeffEq p1 p2) (hq : CoeffEq q1 q2) : CoeffEq (imul p1 q1) (imul p2 q2) :=
  imul_congr hp hq

private theorem coeffEq_imul_comm (p q : List Int) : CoeffEq (imul p q) (imul q p) :=
  imul_comm p q

private theorem coeffEq_imul_assoc (p q r : List Int) :
    CoeffEq (imul (imul p q) r) (imul p (imul q r)) :=
  imul_assoc p q r

private theorem coeffEq_ipow_congr {p q : List Int} (hpq : CoeffEq p q) :
    ∀ n : Nat, CoeffEq (ipow p n) (ipow q n)
  | 0 => fun _ => rfl
  | n + 1 => coeffEq_imul_congr (coeffEq_ipow_congr hpq n) hpq

private theorem coeffEq_ipow_mul (p q : List Int) :
    ∀ n : Nat, CoeffEq (ipow (imul p q) n) (imul (ipow p n) (ipow q n))
  | 0 => by
      intro k
      cases k with
      | zero => rfl
      | succ k => rfl
  | n + 1 => by
      intro k
      change coeff (imul (ipow (imul p q) n) (imul p q)) k =
        coeff (imul (imul (ipow p n) p) (imul (ipow q n) q)) k
      have ih := coeffEq_ipow_mul p q n
      have h1 : coeff (imul (ipow (imul p q) n) (imul p q)) k =
          coeff (imul (imul (ipow p n) (ipow q n)) (imul p q)) k :=
        imul_congr ih (fun _ => rfl) k
      rw [h1]
      have h2 := imul_assoc (ipow p n) (ipow q n) (imul p q) k
      have h3 : CoeffEq (imul (ipow q n) (imul p q)) (imul p (imul (ipow q n) q)) := by
        intro d
        calc coeff (imul (ipow q n) (imul p q)) d
            = coeff (imul (imul (ipow q n) p) q) d := (imul_assoc _ _ _ d).symm
          _ = coeff (imul (imul p (ipow q n)) q) d :=
                imul_congr (imul_comm _ _) (fun _ => rfl) d
          _ = coeff (imul p (imul (ipow q n) q)) d := imul_assoc _ _ _ d
      calc coeff (imul (imul (ipow p n) (ipow q n)) (imul p q)) k
          = coeff (imul (ipow p n) (imul (ipow q n) (imul p q))) k := h2
        _ = coeff (imul (ipow p n) (imul p (imul (ipow q n) q))) k :=
              imul_congr (fun _ => rfl) h3 k
        _ = coeff (imul (imul (ipow p n) p) (imul (ipow q n) q)) k :=
              (imul_assoc _ _ _ k).symm

private theorem coeffEq_ishift_eq_imul (n : Nat) (p : List Int) :
    CoeffEq (ishift n p) (imul (ishift n [1]) p) := by
  intro k
  rw [coeff_ishift]
  have h1 : ∀ m : Nat, CoeffEq (ishift m p) (imul (ishift m [1]) p) := by
    intro m
    induction m with
    | zero =>
        intro d
        change coeff p d = coeff (iadd (iscale 1 p) (0 :: [])) d
        rw [coeff_iadd, coeff_iscale]
        cases d with
        | zero => change coeff p 0 = 1 * coeff p 0 + 0; ring1
        | succ d => change coeff p (d + 1) = 1 * coeff p (d + 1) + 0; ring1
    | succ m ihm =>
        intro d
        change coeff (0 :: ishift m p) d =
          coeff (iadd (iscale 0 p) (0 :: imul (ishift m [1]) p)) d
        rw [coeff_iadd, coeff_iscale]
        have h0 : (0 : Int) * coeff p d = 0 := by ring1
        rw [h0]
        cases d with
        | zero => change (0 : Int) = 0 + 0; ring1
        | succ d =>
            change coeff (ishift m p) d = 0 + coeff (imul (ishift m [1]) p) d
            rw [ihm d]
            ring1
  rw [← coeff_ishift]
  exact h1 n k

private theorem shiftLinProd_factor :
    ∀ (m j : Nat), 1 ≤ j → j ≤ m →
      ∃ g : List Int, CoeffEq (shiftLinProd m) (imul [-((j : Int)), 1] g)
  | 0, j, h1, hm => False.elim (by omega0)
  | m + 1, j, h1, hm => by
      cases decEq j (m + 1) with
      | isTrue heq =>
          subst heq
          refine ⟨shiftLinProd m, ?_⟩
          exact coeffEq_imul_comm (shiftLinProd m) [-((m + 1 : Nat) : Int), 1]
      | isFalse hne =>
          have hjm : j ≤ m := by omega0
          obtain ⟨g, hg⟩ := shiftLinProd_factor m j h1 hjm
          refine ⟨imul g [-((m + 1 : Nat) : Int), 1], ?_⟩
          intro k
          change coeff (imul (shiftLinProd m) [-((m + 1 : Nat) : Int), 1]) k = _
          rw [coeffEq_imul_congr hg (fun _ => rfl) k, coeffEq_imul_assoc]

private theorem coeffEq_intHermiteSum {p q : List Int} (hpq : CoeffEq p q) :
    ∀ n : Nat, CoeffEq (intHermiteSum n p) (intHermiteSum n q)
  | 0 => hpq
  | n + 1 => by
      intro k
      change coeff (iadd (iterDeriv (n + 1) p) (intHermiteSum n p)) k =
        coeff (iadd (iterDeriv (n + 1) q) (intHermiteSum n q)) k
      rw [coeff_iadd, coeff_iadd, coeff_iterDeriv, coeff_iterDeriv,
        hpq (k + (n + 1)), coeffEq_intHermiteSum hpq n k]

private theorem eval_int_coeffEq {p q : List Int} (hpq : CoeffEq p q) (x : Int) :
    eval p x =
      eval q x := by
  have haux : ∀ (l : List Int), (∀ k, coeff l k = 0) →
      eval l x = 0 := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a rest ih =>
        intro h0
        have ha : a = 0 := h0 0
        rw [eval_cons, ha,
          ih (fun k => h0 (k + 1))]
        ring1
  have hev : ∀ (a b : List Int), CoeffEq a b →
      eval a x =
        eval b x := by
    intro a
    induction a with
    | nil =>
        intro b hab
        exact (haux b (fun k => (hab k).symm)).symm
    | cons c rest ih =>
        intro b hab
        cases b with
        | nil => exact haux (c :: rest) hab
        | cons d rest2 =>
            have hcd : c = d := hab 0
            rw [eval_cons,
              eval_cons,
              hcd, ih rest2 (fun k => hab (k + 1))]
  exact hev p q hpq

private theorem eval_int_iadd (p q : List Int) (x : Int) :
    eval (iadd p q) x =
      eval p x +
        eval q x := by
  induction p generalizing q with
  | nil =>
      change eval q x =
        0 + eval q x
      ring1
  | cons a rest ih =>
      cases q with
      | nil =>
          change eval (a :: rest) x =
            eval (a :: rest) x + 0
          ring1
      | cons b rest2 =>
          change (a + b) + x * eval (iadd rest rest2) x =
            (a + x * eval rest x) +
              (b + x * eval rest2 x)
          rw [ih rest2]
          ring1

private theorem eval_int_iscale (c : Int) (p : List Int) (x : Int) :
    eval (iscale c p) x =
      c * eval p x := by
  induction p with
  | nil => change (0 : Int) = c * 0; ring1
  | cons a rest ih =>
      change c * a + x * eval (iscale c rest) x =
        c * (a + x * eval rest x)
      rw [ih]
      ring1

private theorem eval_int_imul (p q : List Int) (x : Int) :
    eval (imul p q) x =
      eval p x *
        eval q x := by
  induction p with
  | nil => change (0 : Int) = 0 * _; ring1
  | cons a rest ih =>
      change eval (iadd (iscale a q) (0 :: imul rest q)) x =
        (a + x * eval rest x) *
          eval q x
      rw [eval_int_iadd, eval_int_iscale]
      change a * eval q x +
          (0 + x * eval (imul rest q) x) = _
      rw [ih]
      ring1

private theorem hermiteIntSum_eval_zero_decomp (m p : Nat) (hp : 1 ≤ p) :
    ∃ rest : Int,
      eval (hermiteIntSum m p) 0 =
        (factorial (p - 1) : Int) * (Int.pow (coeff (shiftLinProd m) 0) p + (p : Int) * rest) := by
  have hev0 : ∀ l : List Int, eval l 0 = coeff l 0 := by
    intro l
    cases l with
    | nil => rfl
    | cons c rest =>
        change c + 0 * eval rest 0 = c
        ring1
  rw [hev0]
  unfold hermiteIntSum hermiteIntPoly
  have hlen : p - 1 ≤ (ishift (p - 1) (ipow (shiftLinProd m) p)).length := by
    change p - 1 ≤ (List.replicate (p - 1) (0 : Int) ++ ipow (shiftLinProd m) p).length
    rw [List.length_append, List.length_replicate]
    exact Nat.le_add_right (p - 1) _
  obtain ⟨rest, hrest⟩ := intHermiteSum_ishift_zero_decomp p hp (ipow (shiftLinProd m) p)
    (ishift (p - 1) (ipow (shiftLinProd m) p)).length hlen
  refine ⟨rest, ?_⟩
  rw [hrest, coeff_ipow_zero]

private theorem hermiteIntSum_eval_pos_dvd (m p j : Nat) (hp : 1 ≤ p) (h1 : 1 ≤ j) (hjm : j ≤ m) :
    ∃ q : Int,
      eval (hermiteIntSum m p) (j : Int) =
        (factorial (p - 1) : Int) * ((p : Int) * q) := by
  obtain ⟨g, hg⟩ := shiftLinProd_factor m j h1 hjm
  let lin : List Int := [-((j : Int)), 1]
  have hfac : CoeffEq (hermiteIntPoly m p)
      (imul (ipow lin p) (imul (ishift (p - 1) [1]) (ipow g p))) := by
    intro k
    unfold hermiteIntPoly
    rw [coeffEq_ishift_eq_imul (p - 1) (ipow (shiftLinProd m) p) k,
      coeffEq_imul_congr (fun _ => rfl) (coeffEq_ipow_congr hg p) k,
      coeffEq_imul_congr (fun _ => rfl) (coeffEq_ipow_mul lin g p) k]
    calc coeff (imul (ishift (p - 1) [1]) (imul (ipow lin p) (ipow g p))) k
        = coeff (imul (imul (ishift (p - 1) [1]) (ipow lin p)) (ipow g p)) k :=
            (coeffEq_imul_assoc _ _ _ k).symm
      _ = coeff (imul (imul (ipow lin p) (ishift (p - 1) [1])) (ipow g p)) k :=
            coeffEq_imul_congr (coeffEq_imul_comm _ _) (fun _ => rfl) k
      _ = coeff (imul (ipow lin p) (imul (ishift (p - 1) [1]) (ipow g p))) k :=
            coeffEq_imul_assoc _ _ _ k
  have hsumEq := coeffEq_intHermiteSum hfac (hermiteIntPoly m p).length
  obtain ⟨W, R, hWR⟩ := intHermiteSum_ipow_mul_decomp lin
    (imul (ishift (p - 1) [1]) (ipow g p)) p (hermiteIntPoly m p).length
  have heq : CoeffEq (hermiteIntSum m p) (iadd (iscale (factorial p : Int) W) (imul lin R)) :=
    fun k => (hsumEq k).trans (hWR k)
  refine ⟨eval W (j : Int), ?_⟩
  rw [eval_int_coeffEq heq (j : Int), eval_int_iadd, eval_int_iscale, eval_int_imul]
  have hlin0 : eval lin (j : Int) = 0 := by
    change -((j : Int)) + (j : Int) * (1 + (j : Int) * 0) = 0
    ring1
  rw [hlin0]
  have hfacP : (factorial p : Int) = (factorial (p - 1) : Int) * (p : Int) := by
    have hp1 : p = (p - 1) + 1 := by omega0
    conv_lhs => rw [hp1, factorial_succ]
    rw [Int.natCast_mul]
    rw [← hp1]
  rw [hfacP]
  ring1

private def evalWeightedInt (F : List Int) : Nat → List Int → Int
  | _, [] => 0
  | j, c :: rest =>
      c * eval F (j : Int) +
        evalWeightedInt F (j + 1) rest

private theorem evalWeightedInt_tail_dvd (m p : Nat) (hp : 1 ≤ p) :
    ∀ (j : Nat) (cs : List Int), 1 ≤ j → j + cs.length ≤ m + 1 →
      ∃ q : Int, evalWeightedInt (hermiteIntSum m p) j cs =
        (factorial (p - 1) : Int) * ((p : Int) * q)
  | _, [], _, _ => ⟨0, by change (0 : Int) = _ * (_ * 0); ring1⟩
  | j, c :: rest, hj1, hlen => by
      have hjm : j ≤ m := by
        change j + (rest.length + 1) ≤ m + 1 at hlen
        omega0
      obtain ⟨q1, hq1⟩ := hermiteIntSum_eval_pos_dvd m p j hp hj1 hjm
      obtain ⟨q2, hq2⟩ := evalWeightedInt_tail_dvd m p hp (j + 1) rest (by omega0) (by
        change j + (rest.length + 1) ≤ m + 1 at hlen
        omega0)
      refine ⟨c * q1 + q2, ?_⟩
      change c * eval (hermiteIntSum m p) (j : Int) +
          evalWeightedInt (hermiteIntSum m p) (j + 1) rest = _
      rw [hq1, hq2]
      ring1

private theorem evalWeightedInt_nonzero_and_div (P1 : List Int) (hc0 : coeff P1 0 ≠ 0)
    (hdeg : 2 ≤ P1.length) :
    let m := P1.length - 1
    let p := hermitePrime P1
    ∃ Z : Int,
      evalWeightedInt (hermiteIntSum m p) 0 P1 = (factorial (p - 1) : Int) * Z ∧
      1 ≤ Z.natAbs := by
  intro m p
  cases P1 with
  | nil => exact False.elim (by change 2 ≤ 0 at hdeg; omega0)
  | cons c0 rest =>
      have hmEq : m = rest.length := by
        change (rest.length + 1) - 1 = rest.length
        omega0
      have hprime := (primeAbove (hermiteThreshold (c0 :: rest))).prime
      have hgt := (primeAbove (hermiteThreshold (c0 :: rest))).above
      have hpGe2 : 2 ≤ p := hprime.two_le
      have hp1 : 1 ≤ p := Nat.le_trans (by decide : 1 ≤ 2) hpGe2
      have hmLtP : m < p := by
        have h1 : m ≤ hermiteThreshold (c0 :: rest) :=
          Nat.le_trans (nat_le_max_left m _) (nat_le_max_left _ _)
        exact Nat.lt_of_le_of_lt h1 hgt
      have hc0LtP : c0.natAbs < p := by
        have h1 : c0.natAbs ≤ hermiteThreshold (c0 :: rest) :=
          Nat.le_trans (nat_le_max_right m c0.natAbs) (nat_le_max_left _ _)
        exact Nat.lt_of_le_of_lt h1 hgt
      obtain ⟨rest0, hrest0⟩ := hermiteIntSum_eval_zero_decomp m p hp1
      obtain ⟨qtail, hqtail⟩ := evalWeightedInt_tail_dvd m p hp1 1 rest (Nat.le_refl 1) (by omega0)
      let h0 : Int := Int.pow (coeff (shiftLinProd m) 0) p
      let Z : Int := c0 * h0 + (p : Int) * (c0 * rest0 + qtail)
      refine ⟨Z, ?_, ?_⟩
      · change c0 * eval (hermiteIntSum m p) 0 +
            evalWeightedInt (hermiteIntSum m p) 1 rest = _
        rw [hrest0, hqtail]
        dsimp only [Z, h0]
        ring1
      · apply one_le_natAbs_of_not_dvd (p := p)
        intro hdiv
        have hdivLead : (p : Int) ∣ c0 * h0 := by
          obtain ⟨k, hk⟩ := hdiv
          refine ⟨k - (c0 * rest0 + qtail), ?_⟩
          have hsub : c0 * h0 = Z - (p : Int) * (c0 * rest0 + qtail) := by dsimp only [Z]; ring1
          rw [hsub, hk]
          ring1
        have hnotC0 : ¬ ((p : Int) ∣ c0) := prime_not_dvd_int_of_natAbs_lt hprime hc0 hc0LtP
        have hnotBase : ¬ ((p : Int) ∣ coeff (shiftLinProd m) 0) := by
          intro hd
          have hnat : p ∣ (coeff (shiftLinProd m) 0).natAbs := by
            obtain ⟨k, hk⟩ := hd
            refine ⟨k.natAbs, ?_⟩
            rw [hk, int_natAbs_mul]
            rfl
          rw [coeff_shiftLinProd_zero_natAbs m] at hnat
          exact prime_not_dvd_factorial hprime hmLtP hnat
        have hnotH0 : ¬ ((p : Int) ∣ h0) := prime_not_dvd_int_pow hprime hnotBase p
        exact prime_not_dvd_int_mul hprime hnotC0 hnotH0 hdivLead

/-! ## Quantitative Hermite integral bound -/

private theorem eval_toGaussian_int (p : List Int) (z : Canonical) :
    Evaluation.eval (toGaussian p) z = eval p z := by
  induction p with
  | nil => rfl
  | cons a rest ih =>
      change (a : Canonical) + z * Evaluation.eval (toGaussian rest) z =
        (a : Canonical) + z * eval rest z
      rw [ih]

private theorem eval_toGaussian_int_at_int (p : List Int) (x : Int) :
    Evaluation.eval (toGaussian p) (x : Canonical) =
      ((eval p x : Int) : Canonical) := by
  rw [eval_toGaussian_int]
  induction p with
  | nil => rfl
  | cons a rest ih =>
      change (a : Canonical) + (x : Canonical) * eval rest (x : Canonical) =
        ((a + x * eval rest x : Int) : Canonical)
      rw [ih, IntCast.add, IntCast.intCast_mul]

private theorem eval_hermitePoly_bound {m p : Nat} (hp : 1 ≤ p) (hm : 1 ≤ m) {t : Rational}
    (ht0 : 0 ≤ t) (htm : t ≤ (m : Rational)) :
    normSq (Evaluation.eval (toGaussian (hermiteIntPoly m p)) (realPoint t)) ≤
      (((m ^ (m + 1) : Nat) : Rational) ^ p) ^ 2 := by
  rw [eval_toGaussian_int]
  have hevShift : ∀ (k : Nat) (g : List Int),
      eval (ishift k g) (realPoint t) =
        (realPoint t) ^ k * eval g (realPoint t) := by
    intro k g
    induction k with
    | zero =>
        change eval g (realPoint t) =
          1 * eval g (realPoint t)
        ring1
    | succ k ih =>
        change (0 : Canonical) + realPoint t *
            eval (ishift k g) (realPoint t) = _
        rw [ih, pow_succ]
        ring1
  have hevMul : ∀ (a b : List Int),
      eval (imul a b) (realPoint t) =
        eval a (realPoint t) *
          eval b (realPoint t) := by
    intro a b
    rw [← eval_toGaussian_int, ← eval_toGaussian_int, ← eval_toGaussian_int]
    have hmul : Coefficient.CoefficientwiseEqual (toGaussian (imul a b))
        (Arithmetic.mul (toGaussian a) (toGaussian b)) := by
      have hiadd : ∀ u v : List Int,
          Coefficient.CoefficientwiseEqual (toGaussian (iadd u v))
            (Arithmetic.add (toGaussian u) (toGaussian v)) := by
        intro u v d
        rw [Arithmetic.coefficient_add, coeff_toGaussian, coeff_toGaussian, coeff_toGaussian,
          coeff_iadd, IntCast.add]
      have hiscale : ∀ (c : Int) (u : List Int),
          Coefficient.CoefficientwiseEqual (toGaussian (iscale c u))
            (Arithmetic.scale (c : Canonical) (toGaussian u)) := by
        intro c u d
        rw [Arithmetic.coefficient_scale, coeff_toGaussian, coeff_toGaussian,
          coeff_iscale, IntCast.intCast_mul]
      induction a with
      | nil => intro _; rfl
      | cons c rest ih =>
          intro d
          change Coefficient.coefficient (toGaussian (iadd (iscale c b) (0 :: imul rest b))) d =
            Coefficient.coefficient
              (Arithmetic.add (Arithmetic.scale (c : Canonical) (toGaussian b))
                (Arithmetic.shift (Arithmetic.mul (toGaussian rest) (toGaussian b)))) d
          rw [hiadd _ _ d, Arithmetic.coefficient_add, Arithmetic.coefficient_add, hiscale c b d]
          congr 1
          cases d with
          | zero => rfl
          | succ d => exact ih d
    rw [Evaluation.eval_eq_of_coefficientwise hmul, Evaluation.eval_mul]
  have hevPow : ∀ (g : List Int) (k : Nat),
      eval (ipow g k) (realPoint t) =
        (eval g (realPoint t)) ^ k := by
    intro g k
    induction k with
    | zero =>
        change (1 : Canonical) + realPoint t * 0 = 1
        ring1
    | succ k ih =>
        change eval (imul (ipow g k) g) (realPoint t) = _
        rw [hevMul, ih, pow_succ]
  unfold hermiteIntPoly
  rw [hevShift, hevPow, Norm.Basic.normSq_mul, normSq_pow, normSq_pow, RationalEmbedding.normSq_realPoint]
  have ht2 : t ^ 2 ≤ (m : Rational) ^ 2 := Arithmetic.pow_le_pow_direct ht0 htm 2
  have htPow : (t ^ 2) ^ (p - 1) ≤ ((m : Rational) ^ 2) ^ (p - 1) :=
    Arithmetic.pow_le_pow_direct (Arithmetic.sq_nonneg_direct t) ht2 (p - 1)
  have hshiftBound : ∀ k : Nat, k ≤ m →
      normSq (eval (shiftLinProd k) (realPoint t)) ≤
        (((m ^ k : Nat) : Rational)) ^ 2 := by
    intro k
    induction k with
    | zero =>
        intro _
        change normSq ((1 : Canonical) + realPoint t * 0) ≤ (((1 : Nat) : Rational)) ^ 2
        have h1 : (1 : Canonical) + realPoint t * 0 = 1 := by ring1
        rw [h1, Norm.Basic.normSq_one]
        decide +kernel
    | succ k ih =>
        intro hk
        change normSq (eval
            (imul (shiftLinProd k) [-((k + 1 : Nat) : Int), 1]) (realPoint t)) ≤ _
        rw [hevMul, Norm.Basic.normSq_mul]
        have hlin : normSq (eval
            [-((k + 1 : Nat) : Int), 1] (realPoint t)) ≤ (m : Rational) ^ 2 := by
          have hev : eval [-((k + 1 : Nat) : Int), 1] (realPoint t) =
              realPoint (t - ((k + 1 : Nat) : Rational)) := by
            change ((-((k + 1 : Nat) : Int) : Int) : Canonical) + realPoint t * (1 + realPoint t * 0) = _
            rw [← realPoint_intCast (-((k + 1 : Nat) : Int))]
            have hneg : ((-((k + 1 : Nat) : Int) : Int) : Rational) = -((k + 1 : Nat) : Rational) := rfl
            rw [hneg]
            apply Basic.Canonical.ext
            · change -((k + 1 : Nat) : Rational) + (t * (1 + (t * 0 - 0 * 0)) - 0 * _) =
                t - ((k + 1 : Nat) : Rational)
              ring1
            · change (0 : Rational) + (t * (0 + (t * 0 + 0 * 0)) + 0 * _) = 0
              ring1
          rw [hev, RationalEmbedding.normSq_realPoint]
          have hlo : -((m : Rational)) ≤ t - ((k + 1 : Nat) : Rational) := by
            have hk1m : ((k + 1 : Nat) : Rational) ≤ (m : Rational) := natCast_le hk
            have hneg := Arithmetic.neg_le_neg_direct hk1m
            have hadd := Arithmetic.add_le_add_direct ht0 hneg
            have hL : (0 : Rational) + -((m : Rational)) = -((m : Rational)) := by ring1
            have hR : t + -((k + 1 : Nat) : Rational) = t - ((k + 1 : Nat) : Rational) := by ring1
            rw [hL, hR] at hadd
            exact hadd
          have hhi : t - ((k + 1 : Nat) : Rational) ≤ (m : Rational) := by
            have hsub := Arithmetic.sub_le_sub_left_direct (natCast_le (Nat.zero_le (k + 1))) t
            have h0 : t - ((0 : Nat) : Rational) = t := by
              change t - 0 = t
              ring1
            rw [h0] at hsub
            exact hsub.trans htm
          cases Basic.le_total (0 : Rational) (t - ((k + 1 : Nat) : Rational)) with
          | inl hnn => exact Arithmetic.pow_le_pow_direct hnn hhi 2
          | inr hnp =>
              have hneg0 : 0 ≤ -(t - ((k + 1 : Nat) : Rational)) := by
                have h := Arithmetic.neg_le_neg_direct hnp
                have h0 : -(0 : Rational) = 0 := by decide +kernel
                rw [h0] at h; exact h
              have hnegLe : -(t - ((k + 1 : Nat) : Rational)) ≤ (m : Rational) := by
                have h := Arithmetic.neg_le_neg_direct hlo
                have hm2 : -(-((m : Rational))) = (m : Rational) := by ring1
                rw [hm2] at h; exact h
              have hsq := Arithmetic.pow_le_pow_direct hneg0 hnegLe 2
              have heq : (-(t - ((k + 1 : Nat) : Rational))) ^ 2 = (t - ((k + 1 : Nat) : Rational)) ^ 2 := by ring1
              rw [heq] at hsq
              exact hsq
        have hmul := Arithmetic.mul_le_mul_direct (ih (Nat.le_trans (Nat.le_succ k) hk)) hlin
          (Norm.Basic.normSq_nonneg _) (Arithmetic.sq_nonneg_direct _)
        have hrhs : (((m ^ k : Nat) : Rational)) ^ 2 * (m : Rational) ^ 2 =
            (((m ^ (k + 1) : Nat) : Rational)) ^ 2 := by
          rw [Nat.pow_succ, NatCast.mul]
          ring1
        rw [hrhs] at hmul
        exact hmul
  have hprodPow := Arithmetic.pow_le_pow_direct (Norm.Basic.normSq_nonneg _)
    (hshiftBound m (Nat.le_refl m)) p
  have hmul := Arithmetic.mul_le_mul_direct htPow hprodPow
    (Arithmetic.pow_nonneg_direct (Norm.Basic.normSq_nonneg _) p)
    (Arithmetic.pow_nonneg_direct (Arithmetic.sq_nonneg_direct _) (p - 1))
  have h1leM : (1 : Rational) ≤ (m : Rational) ^ 2 := by
    have h1 := Arithmetic.pow_le_pow_direct (by decide +kernel : (0 : Rational) ≤ 1) (natCast_le hm) 2
    have h12 : (1 : Rational) ^ 2 = 1 := by decide +kernel
    rw [h12] at h1
    exact h1
  have hmp1 : ((m : Rational) ^ 2) ^ (p - 1) ≤ ((m : Rational) ^ 2) ^ p := by
    have hp1 : p = (p - 1) + 1 := by omega0
    conv_rhs => rw [hp1, pow_succ]
    have hmul1 := Arithmetic.mul_le_mul_of_nonneg_left_direct h1leM
      (Arithmetic.pow_nonneg_direct (Arithmetic.sq_nonneg_direct (m : Rational)) (p - 1))
    calc ((m : Rational) ^ 2) ^ (p - 1) = ((m : Rational) ^ 2) ^ (p - 1) * 1 := by ring1
      _ ≤ ((m : Rational) ^ 2) ^ (p - 1) * (m : Rational) ^ 2 := hmul1
  have hstep2 := Arithmetic.mul_le_mul_of_nonneg_right_direct hmp1
    (Arithmetic.pow_nonneg_direct (Arithmetic.sq_nonneg_direct ((m ^ m : Nat) : Rational)) p)
  have hsqPow : ∀ (R : Rational) (k : Nat), (R ^ 2) ^ k = (R ^ k) ^ 2 := by
    intro R k
    induction k with
    | zero => rw [pow_zero, pow_zero]; decide +kernel
    | succ k ihk => rw [pow_succ (R ^ 2) k, pow_succ R k, ihk]; ring1
  have hcombine : ((m : Rational) ^ 2) ^ p * ((((m ^ m : Nat) : Rational)) ^ 2) ^ p =
      ((((m ^ (m + 1) : Nat) : Rational)) ^ p) ^ 2 := by
    rw [hsqPow (m : Rational) p, hsqPow ((m ^ m : Nat) : Rational) p]
    have hmulP : ∀ (A B : Rational) (k : Nat), A ^ k * B ^ k = (A * B) ^ k := by
      intro A B k
      induction k with
      | zero => rw [pow_zero, pow_zero, pow_zero]; ring1
      | succ k ihk => rw [pow_succ, pow_succ, pow_succ]; calc
          (A ^ k * A) * (B ^ k * B) = (A ^ k * B ^ k) * (A * B) := by ring1
          _ = (A * B) ^ k * (A * B) := by rw [ihk]
    have hsqMul : ((m : Rational) ^ p) ^ 2 * (((m ^ m : Nat) : Rational) ^ p) ^ 2 =
        (((m : Rational) ^ p * ((m ^ m : Nat) : Rational) ^ p)) ^ 2 := by ring1
    rw [hsqMul, hmulP]
    have hbase : (m : Rational) * ((m ^ m : Nat) : Rational) = ((m ^ (m + 1) : Nat) : Rational) := by
      rw [Nat.pow_succ, NatCast.mul]
      ring1
    rw [hbase]
  rw [hcombine] at hstep2
  exact hmul.trans hstep2

private theorem hermitePrime_remainder_small (P1 : List Int) (_hdeg : 2 ≤ P1.length) :
    let m := P1.length - 1
    let p := hermitePrime P1
    let MP := coeffAbsSum P1
    let K := m ^ (m + 1)
    ((MP : Rational) * (m : Rational) * expBound m * ((K : Rational) ^ p)) ≤
      (1 / 2 : Rational) * (factorial (p - 1) : Rational) := by
  intro m p MP K
  have hgt := (primeAbove (hermiteThreshold P1)).above
  have hprime := (primeAbove (hermiteThreshold P1)).prime
  have hpGe2 : 2 ≤ p := hprime.two_le
  let Em : Nat := (2 * m + 3) * (m + 1) ^ (2 * m)
  let s : Nat := 2 * MP * m * Em * K + 2 * K * K
  have hsLe : 2 * K + s ≤ p - 1 := by
    have h1 : 2 * K + s + 1 ≤ hermiteThreshold P1 := nat_le_max_right _ _
    have hlt : 2 * K + s + 1 < p := Nat.lt_of_le_of_lt h1 hgt
    omega0
  let s' : Nat := (p - 1) - 2 * K
  have hp1Eq : 2 * K + s' = p - 1 := by omega0
  have hsLeS' : s ≤ s' := by omega0
  have htail : ((K : Rational) ^ (p - 1)) / (factorial (p - 1) : Rational) ≤
      ((K : Rational) ^ (2 * K)) / ((2 ^ s' : Nat) : Rational) := by
    rw [← hp1Eq]
    exact pow_div_factorial_le_inv_two_pow (natCast_le (Nat.zero_le K)) (Basic.le_refl (K : Rational)) s'
  have hEmEq : expBound m = (Em : Rational) := by
    unfold expBound
    dsimp only [Em]
    rw [NatCast.mul, natCast_pow_rat]
  have h2powBound : 2 * MP * m * Em * K * K ^ (2 * K) ≤ 2 ^ s' := by
    have h1 : 2 * MP * m * Em * K ≤ 2 ^ (2 * MP * m * Em * K) := nat_le_two_pow _
    have h2 : K ^ (2 * K) ≤ 2 ^ (2 * K * K) := by
      have ha := nat_pow_le_pow (nat_le_two_pow K) (2 * K)
      rw [pow_mul_nat 2 K (2 * K)] at ha
      have hidx : K * (2 * K) = 2 * K * K := by rw [Nat.mul_left_comm, ← Nat.mul_assoc]
      rw [hidx] at ha
      exact ha
    have hmul := Nat.mul_le_mul h1 h2
    rw [← Nat.pow_add] at hmul
    have hmono : 2 ^ s ≤ 2 ^ s' := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hsLeS'
      rw [hd, Nat.pow_add 2 s d]
      exact Nat.le_mul_of_pos_right (2 ^ s) (Nat.pow_pos (by decide : 0 < 2))
    exact Nat.le_trans hmul hmono
  have hfacPos : (0 : Rational) < (factorial (p - 1) : Rational) := natCast_pos (factorial_pos (p - 1))
  have h2s'Pos : (0 : Rational) < ((2 ^ s' : Nat) : Rational) := natCast_pos (Nat.pow_pos (by decide : 0 < 2))
  have hdivLe : ((2 * MP * m * Em * K : Nat) : Rational) *
      (((K : Rational) ^ (p - 1)) / (factorial (p - 1) : Rational)) ≤ 1 := by
    have h1 := Arithmetic.mul_le_mul_of_nonneg_left_direct htail
      (natCast_le (Nat.zero_le (2 * MP * m * Em * K)))
    have h2 : ((2 * MP * m * Em * K : Nat) : Rational) *
        (((K : Rational) ^ (2 * K)) / ((2 ^ s' : Nat) : Rational)) ≤ 1 := by
      rw [← natCast_pow_rat K (2 * K), Fraction.Field.div_eq_mul_inv_direct]
      have hlhs : ((2 * MP * m * Em * K : Nat) : Rational) *
            (((K ^ (2 * K) : Nat) : Rational) * ((2 ^ s' : Nat) : Rational)⁻¹) =
          (((2 * MP * m * Em * K * K ^ (2 * K) : Nat) : Rational)) / ((2 ^ s' : Nat) : Rational) := by
        rw [NatCast.mul (2 * MP * m * Em * K) (K ^ (2 * K)), Fraction.Field.div_eq_mul_inv_direct]
        ring1
      rw [hlhs]
      apply (Field.div_le_iff_pos h2s'Pos).mpr
      calc ((2 * MP * m * Em * K * K ^ (2 * K) : Nat) : Rational)
          ≤ ((2 ^ s' : Nat) : Rational) := natCast_le h2powBound
        _ = 1 * ((2 ^ s' : Nat) : Rational) := by ring1
    exact h1.trans h2
  -- Multiply both sides by `(1 / 2) * (factorial (p - 1) : Rational)`!
  have hmulFac := Arithmetic.mul_le_mul_of_nonneg_right_direct hdivLe
    (Arithmetic.mul_pos_direct (by decide +kernel : (0 : Rational) < 1 / 2) hfacPos).le
  have hLHS : ((2 * MP * m * Em * K : Nat) : Rational) *
        (((K : Rational) ^ (p - 1)) / (factorial (p - 1) : Rational)) *
        ((1 / 2 : Rational) * (factorial (p - 1) : Rational)) =
      (MP : Rational) * (m : Rational) * expBound m * ((K : Rational) ^ p) := by
    have hp1 : p = (p - 1) + 1 := by omega0
    rw [hEmEq, NatCast.mul, NatCast.mul, NatCast.mul, NatCast.mul,
      Fraction.Field.div_eq_mul_inv_direct]
    have hfc : (factorial (p - 1) : Rational)⁻¹ * (factorial (p - 1) : Rational) = 1 :=
      Fraction.Field.inv_mul_cancel _ hfacPos.ne'
    have h2h : ((2 : Nat) : Rational) * (1 / 2 : Rational) = 1 := by decide +kernel
    conv_rhs => rw [hp1, pow_succ]
    calc
      ((2 : Nat) : Rational) * (MP : Rational) * (m : Rational) * (Em : Rational) * (K : Rational) *
          ((K : Rational) ^ (p - 1) * (factorial (p - 1) : Rational)⁻¹) *
          ((1 / 2 : Rational) * (factorial (p - 1) : Rational))
          = (((2 : Nat) : Rational) * (1 / 2 : Rational)) *
              ((factorial (p - 1) : Rational)⁻¹ * (factorial (p - 1) : Rational)) *
              ((MP : Rational) * (m : Rational) * (Em : Rational) * ((K : Rational) ^ (p - 1) * (K : Rational))) := by
              ring1
      _ = 1 * 1 * ((MP : Rational) * (m : Rational) * (Em : Rational) *
            ((K : Rational) ^ (p - 1) * (K : Rational))) := by
            rw [h2h, hfc]
      _ = (MP : Rational) * (m : Rational) * (Em : Rational) * ((K : Rational) ^ (p - 1) * (K : Rational)) := by
            ring1
  have hRHS : 1 * ((1 / 2 : Rational) * (factorial (p - 1) : Rational)) =
      (1 / 2 : Rational) * (factorial (p - 1) : Rational) := by ring1
  rw [hLHS, hRHS] at hmulFac
  exact hmulFac

private theorem poly_interval_normSq_bound_m (p : CoefficientPolynomial) (m : Nat) :
    ∃ B : Rational, 0 < B ∧
      ∀ t : Rational, 0 ≤ t → t ≤ (m : Rational) → normSq (Evaluation.eval p (realPoint t)) ≤ B ^ 2 := by
  have hmNn : (0 : Rational) ≤ (m : Rational) := natCast_le (Nat.zero_le m)
  have haux : ∀ cs : List Canonical,
      ∃ B : Rational, 0 < B ∧
        ∀ t : Rational, 0 ≤ t → t ≤ (m : Rational) → normSq (Evaluation.evalCoeffs cs (realPoint t)) ≤ B ^ 2 := by
    intro cs
    induction cs with
    | nil =>
        refine ⟨1, by decide +kernel, fun _ _ _ => ?_⟩
        change normSq (0 : Canonical) ≤ (1 : Rational) ^ 2
        rw [Norm.Basic.normSq_zero]
        decide +kernel
    | cons c rest ih =>
        obtain ⟨Br, hBr, hrest⟩ := ih
        let Kc : Rational := ((Rounding.Floor.ceilNat (normSq c) + 1 : Nat) : Rational)
        have hKcPos : 0 < Kc := natCast_pos (Nat.zero_lt_succ _)
        have hcLe : normSq c ≤ Kc ^ 2 := by
          have h1 := Rounding.Floor.le_natCast_ceilNat_of_nonneg (Norm.Basic.normSq_nonneg c)
          have h2 : ((Rounding.Floor.ceilNat (normSq c) : Nat) : Rational) ≤ Kc := natCast_le (Nat.le_succ _)
          have h3 : (1 : Rational) ≤ Kc := natCast_le (Nat.succ_le_succ (Nat.zero_le _))
          have hsq : Kc ≤ Kc ^ 2 := by
            have hm := Arithmetic.mul_le_mul_of_nonneg_left_direct h3 hKcPos.le
            calc Kc = Kc * 1 := by ring1
              _ ≤ Kc * Kc := hm
              _ = Kc ^ 2 := by ring1
          exact (h1.trans h2).trans hsq
        refine ⟨Kc + (m : Rational) * Br,
          Arithmetic.add_pos_of_pos_of_nonneg_direct hKcPos
            (Arithmetic.mul_nonneg_direct hmNn hBr.le), ?_⟩
        intro t ht0 htm
        change normSq (c + realPoint t * Evaluation.evalCoeffs rest (realPoint t)) ≤
          (Kc + (m : Rational) * Br) ^ 2
        have hterm : normSq (realPoint t * Evaluation.evalCoeffs rest (realPoint t)) ≤
            ((m : Rational) * Br) ^ 2 := by
          rw [Norm.Basic.normSq_mul, RationalEmbedding.normSq_realPoint]
          have ht2 := Arithmetic.pow_le_pow_direct ht0 htm 2
          have hmul := Arithmetic.mul_le_mul_direct ht2 (hrest t ht0 htm)
            (Norm.Basic.normSq_nonneg _) (Arithmetic.sq_nonneg_direct _)
          have hrhs : (m : Rational) ^ 2 * Br ^ 2 = ((m : Rational) * Br) ^ 2 := by ring1
          rw [hrhs] at hmul
          exact hmul
        exact normSq_add_le_sq_nonneg hKcPos.le (Arithmetic.mul_nonneg_direct hmNn hBr.le) hcLe hterm
  exact haux p.coefficients

private def evalWeightedExp (N : Nat) : Nat → List Int → Canonical
  | _, [] => 0
  | j, c :: rest => (c : Canonical) * truncatedExp (j : Canonical) N + evalWeightedExp N (j + 1) rest

private def evalWeightedPow (z : Canonical) : Nat → List Int → Canonical
  | _, [] => 0
  | j, c :: rest => (c : Canonical) * z ^ j + evalWeightedPow z (j + 1) rest

private theorem evalWeightedPow_eq_eval (z : Canonical) :
    ∀ (j : Nat) (cs : List Int),
      evalWeightedPow z j cs = z ^ j * eval cs z
  | j, [] => by
      change (0 : Canonical) = z ^ j * 0
      ring1
  | j, c :: rest => by
      change (c : Canonical) * z ^ j + evalWeightedPow z (j + 1) rest =
        z ^ j * ((c : Canonical) + z * eval rest z)
      rw [evalWeightedPow_eq_eval z (j + 1) rest, pow_succ]
      ring1

private theorem eval_truncatedExp_one_ge_one (N : Nat) :
    (1 : Rational) ≤ normSq (truncatedExp (1 : Canonical) N) := by
  have hre : ∀ k : Nat, (1 : Rational) ≤ (truncatedExp (1 : Canonical) k).re := by
    intro k
    induction k with
    | zero =>
        rw [Taylor.Basic.truncatedExp_zero]
        exact Basic.le_refl 1
    | succ k ih =>
        rw [Taylor.Basic.truncatedExp_succ]
        change (1 : Rational) ≤ (truncatedExp (1 : Canonical) k).re + (taylorTerm (1 : Canonical) (k + 1)).re
        have htNn : (0 : Rational) ≤ (taylorTerm (1 : Canonical) (k + 1)).re := by
          unfold taylorTerm
          have h1pow : ∀ n : Nat, (1 : Canonical) ^ n = 1 := by
            intro n
            induction n with
            | zero => rfl
            | succ n ihn => rw [pow_succ, ihn]; ring1
          rw [h1pow]
          change (0 : Rational) ≤ (1 / (factorial (k + 1) : Rational)) * 1
          have hpos := (Field.div_pos_direct (by decide +kernel : (0 : Rational) < 1)
            (natCast_pos (factorial_pos (k + 1)))).le
          calc (0 : Rational) ≤ 1 / (factorial (k + 1) : Rational) := hpos
            _ = (1 / (factorial (k + 1) : Rational)) * 1 := by ring1
        have hadd := Arithmetic.add_le_add_direct ih htNn
        have h10 : (1 : Rational) + 0 = 1 := by ring1
        rw [h10] at hadd
        exact hadd
  have h1sq : (1 : Rational) ≤ (truncatedExp (1 : Canonical) N).re ^ 2 := by
    have h := Arithmetic.pow_le_pow_direct (by decide +kernel : (0 : Rational) ≤ 1) (hre N) 2
    have h12 : (1 : Rational) ^ 2 = 1 := by decide +kernel
    rw [h12] at h
    exact h
  have hreSq : (truncatedExp (1 : Canonical) N).re ^ 2 ≤ normSq (truncatedExp (1 : Canonical) N) := by
    unfold Norm.Basic.normSq
    have him := Arithmetic.sq_nonneg_direct (truncatedExp (1 : Canonical) N).im
    have hadd := Arithmetic.add_le_add_direct (Basic.le_refl ((truncatedExp (1 : Canonical) N).re ^ 2)) him
    have h0 : (truncatedExp (1 : Canonical) N).re ^ 2 + 0 = (truncatedExp (1 : Canonical) N).re ^ 2 := by ring1
    rw [h0] at hadd
    exact hadd
  exact h1sq.trans hreSq

private theorem transcendence_e_stripped (P1 : List Int) (hc0 : coeff P1 0 ≠ 0) :
    let m := P1.length - 1
    let p := hermitePrime P1
    let F0 : Nat := (coeff (hermiteIntSum m p) 0).natAbs + 1
    let marginSq : Rational :=
      if P1.length ≤ 1 then 1 else ((factorial (p - 1) : Rational) / ((8 * F0 : Nat) : Rational)) ^ 2
    ∃ N0 : Nat, ∀ N : Nat, N0 ≤ N →
      marginSq ≤ normSq (eval P1 (truncatedExp 1 N)) := by
  intro m p F0 marginSq
  cases Nat.decLe P1.length 1 with
  | isTrue hle1 =>
      have hmEq : marginSq = 1 := by dsimp only [marginSq]; rw [ite_eq_left hle1]
      rw [hmEq]
      cases P1 with
      | nil => exact False.elim (hc0 rfl)
      | cons c0 rest =>
          cases rest with
          | nil =>
              refine ⟨0, fun N _ => ?_⟩
              have hev : eval [c0] (truncatedExp 1 N) =
                  (c0 : Canonical) := by
                change (c0 : Canonical) + truncatedExp 1 N * 0 = (c0 : Canonical)
                ring1
              rw [hev, normSq_intCast]
              have h1 : 1 ≤ c0.natAbs := by
                cases c0 with
                | ofNat k =>
                    cases k with
                    | zero => exact False.elim (hc0 rfl)
                    | succ k => exact Nat.succ_le_succ (Nat.zero_le k)
                | negSucc k => exact Nat.succ_le_succ (Nat.zero_le k)
              have hsq := Arithmetic.pow_le_pow_direct (by decide +kernel : (0 : Rational) ≤ 1)
                (natCast_le h1) 2
              have h12 : (1 : Rational) ^ 2 = 1 := by decide +kernel
              rw [h12] at hsq
              exact hsq
          | cons _ _ =>
              exact False.elim (by change (_ + 1 + 1) ≤ 1 at hle1; omega0)
  | isFalse hgt1 =>
      have hdeg : 2 ≤ P1.length := by omega0
      have hm1 : 1 ≤ m := by omega0
      have hmEq : marginSq = ((factorial (p - 1) : Rational) / ((8 * F0 : Nat) : Rational)) ^ 2 := by
        dsimp only [marginSq]
        rw [ite_eq_right hgt1]
      rw [hmEq]
      have hprime := (primeAbove (hermiteThreshold P1)).prime
      have hp1 : 1 ≤ p := Nat.le_trans (by decide : 1 ≤ 2) hprime.two_le
      obtain ⟨Z, hZeq, hZge1⟩ := evalWeightedInt_nonzero_and_div P1 hc0 hdeg
      let fG := toGaussian (hermiteIntPoly m p)
      let FG := hermiteSumForG fG
      have hFGeq : Coefficient.CoefficientwiseEqual FG (toGaussian (hermiteIntSum m p)) := by
        dsimp only [FG, hermiteSumForG, fG, hermiteIntSum]
        have hlenAux : ∀ l : List Int, (toGaussian l).coefficients.length = l.length := by
          intro l
          induction l with
          | nil => rfl
          | cons _ rest ih => exact congrArg Nat.succ ih
        rw [hlenAux (hermiteIntPoly m p)]
        exact Hermite.hermiteSumG_toGaussian (hermiteIntPoly m p) (hermiteIntPoly m p).length
      have hF0eval : Evaluation.eval FG 0 = ((coeff (hermiteIntSum m p) 0 : Int) : Canonical) := by
        rw [Evaluation.eval_eq_of_coefficientwise hFGeq 0]
        change Evaluation.eval (toGaussian (hermiteIntSum m p)) ((0 : Int) : Canonical) = _
        rw [eval_toGaussian_int_at_int]
        cases hermiteIntSum m p with
        | nil => rfl
        | cons a rest =>
            congr 1
            change a + 0 * eval rest 0 = a
            ring1
      -- Bound `FG(t)` uniformly on `[0, m]` for the vanishing tail integral `E_j(N)`!
      obtain ⟨BF, hBFpos, hBF⟩ := poly_interval_normSq_bound_m FG m
      let facR : Rational := (factorial (p - 1) : Rational)
      have hfacPos : 0 < facR := natCast_pos (factorial_pos (p - 1))
      let MP : Nat := coeffAbsSum P1
      have hMP1 : 1 ≤ MP := by
        cases P1 with
        | nil => exact False.elim (hc0 rfl)
        | cons c0 rest =>
            change 1 ≤ c0.natAbs + coeffAbsSum rest
            have h1 : 1 ≤ c0.natAbs := by
              cases c0 with
              | ofNat k =>
                  cases k with
                  | zero => exact False.elim (hc0 rfl)
                  | succ k => exact Nat.succ_le_succ (Nat.zero_le k)
              | negSucc k => exact Nat.succ_le_succ (Nat.zero_le k)
            exact Nat.le_trans h1 (Nat.le_add_right _ _)
      have hMPpos : (0 : Rational) < (MP : Rational) := natCast_pos hMP1
      have hmPos : (0 : Rational) < (m : Rational) := natCast_pos hm1
      -- Choose `N_tail` so `MP * m * (m^N / N!) * BF ≤ facR / 4`!
      have htailTargetPos : 0 < facR / (4 * (MP : Rational) * (m : Rational) * BF) :=
        Field.div_pos_direct hfacPos
          (Arithmetic.mul_pos_direct
            (Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct (by decide +kernel) hMPpos) hmPos) hBFpos)
      obtain ⟨N_tail, hN_tail⟩ := exists_pow_div_factorial_le (m : Rational) hmPos.le _ htailTargetPos
      -- Choose `N_pow` so for every `0 ≤ j ≤ m`, `‖T_N(1)^j - T_N(j)‖ ≤ facR / (8 * F0 * MP)`!
      have hF0pos : (0 : Rational) < (F0 : Rational) := natCast_pos (Nat.zero_lt_succ _)
      let powEps : Rational := facR / (8 * (F0 : Rational) * (MP : Rational))
      have hpowEpsPos : 0 < powEps :=
        Field.div_pos_direct hfacPos
          (Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct (by decide +kernel) hF0pos) hMPpos)
      have hallPow : ∀ k : Nat, ∃ Nk : Nat, ∀ N : Nat, Nk ≤ N →
          ∀ j : Nat, j ≤ k →
            normSq ((truncatedExp (1 : Canonical) N) ^ j - truncatedExp (j : Canonical) N) ≤ powEps ^ 2 := by
        intro k
        induction k with
        | zero =>
            obtain ⟨N0, hN0⟩ := exists_truncatedExp_pow_close (1 : Canonical) 0 (powEps ^ 2)
              (Arithmetic.pow_pos_direct hpowEpsPos 2)
            refine ⟨N0, fun N hN j hj => ?_⟩
            have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
            subst hj0
            have h := hN0 N hN
            have h01 : ((0 : Nat) : Canonical) * (1 : Canonical) = ((0 : Nat) : Canonical) := by ring1
            rw [h01] at h
            exact h
        | succ k ih =>
            obtain ⟨Nk, hNk⟩ := ih
            obtain ⟨Ns, hNs⟩ := exists_truncatedExp_pow_close (1 : Canonical) (k + 1) (powEps ^ 2)
              (Arithmetic.pow_pos_direct hpowEpsPos 2)
            refine ⟨Nk + Ns, fun N hN j hj => ?_⟩
            cases decEq j (k + 1) with
            | isTrue heq =>
                subst heq
                have h := hNs N (Nat.le_trans (Nat.le_add_left Ns Nk) hN)
                have h1 : ((k + 1 : Nat) : Canonical) * (1 : Canonical) = ((k + 1 : Nat) : Canonical) := by ring1
                rw [h1] at h
                exact h
            | isFalse hne =>
                have hjk : j ≤ k := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hj hne)
                exact hNk N (Nat.le_trans (Nat.le_add_right Nk Ns) hN) j hjk
      obtain ⟨N_pow, hN_pow⟩ := hallPow m
      refine ⟨N_tail + N_pow + 1, ?_⟩
      intro N hN
      have hN1 : 1 ≤ N := Nat.le_trans (Nat.le_add_left 1 _) hN
      have hNsucc : (N - 1) + 1 = N := Nat.sub_add_cancel hN1
      have hNgeTail : N_tail ≤ N :=
        Nat.le_trans (Nat.le_add_right N_tail N_pow) (Nat.le_trans (Nat.le_add_right _ 1) hN)
      have hNgePow : N_pow ≤ N :=
        Nat.le_trans (Nat.le_add_left N_pow N_tail) (Nat.le_trans (Nat.le_add_right _ 1) hN)
      -- Step 1: Bound Hermite identity weighted sum `evalWeightedExp N 0 P1 * F(0) - S_int`!
      let K : Nat := m ^ (m + 1)
      have hTermBound : ∀ j : Nat, j ≤ m →
          normSq (truncatedExp (j : Canonical) N * Evaluation.eval FG 0 -
              ((eval (hermiteIntSum m p) (j : Int) : Int) : Canonical)) ≤
            ((m : Rational) * expBound m * ((K : Rational) ^ p) +
              facR / (4 * (MP : Rational))) ^ 2 := by
        intro j hjm
        have hFj : Evaluation.eval FG (j : Canonical) =
            ((eval (hermiteIntSum m p) (j : Int) : Int) : Canonical) := by
          rw [Evaluation.eval_eq_of_coefficientwise hFGeq (j : Canonical)]
          exact eval_toGaussian_int_at_int (hermiteIntSum m p) (j : Int)
        rw [← hFj, ← hNsucc]
        rw [Hermite.hermite_truncated_identity fG (j : Canonical) (N - 1),
          Hermite.definiteIntegral_zero_eq_mul_unit (j : Canonical),
          Hermite.definiteIntegral_zero_eq_mul_unit (j : Canonical)]
        have hjNn : (0 : Rational) ≤ (j : Rational) := natCast_le (Nat.zero_le j)
        have hjmR : (j : Rational) ≤ (m : Rational) := natCast_le hjm
        have hI1 : normSq ((j : Canonical) * Integral.definiteIntegral
            (substScale (j : Canonical) (Arithmetic.mul (revTruncatedExpPoly (j : Canonical) N) fG)) 0 1) ≤
            ((m : Rational) * expBound m * ((K : Rational) ^ p)) ^ 2 := by
          rw [Norm.Basic.normSq_mul, ← realPoint_natCast j, RationalEmbedding.normSq_realPoint]
          have hB1Nn : 0 ≤ expBound m * ((K : Rational) ^ p) :=
            Arithmetic.mul_nonneg_direct (expBound_pos m).le
              (Arithmetic.pow_nonneg_direct (natCast_le (Nat.zero_le K)) p)
          have hint1 : normSq (Integral.definiteIntegral
              (substScale (realPoint (j : Rational))
                (Arithmetic.mul (revTruncatedExpPoly (realPoint (j : Rational)) N) fG)) 0 1) ≤
              (expBound m * ((K : Rational) ^ p)) * (expBound m * ((K : Rational) ^ p)) := by
            apply definiteIntegral_normSq_le_of_unit_bound _ _ hB1Nn
            intro u hu0 hu1
            rw [Hermite.eval_substScale, Evaluation.eval_mul, Hermite.eval_revTruncatedExpPoly,
              Norm.Basic.normSq_mul, ← realPoint_mul, ← realPoint_sub]
            have hju0 : 0 ≤ (j : Rational) * u := Arithmetic.mul_nonneg_direct hjNn hu0
            have hjuM : (j : Rational) * u ≤ (m : Rational) := by
              have h1 := Arithmetic.mul_le_mul_of_nonneg_left_direct hu1 hjNn
              calc (j : Rational) * u ≤ (j : Rational) * 1 := h1
                _ = (j : Rational) := by ring1
                _ ≤ (m : Rational) := hjmR
            have hdiff0 : 0 ≤ (j : Rational) - (j : Rational) * u := by
              have h1 := Arithmetic.mul_le_mul_of_nonneg_left_direct hu1 hjNn
              have hj1 : (j : Rational) * 1 = (j : Rational) := by ring1
              rw [hj1] at h1
              exact Arithmetic.sub_nonneg_direct h1
            have hdiffM : (j : Rational) - (j : Rational) * u ≤ (m : Rational) := by
              have hsub := Arithmetic.sub_le_sub_left_direct hju0 (j : Rational)
              have hj0 : (j : Rational) - 0 = (j : Rational) := by ring1
              rw [hj0] at hsub
              exact hsub.trans hjmR
            have hE : normSq (truncatedExp (realPoint ((j : Rational) - (j : Rational) * u)) N) ≤
                (expBound m) ^ 2 := by
              apply truncatedExp_normSq_le_expBound _ N
              rw [RationalEmbedding.normSq_realPoint]
              exact Arithmetic.pow_le_pow_direct hdiff0 hdiffM 2
            have hf : normSq (Evaluation.eval fG (realPoint ((j : Rational) * u))) ≤
                (((K : Rational) ^ p)) ^ 2 :=
              eval_hermitePoly_bound hp1 hm1 hju0 hjuM
            have hmul := Arithmetic.mul_le_mul_direct hE hf (Norm.Basic.normSq_nonneg _)
              (Arithmetic.sq_nonneg_direct _)
            have hrhs : (expBound m) ^ 2 * ((K : Rational) ^ p) ^ 2 =
                (expBound m * (K : Rational) ^ p) * (expBound m * (K : Rational) ^ p) := by ring1
            rw [hrhs] at hmul
            exact hmul
          have hj2 := Arithmetic.pow_le_pow_direct hjNn hjmR 2
          have hmul := Arithmetic.mul_le_mul_direct hj2 hint1 (Norm.Basic.normSq_nonneg _)
            (Arithmetic.sq_nonneg_direct _)
          have hrhs : (m : Rational) ^ 2 *
                ((expBound m * (K : Rational) ^ p) * (expBound m * (K : Rational) ^ p)) =
              ((m : Rational) * expBound m * (K : Rational) ^ p) ^ 2 := by ring1
          rw [hrhs] at hmul
          exact hmul
        have hI2 : normSq ((j : Canonical) * Integral.definiteIntegral
            (substScale (j : Canonical) (Arithmetic.mul (revTaylorTermPoly (j : Canonical) N) FG)) 0 1) ≤
            (facR / (4 * (MP : Rational))) ^ 2 := by
          rw [Norm.Basic.normSq_mul, ← realPoint_natCast j, RationalEmbedding.normSq_realPoint]
          let B2 : Rational := facR / (4 * (MP : Rational) * (m : Rational))
          have hB2pos : 0 < B2 :=
            Field.div_pos_direct hfacPos
              (Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct (by decide +kernel) hMPpos) hmPos)
          have hint2 : normSq (Integral.definiteIntegral
              (substScale (realPoint (j : Rational))
                (Arithmetic.mul (revTaylorTermPoly (realPoint (j : Rational)) N) FG)) 0 1) ≤
              B2 * B2 := by
            apply definiteIntegral_normSq_le_of_unit_bound _ B2 hB2pos.le
            intro u hu0 hu1
            rw [Hermite.eval_substScale, Evaluation.eval_mul, Hermite.eval_revTaylorTermPoly,
              Norm.Basic.normSq_mul, ← realPoint_mul, ← realPoint_sub]
            have hju0 : 0 ≤ (j : Rational) * u := Arithmetic.mul_nonneg_direct hjNn hu0
            have hjuM : (j : Rational) * u ≤ (m : Rational) := by
              have h1 := Arithmetic.mul_le_mul_of_nonneg_left_direct hu1 hjNn
              calc (j : Rational) * u ≤ (j : Rational) * 1 := h1
                _ = (j : Rational) := by ring1
                _ ≤ (m : Rational) := hjmR
            have hdiff0 : 0 ≤ (j : Rational) - (j : Rational) * u := by
              have h1 := Arithmetic.mul_le_mul_of_nonneg_left_direct hu1 hjNn
              have hj1 : (j : Rational) * 1 = (j : Rational) := by ring1
              rw [hj1] at h1
              exact Arithmetic.sub_nonneg_direct h1
            have hdiffM : (j : Rational) - (j : Rational) * u ≤ (m : Rational) := by
              have hsub := Arithmetic.sub_le_sub_left_direct hju0 (j : Rational)
              have hj0 : (j : Rational) - 0 = (j : Rational) := by ring1
              rw [hj0] at hsub
              exact hsub.trans hjmR
            have hFbound := hBF ((j : Rational) * u) hju0 hjuM
            have hTbound : normSq (taylorTerm (realPoint ((j : Rational) - (j : Rational) * u)) N) ≤
                (facR / (4 * (MP : Rational) * (m : Rational) * BF)) ^ 2 := by
              unfold taylorTerm
              rw [Scale.normSq_scale, normSq_pow, RationalEmbedding.normSq_realPoint]
              have hd2 := Arithmetic.pow_le_pow_direct hdiff0 hdiffM 2
              have hdp := Arithmetic.pow_le_pow_direct (Arithmetic.sq_nonneg_direct _) hd2 N
              have hsqp : ∀ k : Nat, ((m : Rational) ^ 2) ^ k = ((m : Rational) ^ k) ^ 2 := by
                intro k
                induction k with
                | zero => rw [pow_zero, pow_zero]; decide +kernel
                | succ k ihk => rw [pow_succ ((m : Rational) ^ 2) k, pow_succ (m : Rational) k, ihk]; ring1
              rw [hsqp N] at hdp
              have hmul := Arithmetic.mul_le_mul_of_nonneg_left_direct hdp
                (Arithmetic.sq_nonneg_direct (1 / (factorial N : Rational)))
              have hrhs : (1 / (factorial N : Rational)) ^ 2 * ((m : Rational) ^ N) ^ 2 =
                  ((m : Rational) ^ N / (factorial N : Rational)) ^ 2 := by
                rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
                ring1
              rw [hrhs] at hmul
              have htailN := hN_tail N hNgeTail
              have hmnn : 0 ≤ (m : Rational) ^ N / (factorial N : Rational) :=
                Field.div_nonneg_direct (Arithmetic.pow_nonneg_direct hmPos.le N)
                  (natCast_pos (factorial_pos N)).le
              exact hmul.trans (Arithmetic.pow_le_pow_direct hmnn htailN 2)
            have hmul := Arithmetic.mul_le_mul_direct hTbound hFbound (Norm.Basic.normSq_nonneg _)
              (Arithmetic.sq_nonneg_direct _)
            have hcancel : (facR / (4 * (MP : Rational) * (m : Rational) * BF)) ^ 2 * BF ^ 2 = B2 * B2 := by
              dsimp only [B2]
              rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
                Fraction.Field.inv_mul_direct]
              have hBc : BF * BF⁻¹ = 1 := Fraction.Field.mul_inv_cancel BF hBFpos.ne'
              calc
                (facR * ((4 * (MP : Rational) * (m : Rational))⁻¹ * BF⁻¹)) ^ 2 * BF ^ 2
                    = (facR * (4 * (MP : Rational) * (m : Rational))⁻¹) ^ 2 * (BF * BF⁻¹) ^ 2 := by ring1
                _ = (facR * (4 * (MP : Rational) * (m : Rational))⁻¹) ^ 2 * 1 ^ 2 := by rw [hBc]
                _ = (facR * (4 * (MP : Rational) * (m : Rational))⁻¹) *
                      (facR * (4 * (MP : Rational) * (m : Rational))⁻¹) := by ring1
            rw [hcancel] at hmul
            exact hmul
          have hj2 := Arithmetic.pow_le_pow_direct hjNn hjmR 2
          have hmul := Arithmetic.mul_le_mul_direct hj2 hint2 (Norm.Basic.normSq_nonneg _)
            (Arithmetic.sq_nonneg_direct _)
          have hcancel : (m : Rational) ^ 2 * (B2 * B2) = (facR / (4 * (MP : Rational))) ^ 2 := by
            dsimp only [B2]
            rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
              Fraction.Field.inv_mul_direct]
            have hmc : (m : Rational) * (m : Rational)⁻¹ = 1 := Fraction.Field.mul_inv_cancel _ hmPos.ne'
            calc
              (m : Rational) ^ 2 *
                  ((facR * ((4 * (MP : Rational))⁻¹ * (m : Rational)⁻¹)) *
                    (facR * ((4 * (MP : Rational))⁻¹ * (m : Rational)⁻¹)))
                  = (facR * (4 * (MP : Rational))⁻¹) ^ 2 * ((m : Rational) * (m : Rational)⁻¹) ^ 2 := by ring1
              _ = (facR * (4 * (MP : Rational))⁻¹) ^ 2 * 1 ^ 2 := by rw [hmc]
              _ = (facR * (4 * (MP : Rational))⁻¹) ^ 2 := by ring1
          rw [hcancel] at hmul
          exact hmul
        rw [hNsucc]
        exact normSq_sub_le_sq_nonneg
          (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct hmPos.le (expBound_pos m).le)
            (Arithmetic.pow_nonneg_direct (natCast_le (Nat.zero_le K)) p))
          (Field.div_pos_direct hfacPos (Arithmetic.mul_pos_direct (by decide +kernel) hMPpos)).le
          hI1 hI2
      -- Step 2: Sum `hTermBound` over `P1` to bound `‖evalWeightedExp N 0 P1 * F(0) - S_int‖ ≤ (3/4) * facR`!
      let D : Rational := (m : Rational) * expBound m * ((K : Rational) ^ p) + facR / (4 * (MP : Rational))
      have hDnn : 0 ≤ D :=
        (Arithmetic.add_pos_of_pos_of_nonneg_direct
          (Field.div_pos_direct hfacPos (Arithmetic.mul_pos_direct (by decide +kernel : (0 : Rational) < 4) hMPpos))
          (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct hmPos.le (expBound_pos m).le)
            (Arithmetic.pow_nonneg_direct (natCast_le (Nat.zero_le K)) p))).le.trans_eq (by ring1)
      have hSumErr : ∀ (j : Nat) (cs : List Int), j + cs.length ≤ m + 1 →
          normSq (evalWeightedExp N j cs * Evaluation.eval FG 0 -
              ((evalWeightedInt (hermiteIntSum m p) j cs : Int) : Canonical)) ≤
            (((coeffAbsSum cs : Nat) : Rational) * D) ^ 2 := by
        intro j cs
        induction cs generalizing j with
        | nil =>
            intro _
            change normSq ((0 : Canonical) * Evaluation.eval FG 0 - 0) ≤ ((0 : Rational) * D) ^ 2
            have h0 : (0 : Canonical) * Evaluation.eval FG 0 - 0 = 0 := by ring1
            have h0r : ((0 : Rational) * D) ^ 2 = 0 := by ring1
            rw [h0, h0r, Norm.Basic.normSq_zero]
        | cons c rest ih =>
            intro hlen
            have hjm : j ≤ m := by
              change j + (rest.length + 1) ≤ m + 1 at hlen
              omega0
            have hsplit : evalWeightedExp N j (c :: rest) * Evaluation.eval FG 0 -
                  ((evalWeightedInt (hermiteIntSum m p) j (c :: rest) : Int) : Canonical) =
                (c : Canonical) * (truncatedExp (j : Canonical) N * Evaluation.eval FG 0 -
                  ((eval (hermiteIntSum m p) (j : Int) : Int) : Canonical)) +
                (evalWeightedExp N (j + 1) rest * Evaluation.eval FG 0 -
                  ((evalWeightedInt (hermiteIntSum m p) (j + 1) rest : Int) : Canonical)) := by
              change ((c : Canonical) * truncatedExp (j : Canonical) N + evalWeightedExp N (j + 1) rest) *
                  Evaluation.eval FG 0 -
                ((c * eval (hermiteIntSum m p) (j : Int) +
                  evalWeightedInt (hermiteIntSum m p) (j + 1) rest : Int) : Canonical) = _
              rw [IntCast.add, IntCast.intCast_mul]
              ring1
            rw [hsplit]
            have hhead : normSq ((c : Canonical) * (truncatedExp (j : Canonical) N * Evaluation.eval FG 0 -
                ((eval (hermiteIntSum m p) (j : Int) : Int) : Canonical))) ≤
                (((c.natAbs : Nat) : Rational) * D) ^ 2 := by
              rw [Norm.Basic.normSq_mul, normSq_intCast]
              have hmul := Arithmetic.mul_le_mul_of_nonneg_left_direct (hTermBound j hjm)
                (Arithmetic.sq_nonneg_direct ((c.natAbs : Nat) : Rational))
              have hrhs : ((c.natAbs : Nat) : Rational) ^ 2 * D ^ 2 = (((c.natAbs : Nat) : Rational) * D) ^ 2 := by
                ring1
              rw [hrhs] at hmul
              exact hmul
            have htail := ih (j + 1) (by change j + (rest.length + 1) ≤ m + 1 at hlen; omega0)
            have hcomb := normSq_add_le_sq_nonneg
              (Arithmetic.mul_nonneg_direct (natCast_le (Nat.zero_le _)) hDnn)
              (Arithmetic.mul_nonneg_direct (natCast_le (Nat.zero_le _)) hDnn)
              hhead htail
            have hsumEq : ((c.natAbs : Nat) : Rational) * D + ((coeffAbsSum rest : Nat) : Rational) * D =
                ((coeffAbsSum (c :: rest) : Nat) : Rational) * D := by
              change ((c.natAbs : Nat) : Rational) * D + ((coeffAbsSum rest : Nat) : Rational) * D =
                ((c.natAbs + coeffAbsSum rest : Nat) : Rational) * D
              rw [NatCast.add]
              ring1
            rw [hsumEq] at hcomb
            exact hcomb
      have hMainErr : normSq (evalWeightedExp N 0 P1 * Evaluation.eval FG 0 -
          ((evalWeightedInt (hermiteIntSum m p) 0 P1 : Int) : Canonical)) ≤
          ((3 / 4 : Rational) * facR) ^ 2 := by
        have h1 := hSumErr 0 P1 (by omega0)
        have hMPD : (MP : Rational) * D ≤ (3 / 4 : Rational) * facR := by
          dsimp only [D]
          have hrem := hermitePrime_remainder_small P1 hdeg
          have hcancel : (MP : Rational) * (facR / (4 * (MP : Rational))) = (1 / 4 : Rational) * facR := by
            rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
            have hMc : (MP : Rational) * (MP : Rational)⁻¹ = 1 := Fraction.Field.mul_inv_cancel _ hMPpos.ne'
            have h4 : (4 : Rational)⁻¹ = (1 / 4 : Rational) := by decide +kernel
            calc (MP : Rational) * (facR * ((4 : Rational)⁻¹ * (MP : Rational)⁻¹))
                = ((MP : Rational) * (MP : Rational)⁻¹) * ((4 : Rational)⁻¹ * facR) := by ring1
              _ = 1 * ((1 / 4 : Rational) * facR) := by rw [hMc, h4]
              _ = (1 / 4 : Rational) * facR := by ring1
          have hdist : (MP : Rational) * ((m : Rational) * expBound m * (K : Rational) ^ p +
                facR / (4 * (MP : Rational))) =
              ((MP : Rational) * (m : Rational) * expBound m * (K : Rational) ^ p) +
                (1 / 4 : Rational) * facR := by
            rw [← hcancel]; ring1
          rw [hdist]
          have hadd := Arithmetic.add_le_add_right_direct hrem ((1 / 4 : Rational) * facR)
          have h34 : (1 / 2 : Rational) * facR + (1 / 4 : Rational) * facR = (3 / 4 : Rational) * facR := by
            have hc : (1 / 2 : Rational) + (1 / 4 : Rational) = (3 / 4 : Rational) := by decide +kernel
            calc (1 / 2 : Rational) * facR + (1 / 4 : Rational) * facR
                = ((1 / 2 : Rational) + (1 / 4 : Rational)) * facR := by ring1
              _ = (3 / 4 : Rational) * facR := by rw [hc]
          rw [h34] at hadd
          exact hadd
        exact h1.trans (Arithmetic.pow_le_pow_direct
          (Arithmetic.mul_nonneg_direct hMPpos.le hDnn) hMPD 2)
      -- Step 3: Deduce `‖evalWeightedExp N 0 P1 * F(0)‖ ≥ (1/4) * facR`!
      have hSintGe : facR ^ 2 ≤ normSq ((evalWeightedInt (hermiteIntSum m p) 0 P1 : Int) : Canonical) := by
        rw [hZeq, normSq_intCast, int_natAbs_mul]
        change facR ^ 2 ≤ (((factorial (p - 1) * Z.natAbs : Nat) : Rational)) ^ 2
        have h1 : factorial (p - 1) ≤ factorial (p - 1) * Z.natAbs :=
          Nat.le_mul_of_pos_right _ hZge1
        exact Arithmetic.pow_le_pow_direct hfacPos.le (natCast_le h1) 2
      have hWeightedProdGe : ((1 / 4 : Rational) * facR) ^ 2 ≤
          normSq (evalWeightedExp N 0 P1 * Evaluation.eval FG 0) := by
        have hneg : ((evalWeightedInt (hermiteIntSum m p) 0 P1 : Int) : Canonical) -
              evalWeightedExp N 0 P1 * Evaluation.eval FG 0 =
            -(evalWeightedExp N 0 P1 * Evaluation.eval FG 0 -
              ((evalWeightedInt (hermiteIntSum m p) 0 P1 : Int) : Canonical)) := by ring1
        have hdiff' : normSq (((evalWeightedInt (hermiteIntSum m p) 0 P1 : Int) : Canonical) -
            evalWeightedExp N 0 P1 * Evaluation.eval FG 0) ≤ ((3 / 4 : Rational) * facR) ^ 2 := by
          rw [hneg, Norm.Basic.normSq_neg]
          exact hMainErr
        have h34le1 : (3 / 4 : Rational) * facR ≤ facR := by
          have hm := Arithmetic.mul_le_mul_of_nonneg_right_direct
            (by decide +kernel : (3 / 4 : Rational) ≤ 1) hfacPos.le
          calc (3 / 4 : Rational) * facR ≤ 1 * facR := hm
            _ = facR := by ring1
        have hge := normSq_ge_of_sub_close hfacPos.le
          (Arithmetic.mul_pos_direct (by decide +kernel) hfacPos).le h34le1 hSintGe hdiff'
        have hsub : facR - (3 / 4 : Rational) * facR = (1 / 4 : Rational) * facR := by
          have hc : (1 : Rational) - (3 / 4 : Rational) = (1 / 4 : Rational) := by decide +kernel
          calc facR - (3 / 4 : Rational) * facR = (1 - (3 / 4 : Rational)) * facR := by ring1
            _ = (1 / 4 : Rational) * facR := by rw [hc]
        rw [hsub] at hge
        exact hge
      -- Step 4: Divide by `normSq (F(0)) ≤ F0^2` to get `‖evalWeightedExp N 0 P1‖ ≥ facR / (4 * F0)`!
      have hF0bound : normSq (Evaluation.eval FG 0) ≤ (F0 : Rational) ^ 2 := by
        rw [hF0eval, normSq_intCast]
        exact Arithmetic.pow_le_pow_direct (natCast_le (Nat.zero_le _)) (natCast_le (Nat.le_succ _)) 2
      have hWeightedExpGe : (facR / ((4 * F0 : Nat) : Rational)) ^ 2 ≤ normSq (evalWeightedExp N 0 P1) := by
        rw [Norm.Basic.normSq_mul] at hWeightedProdGe
        have hmul := Arithmetic.mul_le_mul_of_nonneg_left_direct hF0bound
          (Norm.Basic.normSq_nonneg (evalWeightedExp N 0 P1))
        have hcomb := hWeightedProdGe.trans hmul
        have hF0sqPos : (0 : Rational) < (F0 : Rational) ^ 2 := Arithmetic.pow_pos_direct hF0pos 2
        have hdiv := Arithmetic.mul_le_mul_of_nonneg_right_direct hcomb
          (Field.div_pos_direct (by decide +kernel : (0 : Rational) < 1) hF0sqPos).le
        have hL : ((1 / 4 : Rational) * facR) ^ 2 * (1 / (F0 : Rational) ^ 2) =
            (facR / ((4 * F0 : Nat) : Rational)) ^ 2 := by
          have hsq : (F0 : Rational) ^ 2 = (F0 : Rational) * (F0 : Rational) := by ring1
          rw [NatCast.mul, Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
            Fraction.Field.div_eq_mul_inv_direct, hsq, Fraction.Field.inv_mul_direct,
            Fraction.Field.inv_mul_direct]
          have h4c : ((4 : Nat) : Rational) = 4 := by decide +kernel
          rw [h4c]
          ring1
        have hR : normSq (evalWeightedExp N 0 P1) * (F0 : Rational) ^ 2 * (1 / (F0 : Rational) ^ 2) =
            normSq (evalWeightedExp N 0 P1) := by
          rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.one_mul]
          calc normSq (evalWeightedExp N 0 P1) * (F0 : Rational) ^ 2 * ((F0 : Rational) ^ 2)⁻¹
              = normSq (evalWeightedExp N 0 P1) * ((F0 : Rational) ^ 2 * ((F0 : Rational) ^ 2)⁻¹) := by ring1
            _ = normSq (evalWeightedExp N 0 P1) * 1 := by rw [Fraction.Field.mul_inv_cancel _ hF0sqPos.ne']
            _ = normSq (evalWeightedExp N 0 P1) := by ring1
        rw [hL, hR] at hdiv
        exact hdiv
      -- Step 5: Replace `T_N(j)` by `(T_N(1))^j` using `hN_pow`!
      have hPowDiff : ∀ (j : Nat) (cs : List Int), j + cs.length ≤ m + 1 →
          normSq (evalWeightedPow (truncatedExp 1 N) j cs - evalWeightedExp N j cs) ≤
            (((coeffAbsSum cs : Nat) : Rational) * powEps) ^ 2 := by
        intro j cs
        induction cs generalizing j with
        | nil =>
            intro _
            change normSq ((0 : Canonical) - 0) ≤ ((0 : Rational) * powEps) ^ 2
            have h0 : (0 : Canonical) - 0 = 0 := by ring1
            have h0r : ((0 : Rational) * powEps) ^ 2 = 0 := by ring1
            rw [h0, h0r, Norm.Basic.normSq_zero]
        | cons c rest ih =>
            intro hlen
            have hjm : j ≤ m := by
              change j + (rest.length + 1) ≤ m + 1 at hlen
              omega0
            have hsplit : evalWeightedPow (truncatedExp 1 N) j (c :: rest) -
                  evalWeightedExp N j (c :: rest) =
                (c : Canonical) * ((truncatedExp 1 N) ^ j - truncatedExp (j : Canonical) N) +
                (evalWeightedPow (truncatedExp 1 N) (j + 1) rest -
                  evalWeightedExp N (j + 1) rest) := by
              change ((c : Canonical) * (truncatedExp 1 N) ^ j + evalWeightedPow (truncatedExp 1 N) (j + 1) rest) -
                ((c : Canonical) * truncatedExp (j : Canonical) N + evalWeightedExp N (j + 1) rest) = _
              ring1
            rw [hsplit]
            have hhead : normSq ((c : Canonical) * ((truncatedExp 1 N) ^ j - truncatedExp (j : Canonical) N)) ≤
                (((c.natAbs : Nat) : Rational) * powEps) ^ 2 := by
              rw [Norm.Basic.normSq_mul, normSq_intCast]
              have hmul := Arithmetic.mul_le_mul_of_nonneg_left_direct (hN_pow N hNgePow j hjm)
                (Arithmetic.sq_nonneg_direct ((c.natAbs : Nat) : Rational))
              have hrhs : ((c.natAbs : Nat) : Rational) ^ 2 * powEps ^ 2 =
                  (((c.natAbs : Nat) : Rational) * powEps) ^ 2 := by ring1
              rw [hrhs] at hmul
              exact hmul
            have htail := ih (j + 1) (by change j + (rest.length + 1) ≤ m + 1 at hlen; omega0)
            have hcomb := normSq_add_le_sq_nonneg
              (Arithmetic.mul_nonneg_direct (natCast_le (Nat.zero_le _)) hpowEpsPos.le)
              (Arithmetic.mul_nonneg_direct (natCast_le (Nat.zero_le _)) hpowEpsPos.le)
              hhead htail
            have hsumEq : ((c.natAbs : Nat) : Rational) * powEps +
                  ((coeffAbsSum rest : Nat) : Rational) * powEps =
                ((coeffAbsSum (c :: rest) : Nat) : Rational) * powEps := by
              change ((c.natAbs : Nat) : Rational) * powEps +
                  ((coeffAbsSum rest : Nat) : Rational) * powEps =
                ((c.natAbs + coeffAbsSum rest : Nat) : Rational) * powEps
              rw [NatCast.add]
              ring1
            rw [hsumEq] at hcomb
            exact hcomb
      have hPowDiffP1 : normSq (evalWeightedExp N 0 P1 -
            eval P1 (truncatedExp 1 N)) ≤
          (facR / ((8 * F0 : Nat) : Rational)) ^ 2 := by
        have h1 := hPowDiff 0 P1 (by omega0)
        have hevEq : evalWeightedPow (truncatedExp 1 N) 0 P1 =
            eval P1 (truncatedExp 1 N) := by
          rw [evalWeightedPow_eq_eval, pow_zero]
          ring1
        have hneg : evalWeightedExp N 0 P1 -
              eval P1 (truncatedExp 1 N) =
            -(evalWeightedPow (truncatedExp 1 N) 0 P1 - evalWeightedExp N 0 P1) := by
          rw [hevEq]; ring1
        rw [hneg, Norm.Basic.normSq_neg]
        have hcancel : (MP : Rational) * powEps = facR / ((8 * F0 : Nat) : Rational) := by
          dsimp only [powEps]
          rw [NatCast.mul, Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
            Fraction.Field.inv_mul_direct, Fraction.Field.inv_mul_direct, Fraction.Field.inv_mul_direct]
          have hMc : (MP : Rational) * (MP : Rational)⁻¹ = 1 := Fraction.Field.mul_inv_cancel _ hMPpos.ne'
          have h8c : ((8 : Nat) : Rational) = 8 := by decide +kernel
          rw [h8c]
          calc
            (MP : Rational) * (facR * (((8 : Rational)⁻¹ * (F0 : Rational)⁻¹) * (MP : Rational)⁻¹))
                = ((MP : Rational) * (MP : Rational)⁻¹) * (facR * ((8 : Rational)⁻¹ * (F0 : Rational)⁻¹)) := by ring1
            _ = 1 * (facR * ((8 : Rational)⁻¹ * (F0 : Rational)⁻¹)) := by rw [hMc]
            _ = facR * ((8 : Rational)⁻¹ * (F0 : Rational)⁻¹) := by ring1
        rw [hcancel] at h1
        exact h1
      have h8le4 : facR / ((8 * F0 : Nat) : Rational) ≤ facR / ((4 * F0 : Nat) : Rational) := by
        have h48 : ((4 * F0 : Nat) : Rational) ≤ ((8 * F0 : Nat) : Rational) :=
          natCast_le (Nat.mul_le_mul_right F0 (by decide : 4 ≤ 8))
        exact Field.div_le_div_of_nonneg_left_direct hfacPos.le
          (natCast_pos (Nat.mul_pos (by decide : 0 < 4) (Nat.zero_lt_succ _))) h48
      have hfinal := normSq_ge_of_sub_close
        (Field.div_pos_direct hfacPos (natCast_pos (Nat.mul_pos (by decide : 0 < 4) (Nat.zero_lt_succ _)))).le
        (Field.div_pos_direct hfacPos (natCast_pos (Nat.mul_pos (by decide : 0 < 8) (Nat.zero_lt_succ _)))).le
        h8le4 hWeightedExpGe hPowDiffP1
      have hsubEq : facR / ((4 * F0 : Nat) : Rational) - facR / ((8 * F0 : Nat) : Rational) =
          facR / ((8 * F0 : Nat) : Rational) := by
        rw [NatCast.mul, NatCast.mul, Fraction.Field.div_eq_mul_inv_direct,
          Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct,
          Fraction.Field.inv_mul_direct]
        have hc : ((4 : Nat) : Rational)⁻¹ - ((8 : Nat) : Rational)⁻¹ = ((8 : Nat) : Rational)⁻¹ := by
          decide +kernel
        calc
          facR * (((4 : Nat) : Rational)⁻¹ * (F0 : Rational)⁻¹) -
              facR * (((8 : Nat) : Rational)⁻¹ * (F0 : Rational)⁻¹)
              = (((4 : Nat) : Rational)⁻¹ - ((8 : Nat) : Rational)⁻¹) * (facR * (F0 : Rational)⁻¹) := by ring1
          _ = ((8 : Nat) : Rational)⁻¹ * (facR * (F0 : Rational)⁻¹) := by rw [hc]
          _ = facR * (((8 : Nat) : Rational)⁻¹ * (F0 : Rational)⁻¹) := by ring1
      rw [hsubEq] at hfinal
      exact hfinal

/-! ## Universal `GeometricApproximation` → `Division.Prepared` bridge & public theorems -/

/-- Turn an eventual squared lower bound `16 * marginSq` on a `GeometricApproximation` into
a certified `Division.Prepared` witness on its canonical coherent channel. -/
public def prepared_of_geometric_eventually_apart
    (g : GeometricApproximation) (marginSq : Rational) (hpos : 0 < marginSq)
    (hmargin : ∃ stage0 : Nat, ∀ stage : Nat, stage0 ≤ stage →
      16 * marginSq ≤ normSq (g.sample stage)) :
    Division.Prepared (CoherentNamed.ofApproximation g.toApproximation) := by
  apply prepared_of_eventually_apart_fast
    (CoherentNamed.ofApproximation g.toApproximation)
    (1 / 64 : Rational) (by decide +kernel)
    marginSq hpos
  obtain ⟨stage0, hstage0⟩ := hmargin
  have h2pos : 0 < 2 * marginSq := Arithmetic.mul_pos_direct (by decide +kernel) hpos
  let j0 : Nat := firstQuarterBelow 1 0 (2 * marginSq)
  refine ⟨j0, ?_⟩
  intro j hj
  rw [show (CoherentNamed.ofApproximation g.toApproximation).name = g.toApproximation.toNamed from rfl,
    Equivalence.Sampling.emittedSample_eq g.toApproximation j]
  let s : Nat := Equivalence.Sampling.emittedSampleIndex g.toApproximation j
  have hacc := Process.Sampling.stateAt_accurate g.toApproximation.toProcess
    (show g.toApproximation.toProcess.State from (0 : Nat)) j
  change g.toApproximation.radiusSq s < quarterRadius 1 j at hacc
  have hjLt : quarterRadius 1 j < 2 * marginSq :=
    (quarterRadius_antitone (by decide +kernel : (0 : Rational) ≤ 1) hj).trans_lt
      (firstQuarterBelow_accurate 1 (by decide +kernel) 0 (2 * marginSq) h2pos)
  have hradLt : g.toApproximation.radiusSq s < 2 * marginSq := hacc.trans hjLt
  let s' : Nat := s + stage0
  have hclose : normSq (g.sample s' - g.sample s) ≤ g.toApproximation.radiusSq s :=
    g.toApproximation.later_close (Nat.le_add_right s stage0)
  have hcloseLt : normSq (g.sample s' - g.sample s) < 2 * marginSq := hclose.trans_lt hradLt
  have hlarge : 16 * marginSq ≤ normSq (g.sample s') := hstage0 s' (Nat.le_add_left stage0 s)
  have htri : normSq (g.sample s') ≤
      2 * (normSq (g.sample s' - g.sample s) + normSq (g.sample s)) := by
    have hsplit : g.sample s' = (g.sample s' - g.sample s) + g.sample s := by ring1
    conv_lhs => rw [hsplit]
    exact Norm.Bounds.normSq_add_le_two (g.sample s' - g.sample s) (g.sample s)
  have hsum : 16 * marginSq ≤ 2 * (2 * marginSq + normSq (g.sample s)) := by
    have h1 := Arithmetic.add_le_add_right_direct hcloseLt.le (normSq (g.sample s))
    have h2 := Arithmetic.mul_le_mul_of_nonneg_left_direct h1 (by decide +kernel : (0 : Rational) ≤ 2)
    exact (hlarge.trans htri).trans h2
  have hlin : 2 * (2 * marginSq + normSq (g.sample s)) = 4 * marginSq + 2 * normSq (g.sample s) := by ring1
  rw [hlin] at hsum
  have h12 : 12 * marginSq ≤ 2 * normSq (g.sample s) := by
    have h := Arithmetic.sub_le_sub_right_direct hsum (4 * marginSq)
    have hL : 16 * marginSq - 4 * marginSq = 12 * marginSq := by ring1
    have hR : 4 * marginSq + 2 * normSq (g.sample s) - 4 * marginSq = 2 * normSq (g.sample s) := by ring1
    rw [hL, hR] at h
    exact h
  have h6 : 6 * marginSq ≤ normSq (g.sample s) := by
    have h := Arithmetic.mul_le_mul_of_nonneg_left_direct h12 (by decide +kernel : (0 : Rational) ≤ 1 / 2)
    have hc1 : (1 / 2 : Rational) * 12 = 6 := by decide +kernel
    have hc2 : (1 / 2 : Rational) * 2 = 1 := by decide +kernel
    have hL : (1 / 2 : Rational) * (12 * marginSq) = 6 * marginSq := by
      calc (1 / 2 : Rational) * (12 * marginSq) = ((1 / 2 : Rational) * 12) * marginSq := by ring1
        _ = 6 * marginSq := by rw [hc1]
    have hR : (1 / 2 : Rational) * (2 * normSq (g.sample s)) = normSq (g.sample s) := by
      calc (1 / 2 : Rational) * (2 * normSq (g.sample s)) = ((1 / 2 : Rational) * 2) * normSq (g.sample s) := by ring1
        _ = 1 * normSq (g.sample s) := by rw [hc2]
        _ = normSq (g.sample s) := by ring1
    rw [hL, hR] at h
    exact h
  exact (Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide +kernel : (4 : Rational) ≤ 6) hpos.le).trans h6

private def eFactorialGeometric : GeometricApproximation where
  sample := E.factorialSample
  errorScale := 10
  errorScale_nonneg := by decide +kernel
  later_close := E.factorialApproximation.later_close
  centerBound := 10
  centerBound_nonneg := by decide +kernel
  sample_bounded := E.factorialApproximation.sample_bounded

private def eFactorial_agrees_geometric :
    NamedEquivalent E.factorial.name eFactorialGeometric.toApproximation.toNamed :=
  Sequence.Name.Equivalence.approximationEquivalent_toNamed
    (Sequence.Equivalence.approximationEquivalentOfSamplesEq
      E.factorialApproximation eFactorialGeometric.toApproximation (fun _ => rfl))

public section

/-- Quantitative transcendence of `e` on finite Taylor truncations `truncatedExp 1 N`:
for every nonzero ascending integer polynomial `P`, eventually
`transcendenceEMarginSq P ≤ ‖P(truncatedExp 1 N)‖²`. -/
theorem eval_truncatedExp_one_eventually_ge (P : List Int) (hP : ∃ k : Nat, coeff P k ≠ 0) :
    ∃ N0 : Nat, ∀ N : Nat, N0 ≤ N →
      transcendenceEMarginSq P ≤
        normSq (eval P (truncatedExp 1 N)) := by
  have hc0 := stripLeadingZeros_const_ne_zero P hP
  obtain ⟨N0, hN0⟩ := transcendence_e_stripped (stripLeadingZeros P).2 hc0
  refine ⟨N0, ?_⟩
  intro N hN
  rw [eval_stripLeadingZeros (truncatedExp 1 N) P, Norm.Basic.normSq_mul, normSq_pow]
  have h1le : (1 : Rational) ≤ (normSq (truncatedExp (1 : Canonical) N)) ^ (stripLeadingZeros P).1 := by
    have hbase := eval_truncatedExp_one_ge_one N
    have hpow := Arithmetic.pow_le_pow_direct (by decide +kernel : (0 : Rational) ≤ 1) hbase
      (stripLeadingZeros P).1
    have h1p : ∀ k : Nat, (1 : Rational) ^ k = 1 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ihk => rw [pow_succ, ihk]; ring1
    rw [h1p] at hpow
    exact hpow
  have hP1 := hN0 N hN
  have hmul := Arithmetic.mul_le_mul_of_nonneg_right_direct h1le
    (Norm.Basic.normSq_nonneg (eval (stripLeadingZeros P).2 (truncatedExp 1 N)))
  calc transcendenceEMarginSq P
      ≤ normSq (eval (stripLeadingZeros P).2 (truncatedExp 1 N)) := hP1
    _ = 1 * normSq (eval (stripLeadingZeros P).2 (truncatedExp 1 N)) := by
          ring1
    _ ≤ normSq (truncatedExp 1 N) ^ (stripLeadingZeros P).1 *
          normSq (eval (stripLeadingZeros P).2 (truncatedExp 1 N)) := hmul

/-- Certified `Division.Prepared` witness for `P(E.factorial)` for every nonzero `P ∈ ℤ[X]`. -/
def prepared_poly_e_factorial (P : List Int) (hP : ∃ k : Nat, coeff P k ≠ 0) :
    Division.Prepared (Horner.polynomialEval (toDenseGaussian P) E.factorial) := by
  let poly := toDenseGaussian P
  let evalGeom := Evaluation.evaluate poly eFactorialGeometric
  let margin : Rational := transcendenceEMarginSq P / 16
  have hmarginPos : 0 < margin :=
    Field.div_pos_direct (transcendenceEMarginSq_pos P) (by decide +kernel)
  have hprepGeom : Division.Prepared (CoherentNamed.ofApproximation evalGeom.toApproximation) :=
    prepared_of_geometric_eventually_apart evalGeom margin hmarginPos (by
      obtain ⟨N0, hN0⟩ := eval_truncatedExp_one_eventually_ge P hP
      refine ⟨N0, ?_⟩
      intro stage hstage
      have h16 : 16 * margin = transcendenceEMarginSq P := by
        dsimp only [margin]
        rw [Fraction.Field.mul_comm]
        exact Fraction.Field.div_mul_cancel_of_ne _ 16 (by decide +kernel)
      rw [h16]
      change transcendenceEMarginSq P ≤ normSq ((toDenseGaussian P).eval (truncatedExp 1 (stage + 1)))
      rw [eval_toDenseGaussian]
      exact hN0 (stage + 1) (Nat.le_trans hstage (Nat.le_succ stage)))
  exact Division.Prepared.transport hprepGeom
    (CoherentEvaluation.evaluate_agrees poly E.factorial eFactorialGeometric eFactorial_agrees_geometric).symm

/-- Certified `Division.Prepared` witness for `P(E.horner)` for every nonzero `P ∈ ℤ[X]`. -/
def prepared_poly_e_horner (P : List Int) (hP : ∃ k : Nat, coeff P k ≠ 0) :
    Division.Prepared (Horner.polynomialEval (toDenseGaussian P) E.horner) := by
  let poly := toDenseGaussian P
  have h1 := CoherentEvaluation.evaluate_agrees poly E.factorial eFactorialGeometric eFactorial_agrees_geometric
  have h2 := CoherentEvaluation.evaluate_agrees poly E.horner eFactorialGeometric
    (E.factorial_equivalent_horner.symm.trans eFactorial_agrees_geometric)
  exact Division.Prepared.transport (prepared_poly_e_factorial P hP) (h1.trans h2.symm)

/-- Certified `Division.Prepared` witness for `P(exp(1))` on the automatic range-reduced exponential channel. -/
def prepared_poly_e_automatic (P : List Int) (hP : ∃ k : Nat, coeff P k ≠ 0) :
    Division.Prepared
      (Horner.polynomialEval (toDenseGaussian P) (Progressive.Range.Coherent.exp (Named.exact 1))) := by
  let poly := toDenseGaussian P
  have h1 := CoherentEvaluation.evaluate_agrees poly E.horner eFactorialGeometric
    (E.factorial_equivalent_horner.symm.trans eFactorial_agrees_geometric)
  have h2 := CoherentEvaluation.evaluate_agrees poly (Progressive.Range.Coherent.exp (Named.exact 1))
    eFactorialGeometric
    (E.automatic_equivalent_horner.trans (E.factorial_equivalent_horner.symm.trans eFactorial_agrees_geometric))
  exact Division.Prepared.transport (prepared_poly_e_horner P hP) (h1.trans h2.symm)

end

end Purelib.NumberTheory.Transcendence.TranscendenceE
