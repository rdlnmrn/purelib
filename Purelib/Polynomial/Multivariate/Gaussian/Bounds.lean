module

import Purelib.Algebra.NatCast
public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Power
public import Purelib.Data.Gaussian.Power.Bounds
public import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
public import Purelib.Polynomial.Multivariate.Evaluation
public import Purelib.Polynomial.Multivariate.Sparse
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Explicit norm-squared magnitude and Lipschitz bounds for Gaussian sparse polynomials

Every canonical multivariate Gaussian polynomial admits executable rational magnitude
and Lipschitz bounds on any squared-norm ball. The bounds scale linearly in the number
of retained terms via Cauchy–Schwarz weighting rather than exponentially.
-/

public section

namespace Purelib.Polynomial.Multivariate.Gaussian.Bounds

open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg normSq_zero normSq_one normSq_mul)
open Purelib.Data.Gaussian.Power.Bounds.ApproximationQuotientVariation
  (powerSlope powerSlope_nonnegative normSq_pow_sub_pow_le)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Field (div_eq_mul_inv_direct mul_inv_cancel)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial.Multivariate

/-- Every rational square is nonnegative. -/
private theorem ratSq_nonneg (x : Rational) : (0 : Rational) ≤ x ^ 2 := by
  have h := normSq_nonneg (⟨x, 0⟩ : Canonical)
  have eq : normSq (⟨x, 0⟩ : Canonical) = x ^ 2 := by
    change x ^ 2 + 0 ^ 2 = x ^ 2
    ring1
  rwa [eq] at h

/-- Squared-norm parallelogram upper bound `|u + v|² ≤ 2 |u|² + 2 |v|²`. -/
theorem normSq_add_le_double (u v : Canonical) :
    normSq (u + v) ≤ 2 * normSq u + 2 * normSq v := by
  have diffNonneg : (0 : Rational) ≤ (u.re - v.re) ^ 2 + (u.im - v.im) ^ 2 :=
    add_nonneg (ratSq_nonneg _) (ratSq_nonneg _)
  have identity : 2 * normSq u + 2 * normSq v - normSq (u + v) =
      (u.re - v.re) ^ 2 + (u.im - v.im) ^ 2 := by
    change 2 * (u.re ^ 2 + u.im ^ 2) + 2 * (v.re ^ 2 + v.im ^ 2) -
        ((u.re + v.re) ^ 2 + (u.im + v.im) ^ 2) =
      (u.re - v.re) ^ 2 + (u.im - v.im) ^ 2
    ring1
  have hSub : (0 : Rational) ≤ 2 * normSq u + 2 * normSq v - normSq (u + v) := by
    rw [identity]
    exact diffNonneg
  exact Arithmetic.le_of_sub_nonneg_direct hSub

/-- Cauchy–Schwarz weighted sum step for `m ≥ 1`:
`|u + v|² ≤ (m + 1) |u|² + (m + 1) * s` whenever `|v|² ≤ m * s`. -/
private theorem normSq_add_le_succ_mul (m : Nat) (mPos : 0 < m) (u v : Canonical)
    (s : Rational) (hv : normSq v ≤ ((m : Nat) : Rational) * s) :
    normSq (u + v) ≤ (((m + 1 : Nat) : Rational)) * (normSq u + s) := by
  have mRatPos : (0 : Rational) < ((m : Nat) : Rational) :=
    Purelib.Data.Rat.Fraction.Cast.Order.natCast_pos_direct mPos
  have mCast : ((m + 1 : Nat) : Rational) = ((m : Nat) : Rational) + 1 := by
    have h := Purelib.Algebra.NatCast.add (R := Rational) m 1
    rw [Nat.cast_one] at h
    exact h
  have diffNonneg : (0 : Rational) ≤
      (((m : Nat) : Rational) * u.re - v.re) ^ 2 + (((m : Nat) : Rational) * u.im - v.im) ^ 2 :=
    add_nonneg (ratSq_nonneg _) (ratSq_nonneg _)
  have scaledIdentity :
      ((m : Nat) : Rational) * (((m : Nat) : Rational) + 1) * normSq u +
        (((m : Nat) : Rational) + 1) * normSq v -
        ((m : Nat) : Rational) * normSq (u + v) =
      (((m : Nat) : Rational) * u.re - v.re) ^ 2 +
        (((m : Nat) : Rational) * u.im - v.im) ^ 2 := by
    change ((m : Nat) : Rational) * (((m : Nat) : Rational) + 1) * (u.re ^ 2 + u.im ^ 2) +
        (((m : Nat) : Rational) + 1) * (v.re ^ 2 + v.im ^ 2) -
        ((m : Nat) : Rational) * ((u.re + v.re) ^ 2 + (u.im + v.im) ^ 2) =
      (((m : Nat) : Rational) * u.re - v.re) ^ 2 + (((m : Nat) : Rational) * u.im - v.im) ^ 2
    ring1
  have step1 : ((m : Nat) : Rational) * normSq (u + v) ≤
      ((m : Nat) : Rational) * (((m : Nat) : Rational) + 1) * normSq u +
        (((m : Nat) : Rational) + 1) * normSq v :=
    Arithmetic.le_of_sub_nonneg_direct (by rw [scaledIdentity]; exact diffNonneg)
  have mSuccNonneg : (0 : Rational) ≤ ((m : Nat) : Rational) + 1 :=
    add_nonneg mRatPos.le (by decide)
  have step2 : ((m : Nat) : Rational) * normSq (u + v) ≤
      ((m : Nat) : Rational) * ((((m : Nat) : Rational) + 1) * (normSq u + s)) := by
    calc
      ((m : Nat) : Rational) * normSq (u + v) ≤
          ((m : Nat) : Rational) * (((m : Nat) : Rational) + 1) * normSq u +
            (((m : Nat) : Rational) + 1) * normSq v := step1
      _ ≤ ((m : Nat) : Rational) * (((m : Nat) : Rational) + 1) * normSq u +
            (((m : Nat) : Rational) + 1) * (((m : Nat) : Rational) * s) :=
        Arithmetic.add_le_add_direct (Basic.le_refl _)
          (Arithmetic.mul_le_mul_of_nonneg_left_direct hv mSuccNonneg)
      _ = ((m : Nat) : Rational) * ((((m : Nat) : Rational) + 1) * (normSq u + s)) := by ring1
  have mNe : ((m : Nat) : Rational) ≠ 0 :=
    fun z => by rw [z] at mRatPos; exact lt_irrefl _ mRatPos
  have invPos : (0 : Rational) < (((m : Nat) : Rational))⁻¹ :=
    Field.inv_pos_direct mRatPos
  have done := Arithmetic.mul_le_mul_of_nonneg_left_direct step2 invPos.le
  have cancelL : ∀ x : Rational, (((m : Nat) : Rational))⁻¹ * (((m : Nat) : Rational) * x) = x := by
    intro x
    calc
      _ = (((m : Nat) : Rational) * (((m : Nat) : Rational))⁻¹) * x := by ring1
      _ = 1 * x := by rw [mul_inv_cancel _ mNe]
      _ = x := one_mul x
  rw [cancelL, cancelL, ← mCast] at done
  exact done

/-- Total degree of a finite monomial. -/
@[expose] def monomialTotalDegree : {arity : Nat} → Monomial arity → Nat
  | 0, .nil => 0
  | _ + 1, .cons exponent tail => exponent + monomialTotalDegree tail

/-- Squared-norm upper bound `B^(totalDegree m)` for a monomial on `{∀ i, |x i|² ≤ B}`. -/
@[expose] def monomialNormSqBound {arity : Nat} (m : Monomial arity) (B : Rational) : Rational :=
  B ^ monomialTotalDegree m

/-- `monomialNormSqBound` is nonnegative whenever `0 ≤ B`. -/
theorem monomialNormSqBound_nonneg {arity : Nat} (m : Monomial arity) {B : Rational}
    (hB : 0 ≤ B) : 0 ≤ monomialNormSqBound m B :=
  Arithmetic.pow_nonneg_direct hB (monomialTotalDegree m)

/-- Squared-norm bound for monomial evaluation on a coordinate squared-norm box. -/
theorem normSq_monomial_eval_le : {arity : Nat} → (m : Monomial arity) → {B : Rational} →
    0 ≤ B → (x : Fin arity → Canonical) → (∀ i, normSq (x i) ≤ B) →
    normSq (m.eval x) ≤ monomialNormSqBound m B
  | 0, .nil, _, _, _, _ => by
      change normSq 1 ≤ _
      rw [normSq_one, monomialNormSqBound, monomialTotalDegree, pow_zero]
  | _ + 1, .cons exponent tail, B, hB, x, hx => by
      change normSq (x 0 ^ exponent * tail.eval (fun i => x i.succ)) ≤
        B ^ (exponent + monomialTotalDegree tail)
      rw [normSq_mul, Norm.Power.normSq_pow, pow_add]
      have hHead : normSq (x 0) ^ exponent ≤ B ^ exponent :=
        Arithmetic.pow_le_pow_direct (normSq_nonneg _) (hx 0) exponent
      have hTail : normSq (tail.eval (fun i => x i.succ)) ≤ B ^ monomialTotalDegree tail :=
        normSq_monomial_eval_le tail hB (fun i => x i.succ) (fun i => hx i.succ)
      exact Arithmetic.mul_le_mul_direct hHead hTail (normSq_nonneg _)
        (Arithmetic.pow_nonneg_direct hB exponent)

/-- Squared-norm Lipschitz coefficient for a monomial on `{∀ i, |x i|² ≤ B}`. -/
@[expose] def monomialLipschitzSqBound : {arity : Nat} → Monomial arity → Rational → Rational
  | 0, .nil, _ => 0
  | _ + 1, .cons exponent tail, B =>
      2 * (powerSlope B exponent * monomialNormSqBound tail B +
        B ^ exponent * monomialLipschitzSqBound tail B)

/-- `monomialLipschitzSqBound` is nonnegative whenever `0 ≤ B`. -/
theorem monomialLipschitzSqBound_nonneg : {arity : Nat} → (m : Monomial arity) → {B : Rational} →
    0 ≤ B → 0 ≤ monomialLipschitzSqBound m B
  | 0, .nil, _, _ => Basic.le_refl 0
  | _ + 1, .cons exponent tail, B, hB =>
      Arithmetic.mul_nonneg_direct (by decide)
        (add_nonneg
          (Arithmetic.mul_nonneg_direct (powerSlope_nonnegative hB exponent)
            (monomialNormSqBound_nonneg tail hB))
          (Arithmetic.mul_nonneg_direct (Arithmetic.pow_nonneg_direct hB exponent)
            (monomialLipschitzSqBound_nonneg tail hB)))

/-- Squared-norm Lipschitz bound for monomial evaluation on a coordinate squared-norm box. -/
theorem normSq_monomial_eval_sub_le : {arity : Nat} → (m : Monomial arity) → {B d : Rational} →
    0 ≤ B → 0 ≤ d → (x y : Fin arity → Canonical) →
    (∀ i, normSq (x i) ≤ B) → (∀ i, normSq (y i) ≤ B) →
    (∀ i, normSq (x i - y i) ≤ d) →
    normSq (m.eval x - m.eval y) ≤ monomialLipschitzSqBound m B * d
  | 0, .nil, _, d, _, hd, _, _, _, _, _ => by
      change normSq ((1 : Canonical) - 1) ≤ 0 * d
      rw [sub_self, normSq_zero, zero_mul]
  | _ + 1, .cons exponent tail, B, d, hB, hd, x, y, hx, hy, hxy => by
      change normSq (x 0 ^ exponent * tail.eval (fun i => x i.succ) -
          y 0 ^ exponent * tail.eval (fun i => y i.succ)) ≤
        2 * (powerSlope B exponent * monomialNormSqBound tail B +
          B ^ exponent * monomialLipschitzSqBound tail B) * d
      have splitEq :
          x 0 ^ exponent * tail.eval (fun i => x i.succ) -
            y 0 ^ exponent * tail.eval (fun i => y i.succ) =
          (x 0 ^ exponent - y 0 ^ exponent) * tail.eval (fun i => x i.succ) +
            y 0 ^ exponent * (tail.eval (fun i => x i.succ) - tail.eval (fun i => y i.succ)) := by
        ring1
      rw [splitEq]
      have hPowDiff : normSq (x 0 ^ exponent - y 0 ^ exponent) ≤ powerSlope B exponent * d :=
        (normSq_pow_sub_pow_le hB exponent (hx 0) (hy 0)).trans
          (Arithmetic.mul_le_mul_of_nonneg_left_direct (hxy 0) (powerSlope_nonnegative hB exponent))
      have hTailVal : normSq (tail.eval (fun i => x i.succ)) ≤ monomialNormSqBound tail B :=
        normSq_monomial_eval_le tail hB (fun i => x i.succ) (fun i => hx i.succ)
      have hTerm1 : normSq ((x 0 ^ exponent - y 0 ^ exponent) * tail.eval (fun i => x i.succ)) ≤
          powerSlope B exponent * monomialNormSqBound tail B * d := by
        rw [normSq_mul]
        calc
          normSq (x 0 ^ exponent - y 0 ^ exponent) * normSq (tail.eval (fun i => x i.succ)) ≤
              (powerSlope B exponent * d) * monomialNormSqBound tail B :=
            Arithmetic.mul_le_mul_direct hPowDiff hTailVal (normSq_nonneg _)
              (Arithmetic.mul_nonneg_direct (powerSlope_nonnegative hB exponent) hd)
          _ = powerSlope B exponent * monomialNormSqBound tail B * d := by ring1
      have hYPow : normSq (y 0 ^ exponent) ≤ B ^ exponent := by
        rw [Norm.Power.normSq_pow]
        exact Arithmetic.pow_le_pow_direct (normSq_nonneg _) (hy 0) exponent
      have hTailDiff : normSq (tail.eval (fun i => x i.succ) - tail.eval (fun i => y i.succ)) ≤
          monomialLipschitzSqBound tail B * d :=
        normSq_monomial_eval_sub_le tail hB hd (fun i => x i.succ) (fun i => y i.succ)
          (fun i => hx i.succ) (fun i => hy i.succ) (fun i => hxy i.succ)
      have hTerm2 : normSq (y 0 ^ exponent *
          (tail.eval (fun i => x i.succ) - tail.eval (fun i => y i.succ))) ≤
          B ^ exponent * monomialLipschitzSqBound tail B * d := by
        rw [normSq_mul]
        calc
          normSq (y 0 ^ exponent) *
              normSq (tail.eval (fun i => x i.succ) - tail.eval (fun i => y i.succ)) ≤
            B ^ exponent * (monomialLipschitzSqBound tail B * d) :=
            Arithmetic.mul_le_mul_direct hYPow hTailDiff (normSq_nonneg _)
              (Arithmetic.pow_nonneg_direct hB exponent)
          _ = B ^ exponent * monomialLipschitzSqBound tail B * d := by ring1
      calc
        normSq ((x 0 ^ exponent - y 0 ^ exponent) * tail.eval (fun i => x i.succ) +
            y 0 ^ exponent * (tail.eval (fun i => x i.succ) - tail.eval (fun i => y i.succ))) ≤
          2 * normSq ((x 0 ^ exponent - y 0 ^ exponent) * tail.eval (fun i => x i.succ)) +
            2 * normSq (y 0 ^ exponent *
              (tail.eval (fun i => x i.succ) - tail.eval (fun i => y i.succ))) :=
          normSq_add_le_double _ _
        _ ≤ 2 * (powerSlope B exponent * monomialNormSqBound tail B * d) +
            2 * (B ^ exponent * monomialLipschitzSqBound tail B * d) :=
          Arithmetic.add_le_add_direct
            (Arithmetic.mul_le_mul_of_nonneg_left_direct hTerm1 (by decide))
            (Arithmetic.mul_le_mul_of_nonneg_left_direct hTerm2 (by decide))
        _ = 2 * (powerSlope B exponent * monomialNormSqBound tail B +
            B ^ exponent * monomialLipschitzSqBound tail B) * d := by ring1

/-- Sum of per-term squared-norm upper bounds for a term list. -/
@[expose] def termsNormSqSum {arity : Nat} (B : Rational) : List (Term Canonical arity) → Rational
  | [] => 0
  | term :: rest =>
      normSq term.coefficient * monomialNormSqBound term.monomial B + termsNormSqSum B rest

/-- `termsNormSqSum` is nonnegative whenever `0 ≤ B`. -/
theorem termsNormSqSum_nonneg {arity : Nat} {B : Rational} (hB : 0 ≤ B) :
    (terms : List (Term Canonical arity)) → 0 ≤ termsNormSqSum B terms
  | [] => Basic.le_refl 0
  | term :: rest =>
      add_nonneg
        (Arithmetic.mul_nonneg_direct (normSq_nonneg _) (monomialNormSqBound_nonneg term.monomial hB))
        (termsNormSqSum_nonneg hB rest)

/-- Cauchy–Schwarz bound for term-list evaluation. -/
theorem normSq_terms_eval_le {arity : Nat} {B : Rational} (hB : 0 ≤ B)
    (x : Fin arity → Canonical) (hx : ∀ i, normSq (x i) ≤ B) :
    (terms : List (Term Canonical arity)) →
    normSq (Terms.eval x terms) ≤ ((terms.length : Nat) : Rational) * termsNormSqSum B terms
  | [] => by
      change normSq 0 ≤ ((0 : Nat) : Rational) * 0
      rw [normSq_zero, mul_zero]
  | [term] => by
      change normSq (term.coefficient * term.monomial.eval x + 0) ≤
        ((1 : Nat) : Rational) * (normSq term.coefficient * monomialNormSqBound term.monomial B + 0)
      rw [add_zero, add_zero, Nat.cast_one, one_mul, normSq_mul]
      exact Arithmetic.mul_le_mul_of_nonneg_left_direct
        (normSq_monomial_eval_le term.monomial hB x hx) (normSq_nonneg _)
  | term :: next :: rest => by
      have ih := normSq_terms_eval_le hB x hx (next :: rest)
      have hHead : normSq (term.eval x) ≤
          normSq term.coefficient * monomialNormSqBound term.monomial B := by
        change normSq (term.coefficient * term.monomial.eval x) ≤ _
        rw [normSq_mul]
        exact Arithmetic.mul_le_mul_of_nonneg_left_direct
          (normSq_monomial_eval_le term.monomial hB x hx) (normSq_nonneg _)
      have mPos : 0 < (next :: rest).length := Nat.succ_pos _
      have step := normSq_add_le_succ_mul (next :: rest).length mPos
        (term.eval x) (Terms.eval x (next :: rest)) (termsNormSqSum B (next :: rest)) ih
      have lenEq : (term :: next :: rest).length = (next :: rest).length + 1 := rfl
      rw [lenEq]
      calc
        normSq (Terms.eval x (term :: next :: rest)) ≤
            (((next :: rest).length + 1 : Nat) : Rational) *
              (normSq (term.eval x) + termsNormSqSum B (next :: rest)) := step
        _ ≤ (((next :: rest).length + 1 : Nat) : Rational) *
              (normSq term.coefficient * monomialNormSqBound term.monomial B +
                termsNormSqSum B (next :: rest)) :=
          Arithmetic.mul_le_mul_of_nonneg_left_direct
            (Arithmetic.add_le_add_right_direct hHead _)
            (Purelib.Data.Rat.Fraction.Cast.Order.natCast_pos_direct (Nat.succ_pos _)).le

/-- Sum of per-term squared-norm Lipschitz coefficients for a term list. -/
@[expose] def termsLipschitzSqSum {arity : Nat} (B : Rational) : List (Term Canonical arity) → Rational
  | [] => 0
  | term :: rest =>
      normSq term.coefficient * monomialLipschitzSqBound term.monomial B + termsLipschitzSqSum B rest

/-- `termsLipschitzSqSum` is nonnegative whenever `0 ≤ B`. -/
theorem termsLipschitzSqSum_nonneg {arity : Nat} {B : Rational} (hB : 0 ≤ B) :
    (terms : List (Term Canonical arity)) → 0 ≤ termsLipschitzSqSum B terms
  | [] => Basic.le_refl 0
  | term :: rest =>
      add_nonneg
        (Arithmetic.mul_nonneg_direct (normSq_nonneg _)
          (monomialLipschitzSqBound_nonneg term.monomial hB))
        (termsLipschitzSqSum_nonneg hB rest)

/-- Cauchy–Schwarz Lipschitz bound for term-list evaluation. -/
theorem normSq_terms_eval_sub_le {arity : Nat} {B d : Rational} (hB : 0 ≤ B) (hd : 0 ≤ d)
    (x y : Fin arity → Canonical)
    (hx : ∀ i, normSq (x i) ≤ B) (hy : ∀ i, normSq (y i) ≤ B)
    (hxy : ∀ i, normSq (x i - y i) ≤ d) :
    (terms : List (Term Canonical arity)) →
    normSq (Terms.eval x terms - Terms.eval y terms) ≤
      ((terms.length : Nat) : Rational) * termsLipschitzSqSum B terms * d
  | [] => by
      change normSq ((0 : Canonical) - 0) ≤ ((0 : Nat) : Rational) * 0 * d
      rw [sub_self, normSq_zero, mul_zero, zero_mul]
  | [term] => by
      change normSq ((term.eval x + 0) - (term.eval y + 0)) ≤
        ((1 : Nat) : Rational) * (normSq term.coefficient * monomialLipschitzSqBound term.monomial B + 0) * d
      rw [add_zero, add_zero, add_zero, Nat.cast_one, one_mul]
      have diffEq : term.eval x - term.eval y =
          term.coefficient * (term.monomial.eval x - term.monomial.eval y) := by
        change term.coefficient * term.monomial.eval x - term.coefficient * term.monomial.eval y = _
        ring1
      rw [diffEq, normSq_mul]
      calc
        normSq term.coefficient * normSq (term.monomial.eval x - term.monomial.eval y) ≤
            normSq term.coefficient * (monomialLipschitzSqBound term.monomial B * d) :=
          Arithmetic.mul_le_mul_of_nonneg_left_direct
            (normSq_monomial_eval_sub_le term.monomial hB hd x y hx hy hxy) (normSq_nonneg _)
        _ = normSq term.coefficient * monomialLipschitzSqBound term.monomial B * d := by ring1
  | term :: next :: rest => by
      have ih := normSq_terms_eval_sub_le hB hd x y hx hy hxy (next :: rest)
      have splitEq : Terms.eval x (term :: next :: rest) - Terms.eval y (term :: next :: rest) =
          (term.eval x - term.eval y) +
            (Terms.eval x (next :: rest) - Terms.eval y (next :: rest)) := by
        change (term.eval x + Terms.eval x (next :: rest)) -
            (term.eval y + Terms.eval y (next :: rest)) = _
        ring1
      have hHead : normSq (term.eval x - term.eval y) ≤
          normSq term.coefficient * monomialLipschitzSqBound term.monomial B * d := by
        have diffEq : term.eval x - term.eval y =
            term.coefficient * (term.monomial.eval x - term.monomial.eval y) := by
          change term.coefficient * term.monomial.eval x - term.coefficient * term.monomial.eval y = _
          ring1
        rw [diffEq, normSq_mul]
        calc
          normSq term.coefficient * normSq (term.monomial.eval x - term.monomial.eval y) ≤
              normSq term.coefficient * (monomialLipschitzSqBound term.monomial B * d) :=
            Arithmetic.mul_le_mul_of_nonneg_left_direct
              (normSq_monomial_eval_sub_le term.monomial hB hd x y hx hy hxy) (normSq_nonneg _)
          _ = normSq term.coefficient * monomialLipschitzSqBound term.monomial B * d := by ring1
      have mPos : 0 < (next :: rest).length := Nat.succ_pos _
      have ihAssoc : normSq (Terms.eval x (next :: rest) - Terms.eval y (next :: rest)) ≤
          (((next :: rest).length : Nat) : Rational) * (termsLipschitzSqSum B (next :: rest) * d) := by
        calc
          _ ≤ (((next :: rest).length : Nat) : Rational) * termsLipschitzSqSum B (next :: rest) * d := ih
          _ = (((next :: rest).length : Nat) : Rational) * (termsLipschitzSqSum B (next :: rest) * d) := by
            ring1
      have step := normSq_add_le_succ_mul (next :: rest).length mPos
        (term.eval x - term.eval y)
        (Terms.eval x (next :: rest) - Terms.eval y (next :: rest))
        (termsLipschitzSqSum B (next :: rest) * d) ihAssoc
      have lenEq : (term :: next :: rest).length = (next :: rest).length + 1 := rfl
      rw [splitEq, lenEq]
      calc
        normSq ((term.eval x - term.eval y) +
            (Terms.eval x (next :: rest) - Terms.eval y (next :: rest))) ≤
          (((next :: rest).length + 1 : Nat) : Rational) *
            (normSq (term.eval x - term.eval y) + termsLipschitzSqSum B (next :: rest) * d) := step
        _ ≤ (((next :: rest).length + 1 : Nat) : Rational) *
            (normSq term.coefficient * monomialLipschitzSqBound term.monomial B * d +
              termsLipschitzSqSum B (next :: rest) * d) :=
          Arithmetic.mul_le_mul_of_nonneg_left_direct
            (Arithmetic.add_le_add_right_direct hHead _)
            (Purelib.Data.Rat.Fraction.Cast.Order.natCast_pos_direct (Nat.succ_pos _)).le
        _ = (((next :: rest).length + 1 : Nat) : Rational) *
            (normSq term.coefficient * monomialLipschitzSqBound term.monomial B +
              termsLipschitzSqSum B (next :: rest)) * d := by ring1

/-- Explicit squared-norm upper bound for a sparse Gaussian polynomial on `{∀ i, |x i|² ≤ B}`. -/
@[expose] def normSqBound {arity : Nat} (f : Sparse Canonical arity) (B : Rational) : Rational :=
  ((f.terms.length : Nat) : Rational) * termsNormSqSum B f.terms

/-- `normSqBound` is nonnegative whenever `0 ≤ B`. -/
theorem normSqBound_nonneg {arity : Nat} (f : Sparse Canonical arity) {B : Rational}
    (hB : 0 ≤ B) : 0 ≤ normSqBound f B :=
  Arithmetic.mul_nonneg_direct
    (Purelib.Data.Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _))
    (termsNormSqSum_nonneg hB f.terms)

/-- Explicit squared-norm magnitude bound for evaluating `f : Sparse Canonical arity`. -/
theorem normSq_eval_le {arity : Nat} (f : Sparse Canonical arity) {B : Rational} (hB : 0 ≤ B)
    (x : Fin arity → Canonical) (hx : ∀ i, normSq (x i) ≤ B) :
    normSq (f.eval x) ≤ normSqBound f B :=
  normSq_terms_eval_le hB x hx f.terms

/-- Explicit squared-norm Lipschitz constant for `f : Sparse Canonical arity` on `{∀ i, |x i|² ≤ B}`. -/
@[expose] def lipschitzSqBound {arity : Nat} (f : Sparse Canonical arity) (B : Rational) : Rational :=
  ((f.terms.length : Nat) : Rational) * termsLipschitzSqSum B f.terms

/-- `lipschitzSqBound` is nonnegative whenever `0 ≤ B`. -/
theorem lipschitzSqBound_nonneg {arity : Nat} (f : Sparse Canonical arity) {B : Rational}
    (hB : 0 ≤ B) : 0 ≤ lipschitzSqBound f B :=
  Arithmetic.mul_nonneg_direct
    (Purelib.Data.Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _))
    (termsLipschitzSqSum_nonneg hB f.terms)

/-- Explicit squared-norm Lipschitz bound for `f : Sparse Canonical arity`. -/
theorem normSq_eval_sub_le {arity : Nat} (f : Sparse Canonical arity) {B d : Rational}
    (hB : 0 ≤ B) (hd : 0 ≤ d) (x y : Fin arity → Canonical)
    (hx : ∀ i, normSq (x i) ≤ B) (hy : ∀ i, normSq (y i) ≤ B)
    (hxy : ∀ i, normSq (x i - y i) ≤ d) :
    normSq (f.eval x - f.eval y) ≤ lipschitzSqBound f B * d :=
  normSq_terms_eval_sub_le hB hd x y hx hy hxy f.terms

/-- Maximum squared norm among the first `k` coordinates of a point tuple. -/
@[expose] def maxCoordNormSq {arity : Nat} (c : Fin arity → Canonical) : Nat → Rational
  | 0 => 0
  | k + 1 =>
      let prev := maxCoordNormSq c k
      if hk : k < arity then max prev (normSq (c ⟨k, hk⟩)) else prev

/-- `maxCoordNormSq` is nonnegative. -/
theorem maxCoordNormSq_nonneg {arity : Nat} (c : Fin arity → Canonical) :
    (k : Nat) → 0 ≤ maxCoordNormSq c k
  | 0 => Basic.le_refl 0
  | k + 1 => by
      unfold maxCoordNormSq
      split
      · exact (maxCoordNormSq_nonneg c k).trans (Basic.le_max_left _ _)
      · exact maxCoordNormSq_nonneg c k

/-- Every coordinate with index `< k` has squared norm at most `maxCoordNormSq c k`. -/
theorem normSq_le_maxCoordNormSq {arity : Nat} (c : Fin arity → Canonical) :
    (k : Nat) → (i : Fin arity) → i.val < k → normSq (c i) ≤ maxCoordNormSq c k
  | 0, _, h => nomatch h
  | k + 1, i, hi => by
      unfold maxCoordNormSq
      by_cases eqK : i.val = k
      · have hk : k < arity := eqK ▸ i.isLt
        rw [dite_eq_left hk]
        have eqFin : i = ⟨k, hk⟩ := Fin.ext eqK
        rw [eqFin]
        exact Basic.le_max_right _ _
      · have ltK : i.val < k := by omega0
        have prev := normSq_le_maxCoordNormSq c k i ltK
        split
        · exact prev.trans (Basic.le_max_left _ _)
        · exact prev

/-- Squared-norm radius around `c` forcing `|f(x) - f(c)|² < eps` for a single polynomial. -/
@[expose] def evalBallRadius {arity : Nat} (f : Sparse Canonical arity)
    (c : Fin arity → Canonical) (eps : Rational) : Rational :=
  let B := 2 * maxCoordNormSq c arity + 2
  min 1 (eps / (lipschitzSqBound f B + 1))

/-- `evalBallRadius` is strictly positive whenever `0 < eps`. -/
theorem evalBallRadius_pos {arity : Nat} (f : Sparse Canonical arity)
    (c : Fin arity → Canonical) {eps : Rational} (hEps : 0 < eps) :
    0 < evalBallRadius f c eps := by
  unfold evalBallRadius
  have hB : (0 : Rational) ≤ 2 * maxCoordNormSq c arity + 2 :=
    add_nonneg (Arithmetic.mul_nonneg_direct (by decide) (maxCoordNormSq_nonneg c arity)) (by decide)
  have hDen : (0 : Rational) < lipschitzSqBound f (2 * maxCoordNormSq c arity + 2) + 1 :=
    Arithmetic.add_pos_of_nonneg_of_pos_direct (lipschitzSqBound_nonneg f hB) (by decide)
  exact Basic.lt_min (by decide) (Field.div_pos_direct hEps hDen)

/-- Pointwise continuity certificate: points within `evalBallRadius f c eps` of `c`
evaluate strictly within `eps` of `f.eval c` in squared norm. -/
theorem normSq_eval_sub_lt_of_ballRadius {arity : Nat} (f : Sparse Canonical arity)
    (c : Fin arity → Canonical) {eps : Rational} (hEps : 0 < eps)
    (x : Fin arity → Canonical) (hx : ∀ i, normSq (x i - c i) ≤ evalBallRadius f c eps) :
    normSq (f.eval x - f.eval c) < eps := by
  let B := 2 * maxCoordNormSq c arity + 2
  have hB : (0 : Rational) ≤ B :=
    add_nonneg (Arithmetic.mul_nonneg_direct (by decide) (maxCoordNormSq_nonneg c arity)) (by decide)
  have rPos : 0 < evalBallRadius f c eps := evalBallRadius_pos f c hEps
  have rLeOne : evalBallRadius f c eps ≤ 1 := Basic.min_le_left _ _
  have hcB : ∀ i, normSq (c i) ≤ B := by
    intro i
    have hci := normSq_le_maxCoordNormSq c arity i i.isLt
    have hM := maxCoordNormSq_nonneg c arity
    calc
      normSq (c i) ≤ maxCoordNormSq c arity := hci
      _ ≤ 2 * maxCoordNormSq c arity + 2 := by
        have h1 : maxCoordNormSq c arity ≤ 2 * maxCoordNormSq c arity := by
          have : (0 : Rational) ≤ maxCoordNormSq c arity := hM
          exact Arithmetic.le_of_sub_nonneg_direct (by
            have eq : 2 * maxCoordNormSq c arity - maxCoordNormSq c arity = maxCoordNormSq c arity := by
              ring1
            rw [eq]; exact this)
        exact h1.trans (by
          calc
            2 * maxCoordNormSq c arity = 2 * maxCoordNormSq c arity + 0 := (add_zero _).symm
            _ ≤ 2 * maxCoordNormSq c arity + 2 :=
              Arithmetic.add_le_add_direct (Basic.le_refl _) (by decide))
  have hxB : ∀ i, normSq (x i) ≤ B := by
    intro i
    have splitEq : x i = (x i - c i) + c i := by ring1
    rw [splitEq]
    calc
      normSq ((x i - c i) + c i) ≤ 2 * normSq (x i - c i) + 2 * normSq (c i) :=
        normSq_add_le_double _ _
      _ ≤ 2 * 1 + 2 * maxCoordNormSq c arity :=
        Arithmetic.add_le_add_direct
          (Arithmetic.mul_le_mul_of_nonneg_left_direct ((hx i).trans rLeOne) (by decide))
          (Arithmetic.mul_le_mul_of_nonneg_left_direct (normSq_le_maxCoordNormSq c arity i i.isLt) (by decide))
      _ = B := by ring1
  have hLip := normSq_eval_sub_le f hB rPos.le x c hxB hcB hx
  have hL : 0 ≤ lipschitzSqBound f B := lipschitzSqBound_nonneg f hB
  have hDenPos : 0 < lipschitzSqBound f B + 1 :=
    Arithmetic.add_pos_of_nonneg_of_pos_direct hL (by decide)
  have rLeDiv : evalBallRadius f c eps ≤ eps / (lipschitzSqBound f B + 1) := Basic.min_le_right _ _
  have mulLt : lipschitzSqBound f B * evalBallRadius f c eps <
      (lipschitzSqBound f B + 1) * evalBallRadius f c eps := by
    have step : (0 : Rational) < 1 * evalBallRadius f c eps := by
      rw [one_mul]; exact rPos
    have eq : (lipschitzSqBound f B + 1) * evalBallRadius f c eps -
        lipschitzSqBound f B * evalBallRadius f c eps = 1 * evalBallRadius f c eps := by ring1
    exact Arithmetic.lt_of_sub_pos_direct (by rw [eq]; exact step)
  have boundLe : (lipschitzSqBound f B + 1) * evalBallRadius f c eps ≤ eps := by
    have hMul := Arithmetic.mul_le_mul_of_nonneg_left_direct rLeDiv hDenPos.le
    have hCancel : (lipschitzSqBound f B + 1) * (eps / (lipschitzSqBound f B + 1)) = eps := by
      have hNe : lipschitzSqBound f B + 1 ≠ 0 :=
        fun z => by rw [z] at hDenPos; exact lt_irrefl _ hDenPos
      rw [div_eq_mul_inv_direct]
      calc
        (lipschitzSqBound f B + 1) * (eps * (lipschitzSqBound f B + 1)⁻¹) =
            eps * ((lipschitzSqBound f B + 1) * (lipschitzSqBound f B + 1)⁻¹) := by ring1
        _ = eps * 1 := by rw [mul_inv_cancel _ hNe]
        _ = eps := mul_one eps
    rwa [hCancel] at hMul
  exact lt_of_le_of_lt hLip (lt_of_lt_of_le mulLt boundLe)

end Purelib.Polynomial.Multivariate.Gaussian.Bounds
