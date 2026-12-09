module
import Purelib.Data.Rat.Fraction.Cast

public import Purelib.Data.Function.Iterate
public import Purelib.Data.Rat.Interval.Basic
public import Purelib.Data.Rat.Interval.Width
public import Purelib.Dynamics.Rational.Covering
public import Purelib.Dynamics.Rational.OrbitBracket
public import Purelib.Dynamics.Rational.PeriodThree
public import Purelib.Polynomial.Dense.Basic
public import Purelib.Polynomial.Dense.Evaluation
public import Purelib.Polynomial.Dense.Rational.Basic
public import Purelib.Polynomial.Dense.Rational.Enclosure.Basic
import Purelib.Algebra.NatCast
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Dynamics.Rational.BracketCycle
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Purely rational dynamics for rational maps `P / Q ∈ ℚ(X)`

Lifts rational interval covering, finite-bisection pullback, certified
periodic-orbit brackets (clearing denominators into `P^[n](X) - X · Q^[n](X)`),
and the Period-Three Theorem to rational maps `R(x) = P(x) / Q(x)` whose
denominator `Q` is certified strictly positive on the working interval by
rational polynomial enclosure.
-/

public section
namespace Purelib.Dynamics.Rational.RationalMap

open Purelib.Algebra.Field
open Purelib.Data.Function (iterateMap)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Interval
open Purelib.Dynamics.Rational.Covering (Orientation polyX eval_polyX InteriorSub shrinkInterval)
open Purelib.Dynamics.Rational.OrbitBracket (SignChange)
open Purelib.Dynamics.Rational.PeriodThree (negInterval)
open Purelib.Dynamics.Rational.BracketCycle
  (absDiff absDiff_nonneg absDiff_comm absDiff_triangle absDiff_sq absDiff_self
   linearLipschitz one_le_linearLipschitz absDiff_eval_le bisectionDepth
   polyAbsBound one_le_polyAbsBound absDiff_eval_zero_le_polyAbsBound)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Enclosure.Basic (evaluate evaluate_contains)

/-! ### Scalar helpers -/

private theorem le_add_nn {a b : Rational} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := Arithmetic.add_le_add_direct (le_refl a) hb
  have hr : a + 0 = a := by ring1
  rw [hr] at h
  exact h

private theorem pow2_nat_pos : ∀ k : Nat, 0 < 2 ^ k
  | 0 => by decide
  | k + 1 => by rw [Nat.pow_succ]; have := pow2_nat_pos k; omega0

private theorem natCast_pow2 : ∀ k : Nat, ((2 ^ k : Nat) : Rational) = (2 : Rational) ^ k
  | 0 => rfl
  | k + 1 => by
      rw [Nat.pow_succ, Purelib.Algebra.NatCast.mul (2 ^ k) 2, natCast_pow2 k]; ring1

private theorem iterateMap_succ_outer {α : Type*} (f : α → α) :
    ∀ (n : Nat) (x : α), iterateMap f (n + 1) x = f (iterateMap f n x)
  | 0, _ => rfl
  | n + 1, x => iterateMap_succ_outer f n (f x)

private theorem eq_of_nonneg_sq_eq {a b : Rational} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsq : a ^ 2 = b ^ 2) : a = b := by
  by_cases h1 : a < b
  · exfalso
    have hp := lt_of_le_of_lt ha h1
    have hA := Arithmetic.mul_le_mul_of_nonneg_left_direct h1.le ha
    have hB := Arithmetic.mul_lt_mul_of_pos_right_direct h1 hp
    have s1 : a ^ 2 = a * a := by ring1
    have s2 : b ^ 2 = b * b := by ring1
    rw [s1, s2] at hsq; exact lt_irrefl _ (hsq ▸ lt_of_le_of_lt hA hB)
  · by_cases h2 : b < a
    · exfalso
      have hp := lt_of_le_of_lt hb h2
      have hA := Arithmetic.mul_le_mul_of_nonneg_left_direct h2.le hb
      have hB := Arithmetic.mul_lt_mul_of_pos_right_direct h2 hp
      have s1 : a ^ 2 = a * a := by ring1
      have s2 : b ^ 2 = b * b := by ring1
      rw [s1, s2] at hsq; exact lt_irrefl _ (hsq.symm ▸ lt_of_le_of_lt hA hB)
    · exact Basic.le_antisymm _ _ (le_of_not_gt h2) (le_of_not_gt h1)

private theorem pow_add_rat (a : Rational) (m : Nat) :
    ∀ n : Nat, a ^ (m + n) = a ^ m * a ^ n
  | 0 => by rw [Nat.add_zero]; ring1
  | n + 1 => by
      rw [← Nat.add_assoc]
      have h1 : a ^ (m + n + 1) = a ^ (m + n) * a := by ring1
      have h2 : a ^ (n + 1) = a ^ n * a := by ring1
      rw [h1, h2, pow_add_rat a m n]; ring1

private theorem mul_div_mul_left_ne {c a b : Rational} (hc : c ≠ 0) (hb : b ≠ 0) :
    (c * a) / (c * b) = a / b := by
  have hcb : c * b ≠ 0 := fun h => by
    have h1 := congrArg (c⁻¹ * ·) h
    have hl : c⁻¹ * (c * b) = (c * c⁻¹) * b := by ring1
    have hr : c⁻¹ * (0 : Rational) = 0 := by ring1
    rw [hl, hr, ExplicitField.mul_inv_cancel _ hc] at h1
    have hb1 : 1 * b = b := by ring1
    rw [hb1] at h1; exact hb h1
  simp only [ExplicitField.div_eq_mul_inv]
  have hinv : (c * b)⁻¹ = c⁻¹ * b⁻¹ := by
    calc
      (c * b)⁻¹ = (c * b)⁻¹ * 1 := by ring1
      _ = (c * b)⁻¹ * ((c * c⁻¹) * (b * b⁻¹)) := by
            rw [ExplicitField.mul_inv_cancel _ hc, ExplicitField.mul_inv_cancel _ hb]; ring1
      _ = ((c * b) * (c * b)⁻¹) * (c⁻¹ * b⁻¹) := by ring1
      _ = 1 * (c⁻¹ * b⁻¹) := by rw [ExplicitField.mul_inv_cancel _ hcb]
      _ = c⁻¹ * b⁻¹ := by ring1
  rw [hinv]
  calc
    c * a * (c⁻¹ * b⁻¹) = (c * c⁻¹) * (a * b⁻¹) := by ring1
    _ = 1 * (a * b⁻¹) := by rw [ExplicitField.mul_inv_cancel _ hc]
    _ = a * b⁻¹ := by ring1

/-! ### Rational maps and homogeneous cleared-denominator iteration -/

set_option genInjectivity false in
/-- A univariate rational map `R(x) = num(x) / den(x)` over `ℚ`. -/
structure RatMap where
  /-- Numerator polynomial `P ∈ ℚ[X]`. -/
  num : CoordinatePolynomial
  /-- Denominator polynomial `Q ∈ ℚ[X]`. -/
  den : CoordinatePolynomial

constructive_injectivity RatMap

namespace RatMap

/-- Evaluate a rational map `R` at `x ∈ ℚ`. -/
@[expose] def eval (R : RatMap) (x : Rational) : Rational :=
  R.num.eval x / R.den.eval x

/-- Enclosure certificate that `R.den` is strictly positive throughout `I`. -/
@[expose] def PosDenomOn (R : RatMap) (I : Interval.Bounds) : Prop :=
  0 < (evaluate R.den I).lower

/-- `PosDenomOn R I` guarantees `0 < R.den.eval x` for every `x ∈ I`. -/
theorem den_pos_of_mem {R : RatMap} {I : Interval.Bounds} (hPos : PosDenomOn R I)
    {x : Rational} (hx : I.Contains x) : 0 < R.den.eval x :=
  lt_of_lt_of_le hPos (evaluate_contains R.den I hx).1

/-- `PosDenomOn R I` transfers to any refining subinterval `J ⊆ I`. -/
theorem den_pos_of_refines {R : RatMap} {I J : Interval.Bounds}
    (hPos : PosDenomOn R I) (hRef : J.Refines I) {x : Rational} (hx : J.Contains x) :
    0 < R.den.eval x :=
  den_pos_of_mem hPos ⟨hRef.1.trans hx.1, hx.2.trans hRef.2⟩

/-- Identity rational map `X / 1`. -/
@[expose] def id : RatMap :=
  ⟨polyX, DensePolynomial.constant 1⟩

/-- Evaluating `RatMap.id` returns `x`. -/
theorem eval_id (x : Rational) : RatMap.id.eval x = x := by
  unfold eval id
  rw [eval_polyX, DensePolynomial.eval_constant]
  simp only [ExplicitField.div_eq_mul_inv]
  change x * 1 = x
  ring1

/-- `RatMap.id` has denominator identically `1`. -/
theorem id_den_eval (x : Rational) : RatMap.id.den.eval x = 1 :=
  DensePolynomial.eval_constant 1 x

end RatMap

/-- Polynomial power `B ^ k` by structural recursion. -/
@[expose] def polyPow (B : CoordinatePolynomial) : Nat → CoordinatePolynomial
  | 0 => DensePolynomial.constant 1
  | k + 1 => B * polyPow B k

/-- Evaluation of `polyPow B k` equals `(B.eval x) ^ k`. -/
theorem eval_polyPow (B : CoordinatePolynomial) (x : Rational) :
    ∀ k : Nat, (polyPow B k).eval x = (B.eval x) ^ k
  | 0 => DensePolynomial.eval_constant 1 x
  | k + 1 => by
      dsimp only [polyPow]
      rw [DensePolynomial.eval_mul, eval_polyPow B x k]
      ring1

/-- Homogeneous Horner accumulation of descending coefficients `cs` at `(A, B)`:
given `acc.eval x = (B.eval x)^k * a` and `bPow.eval x = (B.eval x)^(k + 1)`,
produces a polynomial evaluating to `(B.eval x)^(k + cs.length) * cs.foldl (· * (A/B) + ·) a`. -/
@[expose] def homogHornerAux (A B : CoordinatePolynomial) :
    List Rational → CoordinatePolynomial → CoordinatePolynomial → CoordinatePolynomial
  | [], acc, _ => acc
  | c :: cs, acc, bPow =>
      homogHornerAux A B cs (acc * A + DensePolynomial.constant c * bPow) (bPow * B)

private theorem eval_homogHornerAux (A B : CoordinatePolynomial) (x : Rational) (hB : B.eval x ≠ 0) :
    ∀ (cs : List Rational) (k : Nat) (a : Rational) (acc bPow : CoordinatePolynomial),
      acc.eval x = (B.eval x) ^ k * a →
      bPow.eval x = (B.eval x) ^ (k + 1) →
      (homogHornerAux A B cs acc bPow).eval x =
        (B.eval x) ^ (k + cs.length) *
          cs.foldl (fun u c => u * (A.eval x / B.eval x) + c) a
  | [], k, a, acc, _, hAcc, _ => by
      dsimp only [homogHornerAux, List.length, List.foldl]
      rw [Nat.add_zero, hAcc]
  | c :: cs, k, a, acc, bPow, hAcc, hBPow => by
      dsimp only [homogHornerAux, List.length, List.foldl]
      have hNextAcc : (acc * A + DensePolynomial.constant c * bPow).eval x =
          (B.eval x) ^ (k + 1) * (a * (A.eval x / B.eval x) + c) := by
        rw [DensePolynomial.eval_add, DensePolynomial.eval_mul, DensePolynomial.eval_mul,
            DensePolynomial.eval_constant, hAcc, hBPow]
        have hAB : (B.eval x) ^ k * a * A.eval x =
            (B.eval x) ^ (k + 1) * (a * (A.eval x / B.eval x)) := by
          have hp : (B.eval x) ^ (k + 1) = (B.eval x) ^ k * B.eval x := by ring1
          rw [hp]
          calc
            (B.eval x) ^ k * a * A.eval x
                = (B.eval x) ^ k * a * ((A.eval x / B.eval x) * B.eval x) := by
                    rw [Fraction.Field.div_mul_cancel_of_ne _ _ hB]
            _ = (B.eval x) ^ k * B.eval x * (a * (A.eval x / B.eval x)) := by ring1
        rw [hAB]; ring1
      have hNextB : (bPow * B).eval x = (B.eval x) ^ (k + 1 + 1) := by
        rw [DensePolynomial.eval_mul, hBPow]; ring1
      have hRec := eval_homogHornerAux A B x hB cs (k + 1) (a * (A.eval x / B.eval x) + c)
        (acc * A + DensePolynomial.constant c * bPow) (bPow * B) hNextAcc hNextB
      have hLen : k + 1 + cs.length = k + (cs.length + 1) := by omega0
      rw [hLen] at hRec
      exact hRec

/-- Homogeneous substitution `B ^ P.coeffs.length * P(A / B)` as a polynomial in `ℚ[X]`. -/
@[expose] def homogEval (P A B : CoordinatePolynomial) : CoordinatePolynomial :=
  homogHornerAux A B P.coeffs 0 B

/-- Pointwise evaluation identity for `homogEval`. -/
theorem eval_homogEval (P A B : CoordinatePolynomial) (x : Rational) (hB : B.eval x ≠ 0) :
    (homogEval P A B).eval x = (B.eval x) ^ P.coeffs.length * P.eval (A.eval x / B.eval x) := by
  unfold homogEval
  have h := eval_homogHornerAux A B x hB P.coeffs 0 0 0 B
    (by rw [DensePolynomial.eval_zero]; ring1) (by ring1)
  rw [Nat.zero_add] at h
  exact h

/-- Structural maximum of two natural numbers (propext-free). -/
@[expose] def natMax (a b : Nat) : Nat :=
  if a ≤ b then b else a

private theorem le_natMax_left (a b : Nat) : a ≤ natMax a b := by
  unfold natMax
  by_cases h : a ≤ b
  · rw [ite_eq_left h]; exact h
  · rw [ite_eq_right h]

private theorem le_natMax_right (a b : Nat) : b ≤ natMax a b := by
  unfold natMax
  by_cases h : a ≤ b
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]; omega0

/-- Homogeneous composition `R ∘ S` of rational maps `R` and `S`, clearing common denominator powers. -/
@[expose] def compRatMap (R S : RatMap) : RatMap :=
  let m := natMax R.num.coeffs.length R.den.coeffs.length
  { num := homogEval R.num S.num S.den * polyPow S.den (m - R.num.coeffs.length)
    den := homogEval R.den S.num S.den * polyPow S.den (m - R.den.coeffs.length) }

/-- Denominator positivity and evaluation identity for `compRatMap R S`. -/
theorem eval_compRatMap (R S : RatMap) (x : Rational)
    (hS : 0 < S.den.eval x) (hR : 0 < R.den.eval (S.eval x)) :
    0 < (compRatMap R S).den.eval x ∧ (compRatMap R S).eval x = R.eval (S.eval x) := by
  let m := natMax R.num.coeffs.length R.den.coeffs.length
  have hSNe : S.den.eval x ≠ 0 := ne_of_gt hS
  have hRNe : R.den.eval (S.eval x) ≠ 0 := ne_of_gt hR
  have hLeNum : R.num.coeffs.length ≤ m := le_natMax_left _ _
  have hLeDen : R.den.coeffs.length ≤ m := le_natMax_right _ _
  have hNumEq : (compRatMap R S).num.eval x = (S.den.eval x) ^ m * R.num.eval (S.eval x) := by
    dsimp only [compRatMap, RatMap.eval]
    rw [DensePolynomial.eval_mul, eval_homogEval R.num S.num S.den x hSNe, eval_polyPow]
    have hAdd : R.num.coeffs.length + (m - R.num.coeffs.length) = m := by omega0
    calc
      (S.den.eval x) ^ R.num.coeffs.length * R.num.eval (S.num.eval x / S.den.eval x) *
          (S.den.eval x) ^ (m - R.num.coeffs.length)
          = ((S.den.eval x) ^ R.num.coeffs.length * (S.den.eval x) ^ (m - R.num.coeffs.length)) *
              R.num.eval (S.num.eval x / S.den.eval x) := by ring1
      _ = (S.den.eval x) ^ m * R.num.eval (S.num.eval x / S.den.eval x) := by
            rw [← pow_add_rat, hAdd]
  have hDenEq : (compRatMap R S).den.eval x = (S.den.eval x) ^ m * R.den.eval (S.eval x) := by
    dsimp only [compRatMap, RatMap.eval]
    rw [DensePolynomial.eval_mul, eval_homogEval R.den S.num S.den x hSNe, eval_polyPow]
    have hAdd : R.den.coeffs.length + (m - R.den.coeffs.length) = m := by omega0
    calc
      (S.den.eval x) ^ R.den.coeffs.length * R.den.eval (S.num.eval x / S.den.eval x) *
          (S.den.eval x) ^ (m - R.den.coeffs.length)
          = ((S.den.eval x) ^ R.den.coeffs.length * (S.den.eval x) ^ (m - R.den.coeffs.length)) *
              R.den.eval (S.num.eval x / S.den.eval x) := by ring1
      _ = (S.den.eval x) ^ m * R.den.eval (S.num.eval x / S.den.eval x) := by
            rw [← pow_add_rat, hAdd]
  have hPowPos : 0 < (S.den.eval x) ^ m := Arithmetic.pow_pos_direct hS m
  refine ⟨by rw [hDenEq]; exact Arithmetic.mul_pos_direct hPowPos hR, ?_⟩
  unfold RatMap.eval
  rw [hNumEq, hDenEq]
  exact mul_div_mul_left_ne (ne_of_gt hPowPos) hRNe

/-- The `n`-th iterate `R^[n]` as a cleared rational map `(num_n, den_n)`. -/
@[expose] def iterRatMap (R : RatMap) : Nat → RatMap
  | 0 => RatMap.id
  | n + 1 => compRatMap R (iterRatMap R n)

/-- Whenever `R.den` stays positive at all orbit points `R^[0](x), …, R^[n-1](x)`,
`(iterRatMap R n).den.eval x > 0` and `(iterRatMap R n).eval x = iterateMap R.eval n x`. -/
theorem eval_iterRatMap (R : RatMap) (x : Rational) :
    ∀ n : Nat,
      (∀ s : Nat, s < n → 0 < R.den.eval (iterateMap R.eval s x)) →
      0 < (iterRatMap R n).den.eval x ∧ (iterRatMap R n).eval x = iterateMap R.eval n x
  | 0, _ => ⟨by rw [iterRatMap, RatMap.id_den_eval]; decide, RatMap.eval_id x⟩
  | n + 1, hOrb => by
      have ⟨hDenPrev, hEvalPrev⟩ := eval_iterRatMap R x n (fun s hs => hOrb s (by omega0))
      have hDenCur : 0 < R.den.eval ((iterRatMap R n).eval x) := by
        rw [hEvalPrev]; exact hOrb n (Nat.lt_succ_self n)
      have ⟨hDenNext, hEvalNext⟩ := eval_compRatMap R (iterRatMap R n) x hDenPrev hDenCur
      refine ⟨hDenNext, ?_⟩
      change (compRatMap R (iterRatMap R n)).eval x = iterateMap R.eval (n + 1) x
      rw [hEvalNext, hEvalPrev, iterateMap_succ_outer]

/-- Cleared-denominator period-`n` return polynomial `num_n(X) - X · den_n(X)` in `ℚ[X]`. -/
@[expose] def clearedReturnPoly (R : RatMap) (n : Nat) : CoordinatePolynomial :=
  (iterRatMap R n).num - polyX * (iterRatMap R n).den

/-- Evaluation identity: `(clearedReturnPoly R n).eval x = (iterRatMap R n).den.eval x * (R^[n](x) - x)`. -/
theorem eval_clearedReturnPoly (R : RatMap) (n : Nat) (x : Rational)
    (hDen : (iterRatMap R n).den.eval x ≠ 0) :
    (clearedReturnPoly R n).eval x =
      (iterRatMap R n).den.eval x * ((iterRatMap R n).eval x - x) := by
  unfold clearedReturnPoly RatMap.eval
  rw [DensePolynomial.eval_sub, DensePolynomial.eval_mul, eval_polyX]
  have h1 : (iterRatMap R n).den.eval x * ((iterRatMap R n).num.eval x / (iterRatMap R n).den.eval x) =
      (iterRatMap R n).num.eval x := by
    calc
      (iterRatMap R n).den.eval x * ((iterRatMap R n).num.eval x / (iterRatMap R n).den.eval x)
          = ((iterRatMap R n).num.eval x / (iterRatMap R n).den.eval x) * (iterRatMap R n).den.eval x := by
              ring1
      _ = (iterRatMap R n).num.eval x := Fraction.Field.div_mul_cancel_of_ne _ _ hDen
  calc
    (iterRatMap R n).num.eval x - x * (iterRatMap R n).den.eval x
        = (iterRatMap R n).den.eval x * ((iterRatMap R n).num.eval x / (iterRatMap R n).den.eval x) -
            x * (iterRatMap R n).den.eval x := by rw [h1]
    _ = (iterRatMap R n).den.eval x * ((iterRatMap R n).num.eval x / (iterRatMap R n).den.eval x - x) := by
          ring1

/-! ### Rational-map Lipschitz bound, covering, and pullback -/

/-- Rational endpoint covering of `target` by `R` on `source` with orientation `orient`. -/
@[expose] def RatMapCover (R : RatMap) (orient : Orientation) (source target : Interval.Bounds) : Prop :=
  match orient with
  | .inc => R.eval source.lower ≤ target.lower ∧ target.upper ≤ R.eval source.upper
  | .dec => R.eval source.upper ≤ target.lower ∧ target.upper ≤ R.eval source.lower

/-- Linear target-crossing polynomial `R.num - y · R.den`: for `R.den(x) > 0`,
its sign matches the sign of `R.eval x - y`. -/
@[expose] def targetPoly (R : RatMap) (y : Rational) : CoordinatePolynomial :=
  R.num - DensePolynomial.constant y * R.den

/-- Evaluation identity for `targetPoly R y`. -/
theorem eval_targetPoly (R : RatMap) (y x : Rational) (hDen : R.den.eval x ≠ 0) :
    (targetPoly R y).eval x = R.den.eval x * (R.eval x - y) := by
  unfold targetPoly RatMap.eval
  rw [DensePolynomial.eval_sub, DensePolynomial.eval_mul, DensePolynomial.eval_constant]
  have h1 : R.den.eval x * (R.num.eval x / R.den.eval x) = R.num.eval x := by
    calc
      R.den.eval x * (R.num.eval x / R.den.eval x) = (R.num.eval x / R.den.eval x) * R.den.eval x := by ring1
      _ = R.num.eval x := Fraction.Field.div_mul_cancel_of_ne _ _ hDen
  calc
    R.num.eval x - y * R.den.eval x
        = R.den.eval x * (R.num.eval x / R.den.eval x) - y * R.den.eval x := by rw [h1]
    _ = R.den.eval x * (R.num.eval x / R.den.eval x - y) := by ring1

/-- `R.eval x ≤ y` iff `(targetPoly R y).eval x ≤ 0` when `0 < R.den.eval x`. -/
private theorem eval_le_iff_targetPoly_nonpos {R : RatMap} {y x : Rational}
    (hPos : 0 < R.den.eval x) :
    R.eval x ≤ y ↔ (targetPoly R y).eval x ≤ 0 := by
  rw [eval_targetPoly R y x (ne_of_gt hPos)]
  constructor
  · intro h
    have hsub : R.eval x - y ≤ 0 := by
      have h1 := Arithmetic.add_le_add_right_direct h (-y)
      have hl : R.eval x + -y = R.eval x - y := by ring1
      have hr : y + -y = 0 := by ring1
      rw [hl, hr] at h1; exact h1
    have hm := Arithmetic.mul_le_mul_of_nonneg_left_direct hsub hPos.le
    have h0 : R.den.eval x * (0 : Rational) = 0 := by ring1
    rw [h0] at hm; exact hm
  · intro h
    by_cases hle : R.eval x ≤ y
    · exact hle
    · exfalso
      have hgt : 0 < R.eval x - y := by
        have h1 := Arithmetic.add_lt_add_right_direct (lt_of_not_ge hle) (-y)
        have hl : y + -y = 0 := by ring1
        have hr : R.eval x + -y = R.eval x - y := by ring1
        rw [hl, hr] at h1; exact h1
      exact lt_irrefl 0 (lt_of_lt_of_le (Arithmetic.mul_pos_direct hPos hgt) h)

/-- `y ≤ R.eval x` iff `0 ≤ (targetPoly R y).eval x` when `0 < R.den.eval x`. -/
private theorem le_eval_iff_targetPoly_nonneg {R : RatMap} {y x : Rational}
    (hPos : 0 < R.den.eval x) :
    y ≤ R.eval x ↔ 0 ≤ (targetPoly R y).eval x := by
  rw [eval_targetPoly R y x (ne_of_gt hPos)]
  constructor
  · intro h
    have hsub : 0 ≤ R.eval x - y := Arithmetic.sub_nonneg_direct h
    exact Arithmetic.mul_nonneg_direct hPos.le hsub
  · intro h
    by_cases hle : y ≤ R.eval x
    · exact hle
    · exfalso
      have hlt : R.eval x - y < 0 := by
        have h1 := Arithmetic.add_lt_add_right_direct (lt_of_not_ge hle) (-y)
        have hl : R.eval x + -y = R.eval x - y := by ring1
        have hr : y + -y = 0 := by ring1
        rw [hl, hr] at h1; exact h1
      have hneg : R.den.eval x * (R.eval x - y) < 0 := by
        have hm := Arithmetic.mul_lt_mul_of_pos_left_direct hPos hlt
        have h0 : R.den.eval x * (0 : Rational) = 0 := by ring1
        rw [h0] at hm; exact hm
      exact lt_irrefl 0 (lt_of_le_of_lt h hneg)

/-- Pure scalar helper: linear Lipschitz bound `M ≥ 1` for `R = num / den` on `D`
when `PosDenomOn R D`. -/
private def absDiff_eval_ratMap_le (R : RatMap) (D : Interval.Bounds) (hPos : R.PosDenomOn D) :
    { M : Rational // 1 ≤ M ∧
        ∀ {x y : Rational}, D.Contains x → D.Contains y →
          absDiff (R.eval x) (R.eval y) ≤ M * absDiff x y } := by
  let c := (evaluate R.den D).lower
  have hcPos : 0 < c := hPos
  have hc2Pos : 0 < c * c := Arithmetic.mul_pos_direct hcPos hcPos
  let Lp := linearLipschitz R.num D
  let Lq := linearLipschitz R.den D
  let Bp := polyAbsBound R.num D
  let Bq := polyAbsBound R.den D
  let M : Rational := 1 + (Lp * Bq + Bp * Lq) / (c * c)
  have hLpPos : 0 < Lp := lt_of_lt_of_le (by decide : (0 : Rational) < 1) (one_le_linearLipschitz _ _)
  have hLqPos : 0 < Lq := lt_of_lt_of_le (by decide : (0 : Rational) < 1) (one_le_linearLipschitz _ _)
  have hBpPos : 0 < Bp := lt_of_lt_of_le (by decide : (0 : Rational) < 1) (one_le_polyAbsBound _ _)
  have hBqPos : 0 < Bq := lt_of_lt_of_le (by decide : (0 : Rational) < 1) (one_le_polyAbsBound _ _)
  have hNumNn : 0 ≤ Lp * Bq + Bp * Lq := by
    have h1 := Arithmetic.add_le_add_direct
      (Arithmetic.mul_nonneg_direct hLpPos.le hBqPos.le)
      (Arithmetic.mul_nonneg_direct hBpPos.le hLqPos.le)
    have h0 : (0 : Rational) + 0 = 0 := by ring1
    rw [h0] at h1; exact h1
  have hFracNn : 0 ≤ (Lp * Bq + Bp * Lq) / (c * c) := Field.div_nonneg_direct hNumNn hc2Pos.le
  refine ⟨M, le_add_nn hFracNn, fun {x y} hx hy => ?_⟩
  have hQx : c ≤ R.den.eval x := (evaluate_contains R.den D hx).1
  have hQy : c ≤ R.den.eval y := (evaluate_contains R.den D hy).1
  have hQxPos : 0 < R.den.eval x := lt_of_lt_of_le hcPos hQx
  have hQyPos : 0 < R.den.eval y := lt_of_lt_of_le hcPos hQy
  have hQxQyPos : 0 < R.den.eval x * R.den.eval y := Arithmetic.mul_pos_direct hQxPos hQyPos
  have hC2Le : c * c ≤ R.den.eval x * R.den.eval y :=
    (Arithmetic.mul_le_mul_of_nonneg_left_direct hQy hcPos.le).trans
      (Arithmetic.mul_le_mul_of_nonneg_right_direct hQx hQyPos.le)
  have hCross : (R.eval x - R.eval y) * (R.den.eval x * R.den.eval y) =
      (R.num.eval x - R.num.eval y) * R.den.eval y + R.num.eval y * (R.den.eval y - R.den.eval x) := by
    unfold RatMap.eval
    calc
      (R.num.eval x / R.den.eval x - R.num.eval y / R.den.eval y) * (R.den.eval x * R.den.eval y)
          = ((R.num.eval x / R.den.eval x) * R.den.eval x) * R.den.eval y -
              ((R.num.eval y / R.den.eval y) * R.den.eval y) * R.den.eval x := by ring1
      _ = R.num.eval x * R.den.eval y - R.num.eval y * R.den.eval x := by
            rw [Fraction.Field.div_mul_cancel_of_ne _ _ (ne_of_gt hQxPos),
          Fraction.Field.div_mul_cancel_of_ne _ _ (ne_of_gt hQyPos)]
      _ = (R.num.eval x - R.num.eval y) * R.den.eval y + R.num.eval y * (R.den.eval y - R.den.eval x) := by
            ring1
  have hAbsProd : absDiff (R.eval x) (R.eval y) * (R.den.eval x * R.den.eval y) ≤
      (Lp * Bq + Bp * Lq) * absDiff x y := by
    have hMulAbs : absDiff (R.eval x) (R.eval y) * (R.den.eval x * R.den.eval y) =
        absDiff ((R.num.eval x - R.num.eval y) * R.den.eval y)
          (-(R.num.eval y * (R.den.eval y - R.den.eval x))) := by
      apply eq_of_nonneg_sq_eq
        (Arithmetic.mul_nonneg_direct (absDiff_nonneg (R.eval x) (R.eval y)) hQxQyPos.le)
        (absDiff_nonneg _ _)
      have h1 : (absDiff (R.eval x) (R.eval y) * (R.den.eval x * R.den.eval y)) ^ 2 =
          absDiff (R.eval x) (R.eval y) ^ 2 * (R.den.eval x * R.den.eval y) ^ 2 := by ring1
      rw [h1, absDiff_sq, absDiff_sq]
      have h2 : (R.eval x - R.eval y) ^ 2 * (R.den.eval x * R.den.eval y) ^ 2 =
          ((R.eval x - R.eval y) * (R.den.eval x * R.den.eval y)) ^ 2 := by ring1
      rw [h2, hCross]; ring1
    rw [hMulAbs]
    have htri := absDiff_triangle
      ((R.num.eval x - R.num.eval y) * R.den.eval y) 0
      (-(R.num.eval y * (R.den.eval y - R.den.eval x)))
    have hEq1 : absDiff ((R.num.eval x - R.num.eval y) * R.den.eval y) 0 =
        absDiff (R.num.eval x) (R.num.eval y) * absDiff (R.den.eval y) 0 := by
      apply eq_of_nonneg_sq_eq (absDiff_nonneg _ 0)
        (Arithmetic.mul_nonneg_direct (absDiff_nonneg (R.num.eval x) (R.num.eval y)) (absDiff_nonneg (R.den.eval y) 0))
      have hr : (absDiff (R.num.eval x) (R.num.eval y) * absDiff (R.den.eval y) 0) ^ 2 =
          absDiff (R.num.eval x) (R.num.eval y) ^ 2 * absDiff (R.den.eval y) 0 ^ 2 := by ring1
      rw [hr, absDiff_sq, absDiff_sq, absDiff_sq]; ring1
    have hEq2 : absDiff 0 (-(R.num.eval y * (R.den.eval y - R.den.eval x))) =
        absDiff (R.num.eval y) 0 * absDiff (R.den.eval x) (R.den.eval y) := by
      apply eq_of_nonneg_sq_eq (absDiff_nonneg 0 _)
        (Arithmetic.mul_nonneg_direct (absDiff_nonneg (R.num.eval y) 0) (absDiff_nonneg (R.den.eval x) (R.den.eval y)))
      have hr : (absDiff (R.num.eval y) 0 * absDiff (R.den.eval x) (R.den.eval y)) ^ 2 =
          absDiff (R.num.eval y) 0 ^ 2 * absDiff (R.den.eval x) (R.den.eval y) ^ 2 := by ring1
      rw [hr, absDiff_sq, absDiff_sq, absDiff_sq]; ring1
    rw [hEq1, hEq2] at htri
    have hP1 := absDiff_eval_le R.num D hx hy
    have hQ1 := absDiff_eval_le R.den D hx hy
    have hBp1 := absDiff_eval_zero_le_polyAbsBound R.num D hy
    have hBq1 := absDiff_eval_zero_le_polyAbsBound R.den D hy
    have hT1 : absDiff (R.num.eval x) (R.num.eval y) * absDiff (R.den.eval y) 0 ≤
        (Lp * absDiff x y) * Bq :=
      (Arithmetic.mul_le_mul_of_nonneg_right_direct hP1 (absDiff_nonneg _ 0)).trans
        (Arithmetic.mul_le_mul_of_nonneg_left_direct hBq1
          (Arithmetic.mul_nonneg_direct hLpPos.le (absDiff_nonneg x y)))
    have hT2 : absDiff (R.num.eval y) 0 * absDiff (R.den.eval x) (R.den.eval y) ≤
        Bp * (Lq * absDiff x y) :=
      (Arithmetic.mul_le_mul_of_nonneg_right_direct hBp1 (absDiff_nonneg _ _)).trans
        (Arithmetic.mul_le_mul_of_nonneg_left_direct hQ1 hBpPos.le)
    have hSum := htri.trans (Arithmetic.add_le_add_direct hT1 hT2)
    have hr : Lp * absDiff x y * Bq + Bp * (Lq * absDiff x y) = (Lp * Bq + Bp * Lq) * absDiff x y := by ring1
    rw [hr] at hSum; exact hSum
  have h1 : absDiff (R.eval x) (R.eval y) * (c * c) ≤ (Lp * Bq + Bp * Lq) * absDiff x y :=
    (Arithmetic.mul_le_mul_of_nonneg_left_direct hC2Le (absDiff_nonneg _ _)).trans hAbsProd
  have hDiv := (Field.le_div_iff_pos hc2Pos).mpr h1
  have hDivEq : (Lp * Bq + Bp * Lq) * absDiff x y / (c * c) =
      ((Lp * Bq + Bp * Lq) / (c * c)) * absDiff x y := by
    simp only [ExplicitField.div_eq_mul_inv]; ring1
  rw [hDivEq] at hDiv
  have hLeM : (Lp * Bq + Bp * Lq) / (c * c) ≤ M := by
    dsimp only [M]
    have h := Arithmetic.add_le_add_right_direct (by decide : (0 : Rational) ≤ 1)
      ((Lp * Bq + Bp * Lq) / (c * c))
    have hl : (0 : Rational) + (Lp * Bq + Bp * Lq) / (c * c) = (Lp * Bq + Bp * Lq) / (c * c) := by ring1
    rw [hl] at h; exact h
  exact hDiv.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct hLeM (absDiff_nonneg x y))

/-! ### Rational-map finite-grid pullback -/

set_option genInjectivity false in
/-- Output of pulling back an interior subinterval `K ⊂ J` along `RatMapCover R orient I J`. -/
structure RatMapPullback (R : RatMap) (orient : Orientation) (I J K : Interval.Bounds) where
  /-- The pulled-back rational subinterval `I' ⊆ I`. -/
  sub : Interval.Bounds
  /-- `I'` refines `I`. -/
  refines : sub.Refines I
  /-- `I'` has strictly positive width. -/
  widthPos : 0 < sub.width
  /-- `R` covers `K` on `I'` with orientation `orient`. -/
  cover : RatMapCover R orient sub K
  /-- Every point of `I'` maps strictly inside `J`. -/
  mapsInto : ∀ x : Rational, sub.Contains x → J.lower < R.eval x ∧ R.eval x < J.upper

constructive_injectivity RatMapPullback

private def scanFirstGeIdx (f : Nat → Rational) (thresh : Rational) : Nat → Nat → Nat
  | 0, k => k
  | d + 1, k => if thresh ≤ f k then k else scanFirstGeIdx f thresh d (k + 1)

private theorem scanFirstGeIdx_spec (f : Nat → Rational) (thresh : Rational) (nCells : Nat)
    (hE : thresh ≤ f nCells) :
    ∀ (d k : Nat), k + d = nCells →
      let b := scanFirstGeIdx f thresh d k
      k ≤ b ∧ b ≤ nCells ∧ thresh ≤ f b ∧ ∀ t, k ≤ t → t < b → f t < thresh
  | 0, k, hsum => by
      dsimp only [scanFirstGeIdx]
      exact ⟨Nat.le_refl k, by omega0, by rw [← hsum] at hE; exact hE, fun _ _ _ => by omega0⟩
  | d + 1, k, hsum => by
      dsimp only [scanFirstGeIdx]
      by_cases hk : thresh ≤ f k
      · rw [ite_eq_left hk]
        exact ⟨Nat.le_refl k, by omega0, hk, fun _ _ _ => by omega0⟩
      · rw [ite_eq_right hk]
        have ih := scanFirstGeIdx_spec f thresh nCells hE d (k + 1) (by omega0)
        exact ⟨by omega0, ih.2.1, ih.2.2.1, fun t ht1 ht2 => by
          by_cases htk : t = k
          · subst htk; exact lt_of_not_ge hk
          · exact ih.2.2.2 t (by omega0) ht2⟩

/-- Find the smallest index `b ∈ [k, nCells]` with `thresh ≤ f b`. -/
private def scanFirstGe (f : Nat → Rational) (thresh : Rational) (nCells : Nat)
    (d k : Nat) (hsum : k + d = nCells) (hE : thresh ≤ f nCells) :
    { b : Nat // k ≤ b ∧ b ≤ nCells ∧ thresh ≤ f b ∧ ∀ t, k ≤ t → t < b → f t < thresh } :=
  ⟨scanFirstGeIdx f thresh d k, scanFirstGeIdx_spec f thresh nCells hE d k hsum⟩

private def scanFirstLeIdx (f : Nat → Rational) (thresh : Rational) : Nat → Nat → Nat
  | 0, k => k
  | d + 1, k => if f k ≤ thresh then k else scanFirstLeIdx f thresh d (k + 1)

private theorem scanFirstLeIdx_spec (f : Nat → Rational) (thresh : Rational) (nCells : Nat)
    (hE : f nCells ≤ thresh) :
    ∀ (d k : Nat), k + d = nCells →
      let b := scanFirstLeIdx f thresh d k
      k ≤ b ∧ b ≤ nCells ∧ f b ≤ thresh ∧ ∀ t, k ≤ t → t < b → thresh < f t
  | 0, k, hsum => by
      dsimp only [scanFirstLeIdx]
      exact ⟨Nat.le_refl k, by omega0, by rw [← hsum] at hE; exact hE, fun _ _ _ => by omega0⟩
  | d + 1, k, hsum => by
      dsimp only [scanFirstLeIdx]
      by_cases hk : f k ≤ thresh
      · rw [ite_eq_left hk]
        exact ⟨Nat.le_refl k, by omega0, hk, fun _ _ _ => by omega0⟩
      · rw [ite_eq_right hk]
        have ih := scanFirstLeIdx_spec f thresh nCells hE d (k + 1) (by omega0)
        exact ⟨by omega0, ih.2.1, ih.2.2.1, fun t ht1 ht2 => by
          by_cases htk : t = k
          · subst htk; exact lt_of_not_ge hk
          · exact ih.2.2.2 t (by omega0) ht2⟩

/-- Find the smallest index `b ∈ [k, nCells]` with `f b ≤ thresh`. -/
private def scanFirstLe (f : Nat → Rational) (thresh : Rational) (nCells : Nat)
    (d k : Nat) (hsum : k + d = nCells) (hE : f nCells ≤ thresh) :
    { b : Nat // k ≤ b ∧ b ≤ nCells ∧ f b ≤ thresh ∧ ∀ t, k ≤ t → t < b → thresh < f t } :=
  ⟨scanFirstLeIdx f thresh d k, scanFirstLeIdx_spec f thresh nCells hE d k hsum⟩

private def scanLastLeIdx (f : Nat → Rational) (thresh : Rational) : Nat → Nat
  | 0 => 0
  | k + 1 => if f (k + 1) ≤ thresh then k + 1 else scanLastLeIdx f thresh k

private theorem scanLastLeIdx_spec (f : Nat → Rational) (thresh : Rational) (h0 : f 0 ≤ thresh) :
    ∀ k : Nat,
      let a := scanLastLeIdx f thresh k
      a ≤ k ∧ f a ≤ thresh ∧ ∀ t, a < t → t ≤ k → thresh < f t
  | 0 => ⟨Nat.le_refl 0, h0, fun _ _ _ => by omega0⟩
  | k + 1 => by
      dsimp only [scanLastLeIdx]
      by_cases hku : f (k + 1) ≤ thresh
      · rw [ite_eq_left hku]
        exact ⟨Nat.le_refl _, hku, fun _ _ _ => by omega0⟩
      · rw [ite_eq_right hku]
        have ih := scanLastLeIdx_spec f thresh h0 k
        exact ⟨by omega0, ih.2.1, fun t ht1 ht2 => by
          by_cases hteq : t = k + 1
          · subst hteq; exact lt_of_not_ge hku
          · exact ih.2.2 t ht1 (by omega0)⟩

/-- Find the largest index `a ≤ k` with `f a ≤ thresh`. -/
private def scanLastLe (f : Nat → Rational) (thresh : Rational) (k : Nat) (h0 : f 0 ≤ thresh) :
    { a : Nat // a ≤ k ∧ f a ≤ thresh ∧ ∀ t, a < t → t ≤ k → thresh < f t } :=
  ⟨scanLastLeIdx f thresh k, scanLastLeIdx_spec f thresh h0 k⟩

private def scanLastGeIdx (f : Nat → Rational) (thresh : Rational) : Nat → Nat
  | 0 => 0
  | k + 1 => if thresh ≤ f (k + 1) then k + 1 else scanLastGeIdx f thresh k

private theorem scanLastGeIdx_spec (f : Nat → Rational) (thresh : Rational) (h0 : thresh ≤ f 0) :
    ∀ k : Nat,
      let a := scanLastGeIdx f thresh k
      a ≤ k ∧ thresh ≤ f a ∧ ∀ t, a < t → t ≤ k → f t < thresh
  | 0 => ⟨Nat.le_refl 0, h0, fun _ _ _ => by omega0⟩
  | k + 1 => by
      dsimp only [scanLastGeIdx]
      by_cases hku : thresh ≤ f (k + 1)
      · rw [ite_eq_left hku]
        exact ⟨Nat.le_refl _, hku, fun _ _ _ => by omega0⟩
      · rw [ite_eq_right hku]
        have ih := scanLastGeIdx_spec f thresh h0 k
        exact ⟨by omega0, ih.2.1, fun t ht1 ht2 => by
          by_cases hteq : t = k + 1
          · subst hteq; exact lt_of_not_ge hku
          · exact ih.2.2 t ht1 (by omega0)⟩

/-- Find the largest index `a ≤ k` with `thresh ≤ f a`. -/
private def scanLastGe (f : Nat → Rational) (thresh : Rational) (k : Nat) (h0 : thresh ≤ f 0) :
    { a : Nat // a ≤ k ∧ thresh ≤ f a ∧ ∀ t, a < t → t ≤ k → f t < thresh } :=
  ⟨scanLastGeIdx f thresh k, scanLastGeIdx_spec f thresh h0 k⟩

private def polyPosWorklist (p : CoordinatePolynomial) : Nat → List (Rational × Rational) → Bool
  | _, [] => true
  | 0, _ => false
  | fuel + 1, (a, b) :: rest =>
      if h : a ≤ b then
        if 0 < (evaluate p ⟨a, b, h⟩).lower then
          polyPosWorklist p fuel rest
        else
          let mid := (a + b) / 2
          if p.eval mid ≤ 0 then false
          else polyPosWorklist p fuel ((a, mid) :: (mid, b) :: rest)
      else false

private theorem polyPosWorklist_spec (p : CoordinatePolynomial) :
    ∀ (fuel : Nat) (work : List (Rational × Rational)),
      polyPosWorklist p fuel work = true →
      ∀ ab ∈ work, ∀ x : Rational, ab.1 ≤ x → x ≤ ab.2 → 0 < p.eval x
  | _, [], _, _, hMem, _, _, _ => nomatch hMem
  | 0, _ :: _, hRes, _, _, _, _, _ => by cases hRes
  | fuel + 1, (a, b) :: rest, hRes, ab, hMem, x, hax, hxb => by
      dsimp only [polyPosWorklist] at hRes
      by_cases hab : a ≤ b
      · rw [dite_eq_left hab] at hRes
        by_cases hlow : 0 < (evaluate p ⟨a, b, hab⟩).lower
        · rw [ite_eq_left hlow] at hRes
          cases hMem with
          | head => exact lt_of_lt_of_le hlow (evaluate_contains p ⟨a, b, hab⟩ ⟨hax, hxb⟩).1
          | tail _ hTail => exact polyPosWorklist_spec p fuel rest hRes ab hTail x hax hxb
        · rw [ite_eq_right hlow] at hRes
          let mid := (a + b) / 2
          by_cases hmid : p.eval mid ≤ 0
          · rw [ite_eq_left hmid] at hRes; cases hRes
          · rw [ite_eq_right hmid] at hRes
            have ih := polyPosWorklist_spec p fuel ((a, mid) :: (mid, b) :: rest) hRes
            cases hMem with
            | head =>
                by_cases hxm : x ≤ mid
                · exact ih (a, mid) (List.Mem.head _) x hax hxm
                · exact ih (mid, b) (List.Mem.tail _ (List.Mem.head _)) x (le_of_not_ge hxm) hxb
            | tail _ hTail =>
                exact ih ab (List.Mem.tail _ (List.Mem.tail _ hTail)) x hax hxb
      · rw [dite_eq_right hab] at hRes; cases hRes

private def polyNegWorklist (p : CoordinatePolynomial) : Nat → List (Rational × Rational) → Bool
  | _, [] => true
  | 0, _ => false
  | fuel + 1, (a, b) :: rest =>
      if h : a ≤ b then
        if (evaluate p ⟨a, b, h⟩).upper < 0 then
          polyNegWorklist p fuel rest
        else
          let mid := (a + b) / 2
          if 0 ≤ p.eval mid then false
          else polyNegWorklist p fuel ((a, mid) :: (mid, b) :: rest)
      else false

private theorem polyNegWorklist_spec (p : CoordinatePolynomial) :
    ∀ (fuel : Nat) (work : List (Rational × Rational)),
      polyNegWorklist p fuel work = true →
      ∀ ab ∈ work, ∀ x : Rational, ab.1 ≤ x → x ≤ ab.2 → p.eval x < 0
  | _, [], _, _, hMem, _, _, _ => nomatch hMem
  | 0, _ :: _, hRes, _, _, _, _, _ => by cases hRes
  | fuel + 1, (a, b) :: rest, hRes, ab, hMem, x, hax, hxb => by
      dsimp only [polyNegWorklist] at hRes
      by_cases hab : a ≤ b
      · rw [dite_eq_left hab] at hRes
        by_cases hhi : (evaluate p ⟨a, b, hab⟩).upper < 0
        · rw [ite_eq_left hhi] at hRes
          cases hMem with
          | head => exact lt_of_le_of_lt (evaluate_contains p ⟨a, b, hab⟩ ⟨hax, hxb⟩).2 hhi
          | tail _ hTail => exact polyNegWorklist_spec p fuel rest hRes ab hTail x hax hxb
        · rw [ite_eq_right hhi] at hRes
          let mid := (a + b) / 2
          by_cases hmid : 0 ≤ p.eval mid
          · rw [ite_eq_left hmid] at hRes; cases hRes
          · rw [ite_eq_right hmid] at hRes
            have ih := polyNegWorklist_spec p fuel ((a, mid) :: (mid, b) :: rest) hRes
            cases hMem with
            | head =>
                by_cases hxm : x ≤ mid
                · exact ih (a, mid) (List.Mem.head _) x hax hxm
                · exact ih (mid, b) (List.Mem.tail _ (List.Mem.head _)) x (le_of_not_ge hxm) hxb
            | tail _ hTail =>
                exact ih ab (List.Mem.tail _ (List.Mem.tail _ hTail)) x hax hxb
      · rw [dite_eq_right hab] at hRes; cases hRes

private def narrowRatBracketInc (R : RatMap) (Klo Khi : Rational) :
    Nat → Rational → Rational → Rational × Rational × Option Rational
  | 0, lo, hi => (lo, hi, none)
  | fuel + 1, lo, hi =>
      let mid := (lo + hi) / 2
      let vm := R.eval mid
      if vm ≤ Klo then narrowRatBracketInc R Klo Khi fuel mid hi
      else if Khi ≤ vm then narrowRatBracketInc R Klo Khi fuel lo mid
      else (lo, hi, some mid)

private def refineRatEndpointsInc (R : RatMap) (pLow pHigh : CoordinatePolynomial)
    (I J K : Interval.Bounds) :
    Nat → Rational → Rational → Rational → Rational → Option (Rational × Rational)
  | 0, _, _, _, _ => none
  | fuel + 1, lo, midL, midR, hi =>
      let mL := (lo + midL) / 2
      let (lo', midL') := if R.eval mL ≤ K.lower then (mL, midL) else (lo, mL)
      let mR := (midR + hi) / 2
      let (midR', hi') := if K.upper ≤ R.eval mR then (midR, mR) else (mR, hi)
      let hit : Bool :=
        if I.lower ≤ lo' then
          if lo' < hi' then
            if hi' ≤ I.upper then
              let vlo := R.eval lo'
              let vhi := R.eval hi'
              if J.lower < vlo then
                if vlo ≤ K.lower then
                  if K.upper ≤ vhi then
                    if vhi < J.upper then
                      if polyPosWorklist pLow 1024 [(lo', hi')] then
                        polyNegWorklist pHigh 1024 [(lo', hi')]
                      else false
                    else false
                  else false
                else false
              else false
            else false
          else false
        else false
      if hit then some (lo', hi')
      else refineRatEndpointsInc R pLow pHigh I J K fuel lo' midL' midR' hi'

private def fastDyadicRatMapPullbackInc (R : RatMap) (D I J K : Interval.Bounds)
    (hPos : R.PosDenomOn D) (hRefD : I.Refines D) :
    Option (RatMapPullback R .inc I J K) :=
  let pLow := targetPoly R J.lower
  let pHigh := targetPoly R J.upper
  let (lo0, hi0, omid) := narrowRatBracketInc R K.lower K.upper 1024 I.lower I.upper
  let cand :=
    match omid with
    | some mid => refineRatEndpointsInc R pLow pHigh I J K 1024 lo0 mid mid hi0
    | none => none
  match cand with
  | none => none
  | some (lo, hi) =>
      if h1 : I.lower ≤ lo then
        if h2 : lo < hi then
          if h3 : hi ≤ I.upper then
            if h4 : R.eval lo ≤ K.lower then
              if h5 : K.upper ≤ R.eval hi then
                if h6 : polyPosWorklist pLow 1024 [(lo, hi)] = true then
                  if h7 : polyNegWorklist pHigh 1024 [(lo, hi)] = true then
                    let sub : Interval.Bounds := ⟨lo, hi, h2.le⟩
                    some
                      { sub := sub
                        refines := ⟨h1, h3⟩
                        widthPos := Arithmetic.sub_pos_direct h2
                        cover := ⟨h4, h5⟩
                        mapsInto := fun x hx => by
                          have hxD : D.Contains x :=
                            ⟨hRefD.1.trans (h1.trans hx.1), (hx.2.trans h3).trans hRefD.2⟩
                          have hDenPos : 0 < R.den.eval x :=
                            lt_of_lt_of_le hPos (evaluate_contains R.den D hxD).1
                          have hLowPos : 0 < (targetPoly R J.lower).eval x :=
                            polyPosWorklist_spec pLow 1024 [(lo, hi)] h6 (lo, hi) (List.Mem.head _) x hx.1 hx.2
                          have hHighNeg : (targetPoly R J.upper).eval x < 0 :=
                            polyNegWorklist_spec pHigh 1024 [(lo, hi)] h7 (lo, hi) (List.Mem.head _) x hx.1 hx.2
                          constructor
                          · by_cases hle : R.eval x ≤ J.lower
                            · exfalso
                              exact lt_irrefl 0
                                (lt_of_lt_of_le hLowPos ((eval_le_iff_targetPoly_nonpos hDenPos).mp hle))
                            · exact lt_of_not_ge hle
                          · by_cases hle : J.upper ≤ R.eval x
                            · exfalso
                              exact lt_irrefl 0
                                (lt_of_le_of_lt ((le_eval_iff_targetPoly_nonneg hDenPos).mp hle) hHighNeg)
                            · exact lt_of_not_ge hle }
                  else none
                else none
              else none
            else none
          else none
        else none
      else none

private def narrowRatBracketDec (R : RatMap) (Klo Khi : Rational) :
    Nat → Rational → Rational → Rational × Rational × Option Rational
  | 0, lo, hi => (lo, hi, none)
  | fuel + 1, lo, hi =>
      let mid := (lo + hi) / 2
      let vm := R.eval mid
      if Khi ≤ vm then narrowRatBracketDec R Klo Khi fuel mid hi
      else if vm ≤ Klo then narrowRatBracketDec R Klo Khi fuel lo mid
      else (lo, hi, some mid)

private def refineRatEndpointsDec (R : RatMap) (pLow pHigh : CoordinatePolynomial)
    (I J K : Interval.Bounds) :
    Nat → Rational → Rational → Rational → Rational → Option (Rational × Rational)
  | 0, _, _, _, _ => none
  | fuel + 1, lo, midL, midR, hi =>
      let mL := (lo + midL) / 2
      let (lo', midL') := if K.upper ≤ R.eval mL then (mL, midL) else (lo, mL)
      let mR := (midR + hi) / 2
      let (midR', hi') := if R.eval mR ≤ K.lower then (midR, mR) else (mR, hi)
      let hit : Bool :=
        if I.lower ≤ lo' then
          if lo' < hi' then
            if hi' ≤ I.upper then
              let vlo := R.eval lo'
              let vhi := R.eval hi'
              if J.lower < vhi then
                if vhi ≤ K.lower then
                  if K.upper ≤ vlo then
                    if vlo < J.upper then
                      if polyPosWorklist pLow 1024 [(lo', hi')] then
                        polyNegWorklist pHigh 1024 [(lo', hi')]
                      else false
                    else false
                  else false
                else false
              else false
            else false
          else false
        else false
      if hit then some (lo', hi')
      else refineRatEndpointsDec R pLow pHigh I J K fuel lo' midL' midR' hi'

private def fastDyadicRatMapPullbackDec (R : RatMap) (D I J K : Interval.Bounds)
    (hPos : R.PosDenomOn D) (hRefD : I.Refines D) :
    Option (RatMapPullback R .dec I J K) :=
  let pLow := targetPoly R J.lower
  let pHigh := targetPoly R J.upper
  let (lo0, hi0, omid) := narrowRatBracketDec R K.lower K.upper 1024 I.lower I.upper
  let cand :=
    match omid with
    | some mid => refineRatEndpointsDec R pLow pHigh I J K 1024 lo0 mid mid hi0
    | none => none
  match cand with
  | none => none
  | some (lo, hi) =>
      if h1 : I.lower ≤ lo then
        if h2 : lo < hi then
          if h3 : hi ≤ I.upper then
            if h4 : R.eval hi ≤ K.lower then
              if h5 : K.upper ≤ R.eval lo then
                if h6 : polyPosWorklist pLow 1024 [(lo, hi)] = true then
                  if h7 : polyNegWorklist pHigh 1024 [(lo, hi)] = true then
                    let sub : Interval.Bounds := ⟨lo, hi, h2.le⟩
                    some
                      { sub := sub
                        refines := ⟨h1, h3⟩
                        widthPos := Arithmetic.sub_pos_direct h2
                        cover := ⟨h4, h5⟩
                        mapsInto := fun x hx => by
                          have hxD : D.Contains x :=
                            ⟨hRefD.1.trans (h1.trans hx.1), (hx.2.trans h3).trans hRefD.2⟩
                          have hDenPos : 0 < R.den.eval x :=
                            lt_of_lt_of_le hPos (evaluate_contains R.den D hxD).1
                          have hLowPos : 0 < (targetPoly R J.lower).eval x :=
                            polyPosWorklist_spec pLow 1024 [(lo, hi)] h6 (lo, hi) (List.Mem.head _) x hx.1 hx.2
                          have hHighNeg : (targetPoly R J.upper).eval x < 0 :=
                            polyNegWorklist_spec pHigh 1024 [(lo, hi)] h7 (lo, hi) (List.Mem.head _) x hx.1 hx.2
                          constructor
                          · by_cases hle : R.eval x ≤ J.lower
                            · exfalso
                              exact lt_irrefl 0
                                (lt_of_lt_of_le hLowPos ((eval_le_iff_targetPoly_nonpos hDenPos).mp hle))
                            · exact lt_of_not_ge hle
                          · by_cases hle : J.upper ≤ R.eval x
                            · exfalso
                              exact lt_irrefl 0
                                (lt_of_le_of_lt ((le_eval_iff_targetPoly_nonneg hDenPos).mp hle) hHighNeg)
                            · exact lt_of_not_ge hle }
                  else none
                else none
              else none
            else none
          else none
        else none
      else none

private def ratMapPullbackStepFallback (R : RatMap) (orient : Orientation) (D I J K : Interval.Bounds)
    (hPos : R.PosDenomOn D) (hRefD : I.Refines D)
    (hCov : RatMapCover R orient I J) (hJK : InteriorSub J K) :
    RatMapPullback R orient I J K := by
  let ⟨M, hM1, hLipD⟩ := absDiff_eval_ratMap_le R D hPos
  have hLip : ∀ {x y : Rational}, I.Contains x → I.Contains y →
      absDiff (R.eval x) (R.eval y) ≤ M * absDiff x y := fun hx hy =>
    hLipD ⟨hRefD.1.trans hx.1, hx.2.trans hRefD.2⟩ ⟨hRefD.1.trans hy.1, hy.2.trans hRefD.2⟩
  have hMpos : 0 < M := lt_of_lt_of_le (by decide : (0 : Rational) < 1) hM1
  have hGapL : 0 < K.lower - J.lower := Arithmetic.sub_pos_direct hJK.1
  have hGapR : 0 < J.upper - K.upper := Arithmetic.sub_pos_direct hJK.2.2
  have hGap : 0 < min (K.lower - J.lower) (J.upper - K.upper) := Basic.lt_min hGapL hGapR
  let target : Rational := min (K.lower - J.lower) (J.upper - K.upper) / M
  have htPos : 0 < target := Field.div_pos_direct hGap hMpos
  let ⟨N, hN⟩ := bisectionDepth I.width target htPos
  -- Construct a finite uniform grid of `2^N` subintervals on `I` and scan for a minimal covering span!
  -- Even simpler: bisect `targetPoly R K.lower` and `targetPoly R K.upper` to depth `N`, then take the
  -- convex span of the two tight crossings (or scan the `2^N`-cell grid? Wait: a minimal subinterval
  -- with `R(x) ∈ (J.lower, J.upper)` for ALL `x ∈ I'` is found directly by scanning a uniform `m`-grid!).
  -- Since `I.width / 2^N < target`, ANY step of size `h := I.width / (2^N)` moves `R` by `< min(gapL, gapR)`!
  let nCells : Nat := 2 ^ N
  have hnCellsPos : 0 < nCells := pow2_nat_pos N
  have hnCellsRat : (nCells : Rational) = (2 : Rational) ^ N := natCast_pow2 N
  have hStepSmall : I.width / (nCells : Rational) < target := by
    rw [hnCellsRat]
    exact (Field.div_lt_iff_pos (Arithmetic.pow_pos_direct (by decide : (0 : Rational) < 2) N)).mpr hN
  let step : Rational := I.width / Fraction.Cast.fromInt (nCells : Int)
  have hStepEq : step = I.width / (nCells : Rational) := by
    dsimp only [step]; rw [← Fraction.Cast.natCast_eq_fromInt nCells]
  have hStepNn : 0 ≤ step := by
    rw [hStepEq]
    exact Field.div_nonneg_direct I.width_nonneg
      (by rw [hnCellsRat]; exact (Arithmetic.pow_pos_direct (by decide : (0 : Rational) < 2) N).le)
  let pt : Nat → Rational := fun k => I.lower + Fraction.Cast.fromInt (k : Int) * step
  have hPtEq : ∀ k : Nat, pt k = I.lower + (k : Rational) * step := fun k => by
    dsimp only [pt]; rw [← Fraction.Cast.natCast_eq_fromInt k]
  have hPt0 : pt 0 = I.lower := by rw [hPtEq]; ring1
  have hPtEnd : pt nCells = I.upper := by
    rw [hPtEq, hStepEq]
    have hNe : (nCells : Rational) ≠ 0 := by
      rw [hnCellsRat]; exact ne_of_gt (Arithmetic.pow_pos_direct (by decide : (0 : Rational) < 2) N)
    have h1 : (nCells : Rational) * (I.width / (nCells : Rational)) = I.width := by
      calc
        (nCells : Rational) * (I.width / (nCells : Rational))
            = (I.width / (nCells : Rational)) * (nCells : Rational) := by ring1
        _ = I.width := Fraction.Field.div_mul_cancel_of_ne _ _ hNe
    rw [h1]; unfold Interval.Bounds.width; ring1
  have hPtMono : ∀ a b : Nat, a ≤ b → pt a ≤ pt b := fun a b hab => by
    rw [hPtEq, hPtEq]
    have hCast : (a : Rational) ≤ (b : Rational) := by
      have hdiff : b = a + (b - a) := by omega0
      rw [hdiff, Purelib.Algebra.NatCast.add]
      have hnn : ∀ j : Nat, (0 : Rational) ≤ (j : Rational) := by
        intro j; induction j with
        | zero => exact le_rfl
        | succ j ih => rw [Purelib.Algebra.NatCast.add j 1]; exact ih.trans (le_add_nn (by decide))
      exact le_add_nn (hnn (b - a))
    exact Arithmetic.add_le_add_direct (le_refl I.lower)
      (Arithmetic.mul_le_mul_of_nonneg_right_direct hCast hStepNn)
  have hPtInI : ∀ k : Nat, k ≤ nCells → I.Contains (pt k) := fun k hk =>
    ⟨hPt0 ▸ hPtMono 0 k (Nat.zero_le k), hPtEnd ▸ hPtMono k nCells hk⟩
  have hAdjStep : ∀ k : Nat, k < nCells →
      ∀ x : Rational, pt k ≤ x → x ≤ pt (k + 1) →
        absDiff (R.eval x) (R.eval (pt k)) < min (K.lower - J.lower) (J.upper - K.upper) ∧
        absDiff (R.eval x) (R.eval (pt (k + 1))) < min (K.lower - J.lower) (J.upper - K.upper) := by
    intro k hk x hx1 hx2
    have hxI : I.Contains x := ⟨(hPtInI k (by omega0)).1.trans hx1, hx2.trans (hPtInI (k + 1) (by omega0)).2⟩
    have hWidth : pt (k + 1) - pt k = step := by
      rw [hPtEq, hPtEq, Purelib.Algebra.NatCast.add k 1]; ring1
    have hd1 : absDiff x (pt k) ≤ step := by
      rw [absDiff_comm]; unfold absDiff; rw [ite_eq_left hx1]
      rw [← hWidth]
      exact Arithmetic.add_le_add_right_direct hx2 (-pt k)
    have hd2 : absDiff x (pt (k + 1)) ≤ step := by
      unfold absDiff; rw [ite_eq_left hx2]
      rw [← hWidth]
      exact Arithmetic.add_le_add_direct (le_refl (pt (k + 1))) (Arithmetic.neg_le_neg_direct hx1)
    have hMStep : M * step < min (K.lower - J.lower) (J.upper - K.upper) := by
      rw [hStepEq]
      have h1 := Arithmetic.mul_lt_mul_of_pos_left_direct hMpos hStepSmall
      have hEq : M * target = min (K.lower - J.lower) (J.upper - K.upper) := by
        dsimp only [target]
        calc
          M * (min (K.lower - J.lower) (J.upper - K.upper) / M)
              = (min (K.lower - J.lower) (J.upper - K.upper) / M) * M := by ring1
          _ = min (K.lower - J.lower) (J.upper - K.upper) :=
          Fraction.Field.div_mul_cancel_of_ne _ _ (ne_of_gt hMpos)
      rw [hEq] at h1; exact h1
    exact
      ⟨lt_of_le_of_lt ((hLip hxI (hPtInI k (by omega0))).trans
          (Arithmetic.mul_le_mul_of_nonneg_left_direct hd1 hMpos.le)) hMStep,
       lt_of_le_of_lt ((hLip hxI (hPtInI (k + 1) (by omega0))).trans
          (Arithmetic.mul_le_mul_of_nonneg_left_direct hd2 hMpos.le)) hMStep⟩
  -- Helper: any point `x ∈ [pt a, pt b]` lies in some cell `[pt k, pt (k+1)]` with `a ≤ k < b`.
  have hCellFind : ∀ (a b : Nat), a ≤ b → ∀ x : Rational, pt a ≤ x → x ≤ pt b →
      (a = b ∧ x = pt a) ∨ ∃ k : Nat, a ≤ k ∧ k < b ∧ pt k ≤ x ∧ x ≤ pt (k + 1) := by
    intro a b hab x hxa hxb
    induction b with
    | zero =>
        have ha0 : a = 0 := Nat.le_zero.mp hab
        subst ha0; exact Or.inl ⟨rfl, Basic.le_antisymm _ _ hxb hxa⟩
    | succ b ih =>
        by_cases heq : a = b + 1
        · subst heq; exact Or.inl ⟨rfl, Basic.le_antisymm _ _ hxb hxa⟩
        · by_cases hle : x ≤ pt b
          · rcases ih (by omega0) hle with ⟨rfl, rfl⟩ | ⟨k, h1, h2, h3, h4⟩
            · exact Or.inr ⟨a, Nat.le_refl a, by omega0, le_rfl, hPtMono a (a + 1) (by omega0)⟩
            · exact Or.inr ⟨k, h1, by omega0, h3, h4⟩
          · exact Or.inr ⟨b, by omega0, Nat.lt_succ_self b, le_of_not_ge hle, hxb⟩
  -- Helper: from `K.lower ≤ R(y) ≤ K.upper` and `|R(x) - R(y)| < min(gapL, gapR)`, conclude `J.lower < R(x) < J.upper`.
  have hCloseInJ : ∀ {u v : Rational}, K.lower ≤ v → v ≤ K.upper →
      absDiff u v < min (K.lower - J.lower) (J.upper - K.upper) → J.lower < u ∧ u < J.upper := by
    intro u v hv1 hv2 hdist
    have hdl : absDiff u v < K.lower - J.lower := lt_of_lt_of_le hdist (Basic.min_le_left _ _)
    have hdu : absDiff u v < J.upper - K.upper := lt_of_lt_of_le hdist (Basic.min_le_right _ _)
    constructor
    · have h1 : v - u ≤ absDiff u v := by
        unfold absDiff; by_cases h : u ≤ v
        · rw [ite_eq_left h]
        · rw [ite_eq_right h]
          have hn : v - u ≤ 0 := by
            have ha := Arithmetic.add_le_add_right_direct (le_of_not_ge h) (-u)
            have hl : v + -u = v - u := by ring1
            have hr : u + -u = 0 := by ring1
            rw [hl, hr] at ha; exact ha
          exact hn.trans (Arithmetic.sub_nonneg_direct (le_of_not_ge h))
      have h2 : v - u < K.lower - J.lower := lt_of_le_of_lt h1 hdl
      have h3 := Arithmetic.add_lt_add_right_direct h2 (J.lower + u)
      have hl : v - u + (J.lower + u) = v + J.lower := by ring1
      have hr : K.lower - J.lower + (J.lower + u) = K.lower + u := by ring1
      rw [hl, hr] at h3
      have h4 := lt_of_le_of_lt (Arithmetic.add_le_add_right_direct hv1 J.lower) h3
      have h5 := Arithmetic.add_lt_add_right_direct h4 (-K.lower)
      have hl5 : K.lower + J.lower + -K.lower = J.lower := by ring1
      have hr5 : K.lower + u + -K.lower = u := by ring1
      rw [hl5, hr5] at h5; exact h5
    · have h1 : u - v ≤ absDiff u v := by
        rw [absDiff_comm]; unfold absDiff; by_cases h : v ≤ u
        · rw [ite_eq_left h]
        · rw [ite_eq_right h]
          have hn : u - v ≤ 0 := by
            have ha := Arithmetic.add_le_add_right_direct (le_of_not_ge h) (-v)
            have hl : u + -v = u - v := by ring1
            have hr : v + -v = 0 := by ring1
            rw [hl, hr] at ha; exact ha
          exact hn.trans (Arithmetic.sub_nonneg_direct (le_of_not_ge h))
      have h2 : u - v < J.upper - K.upper := lt_of_le_of_lt h1 hdu
      have h3 := Arithmetic.add_lt_add_right_direct h2 (v + K.upper)
      have hl : u - v + (v + K.upper) = u + K.upper := by ring1
      have hr : J.upper - K.upper + (v + K.upper) = J.upper + v := by ring1
      rw [hl, hr] at h3
      have h4 := lt_of_lt_of_le h3 (Arithmetic.add_le_add_direct (le_refl J.upper) hv2)
      have h5 := Arithmetic.add_lt_add_right_direct h4 (-K.upper)
      have hl5 : u + K.upper + -K.upper = u := by ring1
      have hr5 : J.upper + K.upper + -K.upper = J.upper := by ring1
      rw [hl5, hr5] at h5; exact h5
  -- Scan the finite grid `0 .. nCells` for a minimal covering index pair `(i, j)` (`i < j`).
  cases orient with
  | inc =>
      -- `R(pt 0) ≤ J.lower < K.lower < K.upper < J.upper ≤ R(pt nCells)`.
      have hStart : R.eval (pt 0) ≤ K.lower := by
        rw [hPt0]; exact hCov.1.trans hJK.1.le
      have hEnd : K.upper ≤ R.eval (pt nCells) := by
        rw [hPtEnd]; exact hJK.2.2.le.trans hCov.2
      -- Find first index `b ≤ nCells` with `K.upper ≤ R(pt b)`.
      let hiRes := scanFirstGe (fun k => R.eval (pt k)) K.upper nCells nCells 0 (Nat.zero_add _) hEnd
      let b := hiRes.1
      have hbPos : 0 < b := by
        by_cases hb0 : b = 0
        · exfalso
          have h1 : K.upper ≤ R.eval (pt 0) := hb0 ▸ hiRes.2.2.2.1
          exact lt_irrefl K.lower (lt_of_lt_of_le hJK.2.1 (h1.trans hStart))
        · omega0
      -- Find last index `a < b` with `R(pt a) ≤ K.lower`.
      let loRes := scanLastLe (fun k => R.eval (pt k)) K.lower (b - 1) hStart
      let a := loRes.1
      have haLtB : a < b := by have := loRes.2.1; omega0
      have hSubValid : pt a ≤ pt b := hPtMono a b haLtB.le
      let sub : Interval.Bounds := ⟨pt a, pt b, hSubValid⟩
      have hWidthPos : 0 < sub.width := by
        by_cases hEq : pt a = pt b
        · exfalso
          have h1 := loRes.2.2.1
          rw [hEq] at h1
          exact lt_irrefl K.lower (lt_of_lt_of_le hJK.2.1 (hiRes.2.2.2.1.trans h1))
        · exact Arithmetic.sub_pos_direct (lt_of_le_of_ne hSubValid hEq)
      exact
        { sub := sub
          refines := ⟨(hPtInI a (by have := hiRes.2.2.1; omega0)).1, (hPtInI b hiRes.2.2.1).2⟩
          widthPos := hWidthPos
          cover := ⟨loRes.2.2.1, hiRes.2.2.2.1⟩
          mapsInto := fun x hx => by
            rcases hCellFind a b haLtB.le x hx.1 hx.2 with ⟨hEq, _⟩ | ⟨k, hk1, hk2, hxk1, hxk2⟩
            · omega0
            · have hkN : k < nCells := by have := hiRes.2.2.1; omega0
              have ⟨hdL, hdR⟩ := hAdjStep k hkN x hxk1 hxk2
              by_cases hka : a < k
              · exact hCloseInJ (loRes.2.2.2 k hka (by omega0)).le
                  (hiRes.2.2.2.2 k (Nat.zero_le k) hk2).le hdL
              · by_cases hkb : k + 1 < b
                · exact hCloseInJ (loRes.2.2.2 (k + 1) (by omega0) (by omega0)).le
                    (hiRes.2.2.2.2 (k + 1) (Nat.zero_le _) hkb).le hdR
                · -- Single-cell crossing `a = k` and `b = k + 1`: `R(pt a) ≤ K.lower < K.upper ≤ R(pt b)`,
                  -- yet `|R(pt b) - R(pt a)|`... wait: `x` lies in `[pt a, pt b]` where `R(pt a) ≤ K.lower`
                  -- and `K.upper ≤ R(pt b)`, so `R(x) ≥ R(pt a) - dist > ...`? Wait: `R(pt a)` could be
                  -- BELOW `J.lower`! Instead use `R(x) ≤ R(pt a) + dist < K.lower + (J.upper - K.upper) < J.upper`
                  -- AND `R(x) ≥ R(pt b) - dist > K.upper - (K.lower - J.lower) > J.lower`!!
                  have hkaEq : k = a := by omega0
                  have hkbEq : k + 1 = b := by omega0
                  subst hkaEq; rw [hkbEq] at hdR
                  have h1 : R.eval x - R.eval (pt a) < J.upper - K.upper :=
                    lt_of_le_of_lt (by
                      rw [absDiff_comm]; unfold absDiff
                      by_cases h : R.eval (pt a) ≤ R.eval x
                      · rw [ite_eq_left h]
                      · rw [ite_eq_right h]
                        have hn : R.eval x - R.eval (pt a) ≤ 0 := by
                          have ha := Arithmetic.add_le_add_right_direct (le_of_not_ge h) (-R.eval (pt a))
                          have hl : R.eval x + -R.eval (pt a) = R.eval x - R.eval (pt a) := by ring1
                          have hr : R.eval (pt a) + -R.eval (pt a) = 0 := by ring1
                          rw [hl, hr] at ha; exact ha
                        exact hn.trans (Arithmetic.sub_nonneg_direct (le_of_not_ge h)))
                      (lt_of_lt_of_le hdL (Basic.min_le_right _ _))
                  have h2 : R.eval (pt b) - R.eval x < K.lower - J.lower :=
                    lt_of_le_of_lt (by
                      unfold absDiff
                      by_cases h : R.eval x ≤ R.eval (pt b)
                      · rw [ite_eq_left h]
                      · rw [ite_eq_right h]
                        have hn : R.eval (pt b) - R.eval x ≤ 0 := by
                          have ha := Arithmetic.add_le_add_right_direct (le_of_not_ge h) (-R.eval x)
                          have hl : R.eval (pt b) + -R.eval x = R.eval (pt b) - R.eval x := by ring1
                          have hr : R.eval x + -R.eval x = 0 := by ring1
                          rw [hl, hr] at ha; exact ha
                        exact hn.trans (Arithmetic.sub_nonneg_direct (le_of_not_ge h)))
                      (lt_of_lt_of_le hdR (Basic.min_le_left _ _))
                  constructor
                  · have hA := Arithmetic.add_lt_add_right_direct h2 (R.eval x + J.lower)
                    have hl : R.eval (pt b) - R.eval x + (R.eval x + J.lower) = R.eval (pt b) + J.lower := by ring1
                    have hr : K.lower - J.lower + (R.eval x + J.lower) = K.lower + R.eval x := by ring1
                    rw [hl, hr] at hA
                    have hB := lt_trans
                      (Arithmetic.add_lt_add_right_direct (lt_of_lt_of_le hJK.2.1 hiRes.2.2.2.1) J.lower) hA
                    have hC := Arithmetic.add_lt_add_right_direct hB (-K.lower)
                    have hlC : K.lower + J.lower + -K.lower = J.lower := by ring1
                    have hrC : K.lower + R.eval x + -K.lower = R.eval x := by ring1
                    rw [hlC, hrC] at hC; exact hC
                  · have hA := Arithmetic.add_lt_add_right_direct h1 (R.eval (pt a) + K.upper)
                    have hl : R.eval x - R.eval (pt a) + (R.eval (pt a) + K.upper) = R.eval x + K.upper := by ring1
                    have hr : J.upper - K.upper + (R.eval (pt a) + K.upper) = J.upper + R.eval (pt a) := by ring1
                    rw [hl, hr] at hA
                    have hB := lt_trans hA
                      (Arithmetic.add_lt_add_left_direct (lt_of_le_of_lt loRes.2.2.1 hJK.2.1) J.upper)
                    have hC := Arithmetic.add_lt_add_right_direct hB (-K.upper)
                    have hlC : R.eval x + K.upper + -K.upper = R.eval x := by ring1
                    have hrC : J.upper + K.upper + -K.upper = J.upper := by ring1
                    rw [hlC, hrC] at hC; exact hC }
  | dec =>
      have hStart : K.upper ≤ R.eval (pt 0) := by
        rw [hPt0]; exact hJK.2.2.le.trans hCov.2
      have hEnd : R.eval (pt nCells) ≤ K.lower := by
        rw [hPtEnd]; exact hCov.1.trans hJK.1.le
      let hiRes := scanFirstLe (fun k => R.eval (pt k)) K.lower nCells nCells 0 (Nat.zero_add _) hEnd
      let b := hiRes.1
      have hbPos : 0 < b := by
        by_cases hb0 : b = 0
        · exfalso
          have h1 : R.eval (pt 0) ≤ K.lower := hb0 ▸ hiRes.2.2.2.1
          exact lt_irrefl K.lower (lt_of_lt_of_le hJK.2.1 (hStart.trans h1))
        · omega0
      let loRes := scanLastGe (fun k => R.eval (pt k)) K.upper (b - 1) hStart
      let a := loRes.1
      have haLtB : a < b := by have := loRes.2.1; omega0
      have hSubValid : pt a ≤ pt b := hPtMono a b haLtB.le
      let sub : Interval.Bounds := ⟨pt a, pt b, hSubValid⟩
      have hWidthPos : 0 < sub.width := by
        by_cases hEq : pt a = pt b
        · exfalso
          have h1 := hiRes.2.2.2.1
          rw [← hEq] at h1
          exact lt_irrefl K.lower (lt_of_lt_of_le hJK.2.1 (loRes.2.2.1.trans h1))
        · exact Arithmetic.sub_pos_direct (lt_of_le_of_ne hSubValid hEq)
      exact
        { sub := sub
          refines := ⟨(hPtInI a (by have := hiRes.2.2.1; omega0)).1, (hPtInI b hiRes.2.2.1).2⟩
          widthPos := hWidthPos
          cover := ⟨hiRes.2.2.2.1, loRes.2.2.1⟩
          mapsInto := fun x hx => by
            rcases hCellFind a b haLtB.le x hx.1 hx.2 with ⟨hEq, _⟩ | ⟨k, hk1, hk2, hxk1, hxk2⟩
            · omega0
            · have hkN : k < nCells := by have := hiRes.2.2.1; omega0
              have ⟨hdL, hdR⟩ := hAdjStep k hkN x hxk1 hxk2
              by_cases hka : a < k
              · exact hCloseInJ (hiRes.2.2.2.2 k (Nat.zero_le k) hk2).le
                  (loRes.2.2.2 k hka (by omega0)).le hdL
              · by_cases hkb : k + 1 < b
                · exact hCloseInJ (hiRes.2.2.2.2 (k + 1) (Nat.zero_le _) hkb).le
                    (loRes.2.2.2 (k + 1) (by omega0) (by omega0)).le hdR
                · have hkaEq : k = a := by omega0
                  have hkbEq : k + 1 = b := by omega0
                  subst hkaEq; rw [hkbEq] at hdR
                  have h1 : R.eval x - R.eval (pt b) < J.upper - K.upper :=
                    lt_of_le_of_lt (by
                      rw [absDiff_comm]; unfold absDiff
                      by_cases h : R.eval (pt b) ≤ R.eval x
                      · rw [ite_eq_left h]
                      · rw [ite_eq_right h]
                        have hn : R.eval x - R.eval (pt b) ≤ 0 := by
                          have ha := Arithmetic.add_le_add_right_direct (le_of_not_ge h) (-R.eval (pt b))
                          have hl : R.eval x + -R.eval (pt b) = R.eval x - R.eval (pt b) := by ring1
                          have hr : R.eval (pt b) + -R.eval (pt b) = 0 := by ring1
                          rw [hl, hr] at ha; exact ha
                        exact hn.trans (Arithmetic.sub_nonneg_direct (le_of_not_ge h)))
                      (lt_of_lt_of_le hdR (Basic.min_le_right _ _))
                  have h2 : R.eval (pt a) - R.eval x < K.lower - J.lower :=
                    lt_of_le_of_lt (by
                      unfold absDiff
                      by_cases h : R.eval x ≤ R.eval (pt a)
                      · rw [ite_eq_left h]
                      · rw [ite_eq_right h]
                        have hn : R.eval (pt a) - R.eval x ≤ 0 := by
                          have ha := Arithmetic.add_le_add_right_direct (le_of_not_ge h) (-R.eval x)
                          have hl : R.eval (pt a) + -R.eval x = R.eval (pt a) - R.eval x := by ring1
                          have hr : R.eval x + -R.eval x = 0 := by ring1
                          rw [hl, hr] at ha; exact ha
                        exact hn.trans (Arithmetic.sub_nonneg_direct (le_of_not_ge h)))
                      (lt_of_lt_of_le hdL (Basic.min_le_left _ _))
                  constructor
                  · have hA := Arithmetic.add_lt_add_right_direct h2 (R.eval x + J.lower)
                    have hl : R.eval (pt a) - R.eval x + (R.eval x + J.lower) = R.eval (pt a) + J.lower := by ring1
                    have hr : K.lower - J.lower + (R.eval x + J.lower) = K.lower + R.eval x := by ring1
                    rw [hl, hr] at hA
                    have hB := lt_trans
                      (Arithmetic.add_lt_add_right_direct (lt_of_lt_of_le hJK.2.1 loRes.2.2.1) J.lower) hA
                    have hC := Arithmetic.add_lt_add_right_direct hB (-K.lower)
                    have hlC : K.lower + J.lower + -K.lower = J.lower := by ring1
                    have hrC : K.lower + R.eval x + -K.lower = R.eval x := by ring1
                    rw [hlC, hrC] at hC; exact hC
                  · have hA := Arithmetic.add_lt_add_right_direct h1 (R.eval (pt b) + K.upper)
                    have hl : R.eval x - R.eval (pt b) + (R.eval (pt b) + K.upper) = R.eval x + K.upper := by ring1
                    have hr : J.upper - K.upper + (R.eval (pt b) + K.upper) = J.upper + R.eval (pt b) := by ring1
                    rw [hl, hr] at hA
                    have hB := lt_trans hA
                      (Arithmetic.add_lt_add_left_direct (lt_of_le_of_lt hiRes.2.2.2.1 hJK.2.1) J.upper)
                    have hC := Arithmetic.add_lt_add_right_direct hB (-K.upper)
                    have hlC : R.eval x + K.upper + -K.upper = R.eval x := by ring1
                    have hrC : J.upper + K.upper + -K.upper = J.upper := by ring1
                    rw [hlC, hrC] at hC; exact hC }

/-- Given `RatMapCover R orient I J`, `PosDenomOn R D` with `I.Refines D`, and `InteriorSub J K`,
construct an explicit rational subinterval `I' ⊆ I` covering `K` and mapping strictly into `J`. -/
def ratMapPullbackStep (R : RatMap) (orient : Orientation) (D I J K : Interval.Bounds)
    (hPos : R.PosDenomOn D) (hRefD : I.Refines D)
    (hCov : RatMapCover R orient I J) (hJK : InteriorSub J K) :
    RatMapPullback R orient I J K := by
  cases orient with
  | inc =>
    match fastDyadicRatMapPullbackInc R D I J K hPos hRefD with
    | some pb => exact pb
    | none =>
      exact ratMapPullbackStepFallback R .inc D I J K hPos hRefD hCov hJK
  | dec =>
    match fastDyadicRatMapPullbackDec R D I J K hPos hRefD with
    | some pb => exact pb
    | none =>
      exact ratMapPullbackStepFallback R .dec D I J K hPos hRefD hCov hJK

/-! ### Certified periodic-orbit brackets and Period-Three Theorem for rational maps -/

set_option genInjectivity false in
/-- A certified purely rational periodic-orbit bracket for a rational map `R = P / Q`.

Retains a rational interval `bracket` where `R.den` remains strictly positive along
the first `n` iterates, the cleared-denominator return polynomial `P^[n](X) - X · Q^[n](X)`
carries a certified `SignChange`, and no rational point in `bracket` has smaller period. -/
structure RatMapPeriodicBracket (R : RatMap) (n : Nat) where
  /-- Positivity of the period `n`. -/
  nPos : 0 < n
  /-- The isolating rational interval `I₀`. -/
  bracket : Interval.Bounds
  /-- `R.den` stays strictly positive along the first `n` iterates on `bracket`. -/
  orbitDenPos : ∀ (x : Rational), bracket.Contains x →
    ∀ s : Nat, s < n → 0 < R.den.eval (iterateMap R.eval s x)
  /-- Certified sign change of the cleared return polynomial `num_n - X * den_n` on `bracket`. -/
  signChange : SignChange (clearedReturnPoly R n) bracket
  /-- No rational point in `bracket` is fixed by any positive lower iterate `0 < d < n`. -/
  minimalPeriod : ∀ d : Nat, 0 < d → d < n →
    ∀ x : Rational, bracket.Contains x → iterateMap R.eval d x ≠ x

constructive_injectivity RatMapPeriodicBracket

set_option genInjectivity false in
/-- Result of bisecting a `RatMapPeriodicBracket R n` `k` times while preserving denominator
positivity, the cleared return-polynomial sign change, and minimal period. -/
structure RatMapOrbitRefinement (R : RatMap) (n : Nat)
    (orb : RatMapPeriodicBracket R n) (k : Nat) where
  /-- Refined periodic-orbit bracket. -/
  refined : RatMapPeriodicBracket R n
  /-- Containment inside the original bracket. -/
  refines : refined.bracket.Refines orb.bracket
  /-- Exact dyadic width halving `refined.bracket.width * 2^k = orb.bracket.width`. -/
  widthEq : refined.bracket.width * ((2 : Rational) ^ k) = orb.bracket.width

constructive_injectivity RatMapOrbitRefinement

/-- Bisect a `RatMapPeriodicBracket R n` `k` times, halving its width by `2^k`. -/
def RatMapPeriodicBracket.refineSteps {R : RatMap} {n : Nat}
    (orb : RatMapPeriodicBracket R n) (k : Nat) :
    RatMapOrbitRefinement R n orb k :=
  let sr := orb.signChange.refineSteps k
  { refined :=
      { nPos := orb.nPos
        bracket := sr.sub
        orbitDenPos := fun x hx =>
          orb.orbitDenPos x ⟨sr.refines.1.trans hx.1, hx.2.trans sr.refines.2⟩
        signChange := sr.signChange
        minimalPeriod := fun d hd1 hd2 x hx =>
          orb.minimalPeriod d hd1 hd2 x ⟨sr.refines.1.trans hx.1, hx.2.trans sr.refines.2⟩ }
    refines := sr.refines
    widthEq := sr.widthEq }

/-- Build a `SignChange (clearedReturnPoly R n) I` from endpoint inequalities on `iterateMap R.eval n`
and denominator positivity along the orbit on `I`. -/
private def clearedSignChangeOfEndpoints {R : RatMap} {n : Nat} {I : Interval.Bounds}
    (hOrb : ∀ x : Rational, I.Contains x → ∀ s < n, 0 < R.den.eval (iterateMap R.eval s x))
    (hEnd : (iterateMap R.eval n I.lower ≤ I.lower ∧ I.upper ≤ iterateMap R.eval n I.upper) ∨
            (I.lower ≤ iterateMap R.eval n I.lower ∧ iterateMap R.eval n I.upper ≤ I.upper)) :
    SignChange (clearedReturnPoly R n) I := by
  have ⟨hDenL, hEvalL⟩ := eval_iterRatMap R I.lower n (hOrb I.lower ⟨le_rfl, I.valid⟩)
  have ⟨hDenU, hEvalU⟩ := eval_iterRatMap R I.upper n (hOrb I.upper ⟨I.valid, le_rfl⟩)
  have hCL := eval_clearedReturnPoly R n I.lower (ne_of_gt hDenL)
  have hCU := eval_clearedReturnPoly R n I.upper (ne_of_gt hDenU)
  rw [hEvalL] at hCL; rw [hEvalU] at hCU
  if hl : (clearedReturnPoly R n).eval I.lower ≤ 0 then
    if hu : 0 ≤ (clearedReturnPoly R n).eval I.upper then
      exact .up hl hu
    else
      exact .down (by
        rcases hEnd with ⟨_, hU⟩ | ⟨hL, _⟩
        · exfalso
          have h1 : 0 ≤ (clearedReturnPoly R n).eval I.upper := by
            rw [hCU]; exact Arithmetic.mul_nonneg_direct hDenU.le (Arithmetic.sub_nonneg_direct hU)
          exact hu h1
        · rw [hCL]; exact Arithmetic.mul_nonneg_direct hDenL.le (Arithmetic.sub_nonneg_direct hL))
        (le_of_not_ge hu)
  else
    exact .down (le_of_not_ge hl) (by
      rcases hEnd with ⟨hL, _⟩ | ⟨_, hU⟩
      · exfalso
        have h1 : (clearedReturnPoly R n).eval I.lower ≤ 0 := by
          rw [hCL]
          have hsub : iterateMap R.eval n I.lower - I.lower ≤ 0 := by
            have h := Arithmetic.add_le_add_right_direct hL (-I.lower)
            have hl2 : iterateMap R.eval n I.lower + -I.lower = iterateMap R.eval n I.lower - I.lower := by ring1
            have hr2 : I.lower + -I.lower = 0 := by ring1
            rw [hl2, hr2] at h; exact h
          have hm := Arithmetic.mul_le_mul_of_nonneg_left_direct hsub hDenL.le
          have h0 : (iterRatMap R n).den.eval I.lower * (0 : Rational) = 0 := by ring1
          rw [h0] at hm; exact hm
        exact hl h1
      · rw [hCU]
        have hsub : iterateMap R.eval n I.upper - I.upper ≤ 0 := by
          have h := Arithmetic.add_le_add_right_direct hU (-I.upper)
          have hl2 : iterateMap R.eval n I.upper + -I.upper = iterateMap R.eval n I.upper - I.upper := by ring1
          have hr2 : I.upper + -I.upper = 0 := by ring1
          rw [hl2, hr2] at h; exact h
        have hm := Arithmetic.mul_le_mul_of_nonneg_left_direct hsub hDenU.le
        have h0 : (iterRatMap R n).den.eval I.upper * (0 : Rational) = 0 := by ring1
        rw [h0] at hm; exact hm)

set_option genInjectivity false in
/-- Rational-map period-three covering data `a < b < c` with `R.den > 0` certified on `[a, c]`,
`R(a) ≤ b`, `c ≤ R(b)`, and `R(c) ≤ a`. -/
structure RatMapThreeCover (R : RatMap) where
  /-- Left point `a`. -/
  a : Rational
  /-- Middle point `b`. -/
  b : Rational
  /-- Right point `c`. -/
  c : Rational
  /-- `a < b`. -/
  hab : a < b
  /-- `b < c`. -/
  hbc : b < c
  /-- Denominator `R.den` is certified strictly positive on `[a, c]`. -/
  posDenom : R.PosDenomOn ⟨a, c, (hab.trans hbc).le⟩
  /-- `R(a) ≤ b`. -/
  ha : R.eval a ≤ b
  /-- `c ≤ R(b)`. -/
  hb : c ≤ R.eval b
  /-- `R(c) ≤ a`. -/
  hc : R.eval c ≤ a

constructive_injectivity RatMapThreeCover

namespace RatMapThreeCover

/-- Full working interval `D = [a, c]`. -/
@[expose] def fullInterval {R : RatMap} (tc : RatMapThreeCover R) : Interval.Bounds :=
  ⟨tc.a, tc.c, (tc.hab.trans tc.hbc).le⟩

/-- Denominator positivity typed on `tc.fullInterval`. -/
theorem posDenom_full {R : RatMap} (tc : RatMapThreeCover R) : R.PosDenomOn tc.fullInterval :=
  tc.posDenom

/-- Left region `A = [a, b]`. -/
@[expose] def regA {R : RatMap} (tc : RatMapThreeCover R) : Interval.Bounds :=
  ⟨tc.a, tc.b, tc.hab.le⟩

/-- Right region `B = [b, c]`. -/
@[expose] def regB {R : RatMap} (tc : RatMapThreeCover R) : Interval.Bounds :=
  ⟨tc.b, tc.c, tc.hbc.le⟩

/-- `A` refines `D`. -/
theorem regA_refines_full {R : RatMap} (tc : RatMapThreeCover R) : tc.regA.Refines tc.fullInterval :=
  ⟨le_rfl, tc.hbc.le⟩

/-- `B` refines `D`. -/
theorem regB_refines_full {R : RatMap} (tc : RatMapThreeCover R) : tc.regB.Refines tc.fullInterval :=
  ⟨tc.hab.le, le_rfl⟩

/-- `A` has strictly positive width. -/
theorem widthA_pos {R : RatMap} (tc : RatMapThreeCover R) : 0 < tc.regA.width :=
  Arithmetic.sub_pos_direct tc.hab

/-- `B` has strictly positive width. -/
theorem widthB_pos {R : RatMap} (tc : RatMapThreeCover R) : 0 < tc.regB.width :=
  Arithmetic.sub_pos_direct tc.hbc

/-- `A` covers `B` increasingly. -/
theorem coverAB {R : RatMap} (tc : RatMapThreeCover R) : RatMapCover R .inc tc.regA tc.regB :=
  ⟨tc.ha, tc.hb⟩

/-- `B` covers `A` decreasingly. -/
theorem coverBA {R : RatMap} (tc : RatMapThreeCover R) : RatMapCover R .dec tc.regB tc.regA :=
  ⟨tc.hc, tc.hbc.le.trans tc.hb⟩

/-- `B` covers `B` decreasingly. -/
theorem coverBB {R : RatMap} (tc : RatMapThreeCover R) : RatMapCover R .dec tc.regB tc.regB :=
  ⟨tc.hc.trans tc.hab.le, tc.hb⟩

end RatMapThreeCover

/-- Multi-step Lipschitz bound for `iterateMap R.eval` on points whose iterates stay in `D`. -/
private theorem absDiff_iterateMap_le {R : RatMap} {D : Interval.Bounds} {M : Rational}
    (hMnn : 0 ≤ M)
    (hLip : ∀ {x y : Rational}, D.Contains x → D.Contains y →
      absDiff (R.eval x) (R.eval y) ≤ M * absDiff x y) :
    ∀ (n : Nat) {x y : Rational},
      (∀ s < n, D.Contains (iterateMap R.eval s x)) →
      (∀ s < n, D.Contains (iterateMap R.eval s y)) →
      absDiff (iterateMap R.eval n x) (iterateMap R.eval n y) ≤ M ^ n * absDiff x y
  | 0, x, y, _, _ => by
      change absDiff x y ≤ 1 * absDiff x y
      have h1 : 1 * absDiff x y = absDiff x y := by ring1
      rw [h1]
  | n + 1, x, y, hx, hy => by
      have ih := absDiff_iterateMap_le hMnn hLip n
        (fun s hs => hx s (by omega0)) (fun s hs => hy s (by omega0))
      rw [iterateMap_succ_outer, iterateMap_succ_outer]
      have hstep := hLip (hx n (Nat.lt_succ_self n)) (hy n (Nat.lt_succ_self n))
      have h2 := hstep.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct ih hMnn)
      have hr : M * (M ^ n * absDiff x y) = M ^ (n + 1) * absDiff x y := by ring1
      rw [hr] at h2; exact h2

set_option genInjectivity false in
/-- Multi-step pullback along a chain `reg_0 → reg_1 → … → reg_n` inside `D = [a, c]`. -/
private inductive RatMapChain (R : RatMap) (D : Interval.Bounds) :
    Nat → Interval.Bounds → Interval.Bounds → Orientation → Type where
  | single {I J : Interval.Bounds} {o : Orientation}
      (hI : I.Refines D) (hJ : J.Refines D) (hcov : RatMapCover R o I J) :
      RatMapChain R D 1 I J o
  | cons {n : Nat} {I J L : Interval.Bounds} {o1 o2 : Orientation}
      (hI : I.Refines D) (hcov : RatMapCover R o1 I J)
      (tail : RatMapChain R D n J L o2) :
      RatMapChain R D (n + 1) I L (o1.mul o2)

/-- Region `s` along a `RatMapChain`. -/
private def RatMapChain.region {R : RatMap} {D : Interval.Bounds} :
    {n : Nat} → {I J : Interval.Bounds} → {o : Orientation} →
    RatMapChain R D n I J o → Nat → Interval.Bounds
  | _, I, J, _, .single _ _ _, s => if s = 0 then I else J
  | _, I, _, _, .cons _ _ tail, s => match s with | 0 => I | s' + 1 => tail.region s'

private theorem RatMapChain.region_refines {R : RatMap} {D : Interval.Bounds} :
    ∀ {n : Nat} {I J : Interval.Bounds} {o : Orientation}
      (c : RatMapChain R D n I J o) (s : Nat), (c.region s).Refines D
  | _, _, _, _, .single hI _ _, 0 => hI
  | _, _, _, _, .single _ hJ _, _ + 1 => hJ
  | _, _, _, _, .cons hI _ _, 0 => hI
  | _, _, _, _, .cons _ _ tail, s + 1 => tail.region_refines s

set_option genInjectivity false in
/-- Output of pulling back an interior subinterval `K ⊂ J` along a `RatMapChain`. -/
private structure RatMapChainPullback {R : RatMap} {D : Interval.Bounds} {n : Nat}
    {I J : Interval.Bounds} {o : Orientation} (c : RatMapChain R D n I J o) (K : Interval.Bounds) where
  sub : Interval.Bounds
  refines : sub.Refines I
  widthPos : 0 < sub.width
  cover : match o with
    | .inc => iterateMap R.eval n sub.lower ≤ K.lower ∧ K.upper ≤ iterateMap R.eval n sub.upper
    | .dec => iterateMap R.eval n sub.upper ≤ K.lower ∧ K.upper ≤ iterateMap R.eval n sub.lower
  mapsInto : ∀ x : Rational, sub.Contains x →
    ∀ s : Nat, 1 ≤ s → s ≤ n →
      (c.region s).lower < iterateMap R.eval s x ∧ iterateMap R.eval s x < (c.region s).upper

/-- Pull back an interior subinterval `K ⊂ L` across a `.cons` step given a pullback of `tail`. -/
private def ratMapPullbackCons {R : RatMap} {D : Interval.Bounds} (hPos : R.PosDenomOn D)
    {n : Nat} {I J L : Interval.Bounds} {o1 o2 : Orientation}
    (hI : I.Refines D) (hcov : RatMapCover R o1 I J) (tail : RatMapChain R D n J L o2)
    (recTail : (K' : Interval.Bounds) → InteriorSub L K' → RatMapChainPullback tail K')
    (K : Interval.Bounds) (hLK : InteriorSub L K) :
    RatMapChainPullback (.cons hI hcov tail) K := by
      have h2pos : (0 : Rational) < 2 := by decide
      let c' : Rational := (L.lower + K.lower) / 2
      let d' : Rational := (K.upper + L.upper) / 2
      have hMid : ∀ {u v : Rational}, u < v → u < (u + v) / 2 ∧ (u + v) / 2 < v := fun {u v} huv => by
        constructor
        · apply (Field.lt_div_iff_pos h2pos).mpr
          have h := Arithmetic.add_lt_add_left_direct huv u
          have hl : u + u = u * 2 := by ring1
          rw [hl] at h; exact h
        · apply (Field.div_lt_iff_pos h2pos).mpr
          have h := Arithmetic.add_lt_add_right_direct huv v
          have hr : v + v = v * 2 := by ring1
          rw [hr] at h; exact h
      have hc' := hMid hLK.1
      have hd' := hMid hLK.2.2
      let K' : Interval.Bounds := ⟨c', d', (hc'.2.trans (hLK.2.1.trans hd'.1)).le⟩
      have hK'L : InteriorSub L K' := ⟨hc'.1, hc'.2.trans (hLK.2.1.trans hd'.1), hd'.2⟩
      let resTail := recTail K' hK'L
      let J1 := resTail.sub
      let ⟨M, hM1, hLipD⟩ := absDiff_eval_ratMap_le R D hPos
      have hMpos : 0 < M := lt_of_lt_of_le (by decide : (0 : Rational) < 1) hM1
      have hMnPos : 0 < M ^ n := Arithmetic.pow_pos_direct hMpos n
      have hGapL : 0 < K.lower - c' := Arithmetic.sub_pos_direct hc'.2
      have hGapR : 0 < d' - K.upper := Arithmetic.sub_pos_direct hd'.1
      have hGap : 0 < min (K.lower - c') (d' - K.upper) := Basic.lt_min hGapL hGapR
      let eps : Rational := min (J1.width / 4) (min (K.lower - c') (d' - K.upper) / (2 * M ^ n))
      have h2MnPos : 0 < 2 * M ^ n := Arithmetic.mul_pos_direct (by decide) hMnPos
      have hEpsPos : 0 < eps := Basic.lt_min
        (Field.div_pos_direct resTail.widthPos (by decide))
        (Field.div_pos_direct hGap h2MnPos)
      have h2Eps : eps + eps < J1.width := by
        have h1 : eps ≤ J1.width / 4 := Basic.min_le_left _ _
        have h2 : eps + eps ≤ J1.width / 4 + J1.width / 4 := Arithmetic.add_le_add_direct h1 h1
        have hlt : J1.width / 4 + J1.width / 4 < J1.width := by
          have h4pos : (0 : Rational) < 4 := by decide
          have hmul : (J1.width / 4 + J1.width / 4) * 4 < J1.width * 4 := by
            have h4 : (4 : Rational) ≠ 0 := by decide
            have hl : (J1.width / 4 + J1.width / 4) * 4 = 2 * J1.width := by
              calc
                (J1.width / 4 + J1.width / 4) * 4
                    = (J1.width / 4) * 4 + (J1.width / 4) * 4 := by ring1
                _ = J1.width + J1.width := by rw [Fraction.Field.div_mul_cancel_of_ne _ _ h4]
                _ = 2 * J1.width := by ring1
            rw [hl]
            have h2lt4 : (2 : Rational) < 4 := by decide
            have h := Arithmetic.mul_lt_mul_of_pos_right_direct h2lt4 resTail.widthPos
            have hr : 4 * J1.width = J1.width * 4 := by ring1
            rw [hr] at h; exact h
          by_cases hge : J1.width ≤ J1.width / 4 + J1.width / 4
          · exfalso; exact lt_irrefl _ (lt_of_le_of_lt (Arithmetic.mul_le_mul_of_nonneg_right_direct hge h4pos.le) hmul)
          · exact lt_of_not_ge hge
        exact lt_of_le_of_lt h2 hlt
      let J1_in := shrinkInterval J1 eps hEpsPos h2Eps
      have hJ1_in : InteriorSub J1 J1_in :=
        ⟨by
          change J1.lower < J1.lower + eps
          have h := Arithmetic.add_lt_add_left_direct hEpsPos J1.lower
          have hl : J1.lower + 0 = J1.lower := by ring1
          rw [hl] at h; exact h,
         by
          change J1.lower + eps < J1.upper - eps
          have h := Arithmetic.add_lt_add_right_direct h2Eps (J1.lower - eps)
          have hl : eps + eps + (J1.lower - eps) = J1.lower + eps := by ring1
          have hr : J1.width + (J1.lower - eps) = J1.upper - eps := by
            unfold Interval.Bounds.width; ring1
          rw [hl, hr] at h; exact h,
         by
          change J1.upper - eps < J1.upper
          have h := Arithmetic.add_lt_add_left_direct hEpsPos (J1.upper - eps)
          have hl : J1.upper - eps + 0 = J1.upper - eps := by ring1
          have hr : J1.upper - eps + eps = J1.upper := by ring1
          rw [hl, hr] at h; exact h⟩
      -- Pull back `J1_in ⊂ J1 ⊆ J` along step 0 (`I → J`)!
      have hJ1_in_J : InteriorSub J J1_in :=
        ⟨lt_of_le_of_lt resTail.refines.1 hJ1_in.1, hJ1_in.2.1, lt_of_lt_of_le hJ1_in.2.2 resTail.refines.2⟩
      -- Wait: `st1` maps `sub1` into `J`, and we want `st2` mapping `sub2` into `J1`!
      -- Notice `I` covers `J` (`hcov`), so first pull back `J1`? No: `J1` might touch endpoints of `J`,
      -- wait: `st2` directly needs `RatMapCover R o1 sub1 J1` with `J1_in ⊂ J1`!
      -- Since `J1` refines `J`, `hcov : RatMapCover R o1 I J` ALREADY implies `RatMapCover R o1 I J1`!!
      have hCovJ1 : RatMapCover R o1 I J1 := by
        cases o1 with
        | inc => exact ⟨hcov.1.trans resTail.refines.1, resTail.refines.2.trans hcov.2⟩
        | dec => exact ⟨hcov.1.trans resTail.refines.1, resTail.refines.2.trans hcov.2⟩
      let st := ratMapPullbackStep R o1 D I J1 J1_in hPos hI hCovJ1 hJ1_in
      have hMnEps : M ^ n * eps < min (K.lower - c') (d' - K.upper) := by
        have h1 : eps ≤ min (K.lower - c') (d' - K.upper) / (2 * M ^ n) := Basic.min_le_right _ _
        have h2 := Arithmetic.mul_le_mul_of_nonneg_left_direct h1 hMnPos.le
        have hEq : M ^ n * (min (K.lower - c') (d' - K.upper) / (2 * M ^ n)) =
            min (K.lower - c') (d' - K.upper) / 2 := by
          have hMnNe : M ^ n ≠ 0 := ne_of_gt hMnPos
          have h2ne : (2 : Rational) ≠ 0 := by decide
          have h2MnNe : 2 * M ^ n ≠ 0 := ne_of_gt h2MnPos
          simp only [ExplicitField.div_eq_mul_inv]
          have hinv : (2 * M ^ n)⁻¹ = 2⁻¹ * (M ^ n)⁻¹ := by
            calc
              (2 * M ^ n)⁻¹ = (2 * M ^ n)⁻¹ * 1 := by ring1
              _ = (2 * M ^ n)⁻¹ * ((2 * 2⁻¹) * (M ^ n * (M ^ n)⁻¹)) := by
                    rw [ExplicitField.mul_inv_cancel _ h2ne, ExplicitField.mul_inv_cancel _ hMnNe]; ring1
              _ = ((2 * M ^ n) * (2 * M ^ n)⁻¹) * (2⁻¹ * (M ^ n)⁻¹) := by ring1
              _ = 1 * (2⁻¹ * (M ^ n)⁻¹) := by rw [ExplicitField.mul_inv_cancel _ h2MnNe]
              _ = 2⁻¹ * (M ^ n)⁻¹ := by ring1
          rw [hinv]
          calc
            M ^ n * (min (K.lower - c') (d' - K.upper) * (2⁻¹ * (M ^ n)⁻¹))
                = (min (K.lower - c') (d' - K.upper) * 2⁻¹) * (M ^ n * (M ^ n)⁻¹) := by ring1
            _ = (min (K.lower - c') (d' - K.upper) * 2⁻¹) * 1 := by rw [ExplicitField.mul_inv_cancel _ hMnNe]
            _ = min (K.lower - c') (d' - K.upper) * 2⁻¹ := by ring1
        rw [hEq] at h2
        have hHalfLt : min (K.lower - c') (d' - K.upper) / 2 < min (K.lower - c') (d' - K.upper) :=
          (Field.div_lt_iff_pos h2pos).mpr (by
            have h := Arithmetic.add_lt_add_left_direct hGap (min (K.lower - c') (d' - K.upper))
            have hl : min (K.lower - c') (d' - K.upper) + 0 = min (K.lower - c') (d' - K.upper) := by ring1
            have hr : min (K.lower - c') (d' - K.upper) + min (K.lower - c') (d' - K.upper) =
                min (K.lower - c') (d' - K.upper) * 2 := by ring1
            rw [hl, hr] at h; exact h)
        exact lt_of_le_of_lt h2 hHalfLt
      have hTailInD : ∀ y : Rational, J1.Contains y → ∀ s < n, D.Contains (iterateMap R.eval s y) := by
        intro y hy s hs
        cases s with
        | zero =>
            have hJeq : tail.region 0 = J := by cases tail <;> rfl
            have hJRefD : J.Refines D := hJeq ▸ tail.region_refines 0
            exact ⟨hJRefD.1.trans (resTail.refines.1.trans hy.1), (hy.2.trans resTail.refines.2).trans hJRefD.2⟩
        | succ s' =>
            have hm := resTail.mapsInto y hy (s' + 1) (Nat.succ_pos s') hs.le
            have hRegD : (tail.region (s' + 1)).Refines D := tail.region_refines (s' + 1)
            exact ⟨hRegD.1.trans hm.1.le, hm.2.le.trans hRegD.2⟩
      have hCloseEnd : ∀ {y : Rational}, J1.Contains y →
          (y ≤ J1.lower + eps → iterateMap R.eval n J1.lower ≤ c' → iterateMap R.eval n y ≤ K.lower) ∧
          (y ≤ J1.lower + eps → d' ≤ iterateMap R.eval n J1.lower → K.upper ≤ iterateMap R.eval n y) ∧
          (J1.upper - eps ≤ y → iterateMap R.eval n J1.upper ≤ c' → iterateMap R.eval n y ≤ K.lower) ∧
          (J1.upper - eps ≤ y → d' ≤ iterateMap R.eval n J1.upper → K.upper ≤ iterateMap R.eval n y) := by
        intro y hy
        have hDistL : y ≤ J1.lower + eps → absDiff (iterateMap R.eval n y) (iterateMap R.eval n J1.lower) <
            min (K.lower - c') (d' - K.upper) := fun hyle => by
          have hd : absDiff y J1.lower ≤ eps := by
            rw [absDiff_comm]; unfold absDiff; rw [ite_eq_left hy.1]
            have h := Arithmetic.add_le_add_right_direct hyle (-J1.lower)
            have hl : y + -J1.lower = y - J1.lower := by ring1
            have hr : J1.lower + eps + -J1.lower = eps := by ring1
            rw [hl, hr] at h; exact h
          exact lt_of_le_of_lt ((absDiff_iterateMap_le hMpos.le hLipD n (hTailInD y hy)
            (hTailInD J1.lower ⟨le_rfl, J1.valid⟩)).trans
            (Arithmetic.mul_le_mul_of_nonneg_left_direct hd hMnPos.le)) hMnEps
        have hDistU : J1.upper - eps ≤ y → absDiff (iterateMap R.eval n y) (iterateMap R.eval n J1.upper) <
            min (K.lower - c') (d' - K.upper) := fun hyge => by
          have hd : absDiff y J1.upper ≤ eps := by
            unfold absDiff; rw [ite_eq_left hy.2]
            have h := Arithmetic.add_le_add_direct (le_refl J1.upper) (Arithmetic.neg_le_neg_direct hyge)
            have hl : J1.upper + -y = J1.upper - y := by ring1
            have hr : J1.upper + -(J1.upper - eps) = eps := by ring1
            rw [hl, hr] at h; exact h
          exact lt_of_le_of_lt ((absDiff_iterateMap_le hMpos.le hLipD n (hTailInD y hy)
            (hTailInD J1.upper ⟨J1.valid, le_rfl⟩)).trans
            (Arithmetic.mul_le_mul_of_nonneg_left_direct hd hMnPos.le)) hMnEps
        have hTransferLo : ∀ {u v : Rational}, v ≤ c' → absDiff u v < min (K.lower - c') (d' - K.upper) →
            u ≤ K.lower := fun {u v} hv hdist => by
          have h1 : u - v ≤ absDiff u v := by
            rw [absDiff_comm]; unfold absDiff; by_cases h : v ≤ u
            · rw [ite_eq_left h]
            · rw [ite_eq_right h]
              have hn : u - v ≤ 0 := by
                have ha := Arithmetic.add_le_add_right_direct (le_of_not_ge h) (-v)
                have hl : u + -v = u - v := by ring1
                have hr : v + -v = 0 := by ring1
                rw [hl, hr] at ha; exact ha
              exact hn.trans (Arithmetic.sub_nonneg_direct (le_of_not_ge h))
          have h2 : u - v ≤ K.lower - c' := (h1.trans hdist.le).trans (Basic.min_le_left _ _)
          have h3 := Arithmetic.add_le_add_direct hv h2
          have hl : v + (u - v) = u := by ring1
          have hr : c' + (K.lower - c') = K.lower := by ring1
          rw [hl, hr] at h3; exact h3
        have hTransferHi : ∀ {u v : Rational}, d' ≤ v → absDiff u v < min (K.lower - c') (d' - K.upper) →
            K.upper ≤ u := fun {u v} hv hdist => by
          have h1 : v - u ≤ absDiff u v := by
            unfold absDiff; by_cases h : u ≤ v
            · rw [ite_eq_left h]
            · rw [ite_eq_right h]
              have hn : v - u ≤ 0 := by
                have ha := Arithmetic.add_le_add_right_direct (le_of_not_ge h) (-u)
                have hl : v + -u = v - u := by ring1
                have hr : u + -u = 0 := by ring1
                rw [hl, hr] at ha; exact ha
              exact hn.trans (Arithmetic.sub_nonneg_direct (le_of_not_ge h))
          have h2 : v - u ≤ d' - K.upper := (h1.trans hdist.le).trans (Basic.min_le_right _ _)
          have h3 := Arithmetic.add_le_add_direct h2 (Arithmetic.neg_le_neg_direct hv)
          have hl : v - u + -v = -u := by ring1
          have hr : d' - K.upper + -d' = -K.upper := by ring1
          rw [hl, hr] at h3
          have h4 := Arithmetic.neg_le_neg_direct h3
          have hl4 : -(-K.upper) = K.upper := by ring1
          have hr4 : -(-u) = u := by ring1
          rw [hl4, hr4] at h4; exact h4
        exact
          ⟨fun h1 h2 => hTransferLo h2 (hDistL h1),
           fun h1 h2 => hTransferHi h2 (hDistL h1),
           fun h1 h2 => hTransferLo h2 (hDistU h1),
           fun h1 h2 => hTransferHi h2 (hDistU h1)⟩
      have hRlIn : J1.Contains (R.eval st.sub.lower) :=
        let h := st.mapsInto st.sub.lower ⟨le_rfl, st.sub.valid⟩; ⟨h.1.le, h.2.le⟩
      have hRuIn : J1.Contains (R.eval st.sub.upper) :=
        let h := st.mapsInto st.sub.upper ⟨st.sub.valid, le_rfl⟩; ⟨h.1.le, h.2.le⟩
      have hIterStep : ∀ x : Rational, iterateMap R.eval (n + 1) x = iterateMap R.eval n (R.eval x) :=
        fun _ => rfl
      refine ⟨st.sub, st.refines, st.widthPos, ?_, ?_⟩
      · cases o1 with
        | inc =>
            cases o2 with
            | inc =>
                exact ⟨by rw [hIterStep]; exact (hCloseEnd hRlIn).1 st.cover.1 resTail.cover.1,
                       by rw [hIterStep]; exact (hCloseEnd hRuIn).2.2.2 st.cover.2 resTail.cover.2⟩
            | dec =>
                exact ⟨by rw [hIterStep]; exact (hCloseEnd hRuIn).2.2.1 st.cover.2 resTail.cover.1,
                       by rw [hIterStep]; exact (hCloseEnd hRlIn).2.1 st.cover.1 resTail.cover.2⟩
        | dec =>
            cases o2 with
            | inc =>
                exact ⟨by rw [hIterStep]; exact (hCloseEnd hRuIn).1 st.cover.1 resTail.cover.1,
                       by rw [hIterStep]; exact (hCloseEnd hRlIn).2.2.2 st.cover.2 resTail.cover.2⟩
            | dec =>
                exact ⟨by rw [hIterStep]; exact (hCloseEnd hRlIn).2.2.1 st.cover.2 resTail.cover.1,
                       by rw [hIterStep]; exact (hCloseEnd hRuIn).2.1 st.cover.1 resTail.cover.2⟩
      · intro x hx s hs1 hs2
        cases s with
        | zero => omega0
        | succ s' =>
            cases s' with
            | zero =>
                change (tail.region 0).lower < R.eval x ∧ R.eval x < (tail.region 0).upper
                have hJeq : tail.region 0 = J := by cases tail <;> rfl
                rw [hJeq]
                have hm := st.mapsInto x hx
                exact ⟨lt_of_le_of_lt resTail.refines.1 hm.1, lt_of_lt_of_le hm.2 resTail.refines.2⟩
            | succ s'' =>
                have hm := st.mapsInto x hx
                exact resTail.mapsInto (R.eval x) ⟨hm.1.le, hm.2.le⟩ (s'' + 1) (Nat.succ_pos s'') (by omega0)

/-- Pull back an interior subinterval `K ⊂ J` along a `RatMapChain` by structural recursion. -/
private def ratMapPullbackChain {R : RatMap} {D : Interval.Bounds} (hPos : R.PosDenomOn D) :
    {n : Nat} → {I J : Interval.Bounds} → {o : Orientation} →
    (c : RatMapChain R D n I J o) → (K : Interval.Bounds) → InteriorSub J K →
    RatMapChainPullback c K
  | _, I, J, o, .single hI _ hcov => fun K hJK =>
      let st := ratMapPullbackStep R o D I J K hPos hI hcov hJK
      { sub := st.sub
        refines := st.refines
        widthPos := st.widthPos
        cover := by
          cases o with
          | inc => exact st.cover
          | dec => exact st.cover
        mapsInto := fun x hx s hs1 hs2 => by
          have hs : s = 1 := by omega0
          subst hs
          exact st.mapsInto x hx }
  | _, _, _, _, .cons hI hcov tail =>
      ratMapPullbackCons hPos hI hcov tail (ratMapPullbackChain hPos tail)

/-- Orientation of `m + 1` decreasing steps. -/
private def decPowR : Nat → Orientation
  | 0 => .dec
  | m + 1 => Orientation.dec.mul (decPowR m)

private theorem inc_mul_decPowR_even : ∀ k : Nat, Orientation.inc.mul (decPowR (2 * k)) = .dec
  | 0 => rfl
  | k + 1 => by
      have heq : 2 * (k + 1) = 2 * k + 2 := by omega0
      rw [heq]
      change Orientation.dec.mul (Orientation.dec.mul (decPowR (2 * k))) = .dec
      have ih := inc_mul_decPowR_even k
      change decPowR (2 * k) = .dec at ih
      rw [ih]; rfl

private theorem inc_mul_decPowR_odd : ∀ k : Nat, Orientation.inc.mul (decPowR (2 * k + 1)) = .inc
  | k => by
      have h := inc_mul_decPowR_even k
      change decPowR (2 * k) = .dec at h
      change Orientation.dec.mul (decPowR (2 * k)) = .inc
      rw [h]; rfl

/-- Chain `B → … → B → A` of length `m + 1`. -/
private def tailBRChain {R : RatMap} (tc : RatMapThreeCover R) :
    (m : Nat) → RatMapChain R tc.fullInterval (m + 1) tc.regB tc.regA (decPowR m)
  | 0 => .single tc.regB_refines_full tc.regA_refines_full tc.coverBA
  | m + 1 => .cons tc.regB_refines_full tc.coverBB (tailBRChain tc m)

private theorem tailBRChain_region_le {R : RatMap} (tc : RatMapThreeCover R) :
    ∀ (m s : Nat), s ≤ m → (tailBRChain tc m).region s = tc.regB
  | 0, 0, _ => rfl
  | 0, _ + 1, h => (Nat.not_succ_le_zero _ h).elim
  | _ + 1, 0, _ => rfl
  | m + 1, s + 1, h => tailBRChain_region_le tc m s (Nat.le_of_succ_le_succ h)

/-- Full cycle chain `A → B → … → B → A` of length `m + 2`. -/
private def cycleABRChain {R : RatMap} (tc : RatMapThreeCover R) (m : Nat) :
    RatMapChain R tc.fullInterval (m + 2) tc.regA tc.regA (Orientation.inc.mul (decPowR m)) :=
  .cons tc.regA_refines_full tc.coverAB (tailBRChain tc m)

private theorem cycleABRChain_region_mid {R : RatMap} (tc : RatMapThreeCover R)
    (m s : Nat) (h1 : 1 ≤ s) (h2 : s ≤ m + 1) :
    (cycleABRChain tc m).region s = tc.regB := by
  cases s with
  | zero => exact (Nat.not_succ_le_zero 0 h1).elim
  | succ s' => exact tailBRChain_region_le tc m s' (Nat.le_of_succ_le_succ h2)

private theorem ratMapChain_cast_region {R : RatMap} {D : Interval.Bounds} {n : Nat}
    {I J : Interval.Bounds} {o1 o2 : Orientation} (h : o1 = o2)
    (c : RatMapChain R D n I J o1) (s : Nat) :
    (h ▸ c).region s = c.region s := by
  subst h; rfl

/-- Period-1 bracket for any `RatMapThreeCover R` directly on `regB = [b, c]`. -/
def ratMapPeriodOne {R : RatMap} (tc : RatMapThreeCover R) : RatMapPeriodicBracket R 1 := by
  have hOrb : ∀ x : Rational, tc.regB.Contains x → ∀ s < 1, 0 < R.den.eval (iterateMap R.eval s x) :=
    fun x hx s hs => by
      have hs0 : s = 0 := by omega0
      subst hs0
      exact R.den_pos_of_refines tc.posDenom tc.regB_refines_full hx
  exact
    { nPos := by decide
      bracket := tc.regB
      orbitDenPos := hOrb
      signChange := clearedSignChangeOfEndpoints hOrb (Or.inr
        ⟨tc.hbc.le.trans tc.hb, tc.hc.trans (tc.hab.trans tc.hbc).le⟩)
      minimalPeriod := fun _ hd1 hd2 => (Nat.not_lt_of_ge hd1 hd2).elim }

/-- Even period `n = 2 * k + 2` for any `RatMapThreeCover R` via decreasing cycle closing. -/
def ratMapPeriodEven {R : RatMap} (tc : RatMapThreeCover R) (k : Nat) :
    RatMapPeriodicBracket R (2 * k + 2) := by
  have horient : Orientation.inc.mul (decPowR (2 * k)) = .dec := inc_mul_decPowR_even k
  let chain : RatMapChain R tc.fullInterval (2 * k + 2) tc.regA tc.regA .dec :=
    horient ▸ cycleABRChain tc (2 * k)
  let ⟨M, hM1, hLipD⟩ := absDiff_eval_ratMap_le R tc.fullInterval tc.posDenom
  have hMpos : 0 < M := lt_of_lt_of_le (by decide : (0 : Rational) < 1) hM1
  have hMnPos : 0 < M ^ (2 * k + 2) := Arithmetic.pow_pos_direct hMpos (2 * k + 2)
  let denom : Rational := 2 * (M ^ (2 * k + 2) + 2)
  have hDenPos : 0 < denom :=
    Arithmetic.mul_pos_direct (by decide)
      (lt_of_lt_of_le (by decide : (0 : Rational) < 2)
        (by
          have h := Arithmetic.add_le_add_right_direct hMnPos.le (2 : Rational)
          have hl : (0 : Rational) + 2 = 2 := by ring1
          rw [hl] at h; exact h))
  let delta : Rational := tc.regA.width / denom
  have hDeltaPos : 0 < delta := Field.div_pos_direct tc.widthA_pos hDenPos
  have h2Delta : delta + delta < tc.regA.width := by
    have h4lt : (2 : Rational) < denom := by
      dsimp only [denom]
      have h1 : (2 : Rational) < 2 * (0 + 2) := by decide
      have h2 := Arithmetic.mul_lt_mul_of_pos_left_direct (by decide : (0 : Rational) < 2)
        (Arithmetic.add_lt_add_right_direct hMnPos (2 : Rational))
      exact lt_trans h1 h2
    have hmul : (delta + delta) * denom < tc.regA.width * denom := by
      have hl : (delta + delta) * denom = 2 * tc.regA.width := by
        dsimp only [delta]
        calc
          (tc.regA.width / denom + tc.regA.width / denom) * denom
              = (tc.regA.width / denom) * denom + (tc.regA.width / denom) * denom := by ring1
          _ = tc.regA.width + tc.regA.width := by
                rw [Fraction.Field.div_mul_cancel_of_ne _ _ (ne_of_gt hDenPos)]
          _ = 2 * tc.regA.width := by ring1
      rw [hl]
      have h := Arithmetic.mul_lt_mul_of_pos_right_direct h4lt tc.widthA_pos
      have hr : denom * tc.regA.width = tc.regA.width * denom := by ring1
      rw [hr] at h; exact h
    by_cases hge : tc.regA.width ≤ delta + delta
    · exfalso; exact lt_irrefl _ (lt_of_le_of_lt (Arithmetic.mul_le_mul_of_nonneg_right_direct hge hDenPos.le) hmul)
    · exact lt_of_not_ge hge
  let K := shrinkInterval tc.regA delta hDeltaPos h2Delta
  have hKA : InteriorSub tc.regA K :=
    ⟨by
      change tc.regA.lower < tc.regA.lower + delta
      have h := Arithmetic.add_lt_add_left_direct hDeltaPos tc.regA.lower
      have hl : tc.regA.lower + 0 = tc.regA.lower := by ring1
      rw [hl] at h; exact h,
     by
      change tc.regA.lower + delta < tc.regA.upper - delta
      have h := Arithmetic.add_lt_add_right_direct h2Delta (tc.regA.lower - delta)
      have hl : delta + delta + (tc.regA.lower - delta) = tc.regA.lower + delta := by ring1
      have hr : tc.regA.width + (tc.regA.lower - delta) = tc.regA.upper - delta := by
        unfold Interval.Bounds.width; ring1
      rw [hl, hr] at h; exact h,
     by
      change tc.regA.upper - delta < tc.regA.upper
      have h := Arithmetic.add_lt_add_left_direct hDeltaPos (tc.regA.upper - delta)
      have hl : tc.regA.upper - delta + 0 = tc.regA.upper - delta := by ring1
      have hr : tc.regA.upper - delta + delta = tc.regA.upper := by ring1
      rw [hl, hr] at h; exact h⟩
  let pb := ratMapPullbackChain tc.posDenom_full chain K hKA
  have hOrbInD : ∀ x : Rational, pb.sub.Contains x →
      ∀ s < 2 * k + 2, tc.fullInterval.Contains (iterateMap R.eval s x) := fun x hx s hs => by
    cases s with
    | zero =>
        exact ⟨tc.regA_refines_full.1.trans (pb.refines.1.trans hx.1),
               (hx.2.trans pb.refines.2).trans tc.regA_refines_full.2⟩
    | succ s' =>
        have hm := pb.mapsInto x hx (s' + 1) (Nat.succ_pos s') hs.le
        dsimp only [chain] at hm
        rw [ratMapChain_cast_region horient,
            cycleABRChain_region_mid tc (2 * k) (s' + 1) (Nat.succ_pos _) (by omega0)] at hm
        exact ⟨tc.regB_refines_full.1.trans hm.1.le, hm.2.le.trans tc.regB_refines_full.2⟩
  have hOrbPos : ∀ x : Rational, pb.sub.Contains x →
      ∀ s < 2 * k + 2, 0 < R.den.eval (iterateMap R.eval s x) :=
    fun x hx s hs => R.den_pos_of_mem tc.posDenom (hOrbInD x hx s hs)
  -- `pb.sub.width > 2 * delta`? Even better: `(M^(2k+2) + 2) * delta < tc.regA.width`,
  -- while `|R^[n](sub.lower) - R^[n](sub.upper)| ≥ K.width = tc.regA.width - 2*delta`,
  -- so `M^(2k+2) * sub.width ≥ tc.regA.width - 2*delta > M^(2k+2) * delta`, hence `delta < sub.width`!
  -- Wait: that gives `sub.lower < tc.regA.upper - delta` AND `tc.regA.lower + delta < sub.upper`!
  have hSubWidthGt : delta < pb.sub.width := by
    have hDiffGe : tc.regA.width - 2 * delta ≤
        absDiff (iterateMap R.eval (2 * k + 2) pb.sub.lower) (iterateMap R.eval (2 * k + 2) pb.sub.upper) := by
      have h1 : K.width ≤ iterateMap R.eval (2 * k + 2) pb.sub.lower - iterateMap R.eval (2 * k + 2) pb.sub.upper := by
        unfold Interval.Bounds.width
        exact Arithmetic.add_le_add_direct pb.cover.2 (Arithmetic.neg_le_neg_direct pb.cover.1)
      have hKw : K.width = tc.regA.width - 2 * delta := by
        unfold K shrinkInterval Interval.Bounds.width; ring1
      rw [hKw] at h1
      have h2 : iterateMap R.eval (2 * k + 2) pb.sub.lower - iterateMap R.eval (2 * k + 2) pb.sub.upper ≤
          absDiff (iterateMap R.eval (2 * k + 2) pb.sub.lower) (iterateMap R.eval (2 * k + 2) pb.sub.upper) := by
        rw [absDiff_comm]; unfold absDiff
        by_cases h : iterateMap R.eval (2 * k + 2) pb.sub.upper ≤ iterateMap R.eval (2 * k + 2) pb.sub.lower
        · rw [ite_eq_left h]
        · rw [ite_eq_right h]
          have hn : iterateMap R.eval (2 * k + 2) pb.sub.lower - iterateMap R.eval (2 * k + 2) pb.sub.upper ≤ 0 := by
            have ha := Arithmetic.add_le_add_right_direct (le_of_not_ge h)
              (-iterateMap R.eval (2 * k + 2) pb.sub.upper)
            have hl : iterateMap R.eval (2 * k + 2) pb.sub.lower + -iterateMap R.eval (2 * k + 2) pb.sub.upper =
                iterateMap R.eval (2 * k + 2) pb.sub.lower - iterateMap R.eval (2 * k + 2) pb.sub.upper := by ring1
            have hr : iterateMap R.eval (2 * k + 2) pb.sub.upper + -iterateMap R.eval (2 * k + 2) pb.sub.upper = 0 := by
              ring1
            rw [hl, hr] at ha; exact ha
          exact hn.trans (Arithmetic.sub_nonneg_direct (le_of_not_ge h))
      exact h1.trans h2
    have hDiffLe : absDiff (iterateMap R.eval (2 * k + 2) pb.sub.lower) (iterateMap R.eval (2 * k + 2) pb.sub.upper) ≤
        M ^ (2 * k + 2) * pb.sub.width := by
      have hLip := absDiff_iterateMap_le hMpos.le hLipD (2 * k + 2)
        (hOrbInD pb.sub.lower ⟨le_rfl, pb.sub.valid⟩) (hOrbInD pb.sub.upper ⟨pb.sub.valid, le_rfl⟩)
      have hW : absDiff pb.sub.lower pb.sub.upper = pb.sub.width := by
        unfold absDiff Interval.Bounds.width; rw [ite_eq_left pb.sub.valid]
      rw [hW] at hLip; exact hLip
    have hMidGt : M ^ (2 * k + 2) * delta < tc.regA.width - 2 * delta := by
      have hSum : (M ^ (2 * k + 2) + 2) * delta = tc.regA.width / 2 := by
        dsimp only [delta, denom]
        have h2ne : (2 : Rational) ≠ 0 := by decide
        have hM2pos : 0 < M ^ (2 * k + 2) + 2 := lt_of_lt_of_le (by decide : (0 : Rational) < 2)
          (by
            have h := Arithmetic.add_le_add_right_direct hMnPos.le (2 : Rational)
            have hl : (0 : Rational) + 2 = 2 := by ring1
            rw [hl] at h; exact h)
        have hM2ne : M ^ (2 * k + 2) + 2 ≠ 0 := ne_of_gt hM2pos
        have hDne : 2 * (M ^ (2 * k + 2) + 2) ≠ 0 := ne_of_gt hDenPos
        simp only [ExplicitField.div_eq_mul_inv]
        have hinv : (2 * (M ^ (2 * k + 2) + 2))⁻¹ = 2⁻¹ * (M ^ (2 * k + 2) + 2)⁻¹ := by
          calc
            (2 * (M ^ (2 * k + 2) + 2))⁻¹ = (2 * (M ^ (2 * k + 2) + 2))⁻¹ * 1 := by ring1
            _ = (2 * (M ^ (2 * k + 2) + 2))⁻¹ * ((2 * 2⁻¹) * ((M ^ (2 * k + 2) + 2) * (M ^ (2 * k + 2) + 2)⁻¹)) := by
                  rw [ExplicitField.mul_inv_cancel _ h2ne, ExplicitField.mul_inv_cancel _ hM2ne]; ring1
            _ = ((2 * (M ^ (2 * k + 2) + 2)) * (2 * (M ^ (2 * k + 2) + 2))⁻¹) *
                  (2⁻¹ * (M ^ (2 * k + 2) + 2)⁻¹) := by ring1
            _ = 1 * (2⁻¹ * (M ^ (2 * k + 2) + 2)⁻¹) := by rw [ExplicitField.mul_inv_cancel _ hDne]
            _ = 2⁻¹ * (M ^ (2 * k + 2) + 2)⁻¹ := by ring1
        rw [hinv]
        calc
          (M ^ (2 * k + 2) + 2) * (tc.regA.width * (2⁻¹ * (M ^ (2 * k + 2) + 2)⁻¹))
              = (tc.regA.width * 2⁻¹) * ((M ^ (2 * k + 2) + 2) * (M ^ (2 * k + 2) + 2)⁻¹) := by ring1
          _ = (tc.regA.width * 2⁻¹) * 1 := by rw [ExplicitField.mul_inv_cancel _ hM2ne]
          _ = tc.regA.width * 2⁻¹ := by ring1
      have hHalf : tc.regA.width / 2 < tc.regA.width :=
        (Field.div_lt_iff_pos (by decide : (0 : Rational) < 2)).mpr (by
          have h := Arithmetic.add_lt_add_left_direct tc.widthA_pos tc.regA.width
          have hl : tc.regA.width + 0 = tc.regA.width := by ring1
          have hr : tc.regA.width + tc.regA.width = tc.regA.width * 2 := by ring1
          rw [hl, hr] at h; exact h)
      rw [← hSum] at hHalf
      have h1 := Arithmetic.add_lt_add_right_direct hHalf (-(2 * delta))
      have hl : (M ^ (2 * k + 2) + 2) * delta + -(2 * delta) = M ^ (2 * k + 2) * delta := by ring1
      have hr : tc.regA.width + -(2 * delta) = tc.regA.width - 2 * delta := by ring1
      rw [hl, hr] at h1; exact h1
    have hLt : M ^ (2 * k + 2) * delta < M ^ (2 * k + 2) * pb.sub.width :=
      lt_of_lt_of_le hMidGt (hDiffGe.trans hDiffLe)
    by_cases hle : pb.sub.width ≤ delta
    · exfalso; exact lt_irrefl _ (lt_of_le_of_lt (Arithmetic.mul_le_mul_of_nonneg_left_direct hle hMnPos.le) hLt)
    · exact lt_of_not_ge hle
  have hLoLeKu : pb.sub.lower ≤ K.upper := by
    change pb.sub.lower ≤ tc.regA.upper - delta
    have h1 : pb.sub.lower + delta < pb.sub.upper := by
      have h := Arithmetic.add_lt_add_left_direct hSubWidthGt pb.sub.lower
      have hr : pb.sub.lower + pb.sub.width = pb.sub.upper := by unfold Interval.Bounds.width; ring1
      rw [hr] at h; exact h
    have h2 : pb.sub.lower + delta ≤ tc.regA.upper := h1.le.trans pb.refines.2
    have h3 := Arithmetic.add_le_add_right_direct h2 (-delta)
    have hl : pb.sub.lower + delta + -delta = pb.sub.lower := by ring1
    have hr : tc.regA.upper + -delta = tc.regA.upper - delta := by ring1
    rw [hl, hr] at h3; exact h3
  have hKlLeHi : K.lower ≤ pb.sub.upper := by
    change tc.regA.lower + delta ≤ pb.sub.upper
    have h1 : tc.regA.lower + delta ≤ pb.sub.lower + delta :=
      Arithmetic.add_le_add_right_direct pb.refines.1 delta
    have h2 : pb.sub.lower + delta < pb.sub.upper := by
      have h := Arithmetic.add_lt_add_left_direct hSubWidthGt pb.sub.lower
      have hr : pb.sub.lower + pb.sub.width = pb.sub.upper := by unfold Interval.Bounds.width; ring1
      rw [hr] at h; exact h
    exact h1.trans h2.le
  exact
    { nPos := Nat.succ_pos _
      bracket := pb.sub
      orbitDenPos := hOrbPos
      signChange := clearedSignChangeOfEndpoints hOrbPos (Or.inr
        ⟨hLoLeKu.trans pb.cover.2, pb.cover.1.trans hKlLeHi⟩)
      minimalPeriod := fun d hd1 hd2 x hx hEq => by
        have hm := pb.mapsInto x hx d hd1 (by omega0)
        dsimp only [chain] at hm
        rw [ratMapChain_cast_region horient, cycleABRChain_region_mid tc (2 * k) d hd1 (by omega0)] at hm
        have hxB : x ≤ tc.b := hx.2.trans pb.refines.2
        rw [hEq] at hm
        exact lt_irrefl x (lt_of_le_of_lt hxB hm.1) }

/-- Odd period `n = 2 * k + 3` (`k ≥ 0`) for any `RatMapThreeCover R`. -/
def ratMapPeriodOdd {R : RatMap} (tc : RatMapThreeCover R) (k : Nat) :
    RatMapPeriodicBracket R (2 * k + 3) := by
  by_cases hExact3 : k = 0 ∧ R.eval tc.a = tc.b ∧ R.eval tc.b = tc.c ∧ R.eval tc.c = tc.a
  · rcases hExact3 with ⟨hk0, hEa, hEb, hEc⟩
    subst hk0
    let I0 : Interval.Bounds := ⟨tc.a, tc.a, le_rfl⟩
    have hOrb : ∀ x : Rational, I0.Contains x → ∀ s < 2 * 0 + 3, 0 < R.den.eval (iterateMap R.eval s x) :=
      fun x hx s hs => by
        have hxEq : x = tc.a := Basic.le_antisymm _ _ hx.2 hx.1
        subst hxEq
        have hs012 : s = 0 ∨ s = 1 ∨ s = 2 := by omega0
        rcases hs012 with rfl | rfl | rfl
        · exact R.den_pos_of_mem tc.posDenom ⟨le_rfl, (tc.hab.trans tc.hbc).le⟩
        · change 0 < R.den.eval (R.eval tc.a); rw [hEa]
          exact R.den_pos_of_mem tc.posDenom ⟨tc.hab.le, tc.hbc.le⟩
        · change 0 < R.den.eval (R.eval (R.eval tc.a)); rw [hEa, hEb]
          exact R.den_pos_of_mem tc.posDenom ⟨(tc.hab.trans tc.hbc).le, le_rfl⟩
    exact
      { nPos := by decide
        bracket := I0
        orbitDenPos := hOrb
        signChange := clearedSignChangeOfEndpoints hOrb (Or.inl ⟨by
          change R.eval (R.eval (R.eval tc.a)) ≤ tc.a
          rw [hEa, hEb, hEc], by
          change tc.a ≤ R.eval (R.eval (R.eval tc.a))
          rw [hEa, hEb, hEc]⟩)
        minimalPeriod := fun d hd1 hd2 x hx => by
          have hxEq : x = tc.a := Basic.le_antisymm _ _ hx.2 hx.1
          subst hxEq
          have hd12 : d = 1 ∨ d = 2 := by omega0
          rcases hd12 with rfl | rfl
          · change R.eval tc.a ≠ tc.a; rw [hEa]; exact ne_of_gt tc.hab
          · change R.eval (R.eval tc.a) ≠ tc.a; rw [hEa, hEb]; exact ne_of_gt (tc.hab.trans tc.hbc) }
  · have horient : Orientation.inc.mul (decPowR (2 * k + 1)) = .inc := inc_mul_decPowR_odd k
    let chain : RatMapChain R tc.fullInterval (2 * k + 3) tc.regA tc.regA .inc :=
      horient ▸ cycleABRChain tc (2 * k + 1)
    let ⟨M, hM1, hLipD⟩ := absDiff_eval_ratMap_le R tc.fullInterval tc.posDenom
    have hMpos : 0 < M := lt_of_lt_of_le (by decide : (0 : Rational) < 1) hM1
    have hM2Pos : 0 < M ^ 2 := Arithmetic.pow_pos_direct hMpos 2
    have hM3Pos : 0 < M ^ 3 := Arithmetic.pow_pos_direct hMpos 3
    -- Compute positive escape margins at `tc.b` (upper) and `tc.a` (lower) so no point of `pb.sub`
    -- can land within `delta` of either endpoint!
    have hB_esc : { dB : Rational // 0 < dB ∧
        ∀ x : Rational, tc.regA.Contains x →
          (∀ s : Nat, 1 ≤ s → s ≤ 2 * k + 3 →
            (chain.region s).lower < iterateMap R.eval s x ∧
              iterateMap R.eval s x < (chain.region s).upper) →
          x ≤ tc.b - dB } := by
      have hRegB : ∀ s, 1 ≤ s → s ≤ 2 * k + 2 → chain.region s = tc.regB := fun s h1 h2 => by
        dsimp only [chain]; rw [ratMapChain_cast_region horient]
        exact cycleABRChain_region_mid tc (2 * k + 1) s h1 h2
      by_cases hPbGt : tc.c < R.eval tc.b
      · let gap := R.eval tc.b - tc.c
        have hGapPos : 0 < gap := Arithmetic.sub_pos_direct hPbGt
        refine ⟨gap / M, Field.div_pos_direct hGapPos hMpos, fun x hx hmaps => ?_⟩
        by_cases hle : x ≤ tc.b - gap / M
        · exact hle
        · exfalso
          have hbx : tc.b - x < gap / M := by
            have h := Arithmetic.add_lt_add_right_direct (lt_of_not_ge hle) (gap / M - x)
            have hl : tc.b - gap / M + (gap / M - x) = tc.b - x := by ring1
            have hr : x + (gap / M - x) = gap / M := by ring1
            rw [hl, hr] at h; exact h
          have hDist : absDiff (R.eval x) (R.eval tc.b) < gap := by
            have h1 := hLipD ⟨tc.regA_refines_full.1.trans hx.1, hx.2.trans tc.regA_refines_full.2⟩
              ⟨tc.hab.le, tc.hbc.le⟩
            have hw : absDiff x tc.b = tc.b - x := by
              have hxb : x ≤ tc.b := hx.2
              unfold absDiff; rw [ite_eq_left hxb]
            rw [hw] at h1
            have h2 := lt_of_le_of_lt h1 (Arithmetic.mul_lt_mul_of_pos_left_direct hMpos hbx)
            have hr : M * (gap / M) = gap := by
              calc M * (gap / M) = (gap / M) * M := by ring1
                _ = gap := Fraction.Field.div_mul_cancel_of_ne _ _ (ne_of_gt hMpos)
            rw [hr] at h2; exact h2
          have hRxLtC : R.eval x < tc.c := by
            have hm := hmaps 1 (by decide) (by omega0)
            rw [hRegB 1 (by decide) (by omega0)] at hm
            exact hm.2
          have hDiffGe : gap ≤ absDiff (R.eval x) (R.eval tc.b) := by
            have hlt : R.eval x < R.eval tc.b := hRxLtC.trans hPbGt
            unfold absDiff; rw [ite_eq_left hlt.le]
            exact Arithmetic.add_le_add_direct (le_refl (R.eval tc.b)) (Arithmetic.neg_le_neg_direct hRxLtC.le)
          exact lt_irrefl gap (lt_of_le_of_lt hDiffGe hDist)
      · have hPbEq : R.eval tc.b = tc.c := Basic.le_antisymm _ _ (le_of_not_gt hPbGt) tc.hb
        let gap := tc.b - R.eval tc.c
        have hGapPos : 0 < gap := Arithmetic.sub_pos_direct (lt_of_le_of_lt tc.hc tc.hab)
        refine ⟨gap / M ^ 2, Field.div_pos_direct hGapPos hM2Pos, fun x hx hmaps => ?_⟩
        by_cases hle : x ≤ tc.b - gap / M ^ 2
        · exact hle
        · exfalso
          have hbx : tc.b - x < gap / M ^ 2 := by
            have h := Arithmetic.add_lt_add_right_direct (lt_of_not_ge hle) (gap / M ^ 2 - x)
            have hl : tc.b - gap / M ^ 2 + (gap / M ^ 2 - x) = tc.b - x := by ring1
            have hr : x + (gap / M ^ 2 - x) = gap / M ^ 2 := by ring1
            rw [hl, hr] at h; exact h
          have hxOrb : ∀ s < 2, tc.fullInterval.Contains (iterateMap R.eval s x) := fun s hs => by
            have hs01 : s = 0 ∨ s = 1 := by omega0
            rcases hs01 with rfl | rfl
            · exact ⟨tc.regA_refines_full.1.trans hx.1, hx.2.trans tc.regA_refines_full.2⟩
            · have hm := hmaps 1 (by decide) (by omega0)
              rw [hRegB 1 (by decide) (by omega0)] at hm
              exact ⟨tc.regB_refines_full.1.trans hm.1.le, hm.2.le.trans tc.regB_refines_full.2⟩
          have hbOrb : ∀ s < 2, tc.fullInterval.Contains (iterateMap R.eval s tc.b) := fun s hs => by
            have hs01 : s = 0 ∨ s = 1 := by omega0
            rcases hs01 with rfl | rfl
            · exact ⟨tc.hab.le, tc.hbc.le⟩
            · change tc.fullInterval.Contains (R.eval tc.b); rw [hPbEq]
              exact ⟨(tc.hab.trans tc.hbc).le, le_rfl⟩
          have hDist : absDiff (iterateMap R.eval 2 x) (iterateMap R.eval 2 tc.b) < gap := by
            have h1 := absDiff_iterateMap_le hMpos.le hLipD 2 hxOrb hbOrb
            have hw : absDiff x tc.b = tc.b - x := by
              have hxb : x ≤ tc.b := hx.2
              unfold absDiff; rw [ite_eq_left hxb]
            rw [hw] at h1
            have h2 := lt_of_le_of_lt h1 (Arithmetic.mul_lt_mul_of_pos_left_direct hM2Pos hbx)
            have hr : M ^ 2 * (gap / M ^ 2) = gap := by
              calc M ^ 2 * (gap / M ^ 2) = (gap / M ^ 2) * M ^ 2 := by ring1
                _ = gap := Fraction.Field.div_mul_cancel_of_ne _ _ (ne_of_gt hM2Pos)
            rw [hr] at h2; exact h2
          have hR2GtB : tc.b < iterateMap R.eval 2 x := by
            have hm := hmaps 2 (by decide) (by omega0)
            rw [hRegB 2 (by decide) (by omega0)] at hm
            exact hm.1
          have hR2b : iterateMap R.eval 2 tc.b = R.eval tc.c := by
            change R.eval (R.eval tc.b) = R.eval tc.c; rw [hPbEq]
          rw [hR2b] at hDist
          have hDiffGe : gap ≤ absDiff (iterateMap R.eval 2 x) (R.eval tc.c) := by
            have hlt : R.eval tc.c < iterateMap R.eval 2 x := (lt_of_le_of_lt tc.hc tc.hab).trans hR2GtB
            rw [absDiff_comm]; unfold absDiff; rw [ite_eq_left hlt.le]
            exact Arithmetic.add_le_add_right_direct hR2GtB.le (-R.eval tc.c)
          exact lt_irrefl gap (lt_of_le_of_lt hDiffGe hDist)
    have hA_esc : { dA : Rational // 0 < dA ∧
        ∀ x : Rational, tc.regA.Contains x →
          (∀ s : Nat, 1 ≤ s → s ≤ 2 * k + 3 →
            (chain.region s).lower < iterateMap R.eval s x ∧
              iterateMap R.eval s x < (chain.region s).upper) →
          tc.a + dA ≤ x } := by
      have hRegB : ∀ s, 1 ≤ s → s ≤ 2 * k + 2 → chain.region s = tc.regB := fun s h1 h2 => by
        dsimp only [chain]; rw [ratMapChain_cast_region horient]
        exact cycleABRChain_region_mid tc (2 * k + 1) s h1 h2
      by_cases hPaLt : R.eval tc.a < tc.b
      · let gap := tc.b - R.eval tc.a
        have hGapPos : 0 < gap := Arithmetic.sub_pos_direct hPaLt
        refine ⟨gap / M, Field.div_pos_direct hGapPos hMpos, fun x hx hmaps => ?_⟩
        by_cases hge : tc.a + gap / M ≤ x
        · exact hge
        · exfalso
          have hxa : x - tc.a < gap / M := by
            have h := Arithmetic.add_lt_add_right_direct (lt_of_not_ge hge) (-tc.a)
            have hl : x + -tc.a = x - tc.a := by ring1
            have hr : tc.a + gap / M + -tc.a = gap / M := by ring1
            rw [hl, hr] at h; exact h
          have hDist : absDiff (R.eval x) (R.eval tc.a) < gap := by
            have h1 := hLipD (y := tc.a) ⟨tc.regA_refines_full.1.trans hx.1, hx.2.trans tc.regA_refines_full.2⟩
              ⟨le_rfl, (tc.hab.trans tc.hbc).le⟩
            have hw : absDiff x tc.a = x - tc.a := by
              have hax : tc.a ≤ x := hx.1
              rw [absDiff_comm]; unfold absDiff; rw [ite_eq_left hax]
            rw [hw] at h1
            have h2 := lt_of_le_of_lt h1 (Arithmetic.mul_lt_mul_of_pos_left_direct hMpos hxa)
            have hr : M * (gap / M) = gap := by
              calc M * (gap / M) = (gap / M) * M := by ring1
                _ = gap := Fraction.Field.div_mul_cancel_of_ne _ _ (ne_of_gt hMpos)
            rw [hr] at h2; exact h2
          have hRxGtB : tc.b < R.eval x := by
            have hm := hmaps 1 (by decide) (by omega0)
            rw [hRegB 1 (by decide) (by omega0)] at hm
            exact hm.1
          have hDiffGe : gap ≤ absDiff (R.eval x) (R.eval tc.a) := by
            have hlt : R.eval tc.a < R.eval x := hPaLt.trans hRxGtB
            rw [absDiff_comm]; unfold absDiff; rw [ite_eq_left hlt.le]
            exact Arithmetic.add_le_add_right_direct hRxGtB.le (-R.eval tc.a)
          exact lt_irrefl gap (lt_of_le_of_lt hDiffGe hDist)
      · have hPaEq : R.eval tc.a = tc.b := Basic.le_antisymm _ _ tc.ha (le_of_not_gt hPaLt)
        by_cases hPbGt : tc.c < R.eval tc.b
        · let gap := R.eval tc.b - tc.c
          have hGapPos : 0 < gap := Arithmetic.sub_pos_direct hPbGt
          refine ⟨gap / M ^ 2, Field.div_pos_direct hGapPos hM2Pos, fun x hx hmaps => ?_⟩
          by_cases hge : tc.a + gap / M ^ 2 ≤ x
          · exact hge
          · exfalso
            have hxa : x - tc.a < gap / M ^ 2 := by
              have h := Arithmetic.add_lt_add_right_direct (lt_of_not_ge hge) (-tc.a)
              have hl : x + -tc.a = x - tc.a := by ring1
              have hr : tc.a + gap / M ^ 2 + -tc.a = gap / M ^ 2 := by ring1
              rw [hl, hr] at h; exact h
            have hxOrb : ∀ s < 2, tc.fullInterval.Contains (iterateMap R.eval s x) := fun s hs => by
              have hs01 : s = 0 ∨ s = 1 := by omega0
              rcases hs01 with rfl | rfl
              · exact ⟨tc.regA_refines_full.1.trans hx.1, hx.2.trans tc.regA_refines_full.2⟩
              · have hm := hmaps 1 (by decide) (by omega0)
                rw [hRegB 1 (by decide) (by omega0)] at hm
                exact ⟨tc.regB_refines_full.1.trans hm.1.le, hm.2.le.trans tc.regB_refines_full.2⟩
            have haOrb : ∀ s < 2, tc.fullInterval.Contains (iterateMap R.eval s tc.a) := fun s hs => by
              have hs01 : s = 0 ∨ s = 1 := by omega0
              rcases hs01 with rfl | rfl
              · exact ⟨le_rfl, (tc.hab.trans tc.hbc).le⟩
              · change tc.fullInterval.Contains (R.eval tc.a); rw [hPaEq]; exact ⟨tc.hab.le, tc.hbc.le⟩
            have hDist : absDiff (iterateMap R.eval 2 x) (iterateMap R.eval 2 tc.a) < gap := by
              have h1 := absDiff_iterateMap_le hMpos.le hLipD 2 hxOrb haOrb
              have hw : absDiff x tc.a = x - tc.a := by
                have hax : tc.a ≤ x := hx.1
                rw [absDiff_comm]; unfold absDiff; rw [ite_eq_left hax]
              rw [hw] at h1
              have h2 := lt_of_le_of_lt h1 (Arithmetic.mul_lt_mul_of_pos_left_direct hM2Pos hxa)
              have hr : M ^ 2 * (gap / M ^ 2) = gap := by
                calc M ^ 2 * (gap / M ^ 2) = (gap / M ^ 2) * M ^ 2 := by ring1
                  _ = gap := Fraction.Field.div_mul_cancel_of_ne _ _ (ne_of_gt hM2Pos)
              rw [hr] at h2; exact h2
            have hR2LtC : iterateMap R.eval 2 x < tc.c := by
              have hm := hmaps 2 (by decide) (by omega0)
              rw [hRegB 2 (by decide) (by omega0)] at hm
              exact hm.2
            have hR2a : iterateMap R.eval 2 tc.a = R.eval tc.b := by
              change R.eval (R.eval tc.a) = R.eval tc.b; rw [hPaEq]
            rw [hR2a] at hDist
            have hDiffGe : gap ≤ absDiff (iterateMap R.eval 2 x) (R.eval tc.b) := by
              have hlt : iterateMap R.eval 2 x < R.eval tc.b := hR2LtC.trans hPbGt
              unfold absDiff; rw [ite_eq_left hlt.le]
              exact Arithmetic.add_le_add_direct (le_refl (R.eval tc.b)) (Arithmetic.neg_le_neg_direct hR2LtC.le)
            exact lt_irrefl gap (lt_of_le_of_lt hDiffGe hDist)
        · have hPbEq : R.eval tc.b = tc.c := Basic.le_antisymm _ _ (le_of_not_gt hPbGt) tc.hb
          let reg3 := chain.region 3
          have hReg3Gt : R.eval tc.c < reg3.lower := by
            by_cases hk0 : k = 0
            · subst hk0
              have hPcLt : R.eval tc.c < tc.a := by
                by_cases hEq : R.eval tc.c = tc.a
                · exact False.elim (hExact3 ⟨rfl, hPaEq, hPbEq, hEq⟩)
                · exact lt_of_le_of_ne tc.hc hEq
              have hR3 : reg3 = tc.regA := by
                dsimp only [reg3, chain]
                rw [ratMapChain_cast_region horient]
                rfl
              rw [hR3]; exact hPcLt
            · have hR3 : reg3 = tc.regB := hRegB 3 (by decide) (by omega0)
              rw [hR3]; exact lt_of_le_of_lt tc.hc tc.hab
          let gap := reg3.lower - R.eval tc.c
          have hGapPos : 0 < gap := Arithmetic.sub_pos_direct hReg3Gt
          refine ⟨gap / M ^ 3, Field.div_pos_direct hGapPos hM3Pos, fun x hx hmaps => ?_⟩
          by_cases hge : tc.a + gap / M ^ 3 ≤ x
          · exact hge
          · exfalso
            have hxa : x - tc.a < gap / M ^ 3 := by
              have h := Arithmetic.add_lt_add_right_direct (lt_of_not_ge hge) (-tc.a)
              have hl : x + -tc.a = x - tc.a := by ring1
              have hr : tc.a + gap / M ^ 3 + -tc.a = gap / M ^ 3 := by ring1
              rw [hl, hr] at h; exact h
            have hxOrb : ∀ s < 3, tc.fullInterval.Contains (iterateMap R.eval s x) := fun s hs => by
              have hs012 : s = 0 ∨ s = 1 ∨ s = 2 := by omega0
              rcases hs012 with rfl | rfl | rfl
              · exact ⟨tc.regA_refines_full.1.trans hx.1, hx.2.trans tc.regA_refines_full.2⟩
              · have hm := hmaps 1 (by decide) (by omega0)
                rw [hRegB 1 (by decide) (by omega0)] at hm
                exact ⟨tc.regB_refines_full.1.trans hm.1.le, hm.2.le.trans tc.regB_refines_full.2⟩
              · have hm := hmaps 2 (by decide) (by omega0)
                rw [hRegB 2 (by decide) (by omega0)] at hm
                exact ⟨tc.regB_refines_full.1.trans hm.1.le, hm.2.le.trans tc.regB_refines_full.2⟩
            have haOrb : ∀ s < 3, tc.fullInterval.Contains (iterateMap R.eval s tc.a) := fun s hs => by
              have hs012 : s = 0 ∨ s = 1 ∨ s = 2 := by omega0
              rcases hs012 with rfl | rfl | rfl
              · exact ⟨le_rfl, (tc.hab.trans tc.hbc).le⟩
              · change tc.fullInterval.Contains (R.eval tc.a); rw [hPaEq]; exact ⟨tc.hab.le, tc.hbc.le⟩
              · change tc.fullInterval.Contains (R.eval (R.eval tc.a)); rw [hPaEq, hPbEq]
                exact ⟨(tc.hab.trans tc.hbc).le, le_rfl⟩
            have hDist : absDiff (iterateMap R.eval 3 x) (iterateMap R.eval 3 tc.a) < gap := by
              have h1 := absDiff_iterateMap_le hMpos.le hLipD 3 hxOrb haOrb
              have hw : absDiff x tc.a = x - tc.a := by
                have hax : tc.a ≤ x := hx.1
                rw [absDiff_comm]; unfold absDiff; rw [ite_eq_left hax]
              rw [hw] at h1
              have h2 := lt_of_le_of_lt h1 (Arithmetic.mul_lt_mul_of_pos_left_direct hM3Pos hxa)
              have hr : M ^ 3 * (gap / M ^ 3) = gap := by
                calc M ^ 3 * (gap / M ^ 3) = (gap / M ^ 3) * M ^ 3 := by ring1
                  _ = gap := Fraction.Field.div_mul_cancel_of_ne _ _ (ne_of_gt hM3Pos)
              rw [hr] at h2; exact h2
            have hR3Gt : reg3.lower < iterateMap R.eval 3 x := (hmaps 3 (by decide) (by omega0)).1
            have hR3a : iterateMap R.eval 3 tc.a = R.eval tc.c := by
              change R.eval (R.eval (R.eval tc.a)) = R.eval tc.c; rw [hPaEq, hPbEq]
            rw [hR3a] at hDist
            have hDiffGe : gap ≤ absDiff (iterateMap R.eval 3 x) (R.eval tc.c) := by
              have hlt : R.eval tc.c < iterateMap R.eval 3 x := hReg3Gt.trans hR3Gt
              rw [absDiff_comm]; unfold absDiff; rw [ite_eq_left hlt.le]
              exact Arithmetic.add_le_add_right_direct hR3Gt.le (-R.eval tc.c)
            exact lt_irrefl gap (lt_of_le_of_lt hDiffGe hDist)
    let delta : Rational := min (tc.regA.width / 4) (min hA_esc.1 hB_esc.1)
    have hDeltaPos : 0 < delta := Basic.lt_min (Field.div_pos_direct tc.widthA_pos (by decide))
      (Basic.lt_min hA_esc.2.1 hB_esc.2.1)
    have h2Delta : delta + delta < tc.regA.width := by
      have h1 : delta ≤ tc.regA.width / 4 := Basic.min_le_left _ _
      have h2 := Arithmetic.add_le_add_direct h1 h1
      have h4pos : (0 : Rational) < 4 := by decide
      have hmul : (tc.regA.width / 4 + tc.regA.width / 4) * 4 < tc.regA.width * 4 := by
        have h4 : (4 : Rational) ≠ 0 := by decide
        have hl : (tc.regA.width / 4 + tc.regA.width / 4) * 4 = 2 * tc.regA.width := by
          calc
            (tc.regA.width / 4 + tc.regA.width / 4) * 4
                = (tc.regA.width / 4) * 4 + (tc.regA.width / 4) * 4 := by ring1
            _ = tc.regA.width + tc.regA.width := by rw [Fraction.Field.div_mul_cancel_of_ne _ _ h4]
            _ = 2 * tc.regA.width := by ring1
        rw [hl]
        have h := Arithmetic.mul_lt_mul_of_pos_right_direct (by decide : (2 : Rational) < 4) tc.widthA_pos
        have hr : 4 * tc.regA.width = tc.regA.width * 4 := by ring1
        rw [hr] at h; exact h
      have hlt : tc.regA.width / 4 + tc.regA.width / 4 < tc.regA.width := by
        by_cases hge : tc.regA.width ≤ tc.regA.width / 4 + tc.regA.width / 4
        · exfalso; exact lt_irrefl _ (lt_of_le_of_lt (Arithmetic.mul_le_mul_of_nonneg_right_direct hge h4pos.le) hmul)
        · exact lt_of_not_ge hge
      exact lt_of_le_of_lt h2 hlt
    let K := shrinkInterval tc.regA delta hDeltaPos h2Delta
    have hKA : InteriorSub tc.regA K :=
      ⟨by
        change tc.regA.lower < tc.regA.lower + delta
        have h := Arithmetic.add_lt_add_left_direct hDeltaPos tc.regA.lower
        have hl : tc.regA.lower + 0 = tc.regA.lower := by ring1
        rw [hl] at h; exact h,
       by
        change tc.regA.lower + delta < tc.regA.upper - delta
        have h := Arithmetic.add_lt_add_right_direct h2Delta (tc.regA.lower - delta)
        have hl : delta + delta + (tc.regA.lower - delta) = tc.regA.lower + delta := by ring1
        have hr : tc.regA.width + (tc.regA.lower - delta) = tc.regA.upper - delta := by
          unfold Interval.Bounds.width; ring1
        rw [hl, hr] at h; exact h,
       by
        change tc.regA.upper - delta < tc.regA.upper
        have h := Arithmetic.add_lt_add_left_direct hDeltaPos (tc.regA.upper - delta)
        have hl : tc.regA.upper - delta + 0 = tc.regA.upper - delta := by ring1
        have hr : tc.regA.upper - delta + delta = tc.regA.upper := by ring1
        rw [hl, hr] at h; exact h⟩
    let pb := ratMapPullbackChain tc.posDenom_full chain K hKA
    have hOrbPos : ∀ x : Rational, pb.sub.Contains x →
        ∀ s < 2 * k + 3, 0 < R.den.eval (iterateMap R.eval s x) := fun x hx s hs => by
      cases s with
      | zero =>
          exact R.den_pos_of_refines tc.posDenom tc.regA_refines_full
            ⟨pb.refines.1.trans hx.1, hx.2.trans pb.refines.2⟩
      | succ s' =>
          have hm := pb.mapsInto x hx (s' + 1) (Nat.succ_pos s') hs.le
          dsimp only [chain] at hm
          rw [ratMapChain_cast_region horient,
              cycleABRChain_region_mid tc (2 * k + 1) (s' + 1) (Nat.succ_pos _) (by omega0)] at hm
          exact R.den_pos_of_refines tc.posDenom tc.regB_refines_full ⟨hm.1.le, hm.2.le⟩
    have hDeltaLeA : delta ≤ hA_esc.1 := (Basic.min_le_right _ _).trans (Basic.min_le_left _ _)
    have hDeltaLeB : delta ≤ hB_esc.1 := (Basic.min_le_right _ _).trans (Basic.min_le_right _ _)
    have hKlLeLo : K.lower ≤ pb.sub.lower := by
      have h1 := hA_esc.2.2 pb.sub.lower ⟨pb.refines.1, pb.sub.valid.trans pb.refines.2⟩
        (pb.mapsInto pb.sub.lower ⟨le_rfl, pb.sub.valid⟩)
      exact (Arithmetic.add_le_add_direct (le_refl tc.a) hDeltaLeA).trans h1
    have hHiLeKu : pb.sub.upper ≤ K.upper := by
      have h1 := hB_esc.2.2 pb.sub.upper ⟨pb.refines.1.trans pb.sub.valid, pb.refines.2⟩
        (pb.mapsInto pb.sub.upper ⟨pb.sub.valid, le_rfl⟩)
      exact h1.trans (Arithmetic.add_le_add_direct (le_refl tc.b) (Arithmetic.neg_le_neg_direct hDeltaLeB))
    exact
      { nPos := Nat.succ_pos _
        bracket := pb.sub
        orbitDenPos := hOrbPos
        signChange := clearedSignChangeOfEndpoints hOrbPos (Or.inl
          ⟨pb.cover.1.trans hKlLeLo, hHiLeKu.trans pb.cover.2⟩)
        minimalPeriod := fun d hd1 hd2 x hx hEq => by
          have hm := pb.mapsInto x hx d hd1 (by omega0)
          dsimp only [chain] at hm
          rw [ratMapChain_cast_region horient, cycleABRChain_region_mid tc (2 * k + 1) d hd1 (by omega0)] at hm
          have hxB : x ≤ tc.b := hx.2.trans pb.refines.2
          rw [hEq] at hm
          exact lt_irrefl tc.b (lt_of_lt_of_le hm.1 hxB) }

/-- **Purely Rational Period-Three Theorem for Rational Maps (`ℚ(X)`):**
Any rational map `R = P / Q` with a `RatMapThreeCover R` (certified positive denominator
on `[a, c]` and `R(a) ≤ b`, `c ≤ R(b)`, `R(c) ≤ a`) admits a certified
`RatMapPeriodicBracket R n` for every positive period `n ≥ 1`. -/
def ratMap_periodThree_orbit {R : RatMap} (tc : RatMapThreeCover R)
    (n : Nat) (hn : 0 < n) : RatMapPeriodicBracket R n :=
  if h1 : n = 1 then
    h1 ▸ ratMapPeriodOne tc
  else if hEv : n % 2 = 0 then
    have hEq : 2 * ((n - 2) / 2) + 2 = n := by omega0
    hEq ▸ ratMapPeriodEven tc ((n - 2) / 2)
  else
    have hEq : 2 * ((n - 3) / 2) + 3 = n := by omega0
    hEq ▸ ratMapPeriodOdd tc ((n - 3) / 2)

/-! ### Reflection conjugation (`x ↦ -x`) and unordered rational-map 3-cycles -/

private def flipCoeffsAux : List Rational → Bool × List Rational
  | [] => (false, [])
  | c :: cs =>
      let (neg, cs') := flipCoeffsAux cs
      (!neg, (match neg with | true => -c | false => c) :: cs')

/-- Polynomial `P(-X)` obtained by alternating coefficient signs from the constant term. -/
def flipPoly (P : CoordinatePolynomial) : CoordinatePolynomial :=
  DensePolynomial.mk (flipCoeffsAux P.coeffs).2

private theorem evalCoeffs_flip (x : Rational) :
    ∀ (cs : List Rational) (acc : Rational),
      (flipCoeffsAux cs).2.foldl (fun a c => a * x + c)
        (match (flipCoeffsAux cs).1 with | true => -acc | false => acc) =
      cs.foldl (fun a c => a * (-x) + c) acc
  | [], acc => by
      dsimp only [flipCoeffsAux, List.foldl]
  | c :: cs, acc => by
      dsimp only [flipCoeffsAux]
      have hpair : ∃ b cs', flipCoeffsAux cs = (b, cs') := ⟨_, _, rfl⟩
      rcases hpair with ⟨b, cs', hcs⟩
      rw [hcs]
      cases b with
      | false =>
          rw [Bool.not_false]
          dsimp only [List.foldl]
          have hStep : (-acc) * x + c = acc * (-x) + c := by ring1
          rw [hStep]
          have ih := evalCoeffs_flip x cs (acc * (-x) + c)
          rw [hcs] at ih
          exact ih
      | true =>
          rw [Bool.not_true]
          dsimp only [List.foldl]
          have hStep : acc * x + -c = -(acc * (-x) + c) := by ring1
          rw [hStep]
          have ih := evalCoeffs_flip x cs (acc * (-x) + c)
          rw [hcs] at ih
          exact ih

/-- Evaluation identity: `(flipPoly P).eval x = P.eval (-x)`. -/
theorem eval_flipPoly (P : CoordinatePolynomial) (x : Rational) :
    (flipPoly P).eval x = P.eval (-x) := by
  unfold flipPoly DensePolynomial.eval DensePolynomial.evalCoeffs
  have h := evalCoeffs_flip x P.coeffs 0
  have h0 : (match (flipCoeffsAux P.coeffs).1 with | true => -(0 : Rational) | false => 0) = 0 := by
    cases (flipCoeffsAux P.coeffs).1
    · rfl
    · change -(0 : Rational) = 0; ring1
  rw [h0] at h
  exact h

private theorem min_comm_rat (a b : Rational) : min a b = min b a := by
  by_cases h : a ≤ b
  · rw [Basic.min_eq_left h, Basic.min_eq_right h]
  · have hba : b ≤ a := le_of_not_ge h
    rw [Basic.min_eq_right hba, Basic.min_eq_left hba]

private theorem max_comm_rat (a b : Rational) : max a b = max b a := by
  by_cases h : a ≤ b
  · rw [Basic.max_eq_right h, Basic.max_eq_left h]
  · have hba : b ≤ a := le_of_not_ge h
    rw [Basic.max_eq_left hba, Basic.max_eq_right hba]

private theorem min_neg_neg (a b : Rational) : min (-a) (-b) = -(max a b) := by
  by_cases h : a ≤ b
  · have hneg : -b ≤ -a := Arithmetic.neg_le_neg_direct h
    rw [Basic.min_eq_right hneg, Basic.max_eq_right h]
  · have hba : b ≤ a := le_of_not_ge h
    have hneg : -a ≤ -b := Arithmetic.neg_le_neg_direct hba
    rw [Basic.min_eq_left hneg, Basic.max_eq_left hba]

private theorem max_neg_neg (a b : Rational) : max (-a) (-b) = -(min a b) := by
  by_cases h : a ≤ b
  · have hneg : -b ≤ -a := Arithmetic.neg_le_neg_direct h
    rw [Basic.max_eq_left hneg, Basic.min_eq_left h]
  · have hba : b ≤ a := le_of_not_ge h
    have hneg : -a ≤ -b := Arithmetic.neg_le_neg_direct hba
    rw [Basic.max_eq_right hneg, Basic.min_eq_right hba]

private theorem interval_ext {A B : Interval.Bounds}
    (hl : A.lower = B.lower) (hu : A.upper = B.upper) : A = B := by
  cases A; cases B; dsimp only at hl hu; subst hl; subst hu; rfl

private theorem scale_neg_negInterval (c : Rational) (B : Interval.Bounds) :
    Interval.Arithmetic.scale (-c) (negInterval B) = Interval.Arithmetic.scale c B := by
  apply interval_ext <;> dsimp only [Interval.Arithmetic.scale, negInterval]
  · have h1 : -c * -B.upper = c * B.upper := by ring1
    have h2 : -c * -B.lower = c * B.lower := by ring1
    rw [h1, h2, min_comm_rat]
  · have h1 : -c * -B.upper = c * B.upper := by ring1
    have h2 : -c * -B.lower = c * B.lower := by ring1
    rw [h1, h2, max_comm_rat]

private theorem scale_negInterval_eq_neg (c : Rational) (B : Interval.Bounds) :
    Interval.Arithmetic.scale c (negInterval B) = negInterval (Interval.Arithmetic.scale c B) := by
  apply interval_ext <;> dsimp only [Interval.Arithmetic.scale, negInterval]
  · have h1 : c * -B.upper = -(c * B.upper) := by ring1
    have h2 : c * -B.lower = -(c * B.lower) := by ring1
    rw [h1, h2, min_neg_neg, max_comm_rat]
  · have h1 : c * -B.upper = -(c * B.upper) := by ring1
    have h2 : c * -B.lower = -(c * B.lower) := by ring1
    rw [h1, h2, max_neg_neg, min_comm_rat]

private theorem mul_negInterval_negInterval (A B : Interval.Bounds) :
    Interval.Arithmetic.mul (negInterval A) (negInterval B) = Interval.Arithmetic.mul A B := by
  change Interval.Arithmetic.hull
      (Interval.Arithmetic.scale (-A.upper) (negInterval B))
      (Interval.Arithmetic.scale (-A.lower) (negInterval B)) =
    Interval.Arithmetic.hull
      (Interval.Arithmetic.scale A.lower B)
      (Interval.Arithmetic.scale A.upper B)
  rw [scale_neg_negInterval, scale_neg_negInterval]
  apply interval_ext <;> dsimp only [Interval.Arithmetic.hull]
  · exact min_comm_rat _ _
  · exact max_comm_rat _ _

private theorem mul_negInterval_right (A B : Interval.Bounds) :
    Interval.Arithmetic.mul A (negInterval B) = negInterval (Interval.Arithmetic.mul A B) := by
  unfold Interval.Arithmetic.mul
  rw [scale_negInterval_eq_neg, scale_negInterval_eq_neg]
  apply interval_ext <;> dsimp only [Interval.Arithmetic.hull, negInterval]
  · exact min_neg_neg _ _
  · exact max_neg_neg _ _

private theorem addConstant_negInterval (A : Interval.Bounds) (c : Rational) :
    Interval.Arithmetic.addConstant (negInterval A) (-c) =
      negInterval (Interval.Arithmetic.addConstant A c) := by
  apply interval_ext <;> dsimp only [Interval.Arithmetic.addConstant, negInterval] <;> ring1

private theorem evaluate_flip_foldl (I : Interval.Bounds) :
    ∀ (cs : List Rational) (acc : Interval.Bounds),
      (flipCoeffsAux cs).2.foldl
        (Purelib.Polynomial.Dense.Rational.Enclosure.Basic.step (negInterval I))
        (match (flipCoeffsAux cs).1 with | true => negInterval acc | false => acc) =
      cs.foldl (Purelib.Polynomial.Dense.Rational.Enclosure.Basic.step I) acc
  | [], acc => by
      dsimp only [flipCoeffsAux, List.foldl]
  | c :: cs, acc => by
      dsimp only [flipCoeffsAux]
      have hpair : ∃ b cs', flipCoeffsAux cs = (b, cs') := ⟨_, _, rfl⟩
      rcases hpair with ⟨b, cs', hcs⟩
      rw [hcs]
      cases b with
      | false =>
          rw [Bool.not_false]
          dsimp only [List.foldl, Purelib.Polynomial.Dense.Rational.Enclosure.Basic.step]
          rw [mul_negInterval_negInterval]
          have ih := evaluate_flip_foldl I cs
            (Interval.Arithmetic.addConstant (Interval.Arithmetic.mul acc I) c)
          rw [hcs] at ih
          exact ih
      | true =>
          rw [Bool.not_true]
          dsimp only [List.foldl, Purelib.Polynomial.Dense.Rational.Enclosure.Basic.step]
          rw [mul_negInterval_right, addConstant_negInterval]
          have ih := evaluate_flip_foldl I cs
            (Interval.Arithmetic.addConstant (Interval.Arithmetic.mul acc I) c)
          rw [hcs] at ih
          exact ih

/-- Horner interval enclosure is exactly invariant under simultaneous reflection `(P, I) ↦ (P(-X), -I)`. -/
theorem evaluate_flipPoly_negInterval (P : CoordinatePolynomial) (I : Interval.Bounds) :
    evaluate (flipPoly P) (negInterval I) = evaluate P I := by
  unfold flipPoly evaluate
  have h := evaluate_flip_foldl I P.coeffs (Interval.Arithmetic.constant 0)
  have h0 : (match (flipCoeffsAux P.coeffs).1 with
      | true => negInterval (Interval.Arithmetic.constant 0)
      | false => Interval.Arithmetic.constant 0) = Interval.Arithmetic.constant 0 := by
    cases (flipCoeffsAux P.coeffs).1
    · rfl
    · change negInterval (Interval.Arithmetic.constant 0) = Interval.Arithmetic.constant 0
      apply interval_ext <;> dsimp only [negInterval, Interval.Arithmetic.constant] <;> ring1
  rw [h0] at h
  exact h

/-- Reflected rational map `R.negMap(x) = -R(-x)`. -/
def RatMap.negMap (R : RatMap) : RatMap :=
  { num := -(flipPoly R.num)
    den := flipPoly R.den }

/-- Denominator evaluation of `R.negMap` equals `R.den` at `-x`. -/
theorem RatMap.negMap_den_eval (R : RatMap) (x : Rational) :
    R.negMap.den.eval x = R.den.eval (-x) :=
  eval_flipPoly R.den x

/-- Evaluation identity: `R.negMap.eval x = -(R.eval (-x))`. -/
theorem RatMap.eval_negMap (R : RatMap) (x : Rational) :
    R.negMap.eval x = -(R.eval (-x)) := by
  unfold RatMap.eval RatMap.negMap
  rw [DensePolynomial.eval_neg, eval_flipPoly, eval_flipPoly]
  simp only [ExplicitField.div_eq_mul_inv]
  ring1

/-- Iterated evaluation identity: `R.negMap^[n](x) = -(R^[n](-x))`. -/
theorem RatMap.iter_negMap (R : RatMap) :
    ∀ (n : Nat) (x : Rational), iterateMap R.negMap.eval n x = -(iterateMap R.eval n (-x))
  | 0, x => by change x = - -x; ring1
  | n + 1, x => by
      rw [iterateMap_succ_outer, iterateMap_succ_outer, RatMap.iter_negMap R n x, RatMap.eval_negMap]
      have hnn : -(-(iterateMap R.eval n (-x))) = iterateMap R.eval n (-x) := by ring1
      rw [hnn]

/-- `PosDenomOn` transfers automatically from `R` on `I` to `R.negMap` on `negInterval I`. -/
theorem RatMap.posDenomOn_negMap {R : RatMap} {I : Interval.Bounds} (hPos : R.PosDenomOn I) :
    R.negMap.PosDenomOn (negInterval I) := by
  unfold RatMap.PosDenomOn RatMap.negMap
  rw [evaluate_flipPoly_negInterval]
  exact hPos

/-- Build a `RatMapThreeCover R.negMap` from a descending rational-map three-cycle cover
`a < b < c`, `R.PosDenomOn [a, c]`, `c ≤ R(a)`, `R(b) ≤ a`, `b ≤ R(c)`. -/
def RatMapThreeCover.ofDescending {R : RatMap} {a b c : Rational}
    (hab : a < b) (hbc : b < c)
    (hPos : R.PosDenomOn ⟨a, c, (hab.trans hbc).le⟩)
    (hRa : c ≤ R.eval a) (hRb : R.eval b ≤ a) (hRc : b ≤ R.eval c) :
    RatMapThreeCover R.negMap where
  a := -c
  b := -b
  c := -a
  hab := Arithmetic.neg_lt_neg_direct hbc
  hbc := Arithmetic.neg_lt_neg_direct hab
  posDenom := by
    have hEq : (⟨-c, -a, ((Arithmetic.neg_lt_neg_direct hbc).trans (Arithmetic.neg_lt_neg_direct hab)).le⟩ :
        Interval.Bounds) = negInterval ⟨a, c, (hab.trans hbc).le⟩ := interval_ext rfl rfl
    rw [hEq]
    exact R.posDenomOn_negMap hPos
  ha := by
    rw [RatMap.eval_negMap]
    have hnn : -(-c) = c := by ring1
    rw [hnn]
    exact Arithmetic.neg_le_neg_direct hRc
  hb := by
    rw [RatMap.eval_negMap]
    have hnn : -(-b) = b := by ring1
    rw [hnn]
    exact Arithmetic.neg_le_neg_direct hRb
  hc := by
    rw [RatMap.eval_negMap]
    have hnn : -(-a) = a := by ring1
    rw [hnn]
    exact Arithmetic.neg_le_neg_direct hRa

private theorem contains_neg_of_negInterval {I : Interval.Bounds} {x : Rational}
    (hx : (negInterval I).Contains x) : I.Contains (-x) :=
  ⟨by
    have h := Arithmetic.neg_le_neg_direct hx.2
    dsimp only [negInterval] at h
    have hl : -(-I.lower) = I.lower := by ring1
    rw [hl] at h; exact h,
   by
    have h := Arithmetic.neg_le_neg_direct hx.1
    dsimp only [negInterval] at h
    have hr : -(-I.upper) = I.upper := by ring1
    rw [hr] at h; exact h⟩

/-- Reflect a `RatMapPeriodicBracket R.negMap n` back to a `RatMapPeriodicBracket R n`. -/
def reflectRatMapOrbit {R : RatMap} {n : Nat}
    (orb : RatMapPeriodicBracket R.negMap n) : RatMapPeriodicBracket R n := by
  have hOrbDen : ∀ (x : Rational), (negInterval orb.bracket).Contains x →
      ∀ s : Nat, s < n → 0 < R.den.eval (iterateMap R.eval s x) := by
    intro x hx s hs
    have hPos := orb.orbitDenPos (-x) (contains_neg_of_negInterval hx) s hs
    rw [RatMap.negMap_den_eval, RatMap.iter_negMap] at hPos
    have hnn1 : -(-x) = x := by ring1
    have hnn2 : -(-(iterateMap R.eval s x)) = iterateMap R.eval s x := by ring1
    rw [hnn1, hnn2] at hPos
    exact hPos
  have hSign : SignChange (clearedReturnPoly R n) (negInterval orb.bracket) := by
    have hDenNegLo := (eval_iterRatMap R.negMap orb.bracket.lower n
      (orb.orbitDenPos orb.bracket.lower ⟨le_rfl, orb.bracket.valid⟩)).1
    have hEvalNegLo := (eval_iterRatMap R.negMap orb.bracket.lower n
      (orb.orbitDenPos orb.bracket.lower ⟨le_rfl, orb.bracket.valid⟩)).2
    have hDenNegHi := (eval_iterRatMap R.negMap orb.bracket.upper n
      (orb.orbitDenPos orb.bracket.upper ⟨orb.bracket.valid, le_rfl⟩)).1
    have hEvalNegHi := (eval_iterRatMap R.negMap orb.bracket.upper n
      (orb.orbitDenPos orb.bracket.upper ⟨orb.bracket.valid, le_rfl⟩)).2
    have hCLNeg := eval_clearedReturnPoly R.negMap n orb.bracket.lower (ne_of_gt hDenNegLo)
    have hCHNeg := eval_clearedReturnPoly R.negMap n orb.bracket.upper (ne_of_gt hDenNegHi)
    rw [hEvalNegLo, RatMap.iter_negMap] at hCLNeg
    rw [hEvalNegHi, RatMap.iter_negMap] at hCHNeg
    have hLeOfNonpos : ∀ {y z d : Rational}, 0 < d → d * (-y - z) ≤ 0 → -z ≤ y := by
      intro y z d hd hmul
      by_cases h : -z ≤ y
      · exact h
      · exfalso
        have hgt : 0 < -y - z := by
          have h1 := Arithmetic.add_lt_add_right_direct (lt_of_not_ge h) (-y)
          have hl : y + -y = 0 := by ring1
          have hr : -z + -y = -y - z := by ring1
          rw [hl, hr] at h1; exact h1
        exact lt_irrefl 0 (lt_of_lt_of_le (Arithmetic.mul_pos_direct hd hgt) hmul)
    have hGeOfNonneg : ∀ {y z d : Rational}, 0 < d → 0 ≤ d * (-y - z) → y ≤ -z := by
      intro y z d hd hmul
      by_cases h : y ≤ -z
      · exact h
      · exfalso
        have hlt : -y - z < 0 := by
          have h1 := Arithmetic.add_lt_add_right_direct (lt_of_not_ge h) (-y)
          have hl : -z + -y = -y - z := by ring1
          have hr : y + -y = 0 := by ring1
          rw [hl, hr] at h1; exact h1
        have hneg : d * (-y - z) < 0 := by
          have hm := Arithmetic.mul_lt_mul_of_pos_left_direct hd hlt
          have h0 : d * (0 : Rational) = 0 := by ring1
          rw [h0] at hm; exact hm
        exact lt_irrefl 0 (lt_of_le_of_lt hmul hneg)
    cases hsc : orb.signChange with
    | up hLo hHi =>
        rw [hCLNeg] at hLo; rw [hCHNeg] at hHi
        exact clearedSignChangeOfEndpoints hOrbDen (Or.inl
          ⟨hGeOfNonneg hDenNegHi hHi, hLeOfNonpos hDenNegLo hLo⟩)
    | down hLo hHi =>
        rw [hCLNeg] at hLo; rw [hCHNeg] at hHi
        exact clearedSignChangeOfEndpoints hOrbDen (Or.inr
          ⟨hLeOfNonpos hDenNegHi hHi, hGeOfNonneg hDenNegLo hLo⟩)
  exact
    { nPos := orb.nPos
      bracket := negInterval orb.bracket
      orbitDenPos := hOrbDen
      signChange := hSign
      minimalPeriod := fun d hd1 hd2 x hx hFix => by
        apply orb.minimalPeriod d hd1 hd2 (-x) (contains_neg_of_negInterval hx)
        rw [RatMap.iter_negMap]
        have hnn : -(-x) = x := by ring1
        rw [hnn, hFix] }

/-- **Unordered Rational-Map Three-Cycle Theorem:** given any rational map `R = P / Q` and any
rational 3-cycle `R(x0) = x1, R(x1) = x2, R(x2) = x0` with `x0 ≠ x1` (automatically forcing
`x1 ≠ x2` and `x2 ≠ x0`) and `R.PosDenomOn` the convex hull `[min(x0,x1,x2), max(x0,x1,x2)]`,
construct a certified `RatMapPeriodicBracket R n` for every positive natural `n ≥ 1`. -/
def ratMap_orbitOfThreeCycle {R : RatMap} (x0 x1 x2 : Rational)
    (h01 : x0 ≠ x1)
    (hf0 : R.eval x0 = x1) (hf1 : R.eval x1 = x2) (hf2 : R.eval x2 = x0)
    (hPos : R.PosDenomOn ⟨min x0 (min x1 x2), max x0 (max x1 x2),
      (Basic.min_le_left _ _).trans (Basic.le_max_left _ _)⟩)
    (n : Nat) (hn : 0 < n) : RatMapPeriodicBracket R n :=
  have h12 : x1 ≠ x2 := fun h => h01 (by rw [← hf2, ← h, hf1, h])
  have h20 : x2 ≠ x0 := fun h => h01 (by rw [← hf0, ← h, hf2, h])
  let hull : Interval.Bounds := ⟨min x0 (min x1 x2), max x0 (max x1 x2),
    (Basic.min_le_left _ _).trans (Basic.le_max_left _ _)⟩
  let runSorted (u v w : Rational) (huv : u < v) (huw : u < w) (hvw : v ≠ w)
      (h1 : R.eval u = v) (h2 : R.eval v = w) (h3 : R.eval w = u)
      (hPosUW : ∀ hlt : v < w, R.PosDenomOn ⟨u, w, (huv.trans hlt).le⟩)
      (hPosUV : ∀ hgt : w < v, R.PosDenomOn ⟨u, v, huv.le⟩) :
      RatMapPeriodicBracket R n :=
    if hlt : v < w then
      ratMap_periodThree_orbit
        ⟨u, v, w, huv, hlt, hPosUW hlt, h1.le, h2.symm.le, h3.le⟩ n hn
    else
      have hgt : w < v :=
        ⟨le_of_not_gt hlt, fun h => hvw (Basic.le_antisymm _ _ h (le_of_not_gt hlt))⟩
      reflectRatMapOrbit (ratMap_periodThree_orbit
        (RatMapThreeCover.ofDescending huw hgt (hPosUV hgt) h1.symm.le h3.le h2.symm.le) n hn)
  have hMinMaxEq : ∀ {u v w : Rational} (huv : u < v) (hvw : v < w)
      (hLo : min x0 (min x1 x2) = u) (hHi : max x0 (max x1 x2) = w),
      R.PosDenomOn ⟨u, w, (huv.trans hvw).le⟩ := by
    intro u v w huv hvw hLo hHi
    have hEq : (⟨u, w, (huv.trans hvw).le⟩ : Interval.Bounds) = hull :=
      interval_ext hLo.symm hHi.symm
    rw [hEq]; exact hPos
  if h01lt : x0 < x1 then
    if h02lt : x0 < x2 then
      runSorted x0 x1 x2 h01lt h02lt h12 hf0 hf1 hf2
        (fun hlt => hMinMaxEq h01lt hlt
          (Basic.min_eq_left (Basic.le_min h01lt.le h02lt.le))
          ((Basic.max_eq_right (h02lt.le.trans (Basic.le_max_right _ _))).trans (Basic.max_eq_right hlt.le)))
        (fun hgt => hMinMaxEq h02lt hgt
          (Basic.min_eq_left (Basic.le_min h01lt.le h02lt.le))
          ((Basic.max_eq_right (h01lt.le.trans (Basic.le_max_left _ _))).trans (Basic.max_eq_left hgt.le)))
    else
      have h20lt : x2 < x0 :=
        ⟨le_of_not_gt h02lt, fun h => h20 (Basic.le_antisymm _ _ (le_of_not_gt h02lt) h)⟩
      runSorted x2 x0 x1 h20lt (h20lt.trans h01lt) h01 hf2 hf0 hf1
        (fun hlt => hMinMaxEq h20lt hlt
          ((Basic.min_eq_right ((Basic.min_le_right _ _).trans h20lt.le)).trans
            (Basic.min_eq_right (h20lt.trans h01lt).le))
          ((Basic.max_eq_right (h01lt.le.trans (Basic.le_max_left _ _))).trans
            (Basic.max_eq_left (h20lt.trans h01lt).le)))
        (fun hgt => (lt_irrefl x0 (h01lt.trans hgt)).elim)
  else
    have h10lt : x1 < x0 :=
      ⟨le_of_not_gt h01lt, fun h => h01 (Basic.le_antisymm _ _ h (le_of_not_gt h01lt))⟩
    if h12lt : x1 < x2 then
      runSorted x1 x2 x0 h12lt h10lt (fun h => h20 h) hf1 hf2 hf0
        (fun hlt => hMinMaxEq h12lt hlt
          ((Basic.min_eq_right ((Basic.min_le_left _ _).trans h10lt.le)).trans
            (Basic.min_eq_left h12lt.le))
          (Basic.max_eq_left (Basic.max_le h10lt.le hlt.le)))
        (fun hgt => hMinMaxEq h10lt hgt
          ((Basic.min_eq_right ((Basic.min_le_left _ _).trans h10lt.le)).trans
            (Basic.min_eq_left h12lt.le))
          ((Basic.max_eq_right (hgt.le.trans (Basic.le_max_right _ _))).trans
            (Basic.max_eq_right h12lt.le)))
    else
      have h21lt : x2 < x1 :=
        ⟨le_of_not_gt h12lt, fun h => h12 (Basic.le_antisymm _ _ h (le_of_not_gt h12lt))⟩
      runSorted x2 x0 x1 (h21lt.trans h10lt) h21lt h01 hf2 hf0 hf1
        (fun hlt => (lt_irrefl x1 (h10lt.trans hlt)).elim)
        (fun hgt => hMinMaxEq h21lt hgt
          ((Basic.min_eq_right ((Basic.min_le_right _ _).trans (h21lt.trans h10lt).le)).trans
            (Basic.min_eq_right h21lt.le))
          (Basic.max_eq_left (Basic.max_le h10lt.le (h21lt.trans h10lt).le)))

/-! ### Concrete non-polynomial rational-map example -/

/-- The non-polynomial rational map `R(x) = (1 + 7x - 8x²) / (2 + x²)` over `ℚ`,
which has `2 + x² ≥ 2 > 0` on `[0, 1]` and satisfies `R(0) = 1/2`, `R(1/2) = 10/9 ≥ 1`,
`R(1) = 0`. -/
@[expose] def exampleRatMap : RatMap :=
  { num := DensePolynomial.mk [-8, 7, 1]
    den := DensePolynomial.mk [1, 0, 2] }

/-- Certified `RatMapThreeCover` for `exampleRatMap` on `0 < 1/2 < 1`. -/
def exampleRatMap_threeCover : RatMapThreeCover exampleRatMap where
  a := 0
  b := (1 : Rational) / 2
  c := 1
  hab := by decide
  hbc := by decide
  posDenom := by unfold RatMap.PosDenomOn; decide
  ha := by decide
  hb := by decide
  hc := by decide

/-- Certified `RatMapPeriodicBracket exampleRatMap n` for every `n ≥ 1`. -/
def exampleRatMap_orbit (n : Nat) (hn : 0 < n) : RatMapPeriodicBracket exampleRatMap n :=
  ratMap_periodThree_orbit exampleRatMap_threeCover n hn

end Purelib.Dynamics.Rational.RationalMap
end
