module

public import Purelib.Data.Rat.Interval.Basic
public import Purelib.Dynamics.Rational.Chaos
public import Purelib.Dynamics.Rational.Covering
public import Purelib.Dynamics.Rational.Entropy
public import Purelib.Dynamics.Rational.OrbitBracket
public import Purelib.Dynamics.Rational.PeriodThree
public import Purelib.Dynamics.Rational.Stability
public import Purelib.Polynomial.Dense.Derivative
public import Purelib.Polynomial.Dense.Rational.Basic
public import Purelib.Polynomial.Dense.Rational.CauchyIndex.Basic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Polynomial.Clearance.Pair.Basic
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Rational.CauchyIndex.HalfPlane
import Purelib.Polynomial.Dense.Rational.Composition
import Purelib.Polynomial.Dense.Rational.Enclosure.Basic
import Purelib.Tactic.Ring

/-!
# Rational discriminant window opening for the logistic family

Replaces the irrational saddle-node threshold `r = 1 + √8` of the logistic
family `f_r(x) = r x (1 - x)` with the exact rational discriminant polynomial
`discriminant3 r = r² - 2r - 7 ∈ ℚ[r]`:

1. Explicit degree-6 period-3 dynatomic polynomial `dynatomic3 r ∈ ℚ[X]`
   satisfying `f_r^[3](x) - x = (f_r(x) - x) * dynatomic3 r x`.
2. Exact rational sum-of-squares / quadratic factorization identity
   `4 * (dynatomic3 r).eval x = A(r, x)² - (r² - 2r - 7) * B(r, x)²` and exact
   Bézout identity `r * A(r, x) - (2 r² x - r² + r) * B(r, x) = 2 * r`,
   coalescing to a square on the algebraic tangent locus `r² - 2r - 7 = 0`.
3. **Universal sub-critical theorem:** for EVERY rational `r` with
   `r² - 2r - 7 < 0` (including `r = 0` and `r = 382/100`), `dynatomic3 r` is
   strictly positive everywhere on `ℚ`, has **zero** Sturm root count
   `Sturm.cauchyIndex2 (derivative (dynatomic3 r)) (dynatomic3 r) a b = 0`
   on every proper rational interval `[a, b]`, and admits no primitive rational
   period-3 points.
4. **Super-critical realization (`r = 383/100`, `r² - 2r - 7 > 0`):**
   constructs two disjoint certified hyperbolic period-3 brackets (one
   attracting, one repelling, each with `Sturm.cauchyIndex2 = 2`), plus a
   strict rational Fibonacci cover yielding all periods `n ≥ 1`, `fib (k + 2)`
   literal-`ℚ` entropy, and finite-horizon and cylinder-stream Li–Yorke chaos.
-/

public section

namespace Purelib.Dynamics.Rational.Discriminant

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Dynamics.Rational.Chaos
  (StrictRatFibonacciCover RatChaosStream FiniteHorizonLiYorke AvoidedPeriodicBracket
   rationalChaosStream finiteHorizonLiYorke)
open Purelib.Dynamics.Rational.Covering
open Purelib.Dynamics.Rational.Entropy
  (RatSeparatedFamily fibonacciSeparatedFamily fibonacciSeparatedFamily_length)
open Purelib.Dynamics.Rational.OrbitBracket
  (RatPeriodicBracket SignChange returnPoly eval_returnPoly)
open Purelib.Dynamics.Rational.PeriodThree
  (RatThreeCover periodThree_orbit)
open Purelib.Dynamics.Rational.Stability
  (HyperbolicKind HyperbolicBracket ratAbs)
open Purelib.Polynomial.Clearance.Pair.Basic (Certificate)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Derivative (derivative derivativeStep derivativeState)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.CauchyIndex.Basic
open Purelib.Polynomial.Dense.Rational.CauchyIndex.HalfPlane (zero_of_positive_imag)
open Purelib.Polynomial.Dense.Rational.Composition (compose)
open Purelib.Polynomial.Dense.Rational.Enclosure.Basic (evaluate evaluate_contains)

/-! ### Logistic polynomial, discriminant, and period-3 dynatomic factorization -/

/-- The logistic polynomial `f_r(x) = r * x * (1 - x) = -r x² + r x`. -/
@[expose] def logisticPoly (r : Rational) : CoordinatePolynomial :=
  DensePolynomial.mk [-r, r, 0]

/-- Evaluation of `logisticPoly r`. -/
@[simp] theorem eval_logisticPoly (r x : Rational) :
    (logisticPoly r).eval x = r * x * (1 - x) := by
  change (((0 : Rational) * x + -r) * x + r) * x + 0 = r * x * (1 - x)
  ring1

/-- The exact rational period-3 saddle-node discriminant `D(r) = r² - 2r - 7`. -/
@[expose] def discriminant3 (r : Rational) : Rational :=
  r ^ 2 - 2 * r - 7

/-- The explicit degree-6 period-3 dynatomic polynomial `Φ₃(r, x) ∈ ℚ[X]`. -/
@[expose] def dynatomic3 (r : Rational) : CoordinatePolynomial :=
  DensePolynomial.mk
    [ r ^ 6,
      -(r ^ 5 + 3 * r ^ 6),
      r ^ 4 + 4 * r ^ 5 + 3 * r ^ 6,
      -(r ^ 3 + 3 * r ^ 4 + 5 * r ^ 5 + r ^ 6),
      r ^ 2 + 3 * r ^ 3 + 3 * r ^ 4 + 2 * r ^ 5,
      -(r + 2 * r ^ 2 + 2 * r ^ 3 + r ^ 4),
      1 + r + r ^ 2 ]

/-- The cubic symmetric part `2 A(r, x) = 2 r³ x³ - r²(3r + 1) x² + r(r² + 2r - 1) x - (r² - r - 2)`. -/
@[expose] def dynatomic3HalfA (r : Rational) : CoordinatePolynomial :=
  DensePolynomial.mk
    [ 2 * r ^ 3,
      -(r ^ 2 * (3 * r + 1)),
      r * (r ^ 2 + 2 * r - 1),
      -(r ^ 2 - r - 2) ]

/-- The quadratic discriminant-factor part `2 B(r, x) = r² x² - r(r + 1) x + r`. -/
@[expose] def dynatomic3HalfB (r : Rational) : CoordinatePolynomial :=
  DensePolynomial.mk [r ^ 2, -(r * (r + 1)), r]

/-- Pointwise evaluation of `dynatomic3 r`. -/
theorem eval_dynatomic3 (r x : Rational) :
    (dynatomic3 r).eval x =
      r ^ 6 * x ^ 6 - (r ^ 5 + 3 * r ^ 6) * x ^ 5 + (r ^ 4 + 4 * r ^ 5 + 3 * r ^ 6) * x ^ 4 -
        (r ^ 3 + 3 * r ^ 4 + 5 * r ^ 5 + r ^ 6) * x ^ 3 +
        (r ^ 2 + 3 * r ^ 3 + 3 * r ^ 4 + 2 * r ^ 5) * x ^ 2 -
        (r + 2 * r ^ 2 + 2 * r ^ 3 + r ^ 4) * x + (1 + r + r ^ 2) := by
  change (((((((0 : Rational) * x + r ^ 6) * x + -(r ^ 5 + 3 * r ^ 6)) * x +
    (r ^ 4 + 4 * r ^ 5 + 3 * r ^ 6)) * x + -(r ^ 3 + 3 * r ^ 4 + 5 * r ^ 5 + r ^ 6)) * x +
    (r ^ 2 + 3 * r ^ 3 + 3 * r ^ 4 + 2 * r ^ 5)) * x + -(r + 2 * r ^ 2 + 2 * r ^ 3 + r ^ 4)) * x +
    (1 + r + r ^ 2) = _
  ring1

/-- Pointwise evaluation of `dynatomic3HalfA r`. -/
theorem eval_dynatomic3HalfA (r x : Rational) :
    (dynatomic3HalfA r).eval x =
      2 * r ^ 3 * x ^ 3 - r ^ 2 * (3 * r + 1) * x ^ 2 +
        r * (r ^ 2 + 2 * r - 1) * x - (r ^ 2 - r - 2) := by
  change ((((0 : Rational) * x + 2 * r ^ 3) * x + -(r ^ 2 * (3 * r + 1))) * x +
    r * (r ^ 2 + 2 * r - 1)) * x + -(r ^ 2 - r - 2) = _
  ring1

/-- Pointwise evaluation of `dynatomic3HalfB r`. -/
theorem eval_dynatomic3HalfB (r x : Rational) :
    (dynatomic3HalfB r).eval x = r ^ 2 * x ^ 2 - r * (r + 1) * x + r := by
  change (((0 : Rational) * x + r ^ 2) * x + -(r * (r + 1))) * x + r = _
  ring1

/-- Exact dynatomic factorization of the period-3 return polynomial:
`f_r^[3](x) - x = (f_r(x) - x) * Φ₃(r, x)`. -/
theorem eval_returnPoly3_eq_mul_dynatomic3 (r x : Rational) :
    (returnPoly (logisticPoly r) 3).eval x =
      (returnPoly (logisticPoly r) 1).eval x * (dynatomic3 r).eval x := by
  rw [eval_returnPoly, eval_returnPoly, eval_iterPoly, eval_iterPoly, eval_dynatomic3]
  change (logisticPoly r).eval ((logisticPoly r).eval ((logisticPoly r).eval x)) - x =
    ((logisticPoly r).eval x - x) * _
  rw [eval_logisticPoly, eval_logisticPoly, eval_logisticPoly]
  ring1

/-- **Exact Rational Discriminant Identity:**
`4 * Φ₃(r, x) = (2A(r, x))² - (r² - 2r - 7) * (2B(r, x))²`. -/
theorem four_mul_dynatomic3_eq (r x : Rational) :
    4 * (dynatomic3 r).eval x =
      (dynatomic3HalfA r).eval x ^ 2 - discriminant3 r * (dynatomic3HalfB r).eval x ^ 2 := by
  rw [eval_dynatomic3, eval_dynatomic3HalfA, eval_dynatomic3HalfB, discriminant3]
  ring1

/-- **Algebraic Cubic Factorization Over `ℚ(√(r² - 2r - 7))`:**
Whenever `t² = r² - 2r - 7`, `4 * Φ₃(r, x)` splits into two explicit cubics. -/
theorem four_mul_dynatomic3_factor_of_sq (r t x : Rational) (ht : t ^ 2 = discriminant3 r) :
    4 * (dynatomic3 r).eval x =
      ((dynatomic3HalfA r).eval x + t * (dynatomic3HalfB r).eval x) *
      ((dynatomic3HalfA r).eval x - t * (dynatomic3HalfB r).eval x) := by
  rw [four_mul_dynatomic3_eq, ← ht]
  ring1

/-- **Algebraic Tangent-Locus Coalescence:**
On the locus `r² - 2r - 7 = 0`, `4 * Φ₃(r, x)` coalesces to the exact square `(2A(r, x))²`. -/
theorem four_mul_dynatomic3_tangent_locus (r x : Rational) (hD : discriminant3 r = 0) :
    4 * (dynatomic3 r).eval x = (dynatomic3HalfA r).eval x ^ 2 := by
  rw [four_mul_dynatomic3_eq, hD]
  ring1

/-- **Exact Bézout Coprimality Identity for `(2A, 2B)`:**
`r * (2A(r, x)) - (2 r² x - r² + r) * (2B(r, x)) = 2 * r`. -/
theorem dynatomic3_bezout_identity (r x : Rational) :
    r * (dynatomic3HalfA r).eval x - (2 * r ^ 2 * x - r ^ 2 + r) * (dynatomic3HalfB r).eval x =
      2 * r := by
  rw [eval_dynatomic3HalfA, eval_dynatomic3HalfB]
  ring1

/-! ### Universal sub-critical theorem (`r² - 2r - 7 < 0`) -/

private theorem neg_pos_of_neg {x : Rational} (hx : x < 0) : 0 < -x := by
  have h := Arithmetic.neg_lt_neg_direct hx
  have hl : -(0 : Rational) = 0 := by ring1
  rw [hl] at h; exact h

private theorem add_nonneg_rat {a b : Rational} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := Arithmetic.add_le_add_direct ha hb
  have hl : (0 : Rational) + 0 = 0 := by ring1
  rw [hl] at h; exact h

/-- For EVERY rational `r ∈ ℚ` with `discriminant3 r < 0` and EVERY `x ∈ ℚ`,
`dynatomic3 r` is strictly positive at `x`. -/
theorem dynatomic3_pos_of_discriminant_neg {r : Rational}
    (hD : discriminant3 r < 0) (x : Rational) :
    0 < (dynatomic3 r).eval x := by
  by_cases hr0 : r = 0
  · subst hr0
    rw [eval_dynatomic3]
    have h1 : (0 : Rational) ^ 6 * x ^ 6 - (0 ^ 5 + 3 * 0 ^ 6) * x ^ 5 +
        (0 ^ 4 + 4 * 0 ^ 5 + 3 * 0 ^ 6) * x ^ 4 - (0 ^ 3 + 3 * 0 ^ 4 + 5 * 0 ^ 5 + 0 ^ 6) * x ^ 3 +
        (0 ^ 2 + 3 * 0 ^ 3 + 3 * 0 ^ 4 + 2 * 0 ^ 5) * x ^ 2 -
        (0 + 2 * 0 ^ 2 + 2 * 0 ^ 3 + 0 ^ 4) * x + (1 + 0 + 0 ^ 2) = 1 := by ring1
    rw [h1]; decide
  have hNegD : 0 < -discriminant3 r := neg_pos_of_neg hD
  have hFour : 4 * (dynatomic3 r).eval x =
      (dynatomic3HalfA r).eval x ^ 2 + (-discriminant3 r) * (dynatomic3HalfB r).eval x ^ 2 := by
    rw [four_mul_dynatomic3_eq]; ring1
  have hNonneg : 0 ≤ 4 * (dynatomic3 r).eval x := by
    rw [hFour]
    exact add_nonneg_rat (Arithmetic.sq_nonneg_direct _)
      (Arithmetic.mul_nonneg_direct hNegD.le (Arithmetic.sq_nonneg_direct _))
  have hNe : 4 * (dynatomic3 r).eval x ≠ 0 := by
    intro h0
    rw [h0] at hFour
    have hA0 : (dynatomic3HalfA r).eval x = 0 := by
      by_cases ha : (dynatomic3HalfA r).eval x = 0
      · exact ha
      · exfalso
        have hAsq : 0 < (dynatomic3HalfA r).eval x ^ 2 := by
          by_cases hpos : 0 < (dynatomic3HalfA r).eval x
          · exact Arithmetic.pow_pos_direct hpos 2
          · have hneg : (dynatomic3HalfA r).eval x < 0 := lt_of_le_of_ne (le_of_not_gt hpos) ha
            have hnp := Arithmetic.pow_pos_direct (neg_pos_of_neg hneg) 2
            have heq : (-(dynatomic3HalfA r).eval x) ^ 2 = (dynatomic3HalfA r).eval x ^ 2 := by ring1
            rw [heq] at hnp; exact hnp
        have hBnn := Arithmetic.mul_nonneg_direct hNegD.le (Arithmetic.sq_nonneg_direct ((dynatomic3HalfB r).eval x))
        have hSumPos : 0 < (dynatomic3HalfA r).eval x ^ 2 +
            (-discriminant3 r) * (dynatomic3HalfB r).eval x ^ 2 := by
          have h1 := Arithmetic.add_lt_add_right_direct hAsq
            ((-discriminant3 r) * (dynatomic3HalfB r).eval x ^ 2)
          have hl : 0 + (-discriminant3 r) * (dynatomic3HalfB r).eval x ^ 2 =
              (-discriminant3 r) * (dynatomic3HalfB r).eval x ^ 2 := by ring1
          rw [hl] at h1
          exact lt_of_le_of_lt hBnn h1
        rw [← hFour] at hSumPos
        exact lt_irrefl _ hSumPos
    have hB0 : (dynatomic3HalfB r).eval x = 0 := by
      rw [hA0] at hFour
      have h0sq : (0 : Rational) ^ 2 + (-discriminant3 r) * (dynatomic3HalfB r).eval x ^ 2 =
          (-discriminant3 r) * (dynatomic3HalfB r).eval x ^ 2 := by ring1
      rw [h0sq] at hFour
      by_cases hb : (dynatomic3HalfB r).eval x = 0
      · exact hb
      · exfalso
        have hBsq : 0 < (dynatomic3HalfB r).eval x ^ 2 := by
          by_cases hpos : 0 < (dynatomic3HalfB r).eval x
          · exact Arithmetic.pow_pos_direct hpos 2
          · have hneg : (dynatomic3HalfB r).eval x < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hb
            have hnp := Arithmetic.pow_pos_direct (neg_pos_of_neg hneg) 2
            have heq : (-(dynatomic3HalfB r).eval x) ^ 2 = (dynatomic3HalfB r).eval x ^ 2 := by ring1
            rw [heq] at hnp; exact hnp
        have hProdPos := Arithmetic.mul_pos_direct hNegD hBsq
        rw [← hFour] at hProdPos
        exact lt_irrefl _ hProdPos
    have hBez := dynatomic3_bezout_identity r x
    rw [hA0, hB0] at hBez
    have h2r0 : 2 * r = 0 := by
      have hl : r * 0 - (2 * r ^ 2 * x - r ^ 2 + r) * 0 = 0 := by ring1
      rw [hl] at hBez; exact hBez.symm
    have h2ne : (2 : Rational) ≠ 0 := by decide
    have hr0' : r = 0 := by
      have h := congrArg (fun z => z * (2 : Rational)⁻¹) h2r0
      have hl : 2 * r * (2 : Rational)⁻¹ = r := by
        calc
          2 * r * (2 : Rational)⁻¹ = r * (2 * (2 : Rational)⁻¹) := by ring1
          _ = r * 1 := by rw [ExplicitField.mul_inv_cancel (2 : Rational) h2ne]
          _ = r := by ring1
      have hr' : (0 : Rational) * (2 : Rational)⁻¹ = 0 := by ring1
      rw [hl, hr'] at h; exact h
    exact hr0 hr0'
  have hFourPos : 0 < 4 * (dynatomic3 r).eval x := lt_of_le_of_ne hNonneg hNe.symm
  have h4pos : (0 : Rational) < 4 := by decide
  by_cases hle : (dynatomic3 r).eval x ≤ 0
  · exfalso
    have hmul : 4 * (dynatomic3 r).eval x ≤ 0 := by
      have h1 := Arithmetic.mul_le_mul_of_nonneg_left_direct hle h4pos.le
      have hr0 : (4 : Rational) * 0 = 0 := by ring1
      rw [hr0] at h1; exact h1
    exact lt_irrefl _ (lt_of_lt_of_le hFourPos hmul)
  · exact lt_of_not_ge hle

/-- **No Sub-Critical Rational 3-Cycles:** for EVERY `r ∈ ℚ` with `r² - 2r - 7 < 0`
and EVERY `x ∈ ℚ`, any 3-periodic point of `logisticPoly r` is already a fixed point. -/
theorem logistic_no_period3_of_discriminant_neg {r : Rational}
    (hD : discriminant3 r < 0) (x : Rational)
    (h3 : (iterPoly (logisticPoly r) 3).eval x = x) :
    (logisticPoly r).eval x = x := by
  have hRet3 : (returnPoly (logisticPoly r) 3).eval x = 0 := by
    rw [eval_returnPoly, h3]; ring1
  rw [eval_returnPoly3_eq_mul_dynatomic3] at hRet3
  have hDynNe : (dynatomic3 r).eval x ≠ 0 := ne_of_gt (dynatomic3_pos_of_discriminant_neg hD x)
  have hRet1 : (returnPoly (logisticPoly r) 1).eval x = 0 := by
    have h := congrArg (fun z => z * ((dynatomic3 r).eval x)⁻¹) hRet3
    have hl : (returnPoly (logisticPoly r) 1).eval x * (dynatomic3 r).eval x *
        ((dynatomic3 r).eval x)⁻¹ = (returnPoly (logisticPoly r) 1).eval x := by
      calc
        (returnPoly (logisticPoly r) 1).eval x * (dynatomic3 r).eval x * ((dynatomic3 r).eval x)⁻¹
            = (returnPoly (logisticPoly r) 1).eval x *
                ((dynatomic3 r).eval x * ((dynatomic3 r).eval x)⁻¹) := by ring1
        _ = (returnPoly (logisticPoly r) 1).eval x * 1 := by
              rw [ExplicitField.mul_inv_cancel _ hDynNe]
        _ = (returnPoly (logisticPoly r) 1).eval x := by ring1
    have hr' : (0 : Rational) * ((dynatomic3 r).eval x)⁻¹ = 0 := by ring1
    rw [hl, hr'] at h; exact h
  rw [eval_returnPoly, eval_iterPoly] at hRet1
  change (logisticPoly r).eval x - x = 0 at hRet1
  have h := congrArg (fun z => z + x) hRet1
  have hl : (logisticPoly r).eval x - x + x = (logisticPoly r).eval x := by ring1
  have hr' : (0 : Rational) + x = x := by ring1
  rw [hl, hr'] at h; exact h

/-- **Universal Sub-Critical Sturm Zero Theorem:**
For EVERY rational `r ∈ ℚ` with `discriminant3 r < 0` and EVERY proper rational
interval `I`, the doubled Sturm Cauchy index of `dynatomic3 r` on `I` is `0`. -/
theorem dynatomic3_cauchyIndex2_eq_zero {r : Rational}
    (hD : discriminant3 r < 0) (I : Interval.Bounds) (hProper : I.lower < I.upper) :
    Sturm.cauchyIndex2 (derivative (dynatomic3 r)) (dynatomic3 r) I.lower I.upper = 0 := by
  by_cases hr : r = 0
  · subst hr
    have hEvalOne : ∀ x : Rational, (dynatomic3 0).eval x = 1 := fun x => by
      rw [eval_dynatomic3]; ring1
    let cert0 : Certificate (derivative (dynatomic3 0)) (dynatomic3 0) I :=
      { bound := 1
        positive := by decide
        lower := fun x _ => by
          rw [hEvalOne x]
          have hdnn := Arithmetic.sq_nonneg_direct ((derivative (dynatomic3 0)).eval x)
          have h1 := Arithmetic.add_le_add_right_direct hdnn (1 : Rational)
          have hl : (0 : Rational) + 1 = 1 := by ring1
          have hr1 : (1 : Rational) ^ 2 = 1 := by ring1
          rw [hl] at h1; rw [hr1]; exact h1 }
    exact zero_of_positive_imag cert0 hProper
      (fun x _ => dynatomic3_pos_of_discriminant_neg hD x)
  have hNegD : 0 < -discriminant3 r := neg_pos_of_neg hD
  have hNegDne : -discriminant3 r ≠ 0 := ne_of_gt hNegD
  have hrSqPos : 0 < r ^ 2 := by
    by_cases hpos : 0 < r
    · exact Arithmetic.pow_pos_direct hpos 2
    · have hneg : r < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hr
      have hnp := Arithmetic.pow_pos_direct (neg_pos_of_neg hneg) 2
      have heq : (-r) ^ 2 = r ^ 2 := by ring1
      rw [heq] at hnp; exact hnp
  let Qpoly : CoordinatePolynomial := DensePolynomial.mk [2 * r ^ 2, -r ^ 2 + r]
  let Qenc := evaluate Qpoly I
  let M := max (ratAbs Qenc.lower) (ratAbs Qenc.upper)
  have hMnn : 0 ≤ M := (BracketCycle.absDiff_nonneg Qenc.lower 0).trans (Basic.le_max_left _ _)
  let denom : Rational := r ^ 2 + M ^ 2 / (-discriminant3 r)
  have hDenPos : 0 < denom := by
    have hnn := Field.div_nonneg_direct (Arithmetic.sq_nonneg_direct M) hNegD.le
    have h1 := Arithmetic.add_le_add_direct (le_refl (r ^ 2)) hnn
    have hl : r ^ 2 + 0 = r ^ 2 := by ring1
    rw [hl] at h1
    exact lt_of_lt_of_le hrSqPos h1
  let cFloor : Rational := r ^ 2 / denom
  have hcFloorPos : 0 < cFloor := Field.div_pos_direct hrSqPos hDenPos
  have hFloor : ∀ x : Rational, I.Contains x → cFloor ≤ (dynatomic3 r).eval x := fun x hx => by
    have hQeval : Qpoly.eval x = 2 * r ^ 2 * x - r ^ 2 + r := by
      change ((0 : Rational) * x + 2 * r ^ 2) * x + (-r ^ 2 + r) = 2 * r ^ 2 * x - r ^ 2 + r
      ring1
    have hQmem := evaluate_contains Qpoly I hx
    rw [hQeval] at hQmem
    have hQsqLe : (2 * r ^ 2 * x - r ^ 2 + r) ^ 2 ≤ M ^ 2 := by
      have hAbsLe : ratAbs (2 * r ^ 2 * x - r ^ 2 + r) ≤ M := by
        have hlo : -M ≤ 2 * r ^ 2 * x - r ^ 2 + r := by
          have h1 : -M ≤ -ratAbs Qenc.lower := Arithmetic.neg_le_neg_direct (Basic.le_max_left _ _)
          have h2 : -ratAbs Qenc.lower ≤ Qenc.lower := by
            unfold ratAbs BracketCycle.absDiff
            by_cases h : Qenc.lower ≤ 0
            · rw [ite_eq_left h]; exact le_of_eq (by ring1)
            · rw [ite_eq_right h]
              have hp : 0 ≤ Qenc.lower := (lt_of_not_ge h).le
              have hn : -(Qenc.lower - 0) ≤ 0 := by
                have ha := Arithmetic.add_le_add_right_direct hp (-Qenc.lower)
                have hl : 0 + -Qenc.lower = -(Qenc.lower - 0) := by ring1
                have hr' : Qenc.lower + -Qenc.lower = 0 := by ring1
                rw [hl, hr'] at ha; exact ha
              exact hn.trans hp
          exact (h1.trans h2).trans hQmem.1
        have hhi : 2 * r ^ 2 * x - r ^ 2 + r ≤ M := by
          have h1 : Qenc.upper ≤ ratAbs Qenc.upper := by
            have h := BracketCycle.sub_le_absDiff Qenc.upper 0
            have e : Qenc.upper - 0 = Qenc.upper := by ring1
            rw [e] at h; exact h
          exact hQmem.2.trans (h1.trans (Basic.le_max_right _ _))
        unfold ratAbs BracketCycle.absDiff
        by_cases h0 : 2 * r ^ 2 * x - r ^ 2 + r ≤ 0
        · rw [ite_eq_left h0]
          have h1 := Arithmetic.neg_le_neg_direct hlo
          have hl : -(2 * r ^ 2 * x - r ^ 2 + r) = 0 - (2 * r ^ 2 * x - r ^ 2 + r) := by ring1
          have hr' : -(-M) = M := by ring1
          rw [hl, hr'] at h1; exact h1
        · rw [ite_eq_right h0]
          have hl : 2 * r ^ 2 * x - r ^ 2 + r - 0 = 2 * r ^ 2 * x - r ^ 2 + r := by ring1
          rw [hl]; exact hhi
      have hqnn : 0 ≤ ratAbs (2 * r ^ 2 * x - r ^ 2 + r) := BracketCycle.absDiff_nonneg _ 0
      have h1 := Arithmetic.mul_le_mul_of_nonneg_right_direct hAbsLe hqnn
      have h2 := Arithmetic.mul_le_mul_of_nonneg_left_direct hAbsLe hMnn
      have hs1 : ratAbs (2 * r ^ 2 * x - r ^ 2 + r) * ratAbs (2 * r ^ 2 * x - r ^ 2 + r) =
          (2 * r ^ 2 * x - r ^ 2 + r) ^ 2 := by
        unfold ratAbs BracketCycle.absDiff
        by_cases h0 : 2 * r ^ 2 * x - r ^ 2 + r ≤ 0
        · rw [ite_eq_left h0]; ring1
        · rw [ite_eq_right h0]; ring1
      have hs2 : M * M = M ^ 2 := by ring1
      rw [hs1] at h1; rw [hs2] at h2
      exact h1.trans h2
    -- Cauchy-Schwarz: `4 r^2 ≤ (r^2 + Q^2 / (-D)) * (4 * Φ₃(r, x))`.
    let A := (dynatomic3HalfA r).eval x
    let B := (dynatomic3HalfB r).eval x
    let Q := 2 * r ^ 2 * x - r ^ 2 + r
    have hCS : 4 * r ^ 2 ≤ (r ^ 2 + Q ^ 2 / (-discriminant3 r)) * (4 * (dynatomic3 r).eval x) := by
      have hBez : r * A - Q * B = 2 * r := dynatomic3_bezout_identity r x
      have hPhi : 4 * (dynatomic3 r).eval x = A ^ 2 + (-discriminant3 r) * B ^ 2 := by
        rw [four_mul_dynatomic3_eq]; ring1
      rw [hPhi]
      have hDiffEq : (r ^ 2 + Q ^ 2 / (-discriminant3 r)) * (A ^ 2 + (-discriminant3 r) * B ^ 2) -
          (r * A - Q * B) ^ 2 =
          (Q * A + r * (-discriminant3 r) * B) ^ 2 / (-discriminant3 r) := by
        have hmul : ((r ^ 2 + Q ^ 2 / (-discriminant3 r)) * (A ^ 2 + (-discriminant3 r) * B ^ 2) -
            (r * A - Q * B) ^ 2) * (-discriminant3 r) =
            ((Q * A + r * (-discriminant3 r) * B) ^ 2 / (-discriminant3 r)) * (-discriminant3 r) := by
          rw [Fraction.Field.div_mul_cancel_of_ne _ _ hNegDne]
          have h1 : (r ^ 2 + Q ^ 2 / (-discriminant3 r)) * (-discriminant3 r) =
              r ^ 2 * (-discriminant3 r) + Q ^ 2 := by
            calc
              (r ^ 2 + Q ^ 2 / (-discriminant3 r)) * (-discriminant3 r)
                  = r ^ 2 * (-discriminant3 r) + (Q ^ 2 / (-discriminant3 r)) * (-discriminant3 r) := by
                      ring1
              _ = r ^ 2 * (-discriminant3 r) + Q ^ 2 := by rw [Fraction.Field.div_mul_cancel_of_ne _ _ hNegDne]
          calc
            ((r ^ 2 + Q ^ 2 / (-discriminant3 r)) * (A ^ 2 + (-discriminant3 r) * B ^ 2) -
                (r * A - Q * B) ^ 2) * (-discriminant3 r)
                = ((r ^ 2 + Q ^ 2 / (-discriminant3 r)) * (-discriminant3 r)) *
                    (A ^ 2 + (-discriminant3 r) * B ^ 2) -
                    (r * A - Q * B) ^ 2 * (-discriminant3 r) := by ring1
            _ = (r ^ 2 * (-discriminant3 r) + Q ^ 2) * (A ^ 2 + (-discriminant3 r) * B ^ 2) -
                  (r * A - Q * B) ^ 2 * (-discriminant3 r) := by rw [h1]
            _ = (Q * A + r * (-discriminant3 r) * B) ^ 2 := by ring1
        have h := congrArg (fun z => z * (-discriminant3 r)⁻¹) hmul
        have hcan : ∀ z : Rational, z * (-discriminant3 r) * (-discriminant3 r)⁻¹ = z := fun z => by
          calc
            z * (-discriminant3 r) * (-discriminant3 r)⁻¹
                = z * ((-discriminant3 r) * (-discriminant3 r)⁻¹) := by ring1
            _ = z * 1 := by rw [ExplicitField.mul_inv_cancel _ hNegDne]
            _ = z := by ring1
        rw [hcan, hcan] at h; exact h
      have hSqNN : 0 ≤ (Q * A + r * (-discriminant3 r) * B) ^ 2 / (-discriminant3 r) :=
        Field.div_nonneg_direct (Arithmetic.sq_nonneg_direct _) hNegD.le
      rw [← hDiffEq] at hSqNN
      have h1 := Arithmetic.add_le_add_right_direct hSqNN ((r * A - Q * B) ^ 2)
      have hl : 0 + (r * A - Q * B) ^ 2 = (r * A - Q * B) ^ 2 := by ring1
      have hr' : (r ^ 2 + Q ^ 2 / (-discriminant3 r)) * (A ^ 2 + (-discriminant3 r) * B ^ 2) -
          (r * A - Q * B) ^ 2 + (r * A - Q * B) ^ 2 =
          (r ^ 2 + Q ^ 2 / (-discriminant3 r)) * (A ^ 2 + (-discriminant3 r) * B ^ 2) := by ring1
      rw [hl, hr', hBez] at h1
      have h4 : (2 * r) ^ 2 = 4 * r ^ 2 := by ring1
      rw [h4] at h1; exact h1
    have hDenLe : r ^ 2 + Q ^ 2 / (-discriminant3 r) ≤ denom := by
      dsimp only [denom]
      have hdivLe : Q ^ 2 / (-discriminant3 r) ≤ M ^ 2 / (-discriminant3 r) := by
        rw [ExplicitField.div_eq_mul_inv, ExplicitField.div_eq_mul_inv]
        have hinvPos : 0 < (-discriminant3 r)⁻¹ := by
          by_cases h : (-discriminant3 r)⁻¹ ≤ 0
          · exfalso
            have hm := Arithmetic.mul_le_mul_of_nonneg_left_direct h hNegD.le
            rw [ExplicitField.mul_inv_cancel _ hNegDne] at hm
            have hr0 : (-discriminant3 r) * 0 = 0 := by ring1
            rw [hr0] at hm
            exact lt_irrefl _ (lt_of_lt_of_le (by decide : (0 : Rational) < 1) hm)
          · exact lt_of_not_ge h
        exact Arithmetic.mul_le_mul_of_nonneg_right_direct hQsqLe hinvPos.le
      exact Arithmetic.add_le_add_direct (le_refl (r ^ 2)) hdivLe
    have hPhiPos := dynatomic3_pos_of_discriminant_neg hD x
    have h4PhiPos : 0 < 4 * (dynatomic3 r).eval x := Arithmetic.mul_pos_direct (by decide) hPhiPos
    have hLeDenom : 4 * r ^ 2 ≤ denom * (4 * (dynatomic3 r).eval x) :=
      hCS.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct hDenLe h4PhiPos.le)
    have h4DenPos : 0 < 4 * denom := Arithmetic.mul_pos_direct (by decide) hDenPos
    have hmul : cFloor * (4 * denom) ≤ (dynatomic3 r).eval x * (4 * denom) := by
      have hl : cFloor * (4 * denom) = 4 * r ^ 2 := by
        dsimp only [cFloor]
        calc
          (r ^ 2 / denom) * (4 * denom) = 4 * ((r ^ 2 / denom) * denom) := by ring1
          _ = 4 * r ^ 2 := by rw [Fraction.Field.div_mul_cancel_of_ne _ _ (ne_of_gt hDenPos)]
      have hr' : (dynatomic3 r).eval x * (4 * denom) = denom * (4 * (dynatomic3 r).eval x) := by
        ring1
      rw [hl, hr']; exact hLeDenom
    by_cases hgt : (dynatomic3 r).eval x < cFloor
    · exfalso
      exact lt_irrefl _ (lt_of_lt_of_le
        (Arithmetic.mul_lt_mul_of_pos_right_direct hgt h4DenPos) hmul)
    · exact le_of_not_gt hgt
  let cert : Certificate (derivative (dynatomic3 r)) (dynatomic3 r) I :=
    { bound := cFloor ^ 2
      positive := Arithmetic.pow_pos_direct hcFloorPos 2
      lower := fun x hx => by
        have hfl := hFloor x hx
        have hsq : cFloor ^ 2 ≤ (dynatomic3 r).eval x ^ 2 := by
          have ha := Arithmetic.mul_le_mul_of_nonneg_right_direct hfl hcFloorPos.le
          have hb := Arithmetic.mul_le_mul_of_nonneg_left_direct hfl
            (dynatomic3_pos_of_discriminant_neg hD x).le
          have s1 : cFloor * cFloor = cFloor ^ 2 := by ring1
          have s2 : (dynatomic3 r).eval x * (dynatomic3 r).eval x = (dynatomic3 r).eval x ^ 2 := by
            ring1
          rw [s1] at ha; rw [s2] at hb
          exact ha.trans hb
        have hdnn := Arithmetic.sq_nonneg_direct ((derivative (dynatomic3 r)).eval x)
        have h1 := Arithmetic.add_le_add_right_direct hdnn ((dynatomic3 r).eval x ^ 2)
        have hl : 0 + (dynatomic3 r).eval x ^ 2 = (dynatomic3 r).eval x ^ 2 := by ring1
        rw [hl] at h1
        exact hsq.trans h1 }
  exact zero_of_positive_imag cert hProper
    (fun x _ => dynatomic3_pos_of_discriminant_neg hD x)

/-- Sub-critical witness `r = 382 / 100`: `discriminant3 (382 / 100) < 0`. -/
theorem discriminant3_382_neg : discriminant3 (382 / 100) < 0 := by
  decide +kernel

/-- At `r = 382 / 100`, `dynatomic3 (382 / 100)` has Sturm root count `0` on `[0, 1]`. -/
theorem dynatomic3_382_sturm_zero :
    Sturm.cauchyIndex2 (derivative (dynatomic3 (382 / 100))) (dynatomic3 (382 / 100)) 0 1 = 0 :=
  dynatomic3_cauchyIndex2_eq_zero discriminant3_382_neg
    ⟨0, 1, by decide⟩ (by decide)

/-! ### Chain rule for dense polynomial composition -/

private theorem eval_derivative_compose_fold (Q : CoordinatePolynomial) (x : Rational) :
    ∀ (cs : List Rational) (acc v d : CoordinatePolynomial),
      acc.eval x = v.eval (Q.eval x) →
      (derivative acc).eval x = d.eval (Q.eval x) * (derivative Q).eval x →
      (derivative (cs.foldl (fun a c => a * Q + DensePolynomial.constant c) acc)).eval x =
        (cs.foldl derivativeStep (v, d)).2.eval (Q.eval x) * (derivative Q).eval x
  | [], _, _, _, _, hD => hD
  | c :: rest, acc, v, d, hV, hD => by
      dsimp only [List.foldl, derivativeStep]
      apply eval_derivative_compose_fold Q x rest
      · rw [DensePolynomial.eval_add, DensePolynomial.eval_mul, DensePolynomial.eval_constant,
            DensePolynomial.eval_add, DensePolynomial.eval_shift, DensePolynomial.eval_constant, hV]
        have h1 : (Q.eval x) ^ 1 = Q.eval x := by ring1
        rw [h1]
      · rw [Purelib.Polynomial.Dense.Derivative.eval_derivative_add,
            Purelib.Polynomial.Dense.Derivative.eval_derivative_mul,
            Purelib.Polynomial.Dense.Derivative.derivative_constant,
            DensePolynomial.eval_zero, DensePolynomial.eval_add, DensePolynomial.eval_shift, hV, hD]
        have h1 : (Q.eval x) ^ 1 = Q.eval x := by ring1
        rw [h1]; ring1

/-- **Purely Rational Chain Rule:**
`(derivative (compose P Q)).eval x = (derivative P).eval (Q.eval x) * (derivative Q).eval x`. -/
theorem eval_derivative_compose (P Q : CoordinatePolynomial) (x : Rational) :
    (derivative (compose P Q)).eval x =
      (derivative P).eval (Q.eval x) * (derivative Q).eval x :=
  eval_derivative_compose_fold Q x P.coeffs 0 0 0
    (by rw [DensePolynomial.eval_zero, DensePolynomial.eval_zero])
    (by
      rw [Purelib.Polynomial.Dense.Derivative.derivative_zero,
          DensePolynomial.eval_zero, DensePolynomial.eval_zero]
      ring1)

/-- Derivative of `logisticPoly r` at any rational point: `f_r'(x) = r * (1 - 2 * x)`. -/
theorem eval_derivative_logisticPoly (r x : Rational) :
    (derivative (logisticPoly r)).eval x = r * (1 - 2 * x) := by
  unfold logisticPoly derivative derivativeState
  dsimp only [List.foldl, derivativeStep]
  rw [DensePolynomial.eval_add, DensePolynomial.eval_shift, DensePolynomial.eval_add,
      DensePolynomial.eval_shift, DensePolynomial.eval_add, DensePolynomial.eval_shift,
      DensePolynomial.eval_add, DensePolynomial.eval_shift, DensePolynomial.eval_add,
      DensePolynomial.eval_shift, DensePolynomial.eval_add, DensePolynomial.eval_shift,
      DensePolynomial.eval_constant, DensePolynomial.eval_constant,
      DensePolynomial.eval_zero]
  ring1

/-- Exact chain rule for `logisticPoly r` iterated 3 times:
`(derivative (iterPoly (logisticPoly r) 3)).eval x =
  r * (1 - 2 * x) * (r * (1 - 2 * f(x))) * (r * (1 - 2 * f(f(x))))`. -/
theorem eval_derivative_logistic_iter3 (r x : Rational) :
    (derivative (iterPoly (logisticPoly r) 3)).eval x =
      r * (1 - 2 * x) *
      (r * (1 - 2 * (logisticPoly r).eval x)) *
      (r * (1 - 2 * (logisticPoly r).eval ((logisticPoly r).eval x))) := by
  change (derivative (compose (logisticPoly r) (iterPoly (logisticPoly r) 2))).eval x = _
  rw [eval_derivative_compose]
  change (derivative (logisticPoly r)).eval ((iterPoly (logisticPoly r) 2).eval x) *
    (derivative (compose (logisticPoly r) (iterPoly (logisticPoly r) 1))).eval x = _
  rw [eval_derivative_compose]
  change (derivative (logisticPoly r)).eval ((iterPoly (logisticPoly r) 2).eval x) *
    ((derivative (logisticPoly r)).eval ((iterPoly (logisticPoly r) 1).eval x) *
     (derivative (compose (logisticPoly r) polyX)).eval x) = _
  rw [eval_derivative_compose, eval_polyX, Stability.eval_derivative_polyX,
      eval_iterPoly, eval_iterPoly]
  change (derivative (logisticPoly r)).eval ((logisticPoly r).eval ((logisticPoly r).eval x)) *
    ((derivative (logisticPoly r)).eval ((logisticPoly r).eval x) *
     ((derivative (logisticPoly r)).eval x * 1)) = _
  rw [eval_derivative_logisticPoly, eval_derivative_logisticPoly, eval_derivative_logisticPoly]
  ring1

/-! ### Super-critical realization (`r = 383 / 100`, `discriminant3 > 0`) -/

/-- Super-critical witness `r = 383 / 100`: `0 < discriminant3 (383 / 100)`. -/
theorem discriminant3_383_pos : 0 < discriminant3 (383 / 100) := by
  decide +kernel

/-- The logistic polynomial at `r = 383 / 100`. -/
@[expose] def logistic383 : CoordinatePolynomial :=
  logisticPoly (383 / 100)

private theorem rat_lt_of_scale {a b s : Rational} (hs : 0 < s) (h : a * s < b * s) : a < b := by
  by_cases hle : b ≤ a
  · exfalso
    exact lt_irrefl _ (lt_of_lt_of_le h (Arithmetic.mul_le_mul_of_nonneg_right_direct hle hs.le))
  · exact lt_of_not_ge hle

private theorem natCast_rat_pos {n : Nat} (hn : 0 < n) : (0 : Rational) < (n : Rational) :=
  Fraction.Cast.Order.natCast_pos_direct hn

private theorem natCast_rat_lt {m n : Nat} (h : m < n) : (m : Rational) < (n : Rational) :=
  Fraction.Cast.Order.natCast_lt_direct h

/-- Strict endpoint inequality for the attracting period-3 bracket at `r = 383 / 100`. -/
theorem att_bounds_lt : (39 / 256 : Rational) < 5 / 32 := by
  apply rat_lt_of_scale (natCast_rat_pos (n := 256) (by decide))
  have h256 : (256 : Rational) ≠ 0 := ne_of_gt (natCast_rat_pos (n := 256) (by decide))
  have h32 : (32 : Rational) ≠ 0 := ne_of_gt (natCast_rat_pos (n := 32) (by decide))
  have hl : (39 / 256 : Rational) * (256 : Nat) = (39 : Nat) := by
    change (39 / 256 : Rational) * 256 = 39; exact Fraction.Field.div_mul_cancel_of_ne _ _ h256
  have hr : (5 / 32 : Rational) * (256 : Nat) = (40 : Nat) := by
    change (5 / 32 : Rational) * 256 = 40
    calc
      (5 / 32 : Rational) * 256 = ((5 / 32 : Rational) * 32) * 8 := by ring1
      _ = 5 * 8 := by rw [Fraction.Field.div_mul_cancel_of_ne _ _ h32]
      _ = 40 := by ring1
  rw [hl, hr]; exact natCast_rat_lt (by decide : 39 < 40)

/-- Strict endpoint inequality for the repelling period-3 bracket at `r = 383 / 100`. -/
theorem rep_bounds_lt : (83 / 512 : Rational) < 21 / 128 := by
  apply rat_lt_of_scale (natCast_rat_pos (n := 512) (by decide))
  have h512 : (512 : Rational) ≠ 0 := ne_of_gt (natCast_rat_pos (n := 512) (by decide))
  have h128 : (128 : Rational) ≠ 0 := ne_of_gt (natCast_rat_pos (n := 128) (by decide))
  have hl : (83 / 512 : Rational) * (512 : Nat) = (83 : Nat) := by
    change (83 / 512 : Rational) * 512 = 83; exact Fraction.Field.div_mul_cancel_of_ne _ _ h512
  have hr : (21 / 128 : Rational) * (512 : Nat) = (84 : Nat) := by
    change (21 / 128 : Rational) * 512 = 84
    calc
      (21 / 128 : Rational) * 512 = ((21 / 128 : Rational) * 128) * 4 := by ring1
      _ = 21 * 4 := by rw [Fraction.Field.div_mul_cancel_of_ne _ _ h128]
      _ = 84 := by ring1
  rw [hl, hr]; exact natCast_rat_lt (by decide : 83 < 84)

/-- Isolating interval of the attracting period-3 bracket at `r = 383 / 100`. -/
@[expose] def logistic383_attractingBounds : Interval.Bounds :=
  ⟨39 / 256, 5 / 32, att_bounds_lt.le⟩

/-- Isolating interval of the repelling period-3 bracket at `r = 383 / 100`. -/
@[expose] def logistic383_repellingBounds : Interval.Bounds :=
  ⟨83 / 512, 21 / 128, rep_bounds_lt.le⟩

private theorem logistic383_att_lo :
    0 < (returnPoly logistic383 3).eval logistic383_attractingBounds.lower := by
  rw [eval_returnPoly, eval_iterPoly]
  change 0 < logistic383.eval (logistic383.eval (logistic383.eval (39 / 256))) - 39 / 256
  decide +kernel

private theorem logistic383_att_hi :
    (returnPoly logistic383 3).eval logistic383_attractingBounds.upper < 0 := by
  rw [eval_returnPoly, eval_iterPoly]
  change logistic383.eval (logistic383.eval (logistic383.eval (5 / 32))) - 5 / 32 < 0
  decide +kernel

private theorem logistic383_att_min :
    ∀ d : Nat, 0 < d → d < 3 → ∀ x : Rational, logistic383_attractingBounds.Contains x →
      (iterPoly logistic383 d).eval x ≠ x := by
  intro d hd1 hd2 x hx hFix
  have hxI1 : (evaluate logistic383 logistic383_attractingBounds).Contains (logistic383.eval x) :=
    evaluate_contains logistic383 logistic383_attractingBounds hx
  have hI1Gt : logistic383_attractingBounds.upper <
      (evaluate logistic383 logistic383_attractingBounds).lower := by decide +kernel
  cases d with
  | zero => exact (Nat.lt_irrefl 0 hd1).elim
  | succ d' =>
      cases d' with
      | zero =>
          rw [eval_iterPoly] at hFix
          change logistic383.eval x = x at hFix
          rw [hFix] at hxI1
          exact lt_irrefl _ (lt_of_le_of_lt hx.2 (lt_of_lt_of_le hI1Gt hxI1.1))
      | succ d'' =>
          cases d'' with
          | zero =>
              rw [eval_iterPoly] at hFix
              change logistic383.eval (logistic383.eval x) = x at hFix
              have hxI2 := evaluate_contains logistic383
                (evaluate logistic383 logistic383_attractingBounds) hxI1
              have hI2Gt : logistic383_attractingBounds.upper <
                  (evaluate logistic383 (evaluate logistic383 logistic383_attractingBounds)).lower := by
                decide +kernel
              rw [hFix] at hxI2
              exact lt_irrefl _ (lt_of_le_of_lt hx.2 (lt_of_lt_of_le hI2Gt hxI2.1))
          | succ _ => exact (Nat.not_lt_of_ge (Nat.le_add_left 3 _) hd2).elim

private theorem logistic383_att_deriv :
    ∀ x : Rational, logistic383_attractingBounds.Contains x →
      -(1 - (1 / 4 : Rational)) ≤ (derivative (iterPoly logistic383 3)).eval x ∧
      (derivative (iterPoly logistic383 3)).eval x ≤ 1 - (1 / 4 : Rational) := by
  intro x hx
  change -(1 - (1 / 4 : Rational)) ≤ (derivative (iterPoly (logisticPoly (383 / 100)) 3)).eval x ∧
    (derivative (iterPoly (logisticPoly (383 / 100)) 3)).eval x ≤ 1 - (1 / 4 : Rational)
  rw [eval_derivative_logistic_iter3]
  let dP : CoordinatePolynomial := DensePolynomial.mk [-2 * (383 / 100), 383 / 100]
  have hdP : ∀ u : Rational, dP.eval u = (383 / 100) * (1 - 2 * u) := fun u => by
    change ((0 : Rational) * u + -2 * (383 / 100)) * u + 383 / 100 = (383 / 100) * (1 - 2 * u)
    ring1
  let I0 := logistic383_attractingBounds
  let I1 := evaluate logistic383 I0
  let I2 := evaluate logistic383 I1
  have h1 : I1.Contains (logistic383.eval x) := evaluate_contains logistic383 I0 hx
  have h2 : I2.Contains (logistic383.eval (logistic383.eval x)) := evaluate_contains logistic383 I1 h1
  have hd0 := evaluate_contains dP I0 hx
  have hd1 := evaluate_contains dP I1 h1
  have hd2 := evaluate_contains dP I2 h2
  rw [hdP] at hd0 hd1 hd2
  let prod := Interval.Arithmetic.mul
    (Interval.Arithmetic.mul (evaluate dP I0) (evaluate dP I1)) (evaluate dP I2)
  have hProd : prod.Contains ((383 / 100) * (1 - 2 * x) *
      ((383 / 100) * (1 - 2 * logistic383.eval x)) *
      ((383 / 100) * (1 - 2 * logistic383.eval (logistic383.eval x)))) :=
    Interval.Arithmetic.mul_contains _ _
      (Interval.Arithmetic.mul_contains _ _ hd0 hd1) hd2
  have hLoBnd : -(1 - (1 / 4 : Rational)) ≤ prod.lower := by decide +kernel
  have hHiBnd : prod.upper ≤ 1 - (1 / 4 : Rational) := by decide +kernel
  exact ⟨hLoBnd.trans hProd.1, hProd.2.trans hHiBnd⟩

/-- Certified attracting period-3 hyperbolic bracket for `logistic383` on `[39/256, 5/32]`
with margin `gamma = 1/4` and unique Sturm root count `cauchyIndex2 = 2`. -/
def logistic383_attracting3 : HyperbolicBracket logistic383 3 :=
  { orb :=
      { nPos := by decide
        bracket := logistic383_attractingBounds
        signChange := .down logistic383_att_lo.le logistic383_att_hi.le
        minimalPeriod := logistic383_att_min }
    proper := att_bounds_lt
    gamma := 1 / 4
    gammaPos := by decide
    kind := .attracting
    derivBound := logistic383_att_deriv
    lowerNe := ne_of_gt logistic383_att_lo
    upperNe := ne_of_lt logistic383_att_hi }

private theorem logistic383_rep_lo :
    (returnPoly logistic383 3).eval logistic383_repellingBounds.lower < 0 := by
  rw [eval_returnPoly, eval_iterPoly]
  change logistic383.eval (logistic383.eval (logistic383.eval (83 / 512))) - 83 / 512 < 0
  decide +kernel

private theorem logistic383_rep_hi :
    0 < (returnPoly logistic383 3).eval logistic383_repellingBounds.upper := by
  rw [eval_returnPoly, eval_iterPoly]
  change 0 < logistic383.eval (logistic383.eval (logistic383.eval (21 / 128))) - 21 / 128
  decide +kernel

private theorem logistic383_rep_min :
    ∀ d : Nat, 0 < d → d < 3 → ∀ x : Rational, logistic383_repellingBounds.Contains x →
      (iterPoly logistic383 d).eval x ≠ x := by
  intro d hd1 hd2 x hx hFix
  have hxI1 : (evaluate logistic383 logistic383_repellingBounds).Contains (logistic383.eval x) :=
    evaluate_contains logistic383 logistic383_repellingBounds hx
  have hI1Gt : logistic383_repellingBounds.upper <
      (evaluate logistic383 logistic383_repellingBounds).lower := by decide +kernel
  cases d with
  | zero => exact (Nat.lt_irrefl 0 hd1).elim
  | succ d' =>
      cases d' with
      | zero =>
          rw [eval_iterPoly] at hFix
          change logistic383.eval x = x at hFix
          rw [hFix] at hxI1
          exact lt_irrefl _ (lt_of_le_of_lt hx.2 (lt_of_lt_of_le hI1Gt hxI1.1))
      | succ d'' =>
          cases d'' with
          | zero =>
              rw [eval_iterPoly] at hFix
              change logistic383.eval (logistic383.eval x) = x at hFix
              have hxI2 := evaluate_contains logistic383
                (evaluate logistic383 logistic383_repellingBounds) hxI1
              have hI2Gt : logistic383_repellingBounds.upper <
                  (evaluate logistic383 (evaluate logistic383 logistic383_repellingBounds)).lower := by
                decide +kernel
              rw [hFix] at hxI2
              exact lt_irrefl _ (lt_of_le_of_lt hx.2 (lt_of_lt_of_le hI2Gt hxI2.1))
          | succ _ => exact (Nat.not_lt_of_ge (Nat.le_add_left 3 _) hd2).elim

private theorem logistic383_rep_deriv :
    ∀ x : Rational, logistic383_repellingBounds.Contains x →
      1 + (1 / 4 : Rational) ≤ (derivative (iterPoly logistic383 3)).eval x := by
  intro x hx
  change 1 + (1 / 4 : Rational) ≤ (derivative (iterPoly (logisticPoly (383 / 100)) 3)).eval x
  rw [eval_derivative_logistic_iter3]
  let dP : CoordinatePolynomial := DensePolynomial.mk [-2 * (383 / 100), 383 / 100]
  have hdP : ∀ u : Rational, dP.eval u = (383 / 100) * (1 - 2 * u) := fun u => by
    change ((0 : Rational) * u + -2 * (383 / 100)) * u + 383 / 100 = (383 / 100) * (1 - 2 * u)
    ring1
  let I0 := logistic383_repellingBounds
  let I1 := evaluate logistic383 I0
  let I2 := evaluate logistic383 I1
  have h1 : I1.Contains (logistic383.eval x) := evaluate_contains logistic383 I0 hx
  have h2 : I2.Contains (logistic383.eval (logistic383.eval x)) := evaluate_contains logistic383 I1 h1
  have hd0 := evaluate_contains dP I0 hx
  have hd1 := evaluate_contains dP I1 h1
  have hd2 := evaluate_contains dP I2 h2
  rw [hdP] at hd0 hd1 hd2
  let prod := Interval.Arithmetic.mul
    (Interval.Arithmetic.mul (evaluate dP I0) (evaluate dP I1)) (evaluate dP I2)
  have hProd : prod.Contains ((383 / 100) * (1 - 2 * x) *
      ((383 / 100) * (1 - 2 * logistic383.eval x)) *
      ((383 / 100) * (1 - 2 * logistic383.eval (logistic383.eval x)))) :=
    Interval.Arithmetic.mul_contains _ _
      (Interval.Arithmetic.mul_contains _ _ hd0 hd1) hd2
  have hLoBnd : 1 + (1 / 4 : Rational) ≤ prod.lower := by decide +kernel
  exact hLoBnd.trans hProd.1

/-- Certified repelling period-3 hyperbolic bracket for `logistic383` on `[83/512, 21/128]`
with margin `gamma = 1/4` and unique Sturm root count `cauchyIndex2 = 2`. -/
def logistic383_repelling3 : HyperbolicBracket logistic383 3 :=
  { orb :=
      { nPos := by decide
        bracket := logistic383_repellingBounds
        signChange := .up logistic383_rep_lo.le logistic383_rep_hi.le
        minimalPeriod := logistic383_rep_min }
    proper := rep_bounds_lt
    gamma := 1 / 4
    gammaPos := by decide
    kind := .posRepelling
    derivBound := logistic383_rep_deriv
    lowerNe := ne_of_lt logistic383_rep_lo
    upperNe := ne_of_gt logistic383_rep_hi }

/-- The attracting bracket uses `logistic383_attractingBounds`. -/
theorem logistic383_attracting3_bracket :
    logistic383_attracting3.orb.bracket = logistic383_attractingBounds := by
  unfold logistic383_attracting3; rfl

/-- The repelling bracket uses `logistic383_repellingBounds`. -/
theorem logistic383_repelling3_bracket :
    logistic383_repelling3.orb.bracket = logistic383_repellingBounds := by
  unfold logistic383_repelling3; rfl

/-- The attracting and repelling period-3 brackets at `r = 383 / 100` are strictly disjoint. -/
theorem logistic383_orbits_disjoint :
    logistic383_attracting3.orb.bracket.upper < logistic383_repelling3.orb.bracket.lower := by
  rw [logistic383_attracting3_bracket, logistic383_repelling3_bracket]
  change (5 / 32 : Rational) < 83 / 512
  apply rat_lt_of_scale (natCast_rat_pos (n := 512) (by decide))
  have h512 : (512 : Rational) ≠ 0 := ne_of_gt (natCast_rat_pos (n := 512) (by decide))
  have h32 : (32 : Rational) ≠ 0 := ne_of_gt (natCast_rat_pos (n := 32) (by decide))
  have hl : (5 / 32 : Rational) * (512 : Nat) = (80 : Nat) := by
    change (5 / 32 : Rational) * 512 = 80
    calc
      (5 / 32 : Rational) * 512 = ((5 / 32 : Rational) * 32) * 16 := by ring1
      _ = 5 * 16 := by rw [Fraction.Field.div_mul_cancel_of_ne _ _ h32]
      _ = 80 := by ring1
  have hr : (83 / 512 : Rational) * (512 : Nat) = (83 : Nat) := by
    change (83 / 512 : Rational) * 512 = 83; exact Fraction.Field.div_mul_cancel_of_ne _ _ h512
  rw [hl, hr]; exact natCast_rat_lt (by decide : 80 < 83)

private theorem logistic383_a_lt_b : (4 / 25 : Rational) < 103 / 200 := by
  apply rat_lt_of_scale (natCast_rat_pos (n := 200) (by decide))
  have h25 : (25 : Rational) ≠ 0 := ne_of_gt (natCast_rat_pos (n := 25) (by decide))
  have h200 : (200 : Rational) ≠ 0 := ne_of_gt (natCast_rat_pos (n := 200) (by decide))
  have hl : (4 / 25 : Rational) * (200 : Nat) = (32 : Nat) := by
    change (4 / 25 : Rational) * 200 = 32
    calc
      (4 / 25 : Rational) * 200 = ((4 / 25 : Rational) * 25) * 8 := by ring1
      _ = 4 * 8 := by rw [Fraction.Field.div_mul_cancel_of_ne _ _ h25]
      _ = 32 := by ring1
  have hr : (103 / 200 : Rational) * (200 : Nat) = (103 : Nat) := by
    change (103 / 200 : Rational) * 200 = 103
    exact Fraction.Field.div_mul_cancel_of_ne _ _ h200
  rw [hl, hr]
  exact natCast_rat_lt (by decide : 32 < 103)

private theorem logistic383_b_lt_c : (103 / 200 : Rational) < 1913 / 2000 := by
  apply rat_lt_of_scale (natCast_rat_pos (n := 2000) (by decide))
  have h200 : (200 : Rational) ≠ 0 := ne_of_gt (natCast_rat_pos (n := 200) (by decide))
  have h2000 : (2000 : Rational) ≠ 0 := ne_of_gt (natCast_rat_pos (n := 2000) (by decide))
  have hl : (103 / 200 : Rational) * (2000 : Nat) = (1030 : Nat) := by
    change (103 / 200 : Rational) * 2000 = 1030
    calc
      (103 / 200 : Rational) * 2000 = ((103 / 200 : Rational) * 200) * 10 := by ring1
      _ = 103 * 10 := by rw [Fraction.Field.div_mul_cancel_of_ne _ _ h200]
      _ = 1030 := by ring1
  have hr : (1913 / 2000 : Rational) * (2000 : Nat) = (1913 : Nat) := by
    change (1913 / 2000 : Rational) * 2000 = 1913
    exact Fraction.Field.div_mul_cancel_of_ne _ _ h2000
  rw [hl, hr]
  exact natCast_rat_lt (by decide : 1030 < 1913)

private theorem logistic383_fa_lt_b : logistic383.eval (4 / 25) < 103 / 200 := by
  change (logisticPoly (383 / 100)).eval (4 / 25) < 103 / 200
  rw [eval_logisticPoly]
  apply rat_lt_of_scale (natCast_rat_pos (n := 1000000) (by decide))
  have h100 : (100 : Rational) ≠ 0 := ne_of_gt (natCast_rat_pos (n := 100) (by decide))
  have h25 : (25 : Rational) ≠ 0 := ne_of_gt (natCast_rat_pos (n := 25) (by decide))
  have h200 : (200 : Rational) ≠ 0 := ne_of_gt (natCast_rat_pos (n := 200) (by decide))
  have hl : (383 / 100 : Rational) * (4 / 25) * (1 - 4 / 25) * (1000000 : Nat) = (514752 : Nat) := by
    change (383 / 100 : Rational) * (4 / 25) * (1 - 4 / 25) * 1000000 = 514752
    calc
      (383 / 100 : Rational) * (4 / 25) * (1 - 4 / 25) * 1000000
          = ((383 / 100 : Rational) * 100) * ((4 / 25 : Rational) * 25) *
              (25 - (4 / 25 : Rational) * 25) * 16 := by ring1
      _ = 383 * 4 * (25 - 4) * 16 := by
            rw [Fraction.Field.div_mul_cancel_of_ne _ _ h100,
              Fraction.Field.div_mul_cancel_of_ne _ _ h25]
      _ = 514752 := by ring1
  have hr : (103 / 200 : Rational) * (1000000 : Nat) = (515000 : Nat) := by
    change (103 / 200 : Rational) * 1000000 = 515000
    calc
      (103 / 200 : Rational) * 1000000 = ((103 / 200 : Rational) * 200) * 5000 := by ring1
      _ = 103 * 5000 := by rw [Fraction.Field.div_mul_cancel_of_ne _ _ h200]
      _ = 515000 := by ring1
  rw [hl, hr]
  exact natCast_rat_lt (by decide : 514752 < 515000)

private theorem logistic383_c_lt_fb : (1913 / 2000 : Rational) < logistic383.eval (103 / 200) := by
  change (1913 / 2000 : Rational) < (logisticPoly (383 / 100)).eval (103 / 200)
  rw [eval_logisticPoly]
  apply rat_lt_of_scale (natCast_rat_pos (n := 4000000) (by decide))
  have h100 : (100 : Rational) ≠ 0 := ne_of_gt (natCast_rat_pos (n := 100) (by decide))
  have h200 : (200 : Rational) ≠ 0 := ne_of_gt (natCast_rat_pos (n := 200) (by decide))
  have h2000 : (2000 : Rational) ≠ 0 := ne_of_gt (natCast_rat_pos (n := 2000) (by decide))
  have hl : (1913 / 2000 : Rational) * (4000000 : Nat) = (3826000 : Nat) := by
    change (1913 / 2000 : Rational) * 4000000 = 3826000
    calc
      (1913 / 2000 : Rational) * 4000000 = ((1913 / 2000 : Rational) * 2000) * 2000 := by ring1
      _ = 1913 * 2000 := by rw [Fraction.Field.div_mul_cancel_of_ne _ _ h2000]
      _ = 3826000 := by ring1
  have hr : (383 / 100 : Rational) * (103 / 200) * (1 - 103 / 200) * (4000000 : Nat) = (3826553 : Nat) := by
    change (383 / 100 : Rational) * (103 / 200) * (1 - 103 / 200) * 4000000 = 3826553
    calc
      (383 / 100 : Rational) * (103 / 200) * (1 - 103 / 200) * 4000000
          = ((383 / 100 : Rational) * 100) * ((103 / 200 : Rational) * 200) *
              (200 - (103 / 200 : Rational) * 200) := by ring1
      _ = 383 * 103 * (200 - 103) := by
            rw [Fraction.Field.div_mul_cancel_of_ne _ _ h100,
              Fraction.Field.div_mul_cancel_of_ne _ _ h200]
      _ = 3826553 := by ring1
  rw [hl, hr]
  exact natCast_rat_lt (by decide : 3826000 < 3826553)

private theorem logistic383_fc_lt_a : logistic383.eval (1913 / 2000) < 4 / 25 := by
  change (logisticPoly (383 / 100)).eval (1913 / 2000) < 4 / 25
  rw [eval_logisticPoly]
  apply rat_lt_of_scale (natCast_rat_pos (n := 400000000) (by decide))
  have h100 : (100 : Rational) ≠ 0 := ne_of_gt (natCast_rat_pos (n := 100) (by decide))
  have h25 : (25 : Rational) ≠ 0 := ne_of_gt (natCast_rat_pos (n := 25) (by decide))
  have h2000 : (2000 : Rational) ≠ 0 := ne_of_gt (natCast_rat_pos (n := 2000) (by decide))
  have hl : (383 / 100 : Rational) * (1913 / 2000) * (1 - 1913 / 2000) * (400000000 : Nat) =
      (63743073 : Nat) := by
    change (383 / 100 : Rational) * (1913 / 2000) * (1 - 1913 / 2000) * 400000000 = 63743073
    calc
      (383 / 100 : Rational) * (1913 / 2000) * (1 - 1913 / 2000) * 400000000
          = ((383 / 100 : Rational) * 100) * ((1913 / 2000 : Rational) * 2000) *
              (2000 - (1913 / 2000 : Rational) * 2000) := by ring1
      _ = 383 * 1913 * (2000 - 1913) := by
            rw [Fraction.Field.div_mul_cancel_of_ne _ _ h100,
              Fraction.Field.div_mul_cancel_of_ne _ _ h2000]
      _ = 63743073 := by ring1
  have hr : (4 / 25 : Rational) * (400000000 : Nat) = (64000000 : Nat) := by
    change (4 / 25 : Rational) * 400000000 = 64000000
    calc
      (4 / 25 : Rational) * 400000000 = ((4 / 25 : Rational) * 25) * 16000000 := by ring1
      _ = 4 * 16000000 := by rw [Fraction.Field.div_mul_cancel_of_ne _ _ h25]
      _ = 64000000 := by ring1
  rw [hl, hr]
  exact natCast_rat_lt (by decide : 63743073 < 64000000)

/-- Strict rational Fibonacci cover for `logistic383` via `(4/25, 103/200, 1913/2000)`. -/
def logistic383_strictFibCover : StrictRatFibonacciCover logistic383 :=
  StrictRatFibonacciCover.ofStrictThree (4 / 25) (103 / 200) (1913 / 2000)
    logistic383_a_lt_b logistic383_b_lt_c
    logistic383_fa_lt_b.le logistic383_c_lt_fb logistic383_fc_lt_a.le

/-- Weak rational three-cycle covering for `logistic383`. -/
def logistic383_threeCover : RatThreeCover logistic383 :=
  { a := 4 / 25, b := 103 / 200, c := 1913 / 2000
    hab := logistic383_a_lt_b
    hbc := logistic383_b_lt_c
    hPa := logistic383_fa_lt_b.le
    hPb := logistic383_c_lt_fb.le
    hPc := logistic383_fc_lt_a.le }

/-- Purely rational periodic-orbit brackets of EVERY period `n ≥ 1` at `r = 383 / 100`. -/
def logistic383_period (n : Nat) (hn : 0 < n) : RatPeriodicBracket logistic383 n :=
  periodThree_orbit logistic383_threeCover n hn

/-- Literal-rational `(k, δ)`-separated family of cardinality `fib (k + 2)` at `r = 383 / 100`. -/
def logistic383_separatedFamily (k : Nat) :
    RatSeparatedFamily logistic383 logistic383_strictFibCover.toFib.hull k
      logistic383_strictFibCover.toFib.gap :=
  fibonacciSeparatedFamily logistic383_strictFibCover.toFib k

/-- Exact Fibonacci count for `logistic383_separatedFamily k`. -/
theorem logistic383_separatedFamily_length (k : Nat) :
    (logistic383_separatedFamily k).points.length =
      Purelib.Dynamics.Interval.Entropy.fib (k + 2) :=
  fibonacciSeparatedFamily_length logistic383_strictFibCover.toFib k

/-- Computable rational cylinder stream at `r = 383 / 100`. -/
def logistic383_chaosStream :
    RatChaosStream logistic383 logistic383_strictFibCover.toFib.hull
      logistic383_strictFibCover.toFib.gap :=
  rationalChaosStream logistic383_strictFibCover

/-- Finite-horizon literal-rational Li–Yorke witnesses at `r = 383 / 100`. -/
def logistic383_finiteHorizonLiYorke (eps : Rational) (hEps : 0 < eps) (M : Nat)
    (avoided : List (AvoidedPeriodicBracket logistic383)) :
    FiniteHorizonLiYorke logistic383 logistic383_strictFibCover.toFib.hull
      logistic383_strictFibCover.toFib.gap eps M avoided :=
  finiteHorizonLiYorke logistic383_strictFibCover eps hEps M avoided

end Purelib.Dynamics.Rational.Discriminant

end
