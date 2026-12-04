module

public import Purelib.Approximation.Gaussian.Division.Prepared.Basic
public import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Approximation.Gaussian.Pi.Integral
public import Purelib.Approximation.Gaussian.Pi.Polygon
public import Purelib.Approximation.Rational.Pi.Polygon
public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Data.Gaussian.RationalEmbedding
public import Purelib.Data.Nat.Factorial.Basic
public import Purelib.Data.Rat.Fraction
public import Purelib.Geometry.Gaussian.UnitCircle.Polygon
public import Purelib.NumberTheory.Transcendence.TruncatedExpBounds
import Purelib.Algebra.FiniteSum.Prefix
import Purelib.Algebra.NatCast
import Purelib.Algebra.Ring.IntCast
import Purelib.Approximation.Gaussian.Equivalence.Sampling
import Purelib.Approximation.Gaussian.Exponential.Taylor.Basic
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Law.Arithmetic
import Purelib.Approximation.Gaussian.Pi.Comparison
import Purelib.Approximation.Gaussian.Process.Coherence.Sampling
import Purelib.Approximation.Gaussian.Process.Sampling
import Purelib.Approximation.Gaussian.Trigonometric.Euler
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Approximation.Rational.Pi.Endpoint
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Gaussian.Scale
import Purelib.Data.Int.Arithmetic
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Literal
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Rounding.Floor
import Purelib.NumberTheory.Transcendence.Hermite
import Purelib.NumberTheory.Transcendence.HermiteDivisibility
import Purelib.NumberTheory.Transcendence.PolynomialIntegralBound
import Purelib.NumberTheory.Transcendence.Preparation
import Purelib.Polynomial.Ascending.Gaussian.Affine
import Purelib.Polynomial.Ascending.Gaussian.Affine.Derivative
import Purelib.Polynomial.Ascending.Gaussian.Affine.Integral
import Purelib.Polynomial.Ascending.Gaussian.Antiderivative
import Purelib.Polynomial.Ascending.Gaussian.Arithmetic
import Purelib.Polynomial.Ascending.Gaussian.Basic
import Purelib.Polynomial.Ascending.Gaussian.Coefficient
import Purelib.Polynomial.Ascending.Gaussian.Derivative
import Purelib.Polynomial.Ascending.Gaussian.Evaluation
import Purelib.Polynomial.Ascending.Gaussian.Integral
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Quantitative irrationality of `π`

Proves an explicit positive rational squared lower bound `piIrrationalityMarginSq b > 0`
for `|π - a / b|²` directly on the repository's `Pi.Polygon` and `Pi.Integral`
coherent channels via Niven's symmetric polynomial, finite polynomial integration
by parts, alternating-pair sine positivity on `[0, 2]`, and the Euler identity bridge.
-/

namespace Purelib.NumberTheory.Transcendence.IrrationalityPi

open Purelib.Algebra
open Purelib.Algebra.FiniteSum
open Purelib.Algebra.Ring
open Purelib.Approximation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Division
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Exponential
open Purelib.Approximation.Gaussian.Exponential.Taylor.Basic (truncatedExp taylorTerm)
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Pi
open Purelib.Approximation.Gaussian.Sequence
open Purelib.Approximation.Gaussian.Trigonometric
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_antitone quarterRadius_eq_mul_pow)
open Purelib.Approximation.Rational.Geometric.Search (firstQuarterBelow firstQuarterBelow_ge firstQuarterBelow_accurate)
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.RationalEmbedding (realPoint realPoint_re realPoint_im)
open Purelib.Data.Nat.Factorial.Basic (factorial factorial_zero factorial_succ factorial_pos)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Gaussian
open Purelib.Integration
open Purelib.NumberTheory.Transcendence.Hermite
open Purelib.NumberTheory.Transcendence.HermiteDivisibility
open Purelib.NumberTheory.Transcendence.PolynomialIntegralBound
open Purelib.NumberTheory.Transcendence.Preparation
open Purelib.NumberTheory.Transcendence.TruncatedExpBounds
open Purelib.Polynomial.Ascending.Gaussian (CoefficientPolynomial)
open Purelib.Polynomial.Ascending.Gaussian

private def imagUnit : Canonical := ⟨0, 1⟩

private theorem imagUnit_sq : imagUnit * imagUnit = -1 := by decide +kernel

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
      have hpos : 1 ≤ 2 ^ n := Nat.pow_pos (by decide)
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

private theorem realPoint_add (x y : Rational) :
    realPoint (x + y) = realPoint x + realPoint y := by
  apply Basic.Canonical.ext
  · rfl
  · change (0 : Rational) = 0 + 0; ring1

private theorem realPoint_sub (x y : Rational) :
    realPoint (x - y) = realPoint x - realPoint y := by
  apply Basic.Canonical.ext
  · rfl
  · change (0 : Rational) = 0 - 0; ring1

private theorem realPoint_mul (x y : Rational) :
    realPoint (x * y) = realPoint x * realPoint y := by
  apply Basic.Canonical.ext
  · change x * y = x * y - 0 * 0; ring1
  · change (0 : Rational) = x * 0 + 0 * y; ring1

private theorem realPoint_neg (x : Rational) :
    realPoint (-x) = -realPoint x := by
  apply Basic.Canonical.ext
  · rfl
  · change (0 : Rational) = -0; ring1

private theorem realPoint_add_neg_one_mul (x y : Rational) :
    realPoint x + (-1 : Canonical) * realPoint y = realPoint (x - y) := by
  have hm1 : (-1 : Canonical) = realPoint (-1) := by decide +kernel
  rw [hm1, ← realPoint_mul, ← realPoint_add]
  congr 1
  ring1

private theorem realPoint_pow (x : Rational) :
    ∀ k : Nat, realPoint (x ^ k) = (realPoint x) ^ k
  | 0 => rfl
  | k + 1 => by rw [pow_succ, pow_succ, realPoint_mul, realPoint_pow x k]

private theorem realPoint_natCast :
    ∀ n : Nat, realPoint (n : Rational) = (n : Canonical)
  | 0 => rfl
  | n + 1 => by
      rw [NatCast.add, NatCast.add, realPoint_add, realPoint_natCast n]
      rfl

private theorem realPoint_intCast (z : Int) :
    realPoint (z : Rational) = (z : Canonical) := by
  cases z with
  | ofNat n => exact realPoint_natCast n
  | negSucc n =>
      change realPoint (-((n + 1 : Nat) : Rational)) = -((n + 1 : Nat) : Canonical)
      rw [realPoint_neg, realPoint_natCast]

private theorem normSq_realPoint_sub (x y : Rational) :
    normSq (realPoint x - realPoint y) = (x - y) ^ 2 := by
  rw [← realPoint_sub, RationalEmbedding.normSq_realPoint]

private theorem rational_eq_num_div_den (q : Rational) :
    q = (q.num : Rational) / (q.den : Rational) := by
  have hdenNe : (q.den : Rational) ≠ 0 := (natCast_pos q.den_pos).ne'
  apply Fraction.Field.mul_right_cancel_of_ne hdenNe
  have hraw : q * (q.den : Rational) = (q.num : Rational) := by
    apply Fraction.eq_of_cross
    change Fraction.Equivalent (Fraction.mul q (q.den : Rational)).toRaw ((q.num : Rational)).toRaw
    refine Fraction.equivalent_trans (Fraction.mul_equivalent q (q.den : Rational)) ?_
    rw [Fraction.Cast.natCast_eq_fromInt, Fraction.Cast.intCast_eq_fromInt]
    change q.num * (q.den : Int) * 1 = q.num * ((q.den * 1 : Nat) : Int)
    rw [Nat.mul_one, Purelib.Data.Int.Arithmetic.mul_one]
  rw [hraw, Fraction.Field.div_mul_cancel_of_ne (q.num : Rational) (q.den : Rational) hdenNe]

private theorem abs_bound_of_sq_le {x B : Rational} (hB : 0 ≤ B) (h : x ^ 2 ≤ B ^ 2) :
    -B ≤ x ∧ x ≤ B := by
  constructor
  · cases Basic.le_total (-B) x with
    | inl hle => exact hle
    | inr hgt =>
        by_cases heq : x = -B
        · rw [heq]
        · have hlt : x < -B := ⟨hgt, fun h1 => heq (Basic.le_antisymm _ _ hgt h1)⟩
          have hpos : B < -x := by
            have := Arithmetic.neg_lt_neg_direct hlt
            have hBB : -(-B) = B := by ring1
            rw [hBB] at this
            exact this
          have hsq : B ^ 2 < (-x) ^ 2 := by
            have hmul := Arithmetic.mul_lt_mul_of_pos_right_direct hpos (lt_of_le_of_lt hB hpos)
            have hmul2 := Arithmetic.mul_le_mul_of_nonneg_left_direct hpos.le hB
            have hlt2 := lt_of_le_of_lt hmul2 hmul
            have h1 : B * B = B ^ 2 := by ring1
            have h2 : (-x) * (-x) = (-x) ^ 2 := by ring1
            rw [h1, h2] at hlt2
            exact hlt2
          have hxsq : (-x) ^ 2 = x ^ 2 := by ring1
          rw [hxsq] at hsq
          exact False.elim ((not_le_of_gt hsq) h)
  · cases Basic.le_total x B with
    | inl hle => exact hle
    | inr hgt =>
        by_cases heq : x = B
        · rw [heq]
        · have hlt : B < x := ⟨hgt, fun h1 => heq (Basic.le_antisymm _ _ h1 hgt)⟩
          have hsq : B ^ 2 < x ^ 2 := by
            have hmul := Arithmetic.mul_lt_mul_of_pos_right_direct hlt (lt_of_le_of_lt hB hlt)
            have hmul2 := Arithmetic.mul_le_mul_of_nonneg_left_direct hlt.le hB
            have hlt2 := lt_of_le_of_lt hmul2 hmul
            have h1 : B * B = B ^ 2 := by ring1
            have h2 : x * x = x ^ 2 := by ring1
            rw [h1, h2] at hlt2
            exact hlt2
          exact False.elim ((not_le_of_gt hsq) h)

private theorem sq_le_of_abs_bound {x B : Rational} (hlo : -B ≤ x) (hhi : x ≤ B) :
    x ^ 2 ≤ B ^ 2 := by
  cases Basic.le_total (0 : Rational) x with
  | inl hx0 => exact Arithmetic.pow_le_pow_direct hx0 hhi 2
  | inr hx0 =>
      have hneg0 : 0 ≤ -x := by
        have := Arithmetic.neg_le_neg_direct hx0
        have h0 : -(0 : Rational) = 0 := by decide +kernel
        rw [h0] at this
        exact this
      have hnegLe : -x ≤ B := by
        have := Arithmetic.neg_le_neg_direct hlo
        have hBB : -(-B) = B := by ring1
        rw [hBB] at this
        exact this
      have hsq := Arithmetic.pow_le_pow_direct hneg0 hnegLe 2
      have hxsq : (-x) ^ 2 = x ^ 2 := by ring1
      rw [hxsq] at hsq
      exact hsq

private theorem add_le_add_left_rat {a b : Rational} (h : a ≤ b) (c : Rational) :
    c + a ≤ c + b :=
  Arithmetic.add_le_add_direct (Basic.le_refl c) h

private theorem add_nonneg_rat {a b : Rational} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ a + b := by
  have h := Arithmetic.add_le_add_direct ha hb
  have h0 : (0 : Rational) + 0 = 0 := by decide +kernel
  rw [h0] at h
  exact h

private theorem im_sq_le_normSq (z : Canonical) : z.im ^ 2 ≤ normSq z := by
  unfold Norm.Basic.normSq
  have hre : 0 ≤ z.re ^ 2 := Arithmetic.sq_nonneg_direct z.re
  have h := Arithmetic.add_le_add_right_direct hre (z.im ^ 2)
  have h1 : (0 : Rational) + z.im ^ 2 = z.im ^ 2 := by ring1
  rw [h1] at h
  exact h

private theorem re_sq_le_normSq (z : Canonical) : z.re ^ 2 ≤ normSq z := by
  unfold Norm.Basic.normSq
  have him : 0 ≤ z.im ^ 2 := Arithmetic.sq_nonneg_direct z.im
  have h := add_le_add_left_rat him (z.re ^ 2)
  have h1 : z.re ^ 2 + 0 = z.re ^ 2 := by ring1
  rw [h1] at h
  exact h

private theorem int_not_strictly_between_zero_one (z : Int)
    (h0 : (0 : Rational) < (z : Rational)) (h1 : (z : Rational) < 1) : False := by
  cases z with
  | ofNat n =>
      cases n with
      | zero => exact h0.2 (Basic.le_refl 0)
      | succ m =>
          have hge1 : (1 : Rational) ≤ ((m + 1 : Nat) : Rational) :=
            natCast_le (Nat.succ_le_succ (Nat.zero_le m))
          exact (not_le_of_gt h1) hge1
  | negSucc n =>
      have hpos : (0 : Rational) ≤ ((n + 1 : Nat) : Rational) :=
        (natCast_pos (Nat.zero_lt_succ n)).le
      have hneg : (Int.negSucc n : Rational) ≤ 0 := by
        change -((n + 1 : Nat) : Rational) ≤ 0
        have := Arithmetic.neg_le_neg_direct hpos
        have h00 : -(0 : Rational) = 0 := by decide +kernel
        rw [h00] at this
        exact this
      exact (not_le_of_gt h0) hneg

/-! ## Imaginary-part polynomial integral enclosure -/

private def imagPartPoly (p : CoefficientPolynomial) : CoefficientPolynomial :=
  ⟨p.coefficients.map (fun c => realPoint c.im)⟩

private theorem evalCoeffs_imagPart_re (x : Rational) :
    ∀ cs : List Canonical,
      (Evaluation.evalCoeffs (cs.map (fun c => realPoint c.im)) (realPoint x)).re =
        (Evaluation.evalCoeffs cs (realPoint x)).im ∧
      (Evaluation.evalCoeffs (cs.map (fun c => realPoint c.im)) (realPoint x)).im = 0
  | [] => ⟨rfl, rfl⟩
  | c :: rest => by
      have ih := evalCoeffs_imagPart_re x rest
      constructor
      · change c.im + (x * (Evaluation.evalCoeffs (rest.map (fun c => realPoint c.im)) (realPoint x)).re -
            0 * (Evaluation.evalCoeffs (rest.map (fun c => realPoint c.im)) (realPoint x)).im) =
          c.im + (x * (Evaluation.evalCoeffs rest (realPoint x)).im +
            0 * (Evaluation.evalCoeffs rest (realPoint x)).re)
        rw [ih.1, ih.2]
        ring1
      · change (0 : Rational) +
            (x * (Evaluation.evalCoeffs (rest.map (fun c => realPoint c.im)) (realPoint x)).im +
              0 * (Evaluation.evalCoeffs (rest.map (fun c => realPoint c.im)) (realPoint x)).re) = 0
        rw [ih.2]
        ring1

private theorem eval_imagPartPoly_re (p : CoefficientPolynomial) (x : Rational) :
    (Evaluation.eval (imagPartPoly p) (realPoint x)).re = (Evaluation.eval p (realPoint x)).im :=
  (evalCoeffs_imagPart_re x p.coefficients).1

private theorem eval_imagPartPoly_im (p : CoefficientPolynomial) (x : Rational) :
    (Evaluation.eval (imagPartPoly p) (realPoint x)).im = 0 :=
  (evalCoeffs_imagPart_re x p.coefficients).2

private theorem antiderivativeCoefficients_imagPart (n : Nat) :
    ∀ cs : List Canonical,
      Antiderivative.antiderivativeCoefficients n (cs.map (fun c => realPoint c.im)) =
        (Antiderivative.antiderivativeCoefficients n cs).map (fun c => realPoint c.im)
  | [] => rfl
  | c :: rest => by
      change (realPoint c.im / ((n + 1 : Nat) : Canonical)) ::
          Antiderivative.antiderivativeCoefficients (n + 1) (rest.map (fun c => realPoint c.im)) =
        realPoint (c / ((n + 1 : Nat) : Canonical)).im ::
          (Antiderivative.antiderivativeCoefficients (n + 1) rest).map (fun c => realPoint c.im)
      rw [antiderivativeCoefficients_imagPart (n + 1) rest]
      congr 1
      have hdivEq : ∀ z : Canonical,
          z / ((n + 1 : Nat) : Canonical) = z * realPoint (((n + 1 : Nat) : Rational)⁻¹) := by
        intro z
        have hpos := natCast_pos (Nat.zero_lt_succ n)
        have hne : ((n + 1 : Nat) : Canonical) ≠ 0 := by
          rw [← realPoint_natCast]
          intro h0
          exact hpos.ne' (congrArg Basic.Canonical.re h0)
        have hmul : ((n + 1 : Nat) : Canonical) * realPoint (((n + 1 : Nat) : Rational)⁻¹) = 1 := by
          rw [← realPoint_natCast, ← realPoint_mul, Fraction.Field.mul_inv_cancel _ hpos.ne']
          rfl
        have hdivMul : (z / ((n + 1 : Nat) : Canonical)) * ((n + 1 : Nat) : Canonical) = z := by
          change (z * ((n + 1 : Nat) : Canonical)⁻¹) * ((n + 1 : Nat) : Canonical) = z
          calc
            (z * ((n + 1 : Nat) : Canonical)⁻¹) * ((n + 1 : Nat) : Canonical)
                = z * (((n + 1 : Nat) : Canonical) * ((n + 1 : Nat) : Canonical)⁻¹) := by ring1
            _ = z * 1 := by rw [Basic.Canonical.mul_inv_cancel _ hne]
            _ = z := by ring1
        calc
          z / ((n + 1 : Nat) : Canonical)
              = (z / ((n + 1 : Nat) : Canonical)) * 1 := by ring1
          _ = (z / ((n + 1 : Nat) : Canonical)) *
                (((n + 1 : Nat) : Canonical) * realPoint (((n + 1 : Nat) : Rational)⁻¹)) := by
                rw [hmul]
          _ = ((z / ((n + 1 : Nat) : Canonical)) * ((n + 1 : Nat) : Canonical)) *
                realPoint (((n + 1 : Nat) : Rational)⁻¹) := by ring1
          _ = z * realPoint (((n + 1 : Nat) : Rational)⁻¹) := by rw [hdivMul]
      rw [hdivEq (realPoint c.im), hdivEq c]
      apply Basic.Canonical.ext
      · change c.im * ((n + 1 : Nat) : Rational)⁻¹ - 0 * 0 =
          c.re * 0 + c.im * ((n + 1 : Nat) : Rational)⁻¹
        ring1
      · change c.im * 0 + 0 * ((n + 1 : Nat) : Rational)⁻¹ = 0
        ring1

private theorem definiteIntegral_im_eq_imagPartPoly_re (p : CoefficientPolynomial) (a b : Rational) :
    (Integral.definiteIntegral p (realPoint a) (realPoint b)).im =
      (Integral.definiteIntegral (imagPartPoly p) (realPoint a) (realPoint b)).re := by
  unfold Integral.definiteIntegral Antiderivative.antiderivative
  have hcons : ∀ cs : List Canonical,
      (0 : Canonical) :: (Antiderivative.antiderivativeCoefficients 0 cs).map (fun c => realPoint c.im) =
        ((0 : Canonical) :: Antiderivative.antiderivativeCoefficients 0 cs).map (fun c => realPoint c.im) := by
    intro cs
    rfl
  change (Evaluation.evalCoeffs (0 :: Antiderivative.antiderivativeCoefficients 0 p.coefficients)
        (realPoint b)).im -
      (Evaluation.evalCoeffs (0 :: Antiderivative.antiderivativeCoefficients 0 p.coefficients)
        (realPoint a)).im =
    (Evaluation.evalCoeffs
        (0 :: Antiderivative.antiderivativeCoefficients 0 (p.coefficients.map (fun c => realPoint c.im)))
        (realPoint b)).re -
      (Evaluation.evalCoeffs
        (0 :: Antiderivative.antiderivativeCoefficients 0 (p.coefficients.map (fun c => realPoint c.im)))
        (realPoint a)).re
  rw [antiderivativeCoefficients_imagPart 0 p.coefficients, hcons,
    (evalCoeffs_imagPart_re b _).1, (evalCoeffs_imagPart_re a _).1]

private theorem definiteIntegral_im_bounds (p : CoefficientPolynomial) {a b L U : Rational}
    (hab : a ≤ b)
    (hbound : ∀ t : Rational, a ≤ t → t ≤ b →
      L ≤ (Evaluation.eval p (realPoint t)).im ∧ (Evaluation.eval p (realPoint t)).im ≤ U) :
    (b - a) * L ≤ (Integral.definiteIntegral p (realPoint a) (realPoint b)).im ∧
      (Integral.definiteIntegral p (realPoint a) (realPoint b)).im ≤ (b - a) * U := by
  rw [definiteIntegral_im_eq_imagPartPoly_re]
  have hba0 : 0 ≤ b - a := Arithmetic.sub_nonneg_direct hab
  have hLU : L ≤ U := by
    have ha := hbound a (Basic.le_refl a) hab
    exact ha.1.trans ha.2
  let q := Affine.affine (imagPartPoly p) (realPoint a) (realPoint (b - a))
  have haff := Affine.Integral.definiteIntegral_affine (imagPartPoly p) (realPoint a) (realPoint (b - a)) 0 1
  have hstart : realPoint a + realPoint (b - a) * 0 = realPoint a := by ring1
  have hfin : realPoint a + realPoint (b - a) * 1 = realPoint b := by
    rw [Basic.mul_one, ← realPoint_add]
    congr 1
    ring1
  rw [hstart, hfin] at haff
  have hreEq : (Integral.definiteIntegral (imagPartPoly p) (realPoint a) (realPoint b)).re =
      (b - a) * (Integral.definiteIntegral q 0 1).re := by
    rw [← haff]
    change (b - a) * (Integral.definiteIntegral q 0 1).re -
        0 * (Integral.definiteIntegral q 0 1).im =
      (b - a) * (Integral.definiteIntegral q 0 1).re
    ring1
  let mid : Rational := (L + U) / 2
  let rad : Rational := (U - L) / 2
  have hrad0 : 0 ≤ rad :=
    Field.div_nonneg_direct (Arithmetic.sub_nonneg_direct hLU) (by decide +kernel)
  let shifted := Arithmetic.add q (Basic.constant (-realPoint mid))
  have hshiftBound : normSq (Integral.definiteIntegral shifted 0 1) ≤ rad * rad := by
    apply definiteIntegral_normSq_le_of_unit_bound shifted rad hrad0
    intro u hu0 hu1
    let t : Rational := a + (b - a) * u
    have hta : a ≤ t := by
      have h0 : 0 ≤ (b - a) * u := Arithmetic.mul_nonneg_direct hba0 hu0
      have h1 := add_le_add_left_rat h0 a
      have h2 : a + 0 = a := by ring1
      rw [h2] at h1
      exact h1
    have htb : t ≤ b := by
      have hmul := Arithmetic.mul_le_mul_of_nonneg_left_direct hu1 hba0
      have h1 := add_le_add_left_rat hmul a
      have h2 : a + (b - a) * 1 = b := by ring1
      rw [h2] at h1
      exact h1
    have ht := hbound t hta htb
    have hevalQ : Evaluation.eval q (realPoint u) =
        Evaluation.eval (imagPartPoly p) (realPoint t) := by
      dsimp only [q]
      rw [Affine.eval_affine, ← realPoint_mul, ← realPoint_add]
    have hevalS : Evaluation.eval shifted (realPoint u) =
        Evaluation.eval (imagPartPoly p) (realPoint t) - realPoint mid := by
      dsimp only [shifted]
      rw [Evaluation.eval_add, Evaluation.eval_constant, hevalQ]
      ring1
    rw [hevalS]
    have him0 : (Evaluation.eval (imagPartPoly p) (realPoint t) - realPoint mid).im = 0 := by
      change (Evaluation.eval (imagPartPoly p) (realPoint t)).im - 0 = 0
      rw [eval_imagPartPoly_im]
      ring1
    have hreVal : (Evaluation.eval (imagPartPoly p) (realPoint t) - realPoint mid).re =
        (Evaluation.eval p (realPoint t)).im - mid := by
      change (Evaluation.eval (imagPartPoly p) (realPoint t)).re - mid = _
      rw [eval_imagPartPoly_re]
    have hnorm : normSq (Evaluation.eval (imagPartPoly p) (realPoint t) - realPoint mid) =
        ((Evaluation.eval p (realPoint t)).im - mid) ^ 2 := by
      unfold Norm.Basic.normSq
      rw [hreVal, him0]
      ring1
    rw [hnorm]
    have hlo : -rad ≤ (Evaluation.eval p (realPoint t)).im - mid := by
      have hsub := Arithmetic.sub_le_sub_right_direct ht.1 mid
      have halg : L - mid = -rad := by
        dsimp only [mid, rad]
        rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
        have h2 : (2 : Rational) * (2 : Rational)⁻¹ = 1 := Fraction.Field.mul_inv_cancel 2 (by decide +kernel)
        calc
          L - (L + U) * (2 : Rational)⁻¹
              = (2 * (2 : Rational)⁻¹) * L - (L + U) * (2 : Rational)⁻¹ := by rw [h2]; ring1
          _ = -((U - L) * (2 : Rational)⁻¹) := by ring1
      rw [halg] at hsub
      exact hsub
    have hhi : (Evaluation.eval p (realPoint t)).im - mid ≤ rad := by
      have hsub := Arithmetic.sub_le_sub_right_direct ht.2 mid
      have halg : U - mid = rad := by
        dsimp only [mid, rad]
        rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
        have h2 : (2 : Rational) * (2 : Rational)⁻¹ = 1 := Fraction.Field.mul_inv_cancel 2 (by decide +kernel)
        calc
          U - (L + U) * (2 : Rational)⁻¹
              = (2 * (2 : Rational)⁻¹) * U - (L + U) * (2 : Rational)⁻¹ := by rw [h2]; ring1
          _ = (U - L) * (2 : Rational)⁻¹ := by ring1
      rw [halg] at hsub
      exact hsub
    have hsq := sq_le_of_abs_bound hlo hhi
    have hr : rad ^ 2 = rad * rad := by ring1
    rw [← hr]
    exact hsq
  have hshiftInt : (Integral.definiteIntegral shifted 0 1).re =
      (Integral.definiteIntegral q 0 1).re - mid := by
    dsimp only [shifted]
    rw [Integral.definiteIntegral_add, Integral.definiteIntegral_constant]
    have h1 : (-realPoint mid) * ((1 : Canonical) - 0) = -realPoint mid := by ring1
    rw [h1]
    change (Integral.definiteIntegral q 0 1).re + (-mid) = (Integral.definiteIntegral q 0 1).re - mid
    ring1
  have hreSq : ((Integral.definiteIntegral q 0 1).re - mid) ^ 2 ≤ rad ^ 2 := by
    rw [← hshiftInt]
    have h1 := (re_sq_le_normSq _).trans hshiftBound
    have hr : rad * rad = rad ^ 2 := by ring1
    rw [hr] at h1
    exact h1
  have habs := abs_bound_of_sq_le hrad0 hreSq
  have h2inv : (2 : Rational) * (2 : Rational)⁻¹ = 1 := Fraction.Field.mul_inv_cancel 2 (by decide +kernel)
  have hqLo : L ≤ (Integral.definiteIntegral q 0 1).re := by
    have hadd := Arithmetic.add_le_add_right_direct habs.1 mid
    have halgL : -rad + mid = L := by
      dsimp only [mid, rad]
      rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
      calc
        -((U - L) * (2 : Rational)⁻¹) + (L + U) * (2 : Rational)⁻¹
            = (2 * (2 : Rational)⁻¹) * L := by ring1
        _ = L := by rw [h2inv]; ring1
    have halgR : (Integral.definiteIntegral q 0 1).re - mid + mid = (Integral.definiteIntegral q 0 1).re := by ring1
    rw [halgL, halgR] at hadd
    exact hadd
  have hqHi : (Integral.definiteIntegral q 0 1).re ≤ U := by
    have hadd := Arithmetic.add_le_add_right_direct habs.2 mid
    have halgU : rad + mid = U := by
      dsimp only [mid, rad]
      rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
      calc
        (U - L) * (2 : Rational)⁻¹ + (L + U) * (2 : Rational)⁻¹
            = (2 * (2 : Rational)⁻¹) * U := by ring1
        _ = U := by rw [h2inv]; ring1
    have halgL : (Integral.definiteIntegral q 0 1).re - mid + mid = (Integral.definiteIntegral q 0 1).re := by ring1
    rw [halgL, halgU] at hadd
    exact hadd
  rw [hreEq]
  exact ⟨Arithmetic.mul_le_mul_of_nonneg_left_direct hqLo hba0,
    Arithmetic.mul_le_mul_of_nonneg_left_direct hqHi hba0⟩

/-! ## Coefficientwise affine multiplication and iterated derivative symmetry -/

private theorem prefixSum_eq_zero :
    ∀ (n : Nat) (f : Nat → Canonical), (∀ i, i < n → f i = 0) → Prefix.prefixSum n f = 0
  | 0, _, _ => rfl
  | n + 1, f, hf => by
      rw [Prefix.prefixSum_succ, hf 0 (Nat.zero_lt_succ n),
        prefixSum_eq_zero n (fun i => f (i + 1)) (fun i hi => hf (i + 1) (Nat.succ_lt_succ hi))]
      ring1

private theorem prefixSum_scale_left (c : Canonical) :
    ∀ (n : Nat) (f : Nat → Canonical),
      Prefix.prefixSum n (fun i => c * f i) = c * Prefix.prefixSum n f
  | 0, _ => by change (0 : Canonical) = c * 0; ring1
  | n + 1, f => by
      rw [Prefix.prefixSum_succ, Prefix.prefixSum_succ,
        prefixSum_scale_left c n (fun i => f (i + 1))]
      ring1

private theorem coefficient_mul_congr {p1 p2 q1 q2 : CoefficientPolynomial}
    (hp : Coefficient.CoefficientwiseEqual p1 p2)
    (hq : Coefficient.CoefficientwiseEqual q1 q2) :
    Coefficient.CoefficientwiseEqual (Arithmetic.mul p1 q1) (Arithmetic.mul p2 q2) := by
  intro d
  rw [Arithmetic.coefficient_mul, Arithmetic.coefficient_mul]
  apply Prefix.prefixSum_congr
  intro i _
  rw [hp i, hq (d - i)]

private theorem coefficient_mul_scale_left (c : Canonical) (p q : CoefficientPolynomial) :
    Coefficient.CoefficientwiseEqual (Arithmetic.mul (Arithmetic.scale c p) q)
      (Arithmetic.scale c (Arithmetic.mul p q)) := by
  intro d
  rw [Arithmetic.coefficient_mul, Arithmetic.coefficient_scale, Arithmetic.coefficient_mul]
  have h1 : Prefix.prefixSum (d + 1)
      (fun i => Coefficient.coefficient (Arithmetic.scale c p) i * Coefficient.coefficient q (d - i)) =
      Prefix.prefixSum (d + 1)
        (fun i => c * (Coefficient.coefficient p i * Coefficient.coefficient q (d - i))) := by
    apply Prefix.prefixSum_congr
    intro i _
    rw [Arithmetic.coefficient_scale]
    ring1
  rw [h1, prefixSum_scale_left]

private theorem coefficient_mul_constant_left (c : Canonical) (q : CoefficientPolynomial) :
    Coefficient.CoefficientwiseEqual (Arithmetic.mul (Basic.constant c) q) (Arithmetic.scale c q) := by
  intro d
  rw [Arithmetic.coefficient_mul, Prefix.prefixSum_succ, Arithmetic.coefficient_scale]
  have htail : Prefix.prefixSum d (fun j =>
      Coefficient.coefficient (Basic.constant c) (j + 1) * Coefficient.coefficient q (d - (j + 1))) = 0 := by
    apply prefixSum_eq_zero
    intro j _
    change (0 : Canonical) * _ = 0
    ring1
  rw [htail]
  change c * Coefficient.coefficient q d + 0 = c * Coefficient.coefficient q d
  ring1

private theorem coefficient_mul_shift_left (p q : CoefficientPolynomial) :
    Coefficient.CoefficientwiseEqual (Arithmetic.mul (Arithmetic.shift p) q)
      (Arithmetic.shift (Arithmetic.mul p q)) := by
  intro d
  cases d with
  | zero =>
      rw [Arithmetic.coefficient_mul, Prefix.prefixSum_succ, Arithmetic.coefficient_shift_zero]
      change (0 : Canonical) * Coefficient.coefficient q 0 + 0 = 0
      ring1
  | succ d =>
      rw [Arithmetic.coefficient_mul, Prefix.prefixSum_succ, Arithmetic.coefficient_shift_succ,
        Arithmetic.coefficient_mul]
      change (0 : Canonical) * Coefficient.coefficient q (d + 1) +
          Prefix.prefixSum (d + 1) (fun j =>
            Coefficient.coefficient (Arithmetic.shift p) (j + 1) *
              Coefficient.coefficient q (d + 1 - (j + 1))) =
        Prefix.prefixSum (d + 1) (fun j => Coefficient.coefficient p j * Coefficient.coefficient q (d - j))
      have hcongr : Prefix.prefixSum (d + 1) (fun j =>
          Coefficient.coefficient (Arithmetic.shift p) (j + 1) *
            Coefficient.coefficient q (d + 1 - (j + 1))) =
          Prefix.prefixSum (d + 1) (fun j => Coefficient.coefficient p j * Coefficient.coefficient q (d - j)) := by
        apply Prefix.prefixSum_congr
        intro j _
        rw [Arithmetic.coefficient_shift_succ]
        have hsub : d + 1 - (j + 1) = d - j := by omega0
        rw [hsub]
      rw [hcongr]
      ring1

private theorem affineMul_mul (offset slope : Canonical) (p q : CoefficientPolynomial) :
    Coefficient.CoefficientwiseEqual
      (Affine.affineMul offset slope (Arithmetic.mul p q))
      (Arithmetic.mul (Affine.affineMul offset slope p) q) := by
  intro d
  unfold Affine.affineMul
  rw [Arithmetic.coefficient_mul_add_left,
    coefficient_mul_scale_left offset p q d,
    coefficient_mul_shift_left (Arithmetic.scale slope p) q d,
    Arithmetic.coefficient_add]
  cases d with
  | zero =>
      rw [Arithmetic.coefficient_shift_zero, Arithmetic.coefficient_shift_zero]
  | succ d =>
      rw [Arithmetic.coefficient_shift_succ, Arithmetic.coefficient_shift_succ,
        coefficient_mul_scale_left slope p q d]

private theorem affineCoefficients_scale (offset slope c : Canonical) :
    ∀ cs : List Canonical,
      Coefficient.CoefficientwiseEqual
        (Affine.affineCoefficients offset slope (cs.map (c * ·)))
        (Arithmetic.scale c (Affine.affineCoefficients offset slope cs))
  | [] => by
      intro d
      change (0 : Canonical) = Coefficient.coefficient (Arithmetic.scale c Basic.zero) d
      rw [Arithmetic.coefficient_scale]
      change (0 : Canonical) = c * 0
      ring1
  | a :: rest => by
      intro d
      change Coefficient.coefficient
        (Arithmetic.add (Basic.constant (c * a))
          (Affine.affineMul offset slope (Affine.affineCoefficients offset slope (rest.map (c * ·))))) d =
        Coefficient.coefficient
          (Arithmetic.scale c (Arithmetic.add (Basic.constant a)
            (Affine.affineMul offset slope (Affine.affineCoefficients offset slope rest)))) d
      have ih := affineCoefficients_scale offset slope c rest
      have hmul := Affine.coefficientwise_affineMul offset slope ih
      have hsc := Affine.affineMul_scale offset slope c (Affine.affineCoefficients offset slope rest)
      rw [Arithmetic.coefficient_add, hmul d, hsc d, Arithmetic.coefficient_scale,
        Arithmetic.coefficient_scale, Arithmetic.coefficient_add]
      cases d with
      | zero =>
          change c * a + c * _ = c * (a + _)
          ring1
      | succ d =>
          change (0 : Canonical) + c * _ = c * (0 + _)
          ring1

private theorem affine_scale (p : CoefficientPolynomial) (offset slope c : Canonical) :
    Coefficient.CoefficientwiseEqual
      (Affine.affine (Arithmetic.scale c p) offset slope)
      (Arithmetic.scale c (Affine.affine p offset slope)) :=
  affineCoefficients_scale offset slope c p.coefficients

private theorem affine_shift (p : CoefficientPolynomial) (offset slope : Canonical) :
    Coefficient.CoefficientwiseEqual
      (Affine.affine (Arithmetic.shift p) offset slope)
      (Affine.affineMul offset slope (Affine.affine p offset slope)) := by
  intro d
  change Coefficient.coefficient
    (Arithmetic.add (Basic.constant 0) (Affine.affineMul offset slope (Affine.affine p offset slope))) d = _
  rw [Arithmetic.coefficient_add]
  cases d with
  | zero => change (0 : Canonical) + _ = _; ring1
  | succ _ => change (0 : Canonical) + _ = _; ring1

private theorem affine_mul (p q : CoefficientPolynomial) (offset slope : Canonical) :
    Coefficient.CoefficientwiseEqual
      (Affine.affine (Arithmetic.mul p q) offset slope)
      (Arithmetic.mul (Affine.affine p offset slope) (Affine.affine q offset slope)) := by
  cases p with
  | mk cs =>
      induction cs with
      | nil =>
          intro d
          change (0 : Canonical) = Coefficient.coefficient (Arithmetic.mul Basic.zero _) d
          rfl
      | cons c rest ih =>
          intro d
          have hmulCons : Coefficient.CoefficientwiseEqual
              (Arithmetic.mul ⟨c :: rest⟩ q)
              (Arithmetic.add (Arithmetic.scale c q) (Arithmetic.shift (Arithmetic.mul ⟨rest⟩ q))) := by
            intro j
            change Coefficient.coefficient
              (Arithmetic.add (Arithmetic.scale c q) (Arithmetic.shift (Arithmetic.mul ⟨rest⟩ q))) j = _
            rfl
          have haffL : Coefficient.CoefficientwiseEqual
              (Affine.affine (Arithmetic.mul ⟨c :: rest⟩ q) offset slope)
              (Affine.affine (Arithmetic.add (Arithmetic.scale c q)
                (Arithmetic.shift (Arithmetic.mul ⟨rest⟩ q))) offset slope) := fun _ => by
            rfl
          rw [haffL d, Affine.affine_add _ _ offset slope d, Arithmetic.coefficient_add,
            affine_scale q offset slope c d, affine_shift (Arithmetic.mul ⟨rest⟩ q) offset slope d,
            Affine.coefficientwise_affineMul offset slope ih d,
            affineMul_mul offset slope (Affine.affine ⟨rest⟩ offset slope) (Affine.affine q offset slope) d]
          change Coefficient.coefficient (Arithmetic.scale c (Affine.affine q offset slope)) d +
              Coefficient.coefficient
                (Arithmetic.mul (Affine.affineMul offset slope (Affine.affine ⟨rest⟩ offset slope))
                  (Affine.affine q offset slope)) d =
            Coefficient.coefficient
              (Arithmetic.mul
                (Arithmetic.add (Basic.constant c)
                  (Affine.affineMul offset slope (Affine.affine ⟨rest⟩ offset slope)))
                (Affine.affine q offset slope)) d
          rw [Arithmetic.coefficient_mul_add_left,
            coefficient_mul_constant_left c (Affine.affine q offset slope) d]

private theorem affine_polyPowG (p : CoefficientPolynomial) (offset slope : Canonical)
    (hp : Coefficient.CoefficientwiseEqual (Affine.affine p offset slope) p) :
    ∀ n : Nat, Coefficient.CoefficientwiseEqual (Affine.affine (polyPowG p n) offset slope) (polyPowG p n)
  | 0 => by
      intro d
      change Coefficient.coefficient
        (Arithmetic.add (Basic.constant 1) (Affine.affineMul offset slope Basic.zero)) d =
        Coefficient.coefficient (Basic.constant 1) d
      rw [Arithmetic.coefficient_add]
      cases d with
      | zero =>
          rw [Affine.coefficient_affineMul_zero]
          change (1 : Canonical) + offset * 0 = 1
          ring1
      | succ d =>
          rw [Affine.coefficient_affineMul_succ]
          change (0 : Canonical) + (offset * 0 + slope * 0) = 0
          ring1
  | n + 1 => by
      intro d
      change Coefficient.coefficient (Affine.affine (Arithmetic.mul (polyPowG p n) p) offset slope) d =
        Coefficient.coefficient (Arithmetic.mul (polyPowG p n) p) d
      rw [affine_mul (polyPowG p n) p offset slope d,
        coefficient_mul_congr (affine_polyPowG p offset slope hp n) hp d]

private theorem derivative_congr {p q : CoefficientPolynomial}
    (h : Coefficient.CoefficientwiseEqual p q) :
    Coefficient.CoefficientwiseEqual (Derivative.derivative p) (Derivative.derivative q) := by
  intro d
  rw [Derivative.coefficient_derivative, Derivative.coefficient_derivative, h (d + 1)]

private theorem iterDerivG_congr {p q : CoefficientPolynomial}
    (h : Coefficient.CoefficientwiseEqual p q) :
    ∀ k : Nat, Coefficient.CoefficientwiseEqual (iterDerivG k p) (iterDerivG k q)
  | 0 => h
  | k + 1 => derivative_congr (iterDerivG_congr h k)

private theorem iterDerivG_scale (c : Canonical) (p : CoefficientPolynomial) :
    ∀ k : Nat, Coefficient.CoefficientwiseEqual (iterDerivG k (Arithmetic.scale c p))
      (Arithmetic.scale c (iterDerivG k p))
  | 0 => fun _ => rfl
  | k + 1 => by
      intro d
      have ih := iterDerivG_scale c p k
      change Coefficient.coefficient (Derivative.derivative (iterDerivG k (Arithmetic.scale c p))) d =
        Coefficient.coefficient (Arithmetic.scale c (Derivative.derivative (iterDerivG k p))) d
      rw [derivative_congr ih d, Derivative.derivative_scale]

private theorem iterDerivG_affine_neg_one (p : CoefficientPolynomial) (r : Canonical) :
    ∀ k : Nat,
      Coefficient.CoefficientwiseEqual
        (iterDerivG k (Affine.affine p r (-1)))
        (Arithmetic.scale ((-1 : Canonical) ^ k) (Affine.affine (iterDerivG k p) r (-1)))
  | 0 => by
      intro d
      rw [pow_zero, Arithmetic.coefficient_scale]
      change Coefficient.coefficient (Affine.affine p r (-1)) d =
        1 * Coefficient.coefficient (Affine.affine p r (-1)) d
      ring1
  | k + 1 => by
      intro d
      have ih := iterDerivG_affine_neg_one p r k
      change Coefficient.coefficient (Derivative.derivative (iterDerivG k (Affine.affine p r (-1)))) d =
        Coefficient.coefficient
          (Arithmetic.scale ((-1 : Canonical) ^ (k + 1))
            (Affine.affine (Derivative.derivative (iterDerivG k p)) r (-1))) d
      rw [derivative_congr ih d, Derivative.derivative_scale,
        Arithmetic.coefficient_scale,
        Affine.Derivative.derivative_affine (iterDerivG k p) r (-1) d,
        Arithmetic.coefficient_scale, Arithmetic.coefficient_scale, pow_succ]
      ring1

private theorem eval_of_coefficientwise {p q : CoefficientPolynomial}
    (h : Coefficient.CoefficientwiseEqual p q) (x : Canonical) :
    Evaluation.eval p x = Evaluation.eval q x :=
  Evaluation.eval_eq_of_coefficientwise h x

/-! ## Alternating-pair sine positivity on `[0, 2]` -/

private theorem taylorTerm_neg_I_im (u : Rational) :
    ∀ k : Nat, (taylorTerm (-imagUnit * realPoint u) k).im =
      -(taylorTerm (imagUnit * realPoint u) k).im ∧
      (taylorTerm (-imagUnit * realPoint u) k).re =
      (taylorTerm (imagUnit * realPoint u) k).re := by
  have hpow : ∀ k : Nat,
      ((-imagUnit * realPoint u) ^ k).im = -((imagUnit * realPoint u) ^ k).im ∧
      ((-imagUnit * realPoint u) ^ k).re = ((imagUnit * realPoint u) ^ k).re := by
    intro k
    induction k with
    | zero =>
        rw [pow_zero, pow_zero]
        exact ⟨by decide +kernel, rfl⟩
    | succ k ih =>
        rw [pow_succ, pow_succ]
        have hIuRe : (imagUnit * realPoint u).re = 0 := by
          change (0 : Rational) * u - 1 * 0 = 0; ring1
        have hIuIm : (imagUnit * realPoint u).im = u := by
          change (0 : Rational) * 0 + 1 * u = u; ring1
        have hmIuRe : (-imagUnit * realPoint u).re = 0 := by
          change (-0 : Rational) * u - (-1) * 0 = 0; ring1
        have hmIuIm : (-imagUnit * realPoint u).im = -u := by
          change (-0 : Rational) * 0 + (-1) * u = -u; ring1
        constructor
        · change ((-imagUnit * realPoint u) ^ k).re * (-imagUnit * realPoint u).im +
              ((-imagUnit * realPoint u) ^ k).im * (-imagUnit * realPoint u).re =
            -(((imagUnit * realPoint u) ^ k).re * (imagUnit * realPoint u).im +
              ((imagUnit * realPoint u) ^ k).im * (imagUnit * realPoint u).re)
          rw [ih.1, ih.2, hIuRe, hIuIm, hmIuRe, hmIuIm]
          ring1
        · change ((-imagUnit * realPoint u) ^ k).re * (-imagUnit * realPoint u).re -
              ((-imagUnit * realPoint u) ^ k).im * (-imagUnit * realPoint u).im =
            ((imagUnit * realPoint u) ^ k).re * (imagUnit * realPoint u).re -
              ((imagUnit * realPoint u) ^ k).im * (imagUnit * realPoint u).im
          rw [ih.1, ih.2, hIuRe, hIuIm, hmIuRe, hmIuIm]
          ring1
  intro k
  unfold taylorTerm
  constructor
  · change (1 / (factorial k : Rational)) * ((-imagUnit * realPoint u) ^ k).im =
      -((1 / (factorial k : Rational)) * ((imagUnit * realPoint u) ^ k).im)
    rw [(hpow k).1]
    ring1
  · change (1 / (factorial k : Rational)) * ((-imagUnit * realPoint u) ^ k).re =
      (1 / (factorial k : Rational)) * ((imagUnit * realPoint u) ^ k).re
    rw [(hpow k).2]

private theorem truncatedExp_neg_I_im (u : Rational) :
    ∀ N : Nat, (truncatedExp (-imagUnit * realPoint u) N).im =
      -(truncatedExp (imagUnit * realPoint u) N).im
  | 0 => by
      rw [Taylor.Basic.truncatedExp_zero, Taylor.Basic.truncatedExp_zero]
      decide +kernel
  | N + 1 => by
      rw [Taylor.Basic.truncatedExp_succ, Taylor.Basic.truncatedExp_succ]
      change (truncatedExp (-imagUnit * realPoint u) N).im +
          (taylorTerm (-imagUnit * realPoint u) (N + 1)).im =
        -((truncatedExp (imagUnit * realPoint u) N).im +
          (taylorTerm (imagUnit * realPoint u) (N + 1)).im)
      rw [truncatedExp_neg_I_im u N, (taylorTerm_neg_I_im u (N + 1)).1]
      ring1

private theorem imagUnit_pow_four (j : Nat) : imagUnit ^ (4 * j) = 1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
      have hidx : 4 * (j + 1) = 4 * j + 4 := by omega0
      rw [hidx, pow_succ, pow_succ, pow_succ, pow_succ, ih]
      decide +kernel

private theorem imagUnit_mul_real_pow (u : Rational) :
    ∀ k : Nat, (imagUnit * realPoint u) ^ k = imagUnit ^ k * realPoint (u ^ k)
  | 0 => by rw [pow_zero, pow_zero, pow_zero]; decide +kernel
  | k + 1 => by
      rw [pow_succ, pow_succ, pow_succ, imagUnit_mul_real_pow u k, realPoint_mul]
      ring1

private theorem truncatedExp_I_four_block_im (u : Rational) (j : Nat) :
    (truncatedExp (imagUnit * realPoint u) (4 * j + 4)).im =
      (truncatedExp (imagUnit * realPoint u) (4 * j + 3)).im ∧
    (truncatedExp (imagUnit * realPoint u) (4 * j + 3)).im =
      (truncatedExp (imagUnit * realPoint u) (4 * j)).im +
        (u ^ (4 * j + 1) / (factorial (4 * j + 1) : Rational) -
          u ^ (4 * j + 3) / (factorial (4 * j + 3) : Rational)) := by
  have h1 : (taylorTerm (imagUnit * realPoint u) (4 * j + 1)).im =
      u ^ (4 * j + 1) / (factorial (4 * j + 1) : Rational) := by
    unfold taylorTerm
    rw [imagUnit_mul_real_pow, pow_succ, imagUnit_pow_four]
    change (1 / (factorial (4 * j + 1) : Rational)) *
        ((1 * imagUnit) * realPoint (u ^ (4 * j + 1))).im = _
    have hmul : ((1 * imagUnit) * realPoint (u ^ (4 * j + 1))).im = u ^ (4 * j + 1) := by
      change (0 : Rational) * 0 + 1 * u ^ (4 * j + 1) = u ^ (4 * j + 1)
      ring1
    rw [hmul, Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
    ring1
  have h2 : (taylorTerm (imagUnit * realPoint u) (4 * j + 2)).im = 0 := by
    unfold taylorTerm
    rw [imagUnit_mul_real_pow, pow_succ, pow_succ, imagUnit_pow_four]
    change (1 / (factorial (4 * j + 2) : Rational)) *
        (((1 * imagUnit) * imagUnit) * realPoint (u ^ (4 * j + 2))).im = 0
    have hI2 : ((1 * imagUnit) * imagUnit) = -1 := by decide +kernel
    rw [hI2]
    change (1 / (factorial (4 * j + 2) : Rational)) * ((-1 : Rational) * 0 + 0 * u ^ (4 * j + 2)) = 0
    ring1
  have h3 : (taylorTerm (imagUnit * realPoint u) (4 * j + 3)).im =
      -(u ^ (4 * j + 3) / (factorial (4 * j + 3) : Rational)) := by
    unfold taylorTerm
    rw [imagUnit_mul_real_pow, pow_succ, pow_succ, pow_succ, imagUnit_pow_four]
    change (1 / (factorial (4 * j + 3) : Rational)) *
        ((((1 * imagUnit) * imagUnit) * imagUnit) * realPoint (u ^ (4 * j + 3))).im = _
    have hI3 : (((1 * imagUnit) * imagUnit) * imagUnit) = -imagUnit := by decide +kernel
    rw [hI3]
    have hmul : (-imagUnit * realPoint (u ^ (4 * j + 3))).im = -(u ^ (4 * j + 3)) := by
      change (0 : Rational) * 0 + (-1) * u ^ (4 * j + 3) = -(u ^ (4 * j + 3))
      ring1
    rw [hmul, Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
    ring1
  have h4 : (taylorTerm (imagUnit * realPoint u) (4 * j + 4)).im = 0 := by
    unfold taylorTerm
    have h4eq : 4 * j + 4 = 4 * (j + 1) := by omega0
    rw [imagUnit_mul_real_pow, h4eq, imagUnit_pow_four]
    change (1 / (factorial (4 * (j + 1)) : Rational)) * (1 * realPoint (u ^ (4 * (j + 1)))).im = 0
    change (1 / (factorial (4 * (j + 1)) : Rational)) * ((1 : Rational) * 0 + 0 * u ^ (4 * (j + 1))) = 0
    ring1
  have hstep3 : (truncatedExp (imagUnit * realPoint u) (4 * j + 3)).im =
      (truncatedExp (imagUnit * realPoint u) (4 * j)).im +
        (u ^ (4 * j + 1) / (factorial (4 * j + 1) : Rational) -
          u ^ (4 * j + 3) / (factorial (4 * j + 3) : Rational)) := by
    rw [Taylor.Basic.truncatedExp_succ, Taylor.Basic.truncatedExp_succ, Taylor.Basic.truncatedExp_succ]
    change (((truncatedExp (imagUnit * realPoint u) (4 * j)).im +
        (taylorTerm (imagUnit * realPoint u) (4 * j + 1)).im) +
        (taylorTerm (imagUnit * realPoint u) (4 * j + 2)).im) +
        (taylorTerm (imagUnit * realPoint u) (4 * j + 3)).im = _
    rw [h1, h2, h3]
    ring1
  constructor
  · rw [Taylor.Basic.truncatedExp_succ]
    change (truncatedExp (imagUnit * realPoint u) (4 * j + 3)).im +
        (taylorTerm (imagUnit * realPoint u) (4 * j + 4)).im = _
    rw [h4]
    ring1
  · exact hstep3

private theorem sine_pair_nonneg {u : Rational} (hu0 : 0 ≤ u) (hu2 : u ≤ 2) (j : Nat) :
    0 ≤ u ^ (4 * j + 1) / (factorial (4 * j + 1) : Rational) -
      u ^ (4 * j + 3) / (factorial (4 * j + 3) : Rational) := by
  have hfacEq : (factorial (4 * j + 3) : Rational) =
      (factorial (4 * j + 1) : Rational) * (((4 * j + 2 : Nat) : Rational) * ((4 * j + 3 : Nat) : Rational)) := by
    rw [factorial_succ (4 * j + 2), factorial_succ (4 * j + 1), NatCast.mul, NatCast.mul]
    ring1
  have hfac1Pos : (0 : Rational) < (factorial (4 * j + 1) : Rational) :=
    natCast_pos (factorial_pos (4 * j + 1))
  have hfac3Pos : (0 : Rational) < (factorial (4 * j + 3) : Rational) :=
    natCast_pos (factorial_pos (4 * j + 3))
  have hprodPos : (0 : Rational) < ((4 * j + 2 : Nat) : Rational) * ((4 * j + 3 : Nat) : Rational) :=
    Arithmetic.mul_pos_direct (natCast_pos (Nat.zero_lt_succ _)) (natCast_pos (Nat.zero_lt_succ _))
  have hdiff : u ^ (4 * j + 1) / (factorial (4 * j + 1) : Rational) -
        u ^ (4 * j + 3) / (factorial (4 * j + 3) : Rational) =
      (u ^ (4 * j + 1) * (((4 * j + 2 : Nat) : Rational) * ((4 * j + 3 : Nat) : Rational) - u ^ 2)) /
        (factorial (4 * j + 3) : Rational) := by
    rw [hfacEq, Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
      Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
    have hcancel : (((4 * j + 2 : Nat) : Rational) * ((4 * j + 3 : Nat) : Rational)) *
        (((4 * j + 2 : Nat) : Rational) * ((4 * j + 3 : Nat) : Rational))⁻¹ = 1 :=
      Fraction.Field.mul_inv_cancel _ hprodPos.ne'
    have hpow : u ^ (4 * j + 3) = u ^ (4 * j + 1) * u ^ 2 := by
      rw [pow_succ, pow_succ]
      ring1
    rw [hpow]
    calc
      u ^ (4 * j + 1) * (factorial (4 * j + 1) : Rational)⁻¹ -
          u ^ (4 * j + 1) * u ^ 2 *
            ((factorial (4 * j + 1) : Rational)⁻¹ *
              (((4 * j + 2 : Nat) : Rational) * ((4 * j + 3 : Nat) : Rational))⁻¹)
          = u ^ (4 * j + 1) *
              ((((4 * j + 2 : Nat) : Rational) * ((4 * j + 3 : Nat) : Rational)) *
                (((4 * j + 2 : Nat) : Rational) * ((4 * j + 3 : Nat) : Rational))⁻¹) *
              (factorial (4 * j + 1) : Rational)⁻¹ -
            u ^ (4 * j + 1) * u ^ 2 *
              ((factorial (4 * j + 1) : Rational)⁻¹ *
                (((4 * j + 2 : Nat) : Rational) * ((4 * j + 3 : Nat) : Rational))⁻¹) := by
              rw [hcancel]; ring1
      _ = u ^ (4 * j + 1) * (((4 * j + 2 : Nat) : Rational) * ((4 * j + 3 : Nat) : Rational) - u ^ 2) *
            ((factorial (4 * j + 1) : Rational)⁻¹ *
              (((4 * j + 2 : Nat) : Rational) * ((4 * j + 3 : Nat) : Rational))⁻¹) := by ring1
  rw [hdiff]
  have hu2le : u ^ 2 ≤ 4 := by
    have h := Arithmetic.pow_le_pow_direct hu0 hu2 2
    have h4 : (2 : Rational) ^ 2 = 4 := by decide +kernel
    rw [h4] at h
    exact h
  have h6le : (4 : Rational) ≤ ((4 * j + 2 : Nat) : Rational) * ((4 * j + 3 : Nat) : Rational) := by
    have hnat : 4 ≤ (4 * j + 2) * (4 * j + 3) := by
      have h1 : 2 ≤ 4 * j + 2 := by omega0
      have h2 : 2 ≤ 4 * j + 3 := by omega0
      exact Nat.mul_le_mul h1 h2
    have hrat := natCast_le hnat
    rw [NatCast.mul] at hrat
    exact hrat
  have hsubNonneg : 0 ≤ ((4 * j + 2 : Nat) : Rational) * ((4 * j + 3 : Nat) : Rational) - u ^ 2 :=
    Arithmetic.sub_nonneg_direct (hu2le.trans h6le)
  exact Field.div_nonneg_direct
    (Arithmetic.mul_nonneg_direct (Arithmetic.pow_nonneg_direct hu0 (4 * j + 1)) hsubNonneg)
    hfac3Pos.le

private theorem truncatedExp_I_im_lower {u : Rational} (hu0 : 0 ≤ u) (hu2 : u ≤ 2) :
    ∀ m : Nat,
      u * (6 - u ^ 2) / 6 ≤ (truncatedExp (imagUnit * realPoint u) (4 * m + 3)).im
  | 0 => by
      have hb := (truncatedExp_I_four_block_im u 0).2
      have h0 : (truncatedExp (imagUnit * realPoint u) 0).im = 0 := by
        rw [Taylor.Basic.truncatedExp_zero]; decide +kernel
      rw [hb, h0]
      have hfac1 : (factorial 1 : Rational) = 1 := by decide +kernel
      have hfac3 : (factorial 3 : Rational) = 6 := by decide +kernel
      have hEq : u * (6 - u ^ 2) / 6 =
          0 + (u ^ 1 / (factorial 1 : Rational) - u ^ 3 / (factorial 3 : Rational)) := by
        rw [hfac1, hfac3, Fraction.Field.div_eq_mul_inv_direct,
          Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
        have h6 : (6 : Rational) * (6 : Rational)⁻¹ = 1 :=
          Fraction.Field.mul_inv_cancel 6 (by decide +kernel)
        have h1inv : (1 : Rational)⁻¹ = 1 := by decide +kernel
        rw [h1inv]
        calc
          u * (6 - u ^ 2) * (6 : Rational)⁻¹
              = (6 * (6 : Rational)⁻¹) * u - u ^ 3 * (6 : Rational)⁻¹ := by ring1
          _ = 1 * u - u ^ 3 * (6 : Rational)⁻¹ := by rw [h6]
          _ = 0 + (u ^ 1 * 1 - u ^ 3 * (6 : Rational)⁻¹) := by ring1
      rw [hEq]
  | m + 1 => by
      have ih := truncatedExp_I_im_lower hu0 hu2 m
      have h4 := (truncatedExp_I_four_block_im u m).1
      have h3 := (truncatedExp_I_four_block_im u (m + 1)).2
      have hidx : 4 * (m + 1) = 4 * m + 4 := by omega0
      rw [h3, hidx, h4]
      have hpair := sine_pair_nonneg hu0 hu2 (m + 1)
      have hadd := Arithmetic.add_le_add_direct ih hpair
      have h0 : u * (6 - u ^ 2) / 6 + 0 = u * (6 - u ^ 2) / 6 := by ring1
      rw [h0] at hadd
      exact hadd

/-! ## Niven polynomial, exact symmetry, integrality, and bounds -/

private def nivenIntPoly (a b n : Nat) : List Int :=
  ipow [0, (a : Int), -((b : Int))] n

private def nivenPoly (a b n : Nat) : CoefficientPolynomial :=
  Arithmetic.scale (invFactorialG n)
    (polyPowG ⟨[0, ((a : Int) : Canonical), -(((b : Int) : Canonical))]⟩ n)

private def nivenAltSum (f : CoefficientPolynomial) : Nat → CoefficientPolynomial
  | 0 => f
  | k + 1 =>
      Arithmetic.add
        (Arithmetic.scale ((-1 : Canonical) ^ (k + 1)) (iterDerivG (2 * (k + 1)) f))
        (nivenAltSum f k)

private def nivenG (a b n : Nat) : CoefficientPolynomial :=
  nivenAltSum (nivenPoly a b n) n

private def nivenH (a b n : Nat) : CoefficientPolynomial :=
  Arithmetic.add (Derivative.derivative (nivenG a b n))
    (Arithmetic.scale (-imagUnit) (nivenG a b n))

private theorem coeffAbsSum_le_aux (p : List Int) :
    ∀ k : Nat, (p.getD k 0).natAbs ≤ p.foldr (fun c acc => c.natAbs + acc) 0 := by
  induction p with
  | nil =>
      intro k
      exact Nat.zero_le 0
  | cons c rest ih =>
      intro k
      cases k with
      | zero =>
          change c.natAbs ≤ c.natAbs + rest.foldr (fun c acc => c.natAbs + acc) 0
          exact Nat.le_add_right _ _
      | succ k =>
          change (rest.getD k 0).natAbs ≤ c.natAbs + rest.foldr (fun c acc => c.natAbs + acc) 0
          exact Nat.le_trans (ih k) (Nat.le_add_left _ _)

private def coeffAbsSum (p : List Int) : Nat :=
  p.foldr (fun c acc => c.natAbs + acc) 0

private theorem int_natAbs_neg (z : Int) : (-z).natAbs = z.natAbs := by
  cases z with
  | ofNat n =>
      cases n with
      | zero => rfl
      | succ m => rfl
  | negSucc m => rfl

private theorem int_natAbs_mul (a b : Int) : (a * b).natAbs = a.natAbs * b.natAbs := by
  cases a with
  | ofNat m =>
      cases b with
      | ofNat n => rfl
      | negSucc n =>
          change (Int.negOfNat (m * (n + 1))).natAbs = m * (n + 1)
          cases hm : m * (n + 1) with
          | zero => rfl
          | succ k => rfl
  | negSucc m =>
      cases b with
      | ofNat n =>
          change (Int.negOfNat ((m + 1) * n)).natAbs = (m + 1) * n
          cases hm : (m + 1) * n with
          | zero => rfl
          | succ k => rfl
      | negSucc n => rfl

private theorem nat_sub_natAbs_le (m n : Nat) : (Int.subNatNat m n).natAbs ≤ m + n := by
  unfold Int.subNatNat
  cases hm : n - m with
  | zero =>
      change m - n ≤ m + n
      exact Nat.le_trans (Nat.sub_le m n) (Nat.le_add_right m n)
  | succ k =>
      change k + 1 ≤ m + n
      rw [← hm]
      exact Nat.le_trans (Nat.sub_le n m) (Nat.le_add_left n m)

private theorem int_natAbs_add_le (a b : Int) : (a + b).natAbs ≤ a.natAbs + b.natAbs := by
  cases a with
  | ofNat m =>
      cases b with
      | ofNat n => exact Nat.le_refl (m + n)
      | negSucc n => exact nat_sub_natAbs_le m (n + 1)
  | negSucc m =>
      cases b with
      | ofNat n =>
          change (Int.subNatNat n (m + 1)).natAbs ≤ (m + 1) + n
          have h := nat_sub_natAbs_le n (m + 1)
          rw [Nat.add_comm n (m + 1)] at h
          exact h
      | negSucc n =>
          change m + n + 2 ≤ (m + 1) + (n + 1)
          omega0

private theorem coeffAbsSum_iadd :
    ∀ p q : List Int, coeffAbsSum (iadd p q) ≤ coeffAbsSum p + coeffAbsSum q
  | [], q => by
      change coeffAbsSum q ≤ 0 + coeffAbsSum q
      rw [Nat.zero_add]
  | a :: p, [] => by
      change coeffAbsSum (a :: p) ≤ coeffAbsSum (a :: p) + 0
      rw [Nat.add_zero]
  | a :: p, b :: q => by
      change (a + b).natAbs + coeffAbsSum (iadd p q) ≤
        (a.natAbs + coeffAbsSum p) + (b.natAbs + coeffAbsSum q)
      have hab : (a + b).natAbs ≤ a.natAbs + b.natAbs := int_natAbs_add_le a b
      have ih := coeffAbsSum_iadd p q
      have hsum := Nat.add_le_add hab ih
      have hrhs : (a.natAbs + b.natAbs) + (coeffAbsSum p + coeffAbsSum q) =
          (a.natAbs + coeffAbsSum p) + (b.natAbs + coeffAbsSum q) := by
        rw [Nat.add_assoc, ← Nat.add_assoc b.natAbs, Nat.add_comm b.natAbs (coeffAbsSum p),
          Nat.add_assoc (coeffAbsSum p), ← Nat.add_assoc]
      rw [hrhs] at hsum
      exact hsum

private theorem coeffAbsSum_iscale (c : Int) :
    ∀ p : List Int, coeffAbsSum (iscale c p) = c.natAbs * coeffAbsSum p
  | [] => by change 0 = c.natAbs * 0; rw [Nat.mul_zero]
  | a :: rest => by
      change (c * a).natAbs + coeffAbsSum (iscale c rest) = c.natAbs * (a.natAbs + coeffAbsSum rest)
      rw [int_natAbs_mul, coeffAbsSum_iscale c rest, Nat.mul_add]

private theorem coeffAbsSum_cons_zero (p : List Int) : coeffAbsSum (0 :: p) = coeffAbsSum p := by
  change 0 + coeffAbsSum p = coeffAbsSum p
  rw [Nat.zero_add]

private theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem coeffAbsSum_imul :
    ∀ p q : List Int, coeffAbsSum (imul p q) ≤ coeffAbsSum p * coeffAbsSum q
  | [], q => by
      change 0 ≤ 0 * coeffAbsSum q
      exact Nat.zero_le _
  | a :: rest, q => by
      change coeffAbsSum (iadd (iscale a q) (0 :: imul rest q)) ≤
        (a.natAbs + coeffAbsSum rest) * coeffAbsSum q
      have h1 := coeffAbsSum_iadd (iscale a q) (0 :: imul rest q)
      rw [coeffAbsSum_iscale, coeffAbsSum_cons_zero] at h1
      rw [nat_add_mul]
      exact Nat.le_trans h1 (Nat.add_le_add (Nat.le_refl _) (coeffAbsSum_imul rest q))

private theorem coeffAbsSum_ipow (p : List Int) :
    ∀ n : Nat, coeffAbsSum (ipow p n) ≤ (coeffAbsSum p) ^ n
  | 0 => Nat.le_refl 1
  | n + 1 => by
      change coeffAbsSum (imul (ipow p n) p) ≤ (coeffAbsSum p) ^ (n + 1)
      rw [Nat.pow_succ]
      exact Nat.le_trans (coeffAbsSum_imul _ _)
        (Nat.mul_le_mul_right _ (coeffAbsSum_ipow p n))

private theorem nivenIntPoly_coeffAbsSum_le (a b n : Nat) :
    coeffAbsSum (nivenIntPoly a b n) ≤ (a + b) ^ n := by
  have hbase : coeffAbsSum [0, (a : Int), -((b : Int))] = a + b := by
    change 0 + (a + ((-((b : Int))).natAbs + 0)) = a + b
    rw [int_natAbs_neg]
    change 0 + (a + (b + 0)) = a + b
    omega0
  have h := coeffAbsSum_ipow [0, (a : Int), -((b : Int))] n
  rw [hbase] at h
  exact h

private theorem length_iadd_le :
    ∀ p q : List Int, (iadd p q).length ≤ max p.length q.length
  | [], q => by
      change q.length ≤ max 0 q.length
      cases Nat.decLe 0 q.length with
      | isTrue h => change q.length ≤ if 0 ≤ q.length then q.length else 0; rw [ite_eq_left h]
      | isFalse h => exact False.elim (h (Nat.zero_le _))
  | a :: p, [] => by
      change (a :: p).length ≤ max (a :: p).length 0
      cases Nat.decLe (a :: p).length 0 with
      | isTrue h => exact False.elim (Nat.not_succ_le_zero _ h)
      | isFalse h =>
          change (a :: p).length ≤ if (a :: p).length ≤ 0 then 0 else (a :: p).length
          rw [ite_eq_right h]
  | a :: p, b :: q => by
      change (iadd p q).length + 1 ≤ max (p.length + 1) (q.length + 1)
      have ih := length_iadd_le p q
      have hmax : max (p.length + 1) (q.length + 1) = max p.length q.length + 1 := by
        change (if p.length + 1 ≤ q.length + 1 then q.length + 1 else p.length + 1) =
          (if p.length ≤ q.length then q.length else p.length) + 1
        cases Nat.decLe p.length q.length with
        | isTrue h =>
            have h1 : p.length + 1 ≤ q.length + 1 := Nat.succ_le_succ h
            rw [ite_eq_left h1, ite_eq_left h]
        | isFalse h =>
            have h1 : ¬ (p.length + 1 ≤ q.length + 1) := fun hs => h (Nat.le_of_succ_le_succ hs)
            rw [ite_eq_right h1, ite_eq_right h]
      rw [hmax]
      exact Nat.succ_le_succ ih

private theorem length_iscale (c : Int) : ∀ q : List Int, (iscale c q).length = q.length
  | [] => rfl
  | _ :: rest => congrArg Nat.succ (length_iscale c rest)

private theorem length_nivenIntPoly_le (a b : Nat) :
    ∀ n : Nat, (nivenIntPoly a b n).length ≤ 2 * n + 1
  | 0 => Nat.le_refl 1
  | n + 1 => by
      have htight : ∀ (p q : List Int), 0 < q.length → (imul p q).length ≤ p.length + q.length - 1 := by
        intro p
        induction p with
        | nil => intro q _; exact Nat.zero_le _
        | cons c rest ihr =>
            intro q hq
            change (iadd (iscale c q) (0 :: imul rest q)).length ≤
              (rest.length + 1) + q.length - 1
            have ha := length_iadd_le (iscale c q) (0 :: imul rest q)
            have hsc : (iscale c q).length = q.length := length_iscale c q
            have hsh : (0 :: imul rest q).length = (imul rest q).length + 1 := rfl
            have ih := ihr q hq
            have hL : (iscale c q).length ≤ (rest.length + 1) + q.length - 1 := by rw [hsc]; omega0
            have hR : (0 :: imul rest q).length ≤ (rest.length + 1) + q.length - 1 := by rw [hsh]; omega0
            have hm : max (iscale c q).length (0 :: imul rest q).length ≤
                (rest.length + 1) + q.length - 1 := by
              change (if (iscale c q).length ≤ (0 :: imul rest q).length then
                (0 :: imul rest q).length else (iscale c q).length) ≤ _
              cases Nat.decLe (iscale c q).length (0 :: imul rest q).length with
              | isTrue h => rw [ite_eq_left h]; exact hR
              | isFalse h => rw [ite_eq_right h]; exact hL
            exact Nat.le_trans ha hm
      have h2 := htight (nivenIntPoly a b n) [0, (a : Int), -((b : Int))] (Nat.zero_lt_succ 2)
      have ih := length_nivenIntPoly_le a b n
      change (imul (nivenIntPoly a b n) [0, (a : Int), -((b : Int))]).length ≤
        (nivenIntPoly a b n).length + 3 - 1 at h2
      change (imul (nivenIntPoly a b n) [0, (a : Int), -((b : Int))]).length ≤ 2 * (n + 1) + 1
      omega0

private theorem getD_eq_coeff : ∀ (p : List Int) (k : Nat), p.getD k 0 = coeff p k
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: rest, k + 1 => getD_eq_coeff rest k

private theorem getD_eq_zero_of_le_length :
    ∀ (p : List Int) (k : Nat), p.length ≤ k → p.getD k 0 = 0
  | [], _, _ => rfl
  | _ :: _, 0, h => False.elim (Nat.not_succ_le_zero _ h)
  | _ :: rest, k + 1, h => getD_eq_zero_of_le_length rest k (Nat.le_of_succ_le_succ h)

private theorem getD_nivenIntPoly_lt_zero (a b : Nat) :
    ∀ (n k : Nat), k < n → (nivenIntPoly a b n).getD k 0 = 0 := by
  have hmulShift : ∀ (p q : List Int) (m k : Nat),
      (∀ i, i < m → p.getD i 0 = 0) →
      (q.getD 0 0 = 0) →
      k < m + 1 →
      (imul p q).getD k 0 = 0 := by
    intro p
    induction p with
    | nil =>
        intro q m k _ _ _
        rfl
    | cons c rest ih =>
        intro q m k hp hq hk
        cases m with
        | zero =>
            have hk0 : k = 0 := by omega0
            subst hk0
            change (iadd (iscale c q) (0 :: imul rest q)).getD 0 0 = 0
            rw [getD_eq_coeff, coeff_iadd, coeff_iscale, ← getD_eq_coeff, hq]
            change c * 0 + 0 = 0
            ring1
        | succ m =>
            have hc0 : c = 0 := hp 0 (Nat.zero_lt_succ m)
            subst hc0
            change (iadd (iscale 0 q) (0 :: imul rest q)).getD k 0 = 0
            rw [getD_eq_coeff, coeff_iadd, coeff_iscale]
            have h0q : (0 : Int) * coeff q k = 0 := Purelib.Data.Int.Arithmetic.zero_mul _
            rw [h0q, Purelib.Data.Int.Arithmetic.zero_add]
            cases k with
            | zero => rfl
            | succ k =>
                change coeff (imul rest q) k = 0
                rw [← getD_eq_coeff]
                apply ih q m k
                · intro i hi
                  exact hp (i + 1) (Nat.succ_lt_succ hi)
                · exact hq
                · omega0
  intro n
  induction n with
  | zero => intro k hk; exact False.elim (Nat.not_lt_zero k hk)
  | succ n ih =>
      intro k hk
      exact hmulShift (nivenIntPoly a b n) [0, (a : Int), -((b : Int))] n k ih rfl hk

private theorem toGaussian_iadd (p q : List Int) :
    Coefficient.CoefficientwiseEqual (toGaussian (iadd p q))
      (Arithmetic.add (toGaussian p) (toGaussian q)) := by
  intro d
  rw [Arithmetic.coefficient_add, HermiteDivisibility.coeff_toGaussian,
    HermiteDivisibility.coeff_toGaussian, HermiteDivisibility.coeff_toGaussian,
    coeff_iadd, IntCast.add]

private theorem toGaussian_iscale (c : Int) (p : List Int) :
    Coefficient.CoefficientwiseEqual (toGaussian (iscale c p))
      (Arithmetic.scale (c : Canonical) (toGaussian p)) := by
  intro d
  rw [Arithmetic.coefficient_scale, HermiteDivisibility.coeff_toGaussian,
    HermiteDivisibility.coeff_toGaussian, coeff_iscale, IntCast.intCast_mul]

private theorem toGaussian_imul :
    ∀ (p q : List Int),
      Coefficient.CoefficientwiseEqual (toGaussian (imul p q))
        (Arithmetic.mul (toGaussian p) (toGaussian q))
  | [], q => fun _ => rfl
  | c :: rest, q => by
      intro d
      change Coefficient.coefficient (toGaussian (iadd (iscale c q) (0 :: imul rest q))) d =
        Coefficient.coefficient
          (Arithmetic.add (Arithmetic.scale (c : Canonical) (toGaussian q))
            (Arithmetic.shift (Arithmetic.mul (toGaussian rest) (toGaussian q)))) d
      rw [toGaussian_iadd _ _ d, Arithmetic.coefficient_add, Arithmetic.coefficient_add,
        toGaussian_iscale c q d]
      congr 1
      cases d with
      | zero => rfl
      | succ d =>
          change Coefficient.coefficient (toGaussian (imul rest q)) d =
            Coefficient.coefficient (Arithmetic.mul (toGaussian rest) (toGaussian q)) d
          exact toGaussian_imul rest q d

private theorem toGaussian_nivenIntPoly (a b : Nat) :
    ∀ n : Nat,
      Coefficient.CoefficientwiseEqual
        (toGaussian (nivenIntPoly a b n))
        (polyPowG ⟨[0, ((a : Int) : Canonical), -(((b : Int) : Canonical))]⟩ n)
  | 0 => fun _ => rfl
  | n + 1 => by
      intro d
      change Coefficient.coefficient (toGaussian (imul (nivenIntPoly a b n) [0, (a : Int), -((b : Int))])) d =
        Coefficient.coefficient
          (Arithmetic.mul (polyPowG ⟨[0, ((a : Int) : Canonical), -(((b : Int) : Canonical))]⟩ n)
            ⟨[0, ((a : Int) : Canonical), -(((b : Int) : Canonical))]⟩) d
      rw [toGaussian_imul _ _ d]
      have hbase : Coefficient.CoefficientwiseEqual
          (toGaussian [0, (a : Int), -((b : Int))])
          ⟨[0, ((a : Int) : Canonical), -(((b : Int) : Canonical))]⟩ := by
        intro j
        cases j with
        | zero => rfl
        | succ j =>
            cases j with
            | zero => rfl
            | succ j =>
                cases j with
                | zero =>
                    change ((-((b : Int)) : Int) : Canonical) = -(((b : Int) : Canonical))
                    rw [← realPoint_intCast (-((b : Int))), ← realPoint_intCast (b : Int),
                      ← realPoint_neg]
                    congr 1
                    change (Int.negOfNat b : Rational) = -((b : Nat) : Rational)
                    cases b with
                    | zero => decide +kernel
                    | succ m => rfl
                | succ _ => rfl
      exact coefficient_mul_congr (toGaussian_nivenIntPoly a b n) hbase d

private theorem affine_quad_symm (cA cB rC : Canonical) (hbr : cB * rC = cA) :
    Coefficient.CoefficientwiseEqual
      (Affine.affine ⟨[0, cA, -cB]⟩ rC (-1))
      ⟨[0, cA, -cB]⟩ := by
  let p0 : CoefficientPolynomial :=
    Arithmetic.add (Basic.constant (-cB)) (Affine.affineMul rC (-1) Basic.zero)
  have hp0 : ∀ d : Nat, Coefficient.coefficient p0 d = if d = 0 then -cB else 0 := by
    intro d
    dsimp only [p0]
    rw [Arithmetic.coefficient_add]
    cases d with
    | zero =>
        rw [Affine.coefficient_affineMul_zero]
        change (-cB) + rC * 0 = -cB; ring1
    | succ d =>
        rw [Affine.coefficient_affineMul_succ]
        change (0 : Canonical) + (rC * 0 + (-1) * 0) = 0; ring1
  let p1 : CoefficientPolynomial :=
    Arithmetic.add (Basic.constant cA) (Affine.affineMul rC (-1) p0)
  have hp1_0 : Coefficient.coefficient p1 0 = 0 := by
    dsimp only [p1]
    rw [Arithmetic.coefficient_add, Affine.coefficient_affineMul_zero, hp0 0]
    change cA + rC * (-cB) = 0
    calc cA + rC * (-cB) = cA - cB * rC := by ring1
      _ = cA - cA := by rw [hbr]
      _ = 0 := by ring1
  have hp1_1 : Coefficient.coefficient p1 1 = cB := by
    dsimp only [p1]
    rw [Arithmetic.coefficient_add, Affine.coefficient_affineMul_succ, hp0 1, hp0 0]
    change (0 : Canonical) + (rC * 0 + (-1) * (-cB)) = cB
    ring1
  have hp1_gt : ∀ d : Nat, Coefficient.coefficient p1 (d + 2) = 0 := by
    intro d
    dsimp only [p1]
    rw [Arithmetic.coefficient_add, Affine.coefficient_affineMul_succ, hp0 (d + 2), hp0 (d + 1)]
    change (0 : Canonical) + (rC * 0 + (-1) * 0) = 0
    ring1
  intro d
  change Coefficient.coefficient
    (Arithmetic.add (Basic.constant 0) (Affine.affineMul rC (-1) p1)) d = _
  rw [Arithmetic.coefficient_add]
  cases d with
  | zero =>
      rw [Affine.coefficient_affineMul_zero, hp1_0]
      change (0 : Canonical) + rC * 0 = 0
      ring1
  | succ d =>
      rw [Affine.coefficient_affineMul_succ]
      cases d with
      | zero =>
          rw [hp1_1, hp1_0]
          change (0 : Canonical) + (rC * cB + (-1) * 0) = cA
          calc (0 : Canonical) + (rC * cB + (-1) * 0) = cB * rC := by ring1
            _ = cA := hbr
      | succ d =>
          cases d with
          | zero =>
              rw [hp1_gt 0, hp1_1]
              change (0 : Canonical) + (rC * 0 + (-1) * cB) = -cB
              ring1
          | succ d =>
              rw [hp1_gt (d + 1), hp1_gt d]
              change (0 : Canonical) + (rC * 0 + (-1) * 0) = 0
              ring1

private theorem nivenPoly_symmetric {a b : Nat} (hb : 0 < b) (n : Nat) :
    let r : Rational := (a : Rational) / (b : Rational)
    Coefficient.CoefficientwiseEqual
      (Affine.affine (nivenPoly a b n) (realPoint r) (-1))
      (nivenPoly a b n) := by
  intro r
  have hbNe : (b : Rational) ≠ 0 := (natCast_pos hb).ne'
  have hbr : (b : Rational) * r = (a : Rational) := by
    dsimp only [r]
    rw [Fraction.Field.mul_comm, Fraction.Field.div_mul_cancel_of_ne _ _ hbNe]
  have hbrC : ((b : Int) : Canonical) * realPoint r = ((a : Int) : Canonical) := by
    rw [← realPoint_intCast (b : Int), ← realPoint_intCast (a : Int), ← realPoint_mul]
    change realPoint ((b : Rational) * r) = realPoint (a : Rational)
    rw [hbr]
  have hquad := affine_quad_symm ((a : Int) : Canonical) ((b : Int) : Canonical) (realPoint r) hbrC
  have hpow := affine_polyPowG _ (realPoint r) (-1) hquad n
  intro d
  unfold nivenPoly
  rw [affine_scale _ (realPoint r) (-1) (invFactorialG n) d,
    Arithmetic.coefficient_scale, Arithmetic.coefficient_scale, hpow d]

private theorem nivenPoly_coeff (a b n k : Nat) :
    Coefficient.coefficient (nivenPoly a b n) k =
      invFactorialG n * (((nivenIntPoly a b n).getD k 0 : Int) : Canonical) := by
  unfold nivenPoly
  rw [Arithmetic.coefficient_scale, ← toGaussian_nivenIntPoly a b n k]
  have hget : ∀ (l : List Int) (i : Nat),
      Coefficient.coefficient (toGaussian l) i = ((l.getD i 0 : Int) : Canonical) := by
    intro l
    induction l with
    | nil => intro i; rfl
    | cons c rest ih =>
        intro i
        cases i with
        | zero => rfl
        | succ i => exact ih i
  rw [hget]

private theorem nivenPoly_coeff_gt_zero (a b n k : Nat) (hk : 2 * n < k) :
    Coefficient.coefficient (nivenPoly a b n) k = 0 := by
  rw [nivenPoly_coeff]
  have hlen := length_nivenIntPoly_le a b n
  have hget : (nivenIntPoly a b n).getD k 0 = 0 :=
    getD_eq_zero_of_le_length _ _ (by omega0)
  rw [hget]
  change invFactorialG n * (0 : Canonical) = 0
  ring1

private theorem eval_nivenPoly_real (a b n : Nat) (u : Rational) :
    Evaluation.eval (nivenPoly a b n) (realPoint u) =
      realPoint ((u * ((a : Rational) - (b : Rational) * u)) ^ n / (factorial n : Rational)) := by
  unfold nivenPoly
  rw [Evaluation.eval_scale, Hermite.eval_polyPowG]
  have hquad : Evaluation.eval ⟨[0, ((a : Int) : Canonical), -(((b : Int) : Canonical))]⟩ (realPoint u) =
      realPoint (u * ((a : Rational) - (b : Rational) * u)) := by
    change (0 : Canonical) + realPoint u * (((a : Int) : Canonical) +
        realPoint u * (-(((b : Int) : Canonical)) + realPoint u * 0)) = _
    rw [← realPoint_intCast (a : Int), ← realPoint_intCast (b : Int)]
    apply Basic.Canonical.ext
    · change (0 : Rational) + (u * ((a : Rational) + (u * (-(b : Rational) + (u * 0 - 0 * 0)) -
          0 * (-(0 : Rational) + (u * 0 + 0 * 0)))) - 0 * _) = u * ((a : Rational) - (b : Rational) * u)
      ring1
    · change (0 : Rational) + (u * ((0 : Rational) + (u * (-(0 : Rational) + (u * 0 + 0 * 0)) +
          0 * (-(b : Rational) + (u * 0 - 0 * 0)))) + 0 * _) = 0
      ring1
  rw [hquad, ← realPoint_pow]
  unfold invFactorialG
  rw [← realPoint_mul]
  congr 1
  rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
    Fraction.Field.one_mul, Fraction.Field.mul_comm]

private theorem coefficient_iterDerivG (p : CoefficientPolynomial) :
    ∀ (k d : Nat),
      Coefficient.coefficient (iterDerivG k p) d * (factorial d : Canonical) =
        (factorial (d + k) : Canonical) * Coefficient.coefficient p (d + k)
  | 0, d => by
      change Coefficient.coefficient p d * (factorial d : Canonical) =
        (factorial (d + 0) : Canonical) * Coefficient.coefficient p (d + 0)
      rw [Nat.add_zero]
      ring1
  | k + 1, d => by
      change Coefficient.coefficient (Derivative.derivative (iterDerivG k p)) d * (factorial d : Canonical) =
        (factorial (d + (k + 1)) : Canonical) * Coefficient.coefficient p (d + (k + 1))
      rw [Derivative.coefficient_derivative]
      have ih := coefficient_iterDerivG p k (d + 1)
      have hidx : d + (k + 1) = (d + 1) + k := by omega0
      rw [hidx]
      calc
        (((d + 1 : Nat) : Canonical) * Coefficient.coefficient (iterDerivG k p) (d + 1)) *
            (factorial d : Canonical)
            = Coefficient.coefficient (iterDerivG k p) (d + 1) *
                ((factorial d : Canonical) * ((d + 1 : Nat) : Canonical)) := by ring1
        _ = Coefficient.coefficient (iterDerivG k p) (d + 1) * (factorial (d + 1) : Canonical) := by
              rw [factorial_succ, NatCast.mul]
        _ = (factorial (d + 1 + k) : Canonical) * Coefficient.coefficient p (d + 1 + k) := ih

private theorem eval_iterDerivG_zero (p : CoefficientPolynomial) (k : Nat) :
    Evaluation.eval (iterDerivG k p) 0 = (factorial k : Canonical) * Coefficient.coefficient p k := by
  have hev0 : ∀ q : CoefficientPolynomial, Evaluation.eval q 0 = Coefficient.coefficient q 0 := by
    intro q
    cases q with
    | mk cs =>
        cases cs with
        | nil => rfl
        | cons c rest =>
            change c + (0 : Canonical) * Evaluation.evalCoeffs rest 0 = c
            ring1
  rw [hev0]
  have h := coefficient_iterDerivG p k 0
  rw [Nat.zero_add, factorial_zero] at h
  have h1 : Coefficient.coefficient (iterDerivG k p) 0 * ((1 : Nat) : Canonical) =
      Coefficient.coefficient (iterDerivG k p) 0 := by ring1
  rw [← h1]
  exact h

private theorem iterDerivG_nivenPoly_gt_zero (a b n k : Nat) (hk : 2 * n < k) :
    Coefficient.CoefficientwiseEqual (iterDerivG k (nivenPoly a b n)) Basic.zero := by
  intro d
  have h := coefficient_iterDerivG (nivenPoly a b n) k d
  have hc0 : Coefficient.coefficient (nivenPoly a b n) (d + k) = 0 :=
    nivenPoly_coeff_gt_zero a b n (d + k) (by omega0)
  rw [hc0] at h
  have hr0 : (factorial (d + k) : Canonical) * (0 : Canonical) = 0 := by ring1
  rw [hr0] at h
  have hfacNe : (factorial d : Canonical) ≠ 0 := by
    rw [← realPoint_natCast]
    intro h0
    have hre := congrArg Basic.Canonical.re h0
    exact (natCast_pos (factorial_pos d)).ne' hre
  have hmul : Coefficient.coefficient (iterDerivG k (nivenPoly a b n)) d *
      ((factorial d : Canonical) * (factorial d : Canonical)⁻¹) = 0 := by
    calc
      Coefficient.coefficient (iterDerivG k (nivenPoly a b n)) d *
          ((factorial d : Canonical) * (factorial d : Canonical)⁻¹)
          = (Coefficient.coefficient (iterDerivG k (nivenPoly a b n)) d * (factorial d : Canonical)) *
              (factorial d : Canonical)⁻¹ := by ring1
      _ = 0 * (factorial d : Canonical)⁻¹ := by rw [h]
      _ = 0 := by ring1
  rw [Basic.Canonical.mul_inv_cancel _ hfacNe] at hmul
  calc
    Coefficient.coefficient (iterDerivG k (nivenPoly a b n)) d
        = Coefficient.coefficient (iterDerivG k (nivenPoly a b n)) d * 1 := by ring1
    _ = 0 := hmul

private theorem iterDerivG_add (p q : CoefficientPolynomial) :
    ∀ k : Nat,
      Coefficient.CoefficientwiseEqual (iterDerivG k (Arithmetic.add p q))
        (Arithmetic.add (iterDerivG k p) (iterDerivG k q))
  | 0 => fun _ => rfl
  | k + 1 => by
      intro d
      change Coefficient.coefficient (Derivative.derivative (iterDerivG k (Arithmetic.add p q))) d =
        Coefficient.coefficient (Arithmetic.add (Derivative.derivative (iterDerivG k p))
          (Derivative.derivative (iterDerivG k q))) d
      rw [derivative_congr (iterDerivG_add p q k) d, Derivative.derivative_add]

private theorem iterDerivG_comp (p : CoefficientPolynomial) (m : Nat) :
    ∀ k : Nat, iterDerivG k (iterDerivG m p) = iterDerivG (m + k) p
  | 0 => by rw [Nat.add_zero]; rfl
  | k + 1 => by
      change Derivative.derivative (iterDerivG k (iterDerivG m p)) =
        Derivative.derivative (iterDerivG (m + k) p)
      rw [iterDerivG_comp p m k]

private theorem nivenAltSum_diff_eq (f : CoefficientPolynomial) :
    ∀ k : Nat,
      Coefficient.CoefficientwiseEqual
        (Arithmetic.add (iterDerivG 2 (nivenAltSum f k)) (nivenAltSum f k))
        (Arithmetic.add f
          (Arithmetic.scale ((-1 : Canonical) ^ k) (iterDerivG (2 * k + 2) f)))
  | 0 => by
      intro d
      change Coefficient.coefficient (Arithmetic.add (iterDerivG 2 f) f) d =
        Coefficient.coefficient (Arithmetic.add f (Arithmetic.scale 1 (iterDerivG 2 f))) d
      rw [Arithmetic.coefficient_add, Arithmetic.coefficient_add, Arithmetic.coefficient_scale]
      ring1
  | k + 1 => by
      intro d
      have ih := nivenAltSum_diff_eq f k d
      change Coefficient.coefficient
        (Arithmetic.add
          (iterDerivG 2 (Arithmetic.add
            (Arithmetic.scale ((-1 : Canonical) ^ (k + 1)) (iterDerivG (2 * (k + 1)) f))
            (nivenAltSum f k)))
          (Arithmetic.add
            (Arithmetic.scale ((-1 : Canonical) ^ (k + 1)) (iterDerivG (2 * (k + 1)) f))
            (nivenAltSum f k))) d = _
      rw [Arithmetic.coefficient_add, iterDerivG_add _ _ 2 d, Arithmetic.coefficient_add,
        iterDerivG_scale _ _ 2 d, iterDerivG_comp f (2 * (k + 1)) 2,
        Arithmetic.coefficient_add, Arithmetic.coefficient_scale, Arithmetic.coefficient_scale,
        Arithmetic.coefficient_add, Arithmetic.coefficient_scale]
      rw [Arithmetic.coefficient_add, Arithmetic.coefficient_add, Arithmetic.coefficient_scale] at ih
      have hidx1 : 2 * (k + 1) + 2 = 2 * (k + 1) + 2 := rfl
      have hidx2 : 2 * (k + 1) = 2 * k + 2 := by omega0
      rw [hidx2]
      have hpow : (-1 : Canonical) ^ (k + 1) = -((-1 : Canonical) ^ k) := by
        rw [pow_succ]; ring1
      rw [hpow] at *
      calc
        (-(-1 : Canonical) ^ k) * Coefficient.coefficient (iterDerivG (2 * k + 2 + 2) f) d +
            Coefficient.coefficient (iterDerivG 2 (nivenAltSum f k)) d +
            ((-(-1 : Canonical) ^ k) * Coefficient.coefficient (iterDerivG (2 * k + 2) f) d +
              Coefficient.coefficient (nivenAltSum f k) d)
            = (-(-1 : Canonical) ^ k) * Coefficient.coefficient (iterDerivG (2 * k + 2 + 2) f) d +
              ((-(-1 : Canonical) ^ k) * Coefficient.coefficient (iterDerivG (2 * k + 2) f) d +
                (Coefficient.coefficient (iterDerivG 2 (nivenAltSum f k)) d +
                  Coefficient.coefficient (nivenAltSum f k) d)) := by ring1
        _ = (-(-1 : Canonical) ^ k) * Coefficient.coefficient (iterDerivG (2 * k + 2 + 2) f) d +
              ((-(-1 : Canonical) ^ k) * Coefficient.coefficient (iterDerivG (2 * k + 2) f) d +
                (Coefficient.coefficient f d +
                  (-1 : Canonical) ^ k * Coefficient.coefficient (iterDerivG (2 * k + 2) f) d)) := by
              rw [ih]
        _ = Coefficient.coefficient f d +
              (-(-1 : Canonical) ^ k) * Coefficient.coefficient (iterDerivG (2 * k + 2 + 2) f) d := by
              ring1

private theorem nivenG_diff_eq (a b n : Nat) :
    Coefficient.CoefficientwiseEqual
      (Arithmetic.add (iterDerivG 2 (nivenG a b n)) (nivenG a b n))
      (nivenPoly a b n) := by
  intro d
  unfold nivenG
  have h := nivenAltSum_diff_eq (nivenPoly a b n) n d
  rw [h, Arithmetic.coefficient_add, Arithmetic.coefficient_scale,
    iterDerivG_nivenPoly_gt_zero a b n (2 * n + 2) (by omega0) d]
  change Coefficient.coefficient (nivenPoly a b n) d + _ * 0 =
    Coefficient.coefficient (nivenPoly a b n) d
  ring1

private theorem nivenH_diff_eq (a b n : Nat) :
    Coefficient.CoefficientwiseEqual
      (Arithmetic.add (Derivative.derivative (nivenH a b n))
        (Arithmetic.scale imagUnit (nivenH a b n)))
      (nivenPoly a b n) := by
  intro d
  unfold nivenH
  rw [Arithmetic.coefficient_add, Derivative.derivative_add, Arithmetic.coefficient_add,
    Derivative.derivative_scale, Arithmetic.coefficient_scale, Arithmetic.coefficient_scale,
    Arithmetic.coefficient_add, Arithmetic.coefficient_scale]
  have hg := nivenG_diff_eq a b n d
  rw [Arithmetic.coefficient_add] at hg
  change (Coefficient.coefficient (iterDerivG 2 (nivenG a b n)) d +
      (-imagUnit) * Coefficient.coefficient (Derivative.derivative (nivenG a b n)) d) +
      imagUnit * (Coefficient.coefficient (Derivative.derivative (nivenG a b n)) d +
        (-imagUnit) * Coefficient.coefficient (nivenG a b n) d) = _
  calc
    (Coefficient.coefficient (iterDerivG 2 (nivenG a b n)) d +
        (-imagUnit) * Coefficient.coefficient (Derivative.derivative (nivenG a b n)) d) +
        imagUnit * (Coefficient.coefficient (Derivative.derivative (nivenG a b n)) d +
          (-imagUnit) * Coefficient.coefficient (nivenG a b n) d)
        = Coefficient.coefficient (iterDerivG 2 (nivenG a b n)) d +
          (-(imagUnit * imagUnit)) * Coefficient.coefficient (nivenG a b n) d := by ring1
    _ = Coefficient.coefficient (iterDerivG 2 (nivenG a b n)) d +
          (-(-1 : Canonical)) * Coefficient.coefficient (nivenG a b n) d := by rw [imagUnit_sq]
    _ = Coefficient.coefficient (iterDerivG 2 (nivenG a b n)) d +
          Coefficient.coefficient (nivenG a b n) d := by ring1
    _ = Coefficient.coefficient (nivenPoly a b n) d := hg

private theorem derivative_substScale (c : Canonical) (p : CoefficientPolynomial) :
    Coefficient.CoefficientwiseEqual
      (Derivative.derivative (substScale c p))
      (Arithmetic.scale c (substScale c (Derivative.derivative p))) := by
  have hcoeff : ∀ (q : CoefficientPolynomial) (d : Nat),
      Coefficient.coefficient (substScale c q) d = Coefficient.coefficient q d * c ^ d := by
    intro q
    have haux : ∀ (k : Nat) (cs : List Canonical) (d : Nat),
        Coefficient.coefficientList (substScaleCoeffs c k cs) d =
          Coefficient.coefficientList cs d * c ^ (k + d) := by
      intro k cs
      induction cs generalizing k with
      | nil =>
          intro d
          change (0 : Canonical) = 0 * c ^ (k + d)
          ring1
      | cons a rest ih =>
          intro d
          cases d with
          | zero =>
              change a * c ^ k = a * c ^ (k + 0)
              rw [Nat.add_zero]
          | succ d =>
              change Coefficient.coefficientList (substScaleCoeffs c (k + 1) rest) d =
                Coefficient.coefficientList rest d * c ^ (k + (d + 1))
              rw [ih (k + 1) d]
              have hidx : k + 1 + d = k + (d + 1) := by omega0
              rw [hidx]
    intro d
    have h := haux 0 q.coefficients d
    rw [Nat.zero_add] at h
    exact h
  intro d
  rw [Derivative.coefficient_derivative, hcoeff p (d + 1), Arithmetic.coefficient_scale,
    hcoeff (Derivative.derivative p) d, Derivative.coefficient_derivative, pow_succ]
  ring1

private theorem niven_integration_by_parts (a b n N : Nat) (r : Rational) :
    truncatedExp (imagUnit * realPoint r) (N + 1) * Evaluation.eval (nivenH a b n) (realPoint r) -
        Evaluation.eval (nivenH a b n) 0 =
      Integral.definiteIntegral
          (Arithmetic.mul (substScale imagUnit (fwdTruncatedExpPoly (N + 1))) (nivenPoly a b n))
          0 (realPoint r) -
        imagUnit * Integral.definiteIntegral
          (Arithmetic.mul (substScale imagUnit (fwdTaylorTermPoly (N + 1))) (nivenH a b n))
          0 (realPoint r) := by
  let E := substScale imagUnit (fwdTruncatedExpPoly (N + 1))
  let H := nivenH a b n
  let P := Arithmetic.mul E H
  have hftc := Integral.definiteIntegral_derivative P 0 (realPoint r)
  have hPr : Evaluation.eval P (realPoint r) =
      truncatedExp (imagUnit * realPoint r) (N + 1) * Evaluation.eval H (realPoint r) := by
    change Evaluation.eval (Arithmetic.mul E H) (realPoint r) = _
    rw [Evaluation.eval_mul, Hermite.eval_substScale, eval_fwdTruncatedExpPoly]
  have hP0 : Evaluation.eval P 0 = Evaluation.eval H 0 := by
    change Evaluation.eval (Arithmetic.mul E H) 0 = _
    rw [Evaluation.eval_mul, Hermite.eval_substScale, eval_fwdTruncatedExpPoly]
    have hI0 : imagUnit * (0 : Canonical) = 0 := by ring1
    have hT0 : truncatedExp (0 : Canonical) (N + 1) = 1 := by
      have h1 := eval_fwdTruncatedExpPoly (N + 1) 0
      rw [← h1]
      clear h1
      induction (N + 1) with
      | zero => change (1 : Canonical) + 0 * 0 = 1; ring1
      | succ k ih =>
          change Evaluation.eval (Arithmetic.add (fwdTruncatedExpPoly k) (fwdTaylorTermPoly (k + 1))) 0 = 1
          rw [Evaluation.eval_add, ih, eval_fwdTaylorTermPoly]
          unfold taylorTerm
          rw [pow_succ, Basic.mul_zero]
          apply Basic.Canonical.ext
          · change (1 : Rational) + (1 / (factorial (k + 1) : Rational)) * 0 = 1; ring1
          · change (0 : Rational) + (1 / (factorial (k + 1) : Rational)) * 0 = 0; ring1
    rw [hI0, hT0]
    ring1
  have hderivE : Coefficient.CoefficientwiseEqual (Derivative.derivative E)
      (Arithmetic.scale imagUnit (substScale imagUnit (fwdTruncatedExpPoly N))) := by
    intro d
    dsimp only [E]
    rw [derivative_substScale imagUnit (fwdTruncatedExpPoly (N + 1)) d,
      Arithmetic.coefficient_scale, Arithmetic.coefficient_scale]
    have hsubEq : ∀ (p q : CoefficientPolynomial),
        Coefficient.CoefficientwiseEqual p q →
        Coefficient.CoefficientwiseEqual (substScale imagUnit p) (substScale imagUnit q) := by
      intro p q hpq j
      have haux : ∀ (k : Nat) (cs : List Canonical) (i : Nat),
          Coefficient.coefficientList (substScaleCoeffs imagUnit k cs) i =
            Coefficient.coefficientList cs i * imagUnit ^ (k + i) := by
        intro k cs
        induction cs generalizing k with
        | nil => intro i; change (0 : Canonical) = 0 * _; ring1
        | cons x rest ih =>
            intro i
            cases i with
            | zero => change x * imagUnit ^ k = x * imagUnit ^ (k + 0); rw [Nat.add_zero]
            | succ i =>
                change Coefficient.coefficientList (substScaleCoeffs imagUnit (k + 1) rest) i =
                  Coefficient.coefficientList rest i * imagUnit ^ (k + (i + 1))
                rw [ih (k + 1) i]
                have hidx : k + 1 + i = k + (i + 1) := by omega0
                rw [hidx]
      have h1 := haux 0 p.coefficients j
      have h2 := haux 0 q.coefficients j
      rw [Nat.zero_add] at h1 h2
      change Coefficient.coefficientList (substScaleCoeffs imagUnit 0 p.coefficients) j =
        Coefficient.coefficientList (substScaleCoeffs imagUnit 0 q.coefficients) j
      rw [h1, h2]
      change Coefficient.coefficient p j * imagUnit ^ j = Coefficient.coefficient q j * imagUnit ^ j
      rw [hpq j]
    rw [hsubEq _ _ (derivative_fwdTruncatedExpPoly N) d]
  have hEsplit : Coefficient.CoefficientwiseEqual E
      (Arithmetic.add (substScale imagUnit (fwdTruncatedExpPoly N))
        (substScale imagUnit (fwdTaylorTermPoly (N + 1)))) := by
    intro d
    have haux : ∀ (k : Nat) (cs : List Canonical) (i : Nat),
        Coefficient.coefficientList (substScaleCoeffs imagUnit k cs) i =
          Coefficient.coefficientList cs i * imagUnit ^ (k + i) := by
      intro k cs
      induction cs generalizing k with
      | nil => intro i; change (0 : Canonical) = 0 * _; ring1
      | cons x rest ih =>
          intro i
          cases i with
          | zero => change x * imagUnit ^ k = x * imagUnit ^ (k + 0); rw [Nat.add_zero]
          | succ i =>
              change Coefficient.coefficientList (substScaleCoeffs imagUnit (k + 1) rest) i =
                Coefficient.coefficientList rest i * imagUnit ^ (k + (i + 1))
              rw [ih (k + 1) i]
              have hidx : k + 1 + i = k + (i + 1) := by omega0
              rw [hidx]
    rw [Arithmetic.coefficient_add]
    have h1 := haux 0 (fwdTruncatedExpPoly (N + 1)).coefficients d
    have h2 := haux 0 (fwdTruncatedExpPoly N).coefficients d
    have h3 := haux 0 (fwdTaylorTermPoly (N + 1)).coefficients d
    rw [Nat.zero_add] at h1 h2 h3
    change Coefficient.coefficientList (substScaleCoeffs imagUnit 0 (fwdTruncatedExpPoly (N + 1)).coefficients) d =
      Coefficient.coefficientList (substScaleCoeffs imagUnit 0 (fwdTruncatedExpPoly N).coefficients) d +
      Coefficient.coefficientList (substScaleCoeffs imagUnit 0 (fwdTaylorTermPoly (N + 1)).coefficients) d
    rw [h1, h2, h3]
    change Coefficient.coefficient (Arithmetic.add (fwdTruncatedExpPoly N) (fwdTaylorTermPoly (N + 1))) d *
        imagUnit ^ d =
      Coefficient.coefficient (fwdTruncatedExpPoly N) d * imagUnit ^ d +
      Coefficient.coefficient (fwdTaylorTermPoly (N + 1)) d * imagUnit ^ d
    rw [Arithmetic.coefficient_add]
    ring1
  have hderivP : Coefficient.CoefficientwiseEqual (Derivative.derivative P)
      (Arithmetic.add
        (Arithmetic.mul E (nivenPoly a b n))
        (Arithmetic.scale (-imagUnit)
          (Arithmetic.mul (substScale imagUnit (fwdTaylorTermPoly (N + 1))) H))) := by
    intro d
    change Coefficient.coefficient (Derivative.derivative (Arithmetic.mul E H)) d = _
    rw [Derivative.derivative_mul, Arithmetic.coefficient_add,
      coefficient_mul_congr hderivE (fun _ => rfl) d,
      coefficient_mul_scale_left imagUnit _ H d, Arithmetic.coefficient_scale]
    have hsplitMul : Coefficient.coefficient (Arithmetic.mul E H) d =
        Coefficient.coefficient (Arithmetic.mul (substScale imagUnit (fwdTruncatedExpPoly N)) H) d +
        Coefficient.coefficient (Arithmetic.mul (substScale imagUnit (fwdTaylorTermPoly (N + 1))) H) d := by
      rw [coefficient_mul_congr hEsplit (fun _ => rfl) d,
        Arithmetic.coefficient_mul_add_left]
    have hEf : Coefficient.coefficient (Arithmetic.mul E (nivenPoly a b n)) d =
        Coefficient.coefficient (Arithmetic.mul E (Derivative.derivative H)) d +
        imagUnit * Coefficient.coefficient (Arithmetic.mul E H) d := by
      rw [← coefficient_mul_congr (fun _ => rfl) (nivenH_diff_eq a b n) d,
        Arithmetic.coefficient_mul_add_right]
      have hscR : Coefficient.coefficient (Arithmetic.mul E (Arithmetic.scale imagUnit H)) d =
          imagUnit * Coefficient.coefficient (Arithmetic.mul E H) d := by
        rw [Arithmetic.coefficient_mul_comm, coefficient_mul_scale_left imagUnit H E d,
          Arithmetic.coefficient_scale, Arithmetic.coefficient_mul_comm]
      rw [hscR]
    rw [Arithmetic.coefficient_add, Arithmetic.coefficient_scale, hEf, hsplitMul]
    ring1
  have hint := Integral.definiteIntegral_eq_of_coefficientwise hderivP 0 (realPoint r)
  rw [hftc, hPr, hP0, Integral.definiteIntegral_add, Integral.definiteIntegral_scale] at hint
  calc
    truncatedExp (imagUnit * realPoint r) (N + 1) * Evaluation.eval H (realPoint r) -
        Evaluation.eval H 0
        = Integral.definiteIntegral (Arithmetic.mul E (nivenPoly a b n)) 0 (realPoint r) +
          (-imagUnit) * Integral.definiteIntegral
            (Arithmetic.mul (substScale imagUnit (fwdTaylorTermPoly (N + 1))) H) 0 (realPoint r) := hint
    _ = _ := by ring1

private theorem nivenG_r_and_deriv_r {a b : Nat} (hb : 0 < b) (n : Nat) :
    let r : Rational := (a : Rational) / (b : Rational)
    Evaluation.eval (nivenG a b n) (realPoint r) = Evaluation.eval (nivenG a b n) 0 ∧
    Evaluation.eval (Derivative.derivative (nivenG a b n)) (realPoint r) =
      -Evaluation.eval (Derivative.derivative (nivenG a b n)) 0 := by
  intro r
  have hsym := nivenPoly_symmetric (a := a) hb n
  have hsqNeg : ∀ j : Nat, ((-1 : Canonical) ^ j) * ((-1 : Canonical) ^ j) = 1 := by
    intro j
    induction j with
    | zero => rw [pow_zero]; ring1
    | succ j ih =>
        rw [pow_succ]
        calc
          ((-1 : Canonical) ^ j * -1) * ((-1 : Canonical) ^ j * -1)
              = ((-1 : Canonical) ^ j * (-1 : Canonical) ^ j) * ((-1) * (-1)) := by ring1
          _ = 1 * ((-1) * (-1)) := by rw [ih]
          _ = 1 := by ring1
  have hderivSym : ∀ k : Nat,
      Evaluation.eval (iterDerivG k (nivenPoly a b n)) (realPoint r) =
        ((-1 : Canonical) ^ k) * Evaluation.eval (iterDerivG k (nivenPoly a b n)) 0 := by
    intro k
    have h1 := iterDerivG_congr hsym k
    have h2 := iterDerivG_affine_neg_one (nivenPoly a b n) (realPoint r) k
    have hev : Evaluation.eval (iterDerivG k (nivenPoly a b n)) 0 =
        Evaluation.eval (Arithmetic.scale ((-1 : Canonical) ^ k)
          (Affine.affine (iterDerivG k (nivenPoly a b n)) (realPoint r) (-1))) 0 := by
      rw [← eval_of_coefficientwise h1 0, eval_of_coefficientwise h2 0]
    rw [Evaluation.eval_scale, Affine.eval_affine] at hev
    have hr0 : realPoint r + (-1 : Canonical) * 0 = realPoint r := by ring1
    rw [hr0] at hev
    calc
      Evaluation.eval (iterDerivG k (nivenPoly a b n)) (realPoint r)
          = 1 * Evaluation.eval (iterDerivG k (nivenPoly a b n)) (realPoint r) := by ring1
      _ = ((-1 : Canonical) ^ k * (-1 : Canonical) ^ k) *
            Evaluation.eval (iterDerivG k (nivenPoly a b n)) (realPoint r) := by rw [hsqNeg k]
      _ = (-1 : Canonical) ^ k *
            ((-1 : Canonical) ^ k * Evaluation.eval (iterDerivG k (nivenPoly a b n)) (realPoint r)) := by ring1
      _ = (-1 : Canonical) ^ k * Evaluation.eval (iterDerivG k (nivenPoly a b n)) 0 := by rw [← hev]
  have heven : ∀ k : Nat, (-1 : Canonical) ^ (2 * k) = 1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        have hidx : 2 * (k + 1) = 2 * k + 2 := by omega0
        rw [hidx, pow_succ, pow_succ, ih]
        ring1
  have hodd : ∀ k : Nat, (-1 : Canonical) ^ (2 * k + 1) = -1 := by
    intro k
    rw [pow_succ, heven k]
    ring1
  have haux : ∀ m : Nat,
      Evaluation.eval (nivenAltSum (nivenPoly a b n) m) (realPoint r) =
        Evaluation.eval (nivenAltSum (nivenPoly a b n) m) 0 ∧
      Evaluation.eval (Derivative.derivative (nivenAltSum (nivenPoly a b n) m)) (realPoint r) =
        -Evaluation.eval (Derivative.derivative (nivenAltSum (nivenPoly a b n) m)) 0 := by
    intro m
    induction m with
    | zero =>
        constructor
        · have h0 := hderivSym 0
          rw [pow_zero] at h0
          change Evaluation.eval (iterDerivG 0 (nivenPoly a b n)) (realPoint r) =
            Evaluation.eval (iterDerivG 0 (nivenPoly a b n)) 0
          rw [h0]; ring1
        · have h1 := hderivSym 1
          change Evaluation.eval (iterDerivG 1 (nivenPoly a b n)) (realPoint r) =
            -Evaluation.eval (iterDerivG 1 (nivenPoly a b n)) 0
          rw [h1, hodd 0]; ring1
    | succ m ih =>
        constructor
        · change Evaluation.eval (Arithmetic.add
              (Arithmetic.scale ((-1 : Canonical) ^ (m + 1)) (iterDerivG (2 * (m + 1)) (nivenPoly a b n)))
              (nivenAltSum (nivenPoly a b n) m)) (realPoint r) =
            Evaluation.eval (Arithmetic.add
              (Arithmetic.scale ((-1 : Canonical) ^ (m + 1)) (iterDerivG (2 * (m + 1)) (nivenPoly a b n)))
              (nivenAltSum (nivenPoly a b n) m)) 0
          rw [Evaluation.eval_add, Evaluation.eval_add, Evaluation.eval_scale, Evaluation.eval_scale,
            hderivSym (2 * (m + 1)), heven (m + 1), ih.1]
          ring1
        · change Evaluation.eval (Derivative.derivative (Arithmetic.add
              (Arithmetic.scale ((-1 : Canonical) ^ (m + 1)) (iterDerivG (2 * (m + 1)) (nivenPoly a b n)))
              (nivenAltSum (nivenPoly a b n) m))) (realPoint r) =
            -Evaluation.eval (Derivative.derivative (Arithmetic.add
              (Arithmetic.scale ((-1 : Canonical) ^ (m + 1)) (iterDerivG (2 * (m + 1)) (nivenPoly a b n)))
              (nivenAltSum (nivenPoly a b n) m))) 0
          rw [eval_of_coefficientwise (Derivative.derivative_add _ _),
            eval_of_coefficientwise (Derivative.derivative_add _ _),
            Evaluation.eval_add, Evaluation.eval_add,
            eval_of_coefficientwise (Derivative.derivative_scale _ _),
            eval_of_coefficientwise (Derivative.derivative_scale _ _),
            Evaluation.eval_scale, Evaluation.eval_scale, ih.2]
          have hd := hderivSym (2 * (m + 1) + 1)
          rw [hodd (m + 1)] at hd
          change (-1 : Canonical) ^ (m + 1) *
              Evaluation.eval (iterDerivG (2 * (m + 1) + 1) (nivenPoly a b n)) (realPoint r) +
              (-Evaluation.eval (Derivative.derivative (nivenAltSum (nivenPoly a b n) m)) 0) =
            -((-1 : Canonical) ^ (m + 1) *
              Evaluation.eval (iterDerivG (2 * (m + 1) + 1) (nivenPoly a b n)) 0 +
              Evaluation.eval (Derivative.derivative (nivenAltSum (nivenPoly a b n) m)) 0)
          rw [hd]
          ring1
  exact haux n

private theorem nat_factorial_dvd_of_le {n k : Nat} (h : n ≤ k) : factorial n ∣ factorial k := by
  induction k with
  | zero =>
      have hn0 : n = 0 := by omega0
      subst hn0
      exact ⟨1, by rw [Nat.mul_one]⟩
  | succ k ih =>
      cases Nat.decLe n k with
      | isTrue hle =>
          obtain ⟨q, hq⟩ := ih hle
          refine ⟨q * (k + 1), ?_⟩
          rw [factorial_succ, hq, Nat.mul_assoc]
      | isFalse hnot =>
          have hnk : n = k + 1 := by omega0
          subst hnk
          exact ⟨1, by rw [Nat.mul_one]⟩

private theorem nivenPoly_iterDeriv_zero_int (a b n k : Nat) :
    ∃ z : Int,
      Evaluation.eval (iterDerivG k (nivenPoly a b n)) 0 = realPoint (z : Rational) ∧
      z.natAbs ≤ factorial (2 * n) * (a + b) ^ n := by
  rw [eval_iterDerivG_zero, nivenPoly_coeff]
  cases Nat.decLt k n with
  | isTrue hklt =>
      refine ⟨0, ?_, Nat.zero_le _⟩
      rw [getD_nivenIntPoly_lt_zero a b n k hklt]
      change (factorial k : Canonical) * (invFactorialG n * (0 : Canonical)) = realPoint ((0 : Int) : Rational)
      have h0 : realPoint ((0 : Int) : Rational) = 0 := rfl
      rw [h0]
      ring1
  | isFalse hkle =>
      have hnk : n ≤ k := by omega0
      cases Nat.decLt (2 * n) k with
      | isTrue hkgt =>
          refine ⟨0, ?_, Nat.zero_le _⟩
          have hlen := length_nivenIntPoly_le a b n
          have hget : (nivenIntPoly a b n).getD k 0 = 0 :=
            getD_eq_zero_of_le_length _ _ (by omega0)
          rw [hget]
          change (factorial k : Canonical) * (invFactorialG n * (0 : Canonical)) = realPoint ((0 : Int) : Rational)
          have h0 : realPoint ((0 : Int) : Rational) = 0 := rfl
          rw [h0]
          ring1
      | isFalse hk2n =>
          have hkLe2n : k ≤ 2 * n := by omega0
          obtain ⟨q, hq⟩ := nat_factorial_dvd_of_le hnk
          let c : Int := (nivenIntPoly a b n).getD k 0
          refine ⟨(q : Int) * c, ?_, ?_⟩
          · rw [← realPoint_natCast (factorial k), ← realPoint_intCast c]
            unfold invFactorialG
            rw [← realPoint_mul, ← realPoint_mul]
            congr 1
            have hfacNe : (factorial n : Rational) ≠ 0 := (natCast_pos (factorial_pos n)).ne'
            have hratio : (factorial k : Rational) * (1 / (factorial n : Rational)) = (q : Rational) := by
              rw [hq, NatCast.mul, Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.one_mul]
              calc
                ((factorial n : Rational) * (q : Rational)) * (factorial n : Rational)⁻¹
                    = (q : Rational) * ((factorial n : Rational) * (factorial n : Rational)⁻¹) := by ring1
                _ = (q : Rational) * 1 := by rw [Fraction.Field.mul_inv_cancel _ hfacNe]
                _ = (q : Rational) := by ring1
            calc
              (factorial k : Rational) * ((1 / (factorial n : Rational)) * (c : Rational))
                  = ((factorial k : Rational) * (1 / (factorial n : Rational))) * (c : Rational) := by ring1
              _ = (q : Rational) * (c : Rational) := by rw [hratio]
              _ = (((q : Int) * c : Int) : Rational) := by
                    rw [IntCast.intCast_mul]
                    rfl
          · rw [int_natAbs_mul]
            change q * c.natAbs ≤ factorial (2 * n) * (a + b) ^ n
            have hqLe : q ≤ factorial (2 * n) := by
              have h1 : q ≤ factorial n * q := Nat.le_mul_of_pos_left q (factorial_pos n)
              rw [← hq] at h1
              obtain ⟨m, hm⟩ := nat_factorial_dvd_of_le hkLe2n
              have h2 : factorial k ≤ factorial (2 * n) := by
                rw [hm]
                cases m with
                | zero =>
                    rw [Nat.mul_zero] at hm
                    exact False.elim ((Nat.ne_of_gt (factorial_pos (2 * n))) hm)
                | succ m => exact Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ m)
              exact Nat.le_trans h1 h2
            have hcLe : c.natAbs ≤ (a + b) ^ n :=
              Nat.le_trans (coeffAbsSum_le_aux (nivenIntPoly a b n) k) (nivenIntPoly_coeffAbsSum_le a b n)
            exact Nat.mul_le_mul hqLe hcLe

private theorem nivenG_and_deriv_zero_int (a b n : Nat) :
    (∃ z : Int, Evaluation.eval (nivenG a b n) 0 = realPoint (z : Rational) ∧
      z.natAbs ≤ (n + 1) * factorial (2 * n) * (a + b) ^ n) ∧
    (∃ z' : Int, Evaluation.eval (Derivative.derivative (nivenG a b n)) 0 = realPoint (z' : Rational) ∧
      z'.natAbs ≤ (n + 1) * factorial (2 * n) * (a + b) ^ n) := by
  have haux : ∀ m : Nat,
      (∃ z : Int, Evaluation.eval (nivenAltSum (nivenPoly a b n) m) 0 = realPoint (z : Rational) ∧
        z.natAbs ≤ (m + 1) * factorial (2 * n) * (a + b) ^ n) ∧
      (∃ z' : Int, Evaluation.eval (Derivative.derivative (nivenAltSum (nivenPoly a b n) m)) 0 =
          realPoint (z' : Rational) ∧
        z'.natAbs ≤ (m + 1) * factorial (2 * n) * (a + b) ^ n) := by
    intro m
    induction m with
    | zero =>
        obtain ⟨z0, hz0, hb0⟩ := nivenPoly_iterDeriv_zero_int a b n 0
        obtain ⟨z1, hz1, hb1⟩ := nivenPoly_iterDeriv_zero_int a b n 1
        constructor
        · refine ⟨z0, hz0, ?_⟩
          rw [Nat.one_mul]; exact hb0
        · refine ⟨z1, hz1, ?_⟩
          rw [Nat.one_mul]; exact hb1
    | succ m ih =>
        obtain ⟨⟨zm, hzm, hbm⟩, ⟨zm', hzm', hbm'⟩⟩ := ih
        obtain ⟨ze, hze, hbe⟩ := nivenPoly_iterDeriv_zero_int a b n (2 * (m + 1))
        obtain ⟨zo, hzo, hbo⟩ := nivenPoly_iterDeriv_zero_int a b n (2 * (m + 1) + 1)
        let altSign : Nat → Int := fun k => Nat.rec (1 : Int) (fun _ acc => -acc) k
        let sgn : Int := altSign (m + 1)
        have hsgnC : ((-1 : Canonical) ^ (m + 1)) = realPoint (sgn : Rational) := by
          have hp : ∀ k : Nat, ((-1 : Canonical) ^ k) = realPoint (Int.cast (altSign k)) := by
            intro k
            induction k with
            | zero => rfl
            | succ k ihk =>
                rw [pow_succ, ihk]
                change realPoint (Int.cast (altSign k)) * realPoint ((-1 : Int) : Rational) =
                  realPoint (Int.cast (-(altSign k)))
                rw [← realPoint_mul, ← IntCast.intCast_mul]
                congr 2
                ring1
          exact hp (m + 1)
        have hsgnAbs : sgn.natAbs = 1 := by
          have hp : ∀ k : Nat, (altSign k).natAbs = 1 := by
            intro k
            induction k with
            | zero => rfl
            | succ k ihk =>
                change (-(altSign k)).natAbs = 1
                rw [int_natAbs_neg, ihk]
          exact hp (m + 1)
        constructor
        · refine ⟨sgn * ze + zm, ?_, ?_⟩
          · change Evaluation.eval (Arithmetic.add
                (Arithmetic.scale ((-1 : Canonical) ^ (m + 1)) (iterDerivG (2 * (m + 1)) (nivenPoly a b n)))
                (nivenAltSum (nivenPoly a b n) m)) 0 = _
            rw [Evaluation.eval_add, Evaluation.eval_scale, hsgnC, hze, hzm,
              ← realPoint_mul, ← realPoint_add, ← IntCast.intCast_mul, ← IntCast.add]
          · have h1 := int_natAbs_add_le (sgn * ze) zm
            rw [int_natAbs_mul, hsgnAbs, Nat.one_mul] at h1
            have hstep : (m + 1 + 1) * factorial (2 * n) * (a + b) ^ n =
                factorial (2 * n) * (a + b) ^ n + (m + 1) * factorial (2 * n) * (a + b) ^ n := by
              rw [nat_add_mul, nat_add_mul, Nat.one_mul, Nat.add_comm]
            rw [hstep]
            exact Nat.le_trans h1 (Nat.add_le_add hbe hbm)
        · refine ⟨sgn * zo + zm', ?_, ?_⟩
          · change Evaluation.eval (Derivative.derivative (Arithmetic.add
                (Arithmetic.scale ((-1 : Canonical) ^ (m + 1)) (iterDerivG (2 * (m + 1)) (nivenPoly a b n)))
                (nivenAltSum (nivenPoly a b n) m))) 0 = _
            rw [eval_of_coefficientwise (Derivative.derivative_add _ _), Evaluation.eval_add,
              eval_of_coefficientwise (Derivative.derivative_scale _ _), Evaluation.eval_scale,
              hsgnC, hzm']
            change realPoint (sgn : Rational) *
                Evaluation.eval (iterDerivG (2 * (m + 1) + 1) (nivenPoly a b n)) 0 +
                realPoint (zm' : Rational) = _
            rw [hzo, ← realPoint_mul, ← realPoint_add, ← IntCast.intCast_mul, ← IntCast.add]
          · have h1 := int_natAbs_add_le (sgn * zo) zm'
            rw [int_natAbs_mul, hsgnAbs, Nat.one_mul] at h1
            have hstep : (m + 1 + 1) * factorial (2 * n) * (a + b) ^ n =
                factorial (2 * n) * (a + b) ^ n + (m + 1) * factorial (2 * n) * (a + b) ^ n := by
              rw [nat_add_mul, nat_add_mul, Nat.one_mul, Nat.add_comm]
            rw [hstep]
            exact Nat.le_trans h1 (Nat.add_le_add hbo hbm')
  exact haux n

private theorem int_sq_le_natAbs_sq (z : Int) :
    ((z : Rational)) ^ 2 = ((z.natAbs : Nat) : Rational) ^ 2 := by
  cases z with
  | ofNat n => rfl
  | negSucc n =>
      change (-((n + 1 : Nat) : Rational)) ^ 2 = ((n + 1 : Nat) : Rational) ^ 2
      ring1

private theorem nivenH_r_normSq_le {a b : Nat} (hb : 0 < b) (ha : a ≤ 4 * b) (n : Nat) :
    let r : Rational := (a : Rational) / (b : Rational)
    normSq (Evaluation.eval (nivenH a b n) (realPoint r)) ≤
      (((2 * (n + 1) * factorial (2 * n) * (5 * b) ^ n : Nat) : Rational)) ^ 2 := by
  intro r
  obtain ⟨hGr, hG'r⟩ := nivenG_r_and_deriv_r hb n
  obtain ⟨⟨z, hz, hzb⟩, ⟨z', hz', hz'b⟩⟩ := nivenG_and_deriv_zero_int a b n
  have hab5 : a + b ≤ 5 * b := by omega0
  have hzb5 : z.natAbs ≤ (n + 1) * factorial (2 * n) * (5 * b) ^ n :=
    Nat.le_trans hzb (Nat.mul_le_mul_left _ (nat_pow_le_pow hab5 n))
  have hz'b5 : z'.natAbs ≤ (n + 1) * factorial (2 * n) * (5 * b) ^ n :=
    Nat.le_trans hz'b (Nat.mul_le_mul_left _ (nat_pow_le_pow hab5 n))
  have hHr : Evaluation.eval (nivenH a b n) (realPoint r) =
      ⟨-(z' : Rational), -(z : Rational)⟩ := by
    unfold nivenH
    rw [Evaluation.eval_add, Evaluation.eval_scale, hGr, hG'r, hz, hz']
    apply Basic.Canonical.ext
    · change -(z' : Rational) + ((-0 : Rational) * (z : Rational) - (-1) * 0) = -(z' : Rational)
      ring1
    · change -(0 : Rational) + ((-0 : Rational) * 0 + (-1) * (z : Rational)) = -(z : Rational)
      ring1
  rw [hHr]
  unfold Norm.Basic.normSq
  have hsqEq : (-(z' : Rational)) ^ 2 + (-(z : Rational)) ^ 2 =
      (z' : Rational) ^ 2 + (z : Rational) ^ 2 := by ring1
  rw [hsqEq, int_sq_le_natAbs_sq z', int_sq_le_natAbs_sq z]
  let B : Nat := (n + 1) * factorial (2 * n) * (5 * b) ^ n
  have h1 : ((z'.natAbs : Nat) : Rational) ^ 2 ≤ (B : Rational) ^ 2 :=
    Arithmetic.pow_le_pow_direct (natCast_le (Nat.zero_le _)) (natCast_le hz'b5) 2
  have h2 : ((z.natAbs : Nat) : Rational) ^ 2 ≤ (B : Rational) ^ 2 :=
    Arithmetic.pow_le_pow_direct (natCast_le (Nat.zero_le _)) (natCast_le hzb5) 2
  have hsum := Arithmetic.add_le_add_direct h1 h2
  have h2le4 : (B : Rational) ^ 2 + (B : Rational) ^ 2 ≤ ((2 * B : Nat) : Rational) ^ 2 := by
    rw [NatCast.mul 2 B]
    have hnn : (0 : Rational) ≤ 2 * (B : Rational) ^ 2 :=
      Arithmetic.mul_nonneg_direct (by decide +kernel) (Arithmetic.pow_nonneg_direct (natCast_le (Nat.zero_le B)) 2)
    have hadd := add_le_add_left_rat hnn ((B : Rational) ^ 2 + (B : Rational) ^ 2)
    have hL : (B : Rational) ^ 2 + (B : Rational) ^ 2 + 0 = (B : Rational) ^ 2 + (B : Rational) ^ 2 := by ring1
    have hR : (B : Rational) ^ 2 + (B : Rational) ^ 2 + 2 * (B : Rational) ^ 2 =
        ((2 : Rational) * (B : Rational)) ^ 2 := by ring1
    rw [hL, hR] at hadd
    exact hadd
  have hBmul : 2 * B = 2 * (n + 1) * factorial (2 * n) * (5 * b) ^ n := by
    dsimp only [B]
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  rw [hBmul] at h2le4
  exact hsum.trans h2le4

private theorem poly_interval_normSq_bound (p : CoefficientPolynomial) :
    ∃ B : Rational, 0 < B ∧
      ∀ t : Rational, 0 ≤ t → t ≤ 4 → normSq (Evaluation.eval p (realPoint t)) ≤ B ^ 2 := by
  have haux : ∀ cs : List Canonical,
      ∃ B : Rational, 0 < B ∧
        ∀ t : Rational, 0 ≤ t → t ≤ 4 → normSq (Evaluation.evalCoeffs cs (realPoint t)) ≤ B ^ 2 := by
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
            have hmul := Arithmetic.mul_le_mul_of_nonneg_left_direct h3 hKcPos.le
            calc Kc = Kc * 1 := by ring1
              _ ≤ Kc * Kc := hmul
              _ = Kc ^ 2 := by ring1
          exact (h1.trans h2).trans hsq
        refine ⟨Kc + 4 * Br,
          Arithmetic.add_pos_of_pos_of_nonneg_direct hKcPos
            (Arithmetic.mul_pos_direct (by decide +kernel) hBr).le, ?_⟩
        intro t ht0 ht4
        change normSq (c + realPoint t * Evaluation.evalCoeffs rest (realPoint t)) ≤ (Kc + 4 * Br) ^ 2
        have hterm : normSq (realPoint t * Evaluation.evalCoeffs rest (realPoint t)) ≤ (4 * Br) ^ 2 := by
          rw [Norm.Basic.normSq_mul, RationalEmbedding.normSq_realPoint]
          have ht2 : t ^ 2 ≤ 4 ^ 2 := Arithmetic.pow_le_pow_direct ht0 ht4 2
          have hmul := Arithmetic.mul_le_mul_direct ht2 (hrest t ht0 ht4)
            (Norm.Basic.normSq_nonneg _) (Arithmetic.pow_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 4) 2)
          have hrhs : (4 : Rational) ^ 2 * Br ^ 2 = (4 * Br) ^ 2 := by ring1
          rw [hrhs] at hmul
          exact hmul
        exact normSq_add_le_sq_nonneg hKcPos.le
          (Arithmetic.mul_pos_direct (by decide +kernel) hBr).le hcLe hterm
  exact haux p.coefficients

/-! ## Quantitative irrationality constants and main proof -/

public section

/-- Tight polygon area enclosure `5/2 ≤ area ≤ 7/2` for every dyadic stage `≥ 2`. -/
theorem polygon_area_tight_bounds {stage : Nat} (hstage : 2 ≤ stage) :
    (5 / 2 : Rational) ≤ UnitCircle.Polygon.area (Rational.Pi.Polygon.dyadicExtra stage) ∧
      UnitCircle.Polygon.area (Rational.Pi.Polygon.dyadicExtra stage) ≤ (7 / 2 : Rational) := by
  have nested := Rational.Pi.Polygon.dyadic_frontier_refines hstage
  have inside := nested.contains (Rational.Pi.Polygon.area_in_frontier
    (Rational.Pi.Polygon.dyadicExtra stage))
  have hlo : (5 / 2 : Rational) ≤
      (integralBound (Rational.Pi.Endpoint.frontier (Rational.Pi.Polygon.dyadicExtra 2)).cells).lower := by
    decide +kernel
  have hhi : (integralBound (Rational.Pi.Endpoint.frontier (Rational.Pi.Polygon.dyadicExtra 2)).cells).upper ≤
      (7 / 2 : Rational) := by
    decide +kernel
  exact ⟨hlo.trans inside.1, inside.2.trans hhi⟩

/-- Explicit closed-form Niven polynomial degree for denominator `b`. -/
@[expose] def nivenDegree (b : Nat) : Nat :=
  let K := 16 * b
  2 * K + (14 + 2 * K * K)

/-- Explicit positive rational irrationality half-width `δ(b)` for `|π - a / b|`. -/
@[expose] def piIrrationalityDelta (b : Nat) : Rational :=
  let n := nivenDegree b
  let L : Rational := 1 / ((3 * 2 ^ n * factorial n : Nat) : Rational)
  let M : Rational := ((2 * (n + 1) * factorial (2 * n) * (5 * b) ^ n + 2 : Nat) : Rational)
  L / (8 * M * expBound 4)

/-- Explicit positive rational squared irrationality margin `δ(b)²` for `|π - a / b|²`. -/
@[expose] def piIrrationalityMarginSq (b : Nat) : Rational :=
  (piIrrationalityDelta b) ^ 2

/-- `piIrrationalityDelta b` is strictly positive for every `b : Nat`. -/
theorem piIrrationalityDelta_pos (b : Nat) : (0 : Rational) < piIrrationalityDelta b := by
  unfold piIrrationalityDelta
  have hL : (0 : Rational) < 1 / ((3 * 2 ^ nivenDegree b * factorial (nivenDegree b) : Nat) : Rational) :=
    Field.div_pos_direct (by decide +kernel)
      (natCast_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (factorial_pos _)))
  have hM : (0 : Rational) <
      ((2 * (nivenDegree b + 1) * factorial (2 * nivenDegree b) * (5 * b) ^ nivenDegree b + 2 : Nat) : Rational) :=
    natCast_pos (Nat.zero_lt_succ _)
  exact Field.div_pos_direct hL
    (Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct (by decide +kernel) hM) (expBound_pos 4))

/-- `piIrrationalityMarginSq b` is strictly positive for every `b : Nat`. -/
theorem piIrrationalityMarginSq_pos (b : Nat) : (0 : Rational) < piIrrationalityMarginSq b :=
  Arithmetic.pow_pos_direct (piIrrationalityDelta_pos b) 2

end

private theorem nivenDegree_upper_bound (b : Nat) :
    let n := nivenDegree b
    4 * expBound 2 * (((16 * b : Nat) : Rational) ^ n / (factorial n : Rational)) ≤ (1 / 4 : Rational) := by
  intro n
  let K : Nat := 16 * b
  let m : Nat := 14 + 2 * K * K
  have htail : ((K : Rational) ^ (2 * K + m)) / (factorial (2 * K + m) : Rational) ≤
      ((K : Rational) ^ (2 * K)) / ((2 ^ m : Nat) : Rational) :=
    pow_div_factorial_le_inv_two_pow (natCast_le (Nat.zero_le K)) (Basic.le_refl (K : Rational)) m
  have hpowK : K ^ (2 * K) ≤ 2 ^ (2 * K * K) := by
    have h1 := nat_pow_le_pow (nat_le_two_pow K) (2 * K)
    rw [pow_mul_nat 2 K (2 * K)] at h1
    have hidx : K * (2 * K) = 2 * K * K := by
      rw [Nat.mul_left_comm, ← Nat.mul_assoc]
    rw [hidx] at h1
    exact h1
  have h16E2 : 16 * expBound 2 = (((16 * 7 * 3 ^ 4 : Nat) : Rational)) := by
    unfold expBound
    rw [NatCast.mul, NatCast.mul, natCast_pow_rat 3 4]
    have h7 : ((2 * 2 + 3 : Nat) : Rational) = ((7 : Nat) : Rational) := rfl
    have h3 : ((2 + 1 : Nat) : Rational) = ((3 : Nat) : Rational) := rfl
    have h16 : (16 : Rational) = ((16 : Nat) : Rational) := by decide +kernel
    rw [h7, h3, show 2 * 2 = 4 from rfl, h16]
    ring1
  have h9072le : (16 * 7 * 3 ^ 4) * K ^ (2 * K) ≤ 2 ^ m := by
    have h14 : 16 * 7 * 3 ^ 4 ≤ 2 ^ 14 := by decide
    have hmul := Nat.mul_le_mul h14 hpowK
    rw [← Nat.pow_add] at hmul
    exact hmul
  have h2mPos : (0 : Rational) < ((2 ^ m : Nat) : Rational) :=
    natCast_pos (Nat.pow_pos (by decide))
  have hmul16 : 16 * expBound 2 * (((K : Rational) ^ n) / (factorial n : Rational)) ≤ 1 := by
    have hstep1 := Arithmetic.mul_le_mul_of_nonneg_left_direct htail
      (Arithmetic.mul_pos_direct (by decide +kernel : (0 : Rational) < 16) (expBound_pos 2)).le
    have hstep2 : 16 * expBound 2 * (((K : Rational) ^ (2 * K)) / ((2 ^ m : Nat) : Rational)) ≤ 1 := by
      rw [h16E2, ← natCast_pow_rat K (2 * K), Fraction.Field.div_eq_mul_inv_direct]
      have hlhs : ((16 * 7 * 3 ^ 4 : Nat) : Rational) *
            (((K ^ (2 * K) : Nat) : Rational) * ((2 ^ m : Nat) : Rational)⁻¹) =
          ((((16 * 7 * 3 ^ 4) * K ^ (2 * K) : Nat) : Rational)) / ((2 ^ m : Nat) : Rational) := by
        rw [NatCast.mul (16 * 7 * 3 ^ 4) (K ^ (2 * K)), Fraction.Field.div_eq_mul_inv_direct]
        ring1
      rw [hlhs]
      apply (Field.div_le_iff_pos h2mPos).mpr
      have hrat := natCast_le h9072le
      calc
        (((16 * 7 * 3 ^ 4) * K ^ (2 * K) : Nat) : Rational) ≤ ((2 ^ m : Nat) : Rational) := hrat
        _ = 1 * ((2 ^ m : Nat) : Rational) := by ring1
    exact hstep1.trans hstep2
  have hdiv4 := Arithmetic.mul_le_mul_of_nonneg_left_direct hmul16 (by decide +kernel : (0 : Rational) ≤ 1 / 4)
  have halg : (1 / 4 : Rational) * (16 * expBound 2 * (((K : Rational) ^ n) / (factorial n : Rational))) =
      4 * expBound 2 * (((K : Rational) ^ n) / (factorial n : Rational)) := by
    have h4 : (1 / 4 : Rational) * 16 = 4 := by decide +kernel
    calc
      (1 / 4 : Rational) * (16 * expBound 2 * (((K : Rational) ^ n) / (factorial n : Rational)))
          = ((1 / 4 : Rational) * 16) * expBound 2 * (((K : Rational) ^ n) / (factorial n : Rational)) := by ring1
      _ = 4 * expBound 2 * (((K : Rational) ^ n) / (factorial n : Rational)) := by rw [h4]
  have hrhs : (1 / 4 : Rational) * 1 = (1 / 4 : Rational) := by ring1
  rw [halg, hrhs] at hdiv4
  exact hdiv4

private theorem piIrrationalityDelta_le_half (b : Nat) :
    piIrrationalityDelta b ≤ (1 / 2 : Rational) := by
  unfold piIrrationalityDelta
  let n := nivenDegree b
  let L : Rational := 1 / ((3 * 2 ^ n * factorial n : Nat) : Rational)
  let M : Rational := ((2 * (n + 1) * factorial (2 * n) * (5 * b) ^ n + 2 : Nat) : Rational)
  have hdenPos : 0 < 8 * M * expBound 4 :=
    Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct (by decide +kernel) (natCast_pos (Nat.zero_lt_succ _)))
      (expBound_pos 4)
  have hLle1 : L ≤ 1 := by
    dsimp only [L]
    have hpos : (0 : Rational) < ((3 * 2 ^ n * factorial n : Nat) : Rational) :=
      natCast_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (factorial_pos n))
    apply (Field.div_le_iff_pos hpos).mpr
    have h1 : 1 ≤ 3 * 2 ^ n * factorial n :=
      Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (factorial_pos n)
    have hrat := natCast_le h1
    calc (1 : Rational) ≤ ((3 * 2 ^ n * factorial n : Nat) : Rational) := hrat
      _ = 1 * ((3 * 2 ^ n * factorial n : Nat) : Rational) := by ring1
  have hMge2 : (2 : Rational) ≤ M := natCast_le (Nat.le_add_left 2 _)
  have hE4ge1 : (1 : Rational) ≤ expBound 4 := by
    unfold expBound
    decide +kernel
  have hdenGe2 : (2 : Rational) ≤ 8 * M * expBound 4 := by
    have h1 : (2 : Rational) ≤ 8 * M := by
      have hm := Arithmetic.mul_le_mul_of_nonneg_left_direct hMge2 (by decide +kernel : (0 : Rational) ≤ 8)
      exact (by decide +kernel : (2 : Rational) ≤ 8 * 2).trans hm
    have hm2 := Arithmetic.mul_le_mul_of_nonneg_left_direct hE4ge1 ((by decide +kernel : (0 : Rational) ≤ 2).trans h1)
    calc (2 : Rational) ≤ 8 * M := h1
      _ = 8 * M * 1 := by ring1
      _ ≤ 8 * M * expBound 4 := hm2
  apply (Field.div_le_iff_pos hdenPos).mpr
  have h1 := Arithmetic.mul_le_mul_of_nonneg_left_direct hdenGe2 (by decide +kernel : (0 : Rational) ≤ 1 / 2)
  have h2 : (1 / 2 : Rational) * 2 = 1 := by decide +kernel
  rw [h2] at h1
  exact hLle1.trans h1

section
attribute [local irreducible] nivenDegree

private theorem pi_irrational_in_range {a b : Nat} (hb : 0 < b)
    (hlo : 2 * b < a) (hhi : a < 4 * b) :
    ∃ stage0 : Nat, ∀ stage : Nat, stage0 ≤ stage →
      piIrrationalityMarginSq b ≤
        normSq (realPoint (UnitCircle.Polygon.area (Rational.Pi.Polygon.dyadicExtra stage)) -
          realPoint ((a : Rational) / (b : Rational))) := by
  let r : Rational := (a : Rational) / (b : Rational)
  let n : Nat := nivenDegree b
  let L : Rational := 1 / ((3 * 2 ^ n * factorial n : Nat) : Rational)
  let M : Rational := ((2 * (n + 1) * factorial (2 * n) * (5 * b) ^ n + 2 : Nat) : Rational)
  let δ : Rational := piIrrationalityDelta b
  have hbPos : (0 : Rational) < (b : Rational) := natCast_pos hb
  have hrGt2 : (2 : Rational) < r := by
    apply (Field.lt_div_iff_pos hbPos).mpr
    have h := Fraction.Cast.Order.natCast_lt_direct hlo
    rw [NatCast.mul] at h
    exact h
  have hrLt4 : r < 4 := by
    apply (Field.div_lt_iff_pos hbPos).mpr
    have h := Fraction.Cast.Order.natCast_lt_direct hhi
    rw [NatCast.mul] at h
    exact h
  have hr0 : 0 ≤ r := (by decide +kernel : (0 : Rational) ≤ 2).trans hrGt2.le
  have hLpos : 0 < L :=
    Field.div_pos_direct (by decide +kernel)
      (natCast_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (factorial_pos n)))
  have hMpos : 0 < M := natCast_pos (Nat.zero_lt_succ _)
  have hδpos : 0 < δ := piIrrationalityDelta_pos b
  -- Choose `ε_euler > 0` so that `(T_N(I * area / 4)^4 + 1)` and `T_N(I * area) - T_N(I * area / 4)^4`
  -- each contribute `< L / (32 * M)`!
  let target : Rational := L / (32 * M)
  have htargetPos : 0 < target :=
    Field.div_pos_direct hLpos (Arithmetic.mul_pos_direct (by decide +kernel) hMpos)
  have htargetSqPos : 0 < target ^ 2 := Arithmetic.pow_pos_direct htargetPos 2
  let eulerNum : Rational := Fraction.Literal.rationalLiteral 1047976 1 (by decide)
  let stageE : Nat := Rounding.Floor.ceilNat (eulerNum / target ^ 2) + 4
  refine ⟨stageE, ?_⟩
  intro stage hstage
  cases Basic.le_total (piIrrationalityMarginSq b)
      (normSq (realPoint (UnitCircle.Polygon.area (Rational.Pi.Polygon.dyadicExtra stage)) - realPoint r)) with
  | inl hge => exact hge
  | inr hlt_le =>
      -- Assume for contradiction that `|area - r|² < δ²` (if equal, we are already done!)
      cases decEq (normSq (realPoint (UnitCircle.Polygon.area (Rational.Pi.Polygon.dyadicExtra stage)) -
          realPoint r)) (piIrrationalityMarginSq b) with
      | isTrue heq => rw [heq]
      | isFalse heq =>
        exfalso
        have hlt : normSq (realPoint (UnitCircle.Polygon.area (Rational.Pi.Polygon.dyadicExtra stage)) -
            realPoint r) < δ ^ 2 :=
          ⟨hlt_le, fun h1 => heq (Basic.le_antisymm _ _ hlt_le h1)⟩
        let x : Rational := UnitCircle.Polygon.area (Rational.Pi.Polygon.dyadicExtra stage)
        have hxBounds := Polygon.area_bounds stage
        have hx0 : 0 ≤ x := (by decide +kernel : (0 : Rational) ≤ 2).trans hxBounds.1
        have hx4 : x ≤ 4 := hxBounds.2
        have hstage4 : 4 ≤ stage := Nat.le_trans (Nat.le_add_left 4 _) hstage
        have hEulerClose : ∀ N : Nat, stage + 1 ≤ N →
            normSq ((truncatedExp (imagUnit * realPoint (x / 4)) N) ^ 4 + 1) ≤ target ^ 2 := by
          intro N hN
          have hd : stage ≤ N - 1 := Nat.le_sub_of_add_le hN
          have hN1 : (N - 1) + 1 = N := Nat.sub_add_cancel (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) hN)
          have he := Euler.truncatedExp_i_quarter_area_pow4_close_neg_one stage (N - 1) hstage4 hd
          dsimp only at he
          rw [hN1] at he
          have hsub : (truncatedExp (imagUnit * realPoint (x / 4)) N) ^ 4 - (-1 : Canonical) =
              (truncatedExp (imagUnit * realPoint (x / 4)) N) ^ 4 + 1 := by ring1
          have he' : normSq ((truncatedExp (imagUnit * realPoint (x / 4)) N) ^ 4 + 1) ≤
              eulerNum / (((2 ^ stage : Nat) : Rational) ^ 2) := by
            rw [← hsub]
            exact he
          have h2sqPos : (0 : Rational) < ((2 ^ stage : Nat) : Rational) ^ 2 :=
            Arithmetic.pow_pos_direct (natCast_pos (Nat.pow_pos (by decide))) 2
          have hstageLe2 : stage ≤ 2 ^ stage := nat_le_two_pow stage
          have hceil : eulerNum / target ^ 2 ≤ ((2 ^ stage : Nat) : Rational) ^ 2 := by
            have h1 := Rounding.Floor.le_natCast_ceilNat_of_nonneg
              (Field.div_nonneg_direct (by decide +kernel : (0 : Rational) ≤ eulerNum) htargetSqPos.le)
            have h2 : ((Rounding.Floor.ceilNat (eulerNum / target ^ 2) : Nat) : Rational) ≤ (stage : Rational) :=
              natCast_le (Nat.le_trans (Nat.le_add_right _ 4) hstage)
            have h3 : (stage : Rational) ≤ ((2 ^ stage : Nat) : Rational) := natCast_le hstageLe2
            have h1le : (1 : Rational) ≤ ((2 ^ stage : Nat) : Rational) :=
              natCast_le (Nat.pow_pos (by decide : 0 < 2))
            have hsq : ((2 ^ stage : Nat) : Rational) ≤ ((2 ^ stage : Nat) : Rational) ^ 2 := by
              have h2sPos : (0 : Rational) ≤ ((2 ^ stage : Nat) : Rational) :=
                (natCast_pos (Nat.pow_pos (n := stage) (by decide : 0 < 2))).le
              have hm := Arithmetic.mul_le_mul_of_nonneg_left_direct h1le h2sPos
              calc ((2 ^ stage : Nat) : Rational) = ((2 ^ stage : Nat) : Rational) * 1 := by ring1
                _ ≤ ((2 ^ stage : Nat) : Rational) * ((2 ^ stage : Nat) : Rational) := hm
                _ = ((2 ^ stage : Nat) : Rational) ^ 2 := by ring1
            exact ((h1.trans h2).trans h3).trans hsq
          have hdivLe : eulerNum / ((2 ^ stage : Nat) : Rational) ^ 2 ≤ target ^ 2 := by
            apply (Field.div_le_iff_pos h2sqPos).mpr
            have hmul := Arithmetic.mul_le_mul_of_nonneg_left_direct hceil htargetSqPos.le
            have hcancel : target ^ 2 * (eulerNum / target ^ 2) = eulerNum := by
              rw [Fraction.Field.mul_comm]
              exact Fraction.Field.div_mul_cancel_of_ne eulerNum (target ^ 2) htargetSqPos.ne'
            rw [hcancel] at hmul
            exact hmul
          exact he'.trans hdivLe
        let N_eul : Nat := stage + 1
        -- Bound `T_N(I * x / 4)^4 - T_N(I * x)` via `exists_truncatedExp_pow_close`
        obtain ⟨N_pow, hN_pow⟩ := exists_truncatedExp_pow_close
          (imagUnit * realPoint (x / 4)) 4 (target ^ 2) htargetSqPos
        -- Bound `H(t)` on `[0, 4]` for the tail integral `err_4`
        obtain ⟨BH, hBHpos, hBH⟩ := poly_interval_normSq_bound (nivenH a b n)
        -- Pick `N_tail` so `4 * (4^N / N!) * BH ≤ L / 8`
        have htailReqPos : 0 < L / (32 * BH) :=
          Field.div_pos_direct hLpos (Arithmetic.mul_pos_direct (by decide +kernel) hBHpos)
        obtain ⟨N_tail, hN_tail⟩ := exists_pow_div_factorial_le 4 (by decide +kernel : (0 : Rational) ≤ 4)
          (L / (32 * BH)) htailReqPos
        -- Pick `N_cauchy` so the Cauchy-product error on `[0, r/2]` contributes `≤ L / 8`
        let C_c : Rational := 4 * (expBound 2 + expBound 6)
        have hCcPos : 0 < C_c :=
          Arithmetic.mul_pos_direct (by decide +kernel)
            (Arithmetic.add_pos_of_pos_of_nonneg_direct (expBound_pos 2) (expBound_pos 6).le)
        have hcauchyReqPos : 0 < L / (8 * C_c) :=
          Field.div_pos_direct hLpos (Arithmetic.mul_pos_direct (by decide +kernel) hCcPos)
        obtain ⟨N_c1, hN_c1⟩ := exists_pow_div_factorial_le 6 (by decide +kernel : (0 : Rational) ≤ 6)
          (L / (8 * C_c)) hcauchyReqPos
        -- Choose `m : Nat` so `N = 4 * m + 3` exceeds `N_eul`, `N_pow`, `N_tail`, `N_c1`!
        let m : Nat := N_eul + N_pow + N_tail + N_c1 + 1
        let N : Nat := 4 * m + 3
        have hmLeN : m ≤ N :=
          Nat.le_trans (Nat.le_mul_of_pos_left m (by decide : 0 < 4)) (Nat.le_add_right _ 3)
        have hN_ge_eul : N_eul ≤ N :=
          Nat.le_trans (Nat.le_add_right _ _)
            (Nat.le_trans (Nat.le_add_right _ _)
              (Nat.le_trans (Nat.le_add_right _ _)
                (Nat.le_trans (Nat.le_add_right _ _) hmLeN)))
        have hN_ge_pow : N_pow ≤ N :=
          Nat.le_trans (Nat.le_add_left _ _)
            (Nat.le_trans (Nat.le_add_right _ _)
              (Nat.le_trans (Nat.le_add_right _ _)
                (Nat.le_trans (Nat.le_add_right _ _) hmLeN)))
        have hN_ge_tail : N_tail ≤ N :=
          Nat.le_trans (Nat.le_add_left _ _)
            (Nat.le_trans (Nat.le_add_right _ _)
              (Nat.le_trans (Nat.le_add_right _ _) hmLeN))
        have hN_ge_c1 : N_c1 ≤ N :=
          Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ _) hmLeN)
        -- Step 1: Bound `normSq (truncatedExp (I * r) N + 1) ≤ (L / (4 * M))^2`
        have h4x : ((4 : Nat) : Canonical) * (imagUnit * realPoint (x / 4)) = imagUnit * realPoint x := by
          rw [← realPoint_natCast 4]
          have hmul4 : (4 : Rational) * (x / 4) = x := by
            rw [Fraction.Field.mul_comm]
            exact Fraction.Field.div_mul_cancel_of_ne x 4 (by decide +kernel)
          calc
            realPoint 4 * (imagUnit * realPoint (x / 4))
                = imagUnit * (realPoint 4 * realPoint (x / 4)) := by ring1
            _ = imagUnit * realPoint (4 * (x / 4)) := by rw [← realPoint_mul]
            _ = imagUnit * realPoint x := by rw [hmul4]
        have hEulerTerm : normSq ((truncatedExp (imagUnit * realPoint (x / 4)) N) ^ 4 + 1) ≤ target ^ 2 :=
          hEulerClose N hN_ge_eul
        have hPowTerm : normSq (truncatedExp (imagUnit * realPoint x) N -
            (truncatedExp (imagUnit * realPoint (x / 4)) N) ^ 4) ≤ target ^ 2 := by
          have h := hN_pow N hN_ge_pow
          rw [h4x] at h
          have hneg : truncatedExp (imagUnit * realPoint x) N -
                (truncatedExp (imagUnit * realPoint (x / 4)) N) ^ 4 =
              -((truncatedExp (imagUnit * realPoint (x / 4)) N) ^ 4 -
                truncatedExp (imagUnit * realPoint x) N) := by ring1
          rw [hneg, Norm.Basic.normSq_neg]
          exact h
        have hLipTerm : normSq (truncatedExp (imagUnit * realPoint r) N -
            truncatedExp (imagUnit * realPoint x) N) ≤ (L / (8 * M)) ^ 2 := by
          have hIr : normSq (imagUnit * realPoint r) ≤ (4 : Rational) ^ 2 := by
            rw [Norm.Basic.normSq_mul, RationalEmbedding.normSq_realPoint]
            have hI1 : normSq imagUnit = 1 := by decide +kernel
            rw [hI1]
            have hsq := Arithmetic.pow_le_pow_direct hr0 hrLt4.le 2
            have hr2 : 1 * r ^ 2 = r ^ 2 := by ring1
            rw [hr2]
            exact hsq
          have hIx : normSq (imagUnit * realPoint x) ≤ (4 : Rational) ^ 2 := by
            rw [Norm.Basic.normSq_mul, RationalEmbedding.normSq_realPoint]
            have hI1 : normSq imagUnit = 1 := by decide +kernel
            rw [hI1]
            have hsq := Arithmetic.pow_le_pow_direct hx0 hx4 2
            have hx2 : 1 * x ^ 2 = x ^ 2 := by ring1
            rw [hx2]
            exact hsq
          have hlip := truncatedExp_sub_normSq_le hIr hIx N
          have hdiffEq : normSq (imagUnit * realPoint r - imagUnit * realPoint x) =
              normSq (realPoint x - realPoint r) := by
            have h1 : imagUnit * realPoint r - imagUnit * realPoint x =
                (-imagUnit) * (realPoint x - realPoint r) := by ring1
            rw [h1, Norm.Basic.normSq_mul]
            have hI1 : normSq (-imagUnit) = 1 := by decide +kernel
            rw [hI1]
            ring1
          rw [hdiffEq] at hlip
          have hmul := Arithmetic.mul_le_mul_of_nonneg_left_direct hlt.le
            (Arithmetic.pow_nonneg_direct (expBound_pos 4).le 2)
          have hcancel : (expBound 4) ^ 2 * δ ^ 2 = (L / (8 * M)) ^ 2 := by
            dsimp only [δ, piIrrationalityDelta, n, L, M]
            rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
              Fraction.Field.inv_mul_direct]
            have hEne : expBound 4 ≠ 0 := (expBound_pos 4).ne'
            have hEcancel : expBound 4 * (expBound 4)⁻¹ = 1 := Fraction.Field.mul_inv_cancel _ hEne
            calc
              (expBound 4) ^ 2 * (L * ((8 * M)⁻¹ * (expBound 4)⁻¹)) ^ 2
                  = (L * (8 * M)⁻¹) ^ 2 * (expBound 4 * (expBound 4)⁻¹) ^ 2 := by ring1
              _ = (L * (8 * M)⁻¹) ^ 2 * 1 ^ 2 := by rw [hEcancel]
              _ = (L * (8 * M)⁻¹) ^ 2 := by ring1
          rw [hcancel] at hmul
          exact hlip.trans hmul
        have hTrPlus1 : normSq (truncatedExp (imagUnit * realPoint r) N + 1) ≤ (L / (4 * M)) ^ 2 := by
          have hsplit : truncatedExp (imagUnit * realPoint r) N + 1 =
              (truncatedExp (imagUnit * realPoint r) N - truncatedExp (imagUnit * realPoint x) N) +
              ((truncatedExp (imagUnit * realPoint x) N -
                  (truncatedExp (imagUnit * realPoint (x / 4)) N) ^ 4) +
                ((truncatedExp (imagUnit * realPoint (x / 4)) N) ^ 4 + 1)) := by ring1
          rw [hsplit]
          have h23 := normSq_add_le_sq_nonneg htargetPos.le htargetPos.le hPowTerm hEulerTerm
          have h123 := normSq_add_le_sq_nonneg
            (Field.div_pos_direct hLpos (Arithmetic.mul_pos_direct (by decide +kernel) hMpos)).le
            (Arithmetic.add_pos_of_pos_of_nonneg_direct htargetPos htargetPos.le).le
            hLipTerm h23
          have hsumLe : L / (8 * M) + (target + target) ≤ L / (4 * M) := by
            dsimp only [target]
            rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
              Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct,
              Fraction.Field.inv_mul_direct, Fraction.Field.inv_mul_direct]
            have hcoeff : (8 : Rational)⁻¹ + ((32 : Rational)⁻¹ + (32 : Rational)⁻¹) ≤ (4 : Rational)⁻¹ := by
              decide +kernel
            have hMinv : (0 : Rational) ≤ M⁻¹ := by
              have h := (Field.div_pos_direct (by decide +kernel : (0 : Rational) < 1) hMpos).le
              rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.one_mul] at h
              exact h
            have hLM : 0 ≤ L * M⁻¹ := Arithmetic.mul_nonneg_direct hLpos.le hMinv
            have hmul := Arithmetic.mul_le_mul_of_nonneg_left_direct hcoeff hLM
            calc
              L * ((8 : Rational)⁻¹ * M⁻¹) + (L * ((32 : Rational)⁻¹ * M⁻¹) + L * ((32 : Rational)⁻¹ * M⁻¹))
                  = (L * M⁻¹) * ((8 : Rational)⁻¹ + ((32 : Rational)⁻¹ + (32 : Rational)⁻¹)) := by ring1
              _ ≤ (L * M⁻¹) * (4 : Rational)⁻¹ := hmul
              _ = L * ((4 : Rational)⁻¹ * M⁻¹) := by ring1
          have hsumNonneg : 0 ≤ L / (8 * M) + (target + target) :=
            (Arithmetic.add_pos_of_pos_of_nonneg_direct
              (Field.div_pos_direct hLpos (Arithmetic.mul_pos_direct (by decide +kernel) hMpos))
              (Arithmetic.add_pos_of_pos_of_nonneg_direct htargetPos htargetPos.le).le).le
          exact h123.trans (Arithmetic.pow_le_pow_direct hsumNonneg hsumLe 2)
        -- Step 2: Apply Niven integration by parts at degree `N = (4 * m + 2) + 1`!
        have hNsucc : N = (4 * m + 2) + 1 := rfl
        have hibp := niven_integration_by_parts a b n (4 * m + 2) r
        rw [← hNsucc] at hibp
        obtain ⟨hGr, hG'r⟩ := nivenG_r_and_deriv_r hb n
        have hGZ := (nivenG_and_deriv_zero_int a b n).1
        obtain ⟨Z, hZ, _⟩ := hGZ
        have hHsum : Evaluation.eval (nivenH a b n) (realPoint r) + Evaluation.eval (nivenH a b n) 0 =
            -imagUnit * realPoint (((2 * Z : Int) : Rational)) := by
          unfold nivenH
          rw [Evaluation.eval_add, Evaluation.eval_add, Evaluation.eval_scale, Evaluation.eval_scale,
            hGr, hG'r, hZ]
          have h2Z : ((2 * Z : Int) : Rational) = 2 * (Z : Rational) := by
            rw [IntCast.intCast_mul]; rfl
          rw [h2Z]
          apply Basic.Canonical.ext
          · change -(Evaluation.eval (Derivative.derivative (nivenG a b n)) 0).re +
                ((-0 : Rational) * (Z : Rational) - (-1) * 0) +
                ((Evaluation.eval (Derivative.derivative (nivenG a b n)) 0).re +
                  ((-0 : Rational) * (Z : Rational) - (-1) * 0)) =
              (-0 : Rational) * (2 * (Z : Rational)) - (-1) * 0
            ring1
          · change -(Evaluation.eval (Derivative.derivative (nivenG a b n)) 0).im +
                ((-0 : Rational) * 0 + (-1) * (Z : Rational)) +
                ((Evaluation.eval (Derivative.derivative (nivenG a b n)) 0).im +
                  ((-0 : Rational) * 0 + (-1) * (Z : Rational))) =
              (-0 : Rational) * 0 + (-1) * (2 * (Z : Rational))
            ring1
        -- Rearrange IBP to isolate `I * (2 * Z)`:
        -- `I * (2 * Z) = mainInt - tailInt - (T_N(I r) + 1) * H(r)`
        let mainInt := Integral.definiteIntegral
          (Arithmetic.mul (substScale imagUnit (fwdTruncatedExpPoly N)) (nivenPoly a b n)) 0 (realPoint r)
        let tailInt := imagUnit * Integral.definiteIntegral
          (Arithmetic.mul (substScale imagUnit (fwdTaylorTermPoly N)) (nivenH a b n)) 0 (realPoint r)
        let bdryErr := (truncatedExp (imagUnit * realPoint r) N + 1) *
          Evaluation.eval (nivenH a b n) (realPoint r)
        have h2Zeq : ((2 * Z : Int) : Rational) = mainInt.im - tailInt.im - bdryErr.im := by
          have hC : imagUnit * realPoint (((2 * Z : Int) : Rational)) = mainInt - tailInt - bdryErr := by
            have hnegH : -(Evaluation.eval (nivenH a b n) (realPoint r) + Evaluation.eval (nivenH a b n) 0) =
                imagUnit * realPoint (((2 * Z : Int) : Rational)) := by
              rw [hHsum]; ring1
            rw [← hnegH]
            dsimp only [mainInt, tailInt, bdryErr]
            rw [← hibp]
            ring1
          have him := congrArg Basic.Canonical.im hC
          have hlhs : (imagUnit * realPoint (((2 * Z : Int) : Rational))).im = ((2 * Z : Int) : Rational) := by
            change (0 : Rational) * 0 + 1 * ((2 * Z : Int) : Rational) = _
            ring1
          rw [hlhs] at him
          exact him
        -- Step 3: Bound `bdryErr.im` by `L / 4`!
        have hbdryBound : -(L / 4) ≤ bdryErr.im ∧ bdryErr.im ≤ L / 4 := by
          apply abs_bound_of_sq_le (Field.div_pos_direct hLpos (by decide +kernel)).le
          have h1 := im_sq_le_normSq bdryErr
          dsimp only [bdryErr] at h1 ⊢
          rw [Norm.Basic.normSq_mul] at h1
          have haLe : a ≤ 4 * b := Nat.le_of_lt hhi
          have hHrBound := nivenH_r_normSq_le hb haLe n
          have hB1leM : (((2 * (n + 1) * factorial (2 * n) * (5 * b) ^ n : Nat) : Rational)) ≤ M :=
            natCast_le (Nat.le_add_right _ 2)
          have hHrM : normSq (Evaluation.eval (nivenH a b n) (realPoint r)) ≤ M ^ 2 :=
            hHrBound.trans (Arithmetic.pow_le_pow_direct (natCast_le (Nat.zero_le _)) hB1leM 2)
          have hmul := Arithmetic.mul_le_mul_direct hTrPlus1 hHrM
            (Norm.Basic.normSq_nonneg _) (Arithmetic.pow_nonneg_direct (Field.div_pos_direct hLpos
              (Arithmetic.mul_pos_direct (by decide +kernel) hMpos)).le 2)
          have hcancel : (L / (4 * M)) ^ 2 * M ^ 2 = (L / 4) ^ 2 := by
            rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
              Fraction.Field.inv_mul_direct]
            have hMc : M * M⁻¹ = 1 := Fraction.Field.mul_inv_cancel M hMpos.ne'
            calc
              (L * ((4 : Rational)⁻¹ * M⁻¹)) ^ 2 * M ^ 2
                  = (L * (4 : Rational)⁻¹) ^ 2 * (M * M⁻¹) ^ 2 := by ring1
              _ = (L * (4 : Rational)⁻¹) ^ 2 * 1 ^ 2 := by rw [hMc]
              _ = (L * (4 : Rational)⁻¹) ^ 2 := by ring1
          rw [hcancel] at hmul
          exact h1.trans hmul
        -- Step 4: Bound `tailInt.im` by `L / 8`!
        have htailBound : -(L / 8) ≤ tailInt.im ∧ tailInt.im ≤ L / 8 := by
          apply abs_bound_of_sq_le (Field.div_pos_direct hLpos (by decide +kernel)).le
          have h1 : tailInt.im ^ 2 ≤ 1 * (r ^ 2 * normSq (Integral.definiteIntegral
              (substScale (realPoint r)
                (Arithmetic.mul (substScale imagUnit (fwdTaylorTermPoly N)) (nivenH a b n))) 0 1)) := by
            have hbase := im_sq_le_normSq tailInt
            have hrw : normSq tailInt = 1 * (r ^ 2 * normSq (Integral.definiteIntegral
                (substScale (realPoint r)
                  (Arithmetic.mul (substScale imagUnit (fwdTaylorTermPoly N)) (nivenH a b n))) 0 1)) := by
              dsimp only [tailInt]
              rw [Norm.Basic.normSq_mul, Hermite.definiteIntegral_zero_eq_mul_unit (realPoint r),
                Norm.Basic.normSq_mul, RationalEmbedding.normSq_realPoint]
              have hI1 : normSq imagUnit = 1 := by decide +kernel
              rw [hI1]
            rw [← hrw]
            exact hbase
          have hIntBound : normSq (Integral.definiteIntegral
              (substScale (realPoint r)
                (Arithmetic.mul (substScale imagUnit (fwdTaylorTermPoly N)) (nivenH a b n))) 0 1) ≤
              (L / 32) ^ 2 := by
            have hL32pos : 0 ≤ L / 32 := (Field.div_pos_direct hLpos (by decide +kernel)).le
            have hsq : (L / 32) ^ 2 = (L / 32) * (L / 32) := by ring1
            rw [hsq]
            apply definiteIntegral_normSq_le_of_unit_bound _ (L / 32) hL32pos
            intro u hu0 hu1
            rw [Hermite.eval_substScale, Evaluation.eval_mul, Hermite.eval_substScale,
              eval_fwdTaylorTermPoly, Norm.Basic.normSq_mul]
            have hru0 : 0 ≤ r * u := Arithmetic.mul_nonneg_direct hr0 hu0
            have hru4 : r * u ≤ 4 := by
              have hmul := Arithmetic.mul_le_mul_of_nonneg_left_direct hu1 hr0
              calc r * u ≤ r * 1 := hmul
                _ = r := by ring1
                _ ≤ 4 := hrLt4.le
            have hHru : normSq (Evaluation.eval (nivenH a b n) (realPoint r * realPoint u)) ≤ BH ^ 2 := by
              rw [← realPoint_mul]
              exact hBH (r * u) hru0 hru4
            have hTterm : normSq (taylorTerm (imagUnit * (realPoint r * realPoint u)) N) ≤
                (L / (32 * BH)) ^ 2 := by
              unfold taylorTerm
              rw [Scale.normSq_scale, ← realPoint_mul]
              have hpowNorm : normSq ((imagUnit * realPoint (r * u)) ^ N) ≤ ((4 : Rational) ^ N) ^ 2 := by
                have hbase : normSq (imagUnit * realPoint (r * u)) ≤ (4 : Rational) ^ 2 := by
                  rw [Norm.Basic.normSq_mul, RationalEmbedding.normSq_realPoint]
                  have hI : normSq imagUnit = 1 := by decide +kernel
                  rw [hI]
                  have hsq4 := Arithmetic.pow_le_pow_direct hru0 hru4 2
                  have hrew : 1 * (r * u) ^ 2 = (r * u) ^ 2 := by ring1
                  rw [hrew]
                  exact hsq4
                have hnp : ∀ (z : Canonical) (k : Nat), normSq (z ^ k) = (normSq z) ^ k := by
                  intro z k
                  induction k with
                  | zero => rw [pow_zero, pow_zero, Norm.Basic.normSq_one]
                  | succ k ihk => rw [pow_succ, pow_succ, Norm.Basic.normSq_mul, ihk]
                rw [hnp]
                have h1p := Arithmetic.pow_le_pow_direct (Norm.Basic.normSq_nonneg _) hbase N
                have hsqp : ∀ k : Nat, ((4 : Rational) ^ 2) ^ k = ((4 : Rational) ^ k) ^ 2 := by
                  intro k
                  induction k with
                  | zero => decide +kernel
                  | succ k ihk => rw [pow_succ ((4 : Rational) ^ 2) k, pow_succ (4 : Rational) k, ihk]; ring1
                rw [hsqp N] at h1p
                exact h1p
              have hmul := Arithmetic.mul_le_mul_of_nonneg_left_direct hpowNorm
                (Arithmetic.sq_nonneg_direct (1 / (factorial N : Rational)))
              have hrhs : (1 / (factorial N : Rational)) ^ 2 * ((4 : Rational) ^ N) ^ 2 =
                  ((4 : Rational) ^ N / (factorial N : Rational)) ^ 2 := by
                rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
                ring1
              rw [hrhs] at hmul
              have htailN := hN_tail N hN_ge_tail
              have h4Nnonneg : 0 ≤ (4 : Rational) ^ N / (factorial N : Rational) :=
                Field.div_nonneg_direct (Arithmetic.pow_nonneg_direct (by decide +kernel) N)
                  (natCast_pos (factorial_pos N)).le
              exact hmul.trans (Arithmetic.pow_le_pow_direct h4Nnonneg htailN 2)
            have hmul := Arithmetic.mul_le_mul_direct hTterm hHru
              (Norm.Basic.normSq_nonneg _) (Arithmetic.sq_nonneg_direct _)
            have hcancel : (L / (32 * BH)) ^ 2 * BH ^ 2 = (L / 32) * (L / 32) := by
              rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
                Fraction.Field.inv_mul_direct]
              have hBc : BH * BH⁻¹ = 1 := Fraction.Field.mul_inv_cancel BH hBHpos.ne'
              calc
                (L * ((32 : Rational)⁻¹ * BH⁻¹)) ^ 2 * BH ^ 2
                    = (L * (32 : Rational)⁻¹) ^ 2 * (BH * BH⁻¹) ^ 2 := by ring1
                _ = (L * (32 : Rational)⁻¹) ^ 2 * 1 ^ 2 := by rw [hBc]
                _ = (L * (32 : Rational)⁻¹) * (L * (32 : Rational)⁻¹) := by ring1
            rw [hcancel] at hmul
            exact hmul
          have hr2le16 : r ^ 2 ≤ 16 := by
            have h := Arithmetic.pow_le_pow_direct hr0 hrLt4.le 2
            have h16 : (4 : Rational) ^ 2 = 16 := by decide +kernel
            rw [h16] at h
            exact h
          have hmul := Arithmetic.mul_le_mul_direct hr2le16 hIntBound
            (Norm.Basic.normSq_nonneg _) (by decide +kernel : (0 : Rational) ≤ 16)
          have hfinal : 1 * (16 * (L / 32) ^ 2) = (L / 8) ^ 2 := by
            rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
            have hc : (16 : Rational) * ((32 : Rational)⁻¹) ^ 2 = ((8 : Rational)⁻¹) ^ 2 := by
              decide +kernel
            calc
              1 * (16 * (L * (32 : Rational)⁻¹) ^ 2)
                  = (16 * ((32 : Rational)⁻¹) ^ 2) * L ^ 2 := by ring1
              _ = ((8 : Rational)⁻¹) ^ 2 * L ^ 2 := by rw [hc]
              _ = (L * (8 : Rational)⁻¹) ^ 2 := by ring1
          have h1' : tailInt.im ^ 2 ≤ 1 * (16 * (L / 32) ^ 2) := by
            have hmul1 := Arithmetic.mul_le_mul_of_nonneg_left_direct hmul (by decide +kernel : (0 : Rational) ≤ 1)
            exact h1.trans hmul1
          rw [hfinal] at h1'
          exact h1'
        -- Step 5: Split `mainInt` over `[0, r/2]` + `[r/2, r]` via symmetry `t = r - u`!
        let fP := nivenPoly a b n
        let EN := substScale imagUnit (fwdTruncatedExpPoly N)
        let ENrev := Affine.affine EN (realPoint r) (-1)
        let pairPoly := Arithmetic.mul (Arithmetic.add EN ENrev) fP
        have hmainEq : mainInt = Integral.definiteIntegral pairPoly 0 (realPoint (r / 2)) := by
          dsimp only [mainInt]
          have hconcat := Integral.definiteIntegral_concat (Arithmetic.mul EN fP)
            0 (realPoint (r / 2)) (realPoint r)
          have haff := Affine.Integral.definiteIntegral_affine (Arithmetic.mul EN fP)
            (realPoint r) (-1) (realPoint (r / 2)) 0
          have hstart : realPoint r + (-1 : Canonical) * realPoint (r / 2) = realPoint (r / 2) := by
            rw [realPoint_add_neg_one_mul]
            congr 1
            rw [Fraction.Field.div_eq_mul_inv_direct]
            have h2 : (2 : Rational) * (2 : Rational)⁻¹ = 1 :=
              Fraction.Field.mul_inv_cancel 2 (by decide +kernel)
            calc
              r - r * (2 : Rational)⁻¹
                  = (2 * (2 : Rational)⁻¹) * r - r * (2 : Rational)⁻¹ := by rw [h2]; ring1
              _ = r * (2 : Rational)⁻¹ := by ring1
          have hfin : realPoint r + (-1 : Canonical) * 0 = realPoint r := by ring1
          rw [hstart, hfin, Integral.definiteIntegral_reverse _ 0 (realPoint (r / 2))] at haff
          have hsecond : Integral.definiteIntegral (Arithmetic.mul EN fP) (realPoint (r / 2)) (realPoint r) =
              Integral.definiteIntegral (Affine.affine (Arithmetic.mul EN fP) (realPoint r) (-1))
                0 (realPoint (r / 2)) := by
            rw [← haff]
            ring1
          have haffSym : Coefficient.CoefficientwiseEqual
              (Affine.affine (Arithmetic.mul EN fP) (realPoint r) (-1))
              (Arithmetic.mul ENrev fP) := by
            intro d
            rw [affine_mul EN fP (realPoint r) (-1) d,
              coefficient_mul_congr (fun _ => rfl) (nivenPoly_symmetric (a := a) hb n) d]
          have hsecond' := Integral.definiteIntegral_eq_of_coefficientwise haffSym 0 (realPoint (r / 2))
          rw [hconcat, hsecond, hsecond', ← Integral.definiteIntegral_add]
          apply Integral.definiteIntegral_eq_of_coefficientwise
          intro d
          rw [Arithmetic.coefficient_add]
          exact (Arithmetic.coefficient_mul_add_left EN ENrev fP d).symm
        -- Now evaluate `(eval pairPoly (realPoint u)).im` for `u ∈ [0, r/2] ⊆ [0, 2]`!
        have hhalfGt1 : (1 : Rational) < r / 2 := by
          apply (Field.lt_div_iff_pos (by decide +kernel : (0 : Rational) < 2)).mpr
          have h2 : (1 : Rational) * 2 = 2 := by decide +kernel
          rw [h2]; exact hrGt2
        have hhalfLt2 : r / 2 < 2 := by
          apply (Field.div_lt_iff_pos (by decide +kernel : (0 : Rational) < 2)).mpr
          have h4 : (2 : Rational) * 2 = 4 := by decide +kernel
          rw [h4]; exact hrLt4
        -- Pointwise helper for `eval pairPoly (realPoint u)` on `[0, r/2]`:
        have hpairEval : ∀ u : Rational, 0 ≤ u → u ≤ r / 2 →
            let fVal : Rational := (u * ((a : Rational) - (b : Rational) * u)) ^ n / (factorial n : Rational)
            (Evaluation.eval pairPoly (realPoint u)).im =
              (2 * (truncatedExp (imagUnit * realPoint u) N).im +
                ((truncatedExp (imagUnit * realPoint r) N + 1) *
                    truncatedExp (-imagUnit * realPoint u) N +
                  (truncatedExp (imagUnit * realPoint (r - u)) N -
                    truncatedExp (imagUnit * realPoint r) N *
                      truncatedExp (-imagUnit * realPoint u) N)).im) * fVal ∧
            0 ≤ fVal ∧
            fVal ≤ ((16 * b : Nat) : Rational) ^ n / (factorial n : Rational) ∧
            -(L / 4) ≤ ((truncatedExp (imagUnit * realPoint r) N + 1) *
                truncatedExp (-imagUnit * realPoint u) N +
              (truncatedExp (imagUnit * realPoint (r - u)) N -
                truncatedExp (imagUnit * realPoint r) N *
                  truncatedExp (-imagUnit * realPoint u) N)).im * fVal ∧
            ((truncatedExp (imagUnit * realPoint r) N + 1) *
                truncatedExp (-imagUnit * realPoint u) N +
              (truncatedExp (imagUnit * realPoint (r - u)) N -
                truncatedExp (imagUnit * realPoint r) N *
                  truncatedExp (-imagUnit * realPoint u) N)).im * fVal ≤ L / 4 := by
          intro u hu0 huHalf fVal
          have hu2 : u ≤ 2 := huHalf.trans hhalfLt2.le
          have huR : u ≤ r := by
            have h2 := hhalfGt1.le
            have hle : r / 2 ≤ r := by
              apply (Field.div_le_iff_pos (by decide +kernel : (0 : Rational) < 2)).mpr
              have h1 : r * 1 ≤ r * 2 := Arithmetic.mul_le_mul_of_nonneg_left_direct
                (by decide +kernel : (1 : Rational) ≤ 2) hr0
              calc r = r * 1 := by ring1
                _ ≤ r * 2 := h1
            exact huHalf.trans hle
          have habu0 : 0 ≤ (a : Rational) - (b : Rational) * u := by
            have hmul := Arithmetic.mul_le_mul_of_nonneg_left_direct huR hbPos.le
            have hbr : (b : Rational) * r = (a : Rational) := by
              dsimp only [r]
              rw [Fraction.Field.mul_comm]
              exact Fraction.Field.div_mul_cancel_of_ne _ _ hbPos.ne'
            rw [hbr] at hmul
            exact Arithmetic.sub_nonneg_direct hmul
          have habu4b : (a : Rational) - (b : Rational) * u ≤ (4 * b : Nat) := by
            have h1 : (a : Rational) - (b : Rational) * u ≤ (a : Rational) := by
              have h0 := Arithmetic.mul_nonneg_direct hbPos.le hu0
              have hsub := Arithmetic.sub_le_sub_left_direct h0 (a : Rational)
              calc (a : Rational) - (b : Rational) * u ≤ (a : Rational) - 0 := hsub
                _ = (a : Rational) := by ring1
            exact h1.trans (natCast_le (Nat.le_of_lt hhi))
          have hf0 : 0 ≤ fVal :=
            Field.div_nonneg_direct
              (Arithmetic.pow_nonneg_direct (Arithmetic.mul_nonneg_direct hu0 habu0) n)
              (natCast_pos (factorial_pos n)).le
          have hfMax : fVal ≤ ((16 * b : Nat) : Rational) ^ n / (factorial n : Rational) := by
            have hprod : u * ((a : Rational) - (b : Rational) * u) ≤ ((16 * b : Nat) : Rational) := by
              have h4 : u ≤ 4 := hu2.trans (by decide +kernel)
              have hm := Arithmetic.mul_le_mul_direct h4 habu4b habu0 (by decide +kernel : (0 : Rational) ≤ 4)
              have h16 : (4 : Rational) * ((4 * b : Nat) : Rational) = ((16 * b : Nat) : Rational) := by
                rw [NatCast.mul, NatCast.mul]
                have h44 : (4 : Rational) * 4 = 16 := by decide +kernel
                calc (4 : Rational) * ((4 : Rational) * (b : Rational))
                    = (4 * 4) * (b : Rational) := by ring1
                  _ = 16 * (b : Rational) := by rw [h44]
              rw [h16] at hm
              exact hm
            have hpow := Arithmetic.pow_le_pow_direct (Arithmetic.mul_nonneg_direct hu0 habu0) hprod n
            dsimp only [fVal]
            rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
            have hinv0 : (0 : Rational) ≤ (factorial n : Rational)⁻¹ := by
              have h := (Field.div_pos_direct (by decide +kernel : (0 : Rational) < 1)
                (natCast_pos (factorial_pos n))).le
              rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.one_mul] at h
              exact h
            exact Arithmetic.mul_le_mul_of_nonneg_right_direct hpow hinv0
          have hfLeQuarter : 4 * expBound 2 * fVal ≤ (1 / 4 : Rational) := by
            have h1 := Arithmetic.mul_le_mul_of_nonneg_left_direct hfMax
              (Arithmetic.mul_pos_direct (by decide +kernel : (0 : Rational) < 4) (expBound_pos 2)).le
            exact h1.trans (nivenDegree_upper_bound b)
          have hfLeInvE2 : expBound 2 * fVal ≤ 1 := by
            have h1 := hfLeQuarter
            have h2 := Arithmetic.mul_le_mul_of_nonneg_left_direct h1 (by decide +kernel : (0 : Rational) ≤ 1 / 4)
            have hL1 : (1 / 4 : Rational) * (4 * expBound 2 * fVal) = expBound 2 * fVal := by
              have hc : (1 / 4 : Rational) * 4 = 1 := by decide +kernel
              calc (1 / 4 : Rational) * (4 * expBound 2 * fVal)
                  = ((1 / 4 : Rational) * 4) * (expBound 2 * fVal) := by ring1
                _ = 1 * (expBound 2 * fVal) := by rw [hc]
                _ = expBound 2 * fVal := by ring1
            have hR1 : (1 / 4 : Rational) * (1 / 4 : Rational) ≤ 1 := by decide +kernel
            rw [hL1] at h2
            exact h2.trans hR1
          have hfLe1 : fVal ≤ 1 := by
            have hE2ge1 : (1 : Rational) ≤ expBound 2 := by unfold expBound; decide +kernel
            have h1 := Arithmetic.mul_le_mul_of_nonneg_right_direct hE2ge1 hf0
            calc fVal = 1 * fVal := by ring1
              _ ≤ expBound 2 * fVal := h1
              _ ≤ 1 := hfLeInvE2
          have hevalPair : (Evaluation.eval pairPoly (realPoint u)).im =
              (2 * (truncatedExp (imagUnit * realPoint u) N).im +
                ((truncatedExp (imagUnit * realPoint r) N + 1) *
                    truncatedExp (-imagUnit * realPoint u) N +
                  (truncatedExp (imagUnit * realPoint (r - u)) N -
                    truncatedExp (imagUnit * realPoint r) N *
                      truncatedExp (-imagUnit * realPoint u) N)).im) * fVal := by
            dsimp only [pairPoly, EN, ENrev, fP]
            rw [Evaluation.eval_mul, Evaluation.eval_add, Hermite.eval_substScale,
              Affine.eval_affine, Hermite.eval_substScale, eval_fwdTruncatedExpPoly,
              eval_fwdTruncatedExpPoly, eval_nivenPoly_real]
            rw [realPoint_add_neg_one_mul]
            have himMul : ∀ (z : Canonical), (z * realPoint fVal).im = z.im * fVal := by
              intro z
              change z.re * 0 + z.im * fVal = z.im * fVal
              ring1
            rw [himMul]
            apply congrArg (· * fVal)
            have hdecomp : truncatedExp (imagUnit * realPoint u) N +
                  truncatedExp (imagUnit * realPoint (r - u)) N =
                (truncatedExp (imagUnit * realPoint u) N -
                  truncatedExp (-imagUnit * realPoint u) N) +
                ((truncatedExp (imagUnit * realPoint r) N + 1) *
                    truncatedExp (-imagUnit * realPoint u) N +
                  (truncatedExp (imagUnit * realPoint (r - u)) N -
                    truncatedExp (imagUnit * realPoint r) N *
                      truncatedExp (-imagUnit * realPoint u) N)) := by ring1
            rw [hdecomp]
            change ((truncatedExp (imagUnit * realPoint u) N).im -
                (truncatedExp (-imagUnit * realPoint u) N).im) + _ = _
            rw [truncatedExp_neg_I_im u N]
            ring1
          -- Bound the two error summands inside `pairPoly`!
          have hmIuBound : normSq (-imagUnit * realPoint u) ≤ (2 : Rational) ^ 2 := by
            rw [Norm.Basic.normSq_mul, RationalEmbedding.normSq_realPoint]
            have hI1 : normSq (-imagUnit) = 1 := by decide +kernel
            rw [hI1]
            have hsq := Arithmetic.pow_le_pow_direct hu0 hu2 2
            have hu2eq : 1 * u ^ 2 = u ^ 2 := by ring1
            rw [hu2eq]
            exact hsq
          have hErrA : normSq ((truncatedExp (imagUnit * realPoint r) N + 1) *
              truncatedExp (-imagUnit * realPoint u) N) ≤ ((L / 8) * (expBound 2)) ^ 2 := by
            rw [Norm.Basic.normSq_mul]
            have hT2 := truncatedExp_normSq_le_expBound hmIuBound N
            have hMge2 : (2 : Rational) ≤ M := natCast_le (Nat.le_add_left 2 _)
            have h4Mge8 : (8 : Rational) ≤ 4 * M := by
              have h := Arithmetic.mul_le_mul_of_nonneg_left_direct hMge2 (by decide +kernel : (0 : Rational) ≤ 4)
              have h8 : (4 : Rational) * 2 = 8 := by decide +kernel
              rw [h8] at h
              exact h
            have hL4MleL8 : L / (4 * M) ≤ L / 8 :=
              Field.div_le_div_of_nonneg_left_direct hLpos.le (by decide +kernel : (0 : Rational) < 8) h4Mge8
            have h1 := hTrPlus1.trans
              (Arithmetic.pow_le_pow_direct
                (Field.div_pos_direct hLpos (Arithmetic.mul_pos_direct (by decide +kernel) hMpos)).le
                hL4MleL8 2)
            have hmul := Arithmetic.mul_le_mul_direct h1 hT2 (Norm.Basic.normSq_nonneg _)
              (Arithmetic.pow_nonneg_direct (Field.div_pos_direct hLpos (by decide +kernel)).le 2)
            have hrhs : (L / 8) ^ 2 * (expBound 2) ^ 2 = ((L / 8) * expBound 2) ^ 2 := by ring1
            rw [hrhs] at hmul
            exact hmul
          have hErrA_im : -(L / 8) ≤ ((truncatedExp (imagUnit * realPoint r) N + 1) *
                truncatedExp (-imagUnit * realPoint u) N).im * fVal ∧
              ((truncatedExp (imagUnit * realPoint r) N + 1) *
                truncatedExp (-imagUnit * realPoint u) N).im * fVal ≤ L / 8 := by
            have habs := abs_bound_of_sq_le
              (Arithmetic.mul_pos_direct (Field.div_pos_direct hLpos (by decide +kernel)) (expBound_pos 2)).le
              ((im_sq_le_normSq _).trans hErrA)
            have h1 := Arithmetic.mul_le_mul_of_nonneg_right_direct habs.1 hf0
            have h2 := Arithmetic.mul_le_mul_of_nonneg_right_direct habs.2 hf0
            have hbound : (L / 8) * expBound 2 * fVal ≤ L / 8 := by
              have hm := Arithmetic.mul_le_mul_of_nonneg_left_direct hfLeInvE2
                (Field.div_pos_direct hLpos (by decide +kernel : (0 : Rational) < 8)).le
              calc (L / 8) * expBound 2 * fVal = (L / 8) * (expBound 2 * fVal) := by ring1
                _ ≤ (L / 8) * 1 := hm
                _ = L / 8 := by ring1
            have hnegBound : -(L / 8) ≤ -((L / 8) * expBound 2) * fVal := by
              have h := Arithmetic.neg_le_neg_direct hbound
              have halg : -((L / 8) * expBound 2 * fVal) = -((L / 8) * expBound 2) * fVal := by ring1
              rw [halg] at h
              exact h
            exact ⟨hnegBound.trans h1, h2.trans hbound⟩
          have hErrB : normSq (truncatedExp (imagUnit * realPoint (r - u)) N -
              truncatedExp (imagUnit * realPoint r) N * truncatedExp (-imagUnit * realPoint u) N) ≤
              (L / 8) ^ 2 := by
            have hIr : normSq (imagUnit * realPoint r) ≤ (4 : Rational) ^ 2 := by
              rw [Norm.Basic.normSq_mul, RationalEmbedding.normSq_realPoint]
              have hI1 : normSq imagUnit = 1 := by decide +kernel
              rw [hI1]
              have hsq := Arithmetic.pow_le_pow_direct hr0 hrLt4.le 2
              have hr2 : 1 * r ^ 2 = r ^ 2 := by ring1
              rw [hr2]; exact hsq
            have hsumArg : imagUnit * realPoint r + (-imagUnit * realPoint u) =
                imagUnit * realPoint (r - u) := by
              rw [realPoint_sub]; ring1
            have hnegDiff : truncatedExp (imagUnit * realPoint (r - u)) N -
                  truncatedExp (imagUnit * realPoint r) N * truncatedExp (-imagUnit * realPoint u) N =
                -(truncatedExp (imagUnit * realPoint r) N * truncatedExp (-imagUnit * realPoint u) N -
                  truncatedExp (imagUnit * realPoint r + (-imagUnit * realPoint u)) N) := by
              rw [hsumArg]; ring1
            rw [hnegDiff, Norm.Basic.normSq_neg, hNsucc]
            have hcauchy := truncatedExp_mul_sub_add_normSq_le hIr hmIuBound (4 * m + 2)
            rw [← hNsucc] at hcauchy
            have h6pow := hN_c1 N hN_ge_c1
            have h2le6 : ((2 : Rational) ^ N / (factorial N : Rational)) ≤
                ((6 : Rational) ^ N / (factorial N : Rational)) := by
              have hp := Arithmetic.pow_le_pow_direct (by decide +kernel : (0 : Rational) ≤ 2)
                (by decide +kernel : (2 : Rational) ≤ 6) N
              rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
              have hinv0 : (0 : Rational) ≤ (factorial N : Rational)⁻¹ := by
                have h := (Field.div_pos_direct (by decide +kernel : (0 : Rational) < 1)
                  (natCast_pos (factorial_pos N))).le
                rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.one_mul] at h
                exact h
              exact Arithmetic.mul_le_mul_of_nonneg_right_direct hp hinv0
            have h6term := h6pow
            have h2term := h2le6.trans h6pow
            have h6eq : ((4 + 2 : Nat) : Rational) = 6 := by decide +kernel
            rw [h6eq] at hcauchy
            have hinnerLe : ((2 : Nat) : Rational) *
                (((6 : Rational) ^ N / (factorial N : Rational)) * expBound 2 +
                  expBound (4 + 2) * ((2 : Rational) ^ N / (factorial N : Rational))) ≤ L / 8 := by
              have h1 := Arithmetic.mul_le_mul_of_nonneg_right_direct h6term (expBound_pos 2).le
              have h2 := Arithmetic.mul_le_mul_of_nonneg_left_direct h2term (expBound_pos 6).le
              have hsum := Arithmetic.add_le_add_direct h1 h2
              have hmul2 := Arithmetic.mul_le_mul_of_nonneg_left_direct hsum (by decide +kernel : (0 : Rational) ≤ 2)
              have h4le : (2 : Rational) * ((L / (8 * C_c)) * expBound 2 + expBound 6 * (L / (8 * C_c))) ≤
                  L / 8 := by
                have hCeq : (2 : Rational) * ((L / (8 * C_c)) * expBound 2 + expBound 6 * (L / (8 * C_c))) =
                    (1 / 2 : Rational) * (L / 8) := by
                  dsimp only [C_c]
                  rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
                    Fraction.Field.inv_mul_direct]
                  have hCcNe : 4 * (expBound 2 + expBound 6) ≠ 0 := hCcPos.ne'
                  have hEne : expBound 2 + expBound 6 ≠ 0 :=
                    (Arithmetic.add_pos_of_pos_of_nonneg_direct (expBound_pos 2) (expBound_pos 6).le).ne'
                  have hEc : (expBound 2 + expBound 6) * (expBound 2 + expBound 6)⁻¹ = 1 :=
                    Fraction.Field.mul_inv_cancel _ hEne
                  rw [Fraction.Field.inv_mul_direct]
                  have hc : (2 : Rational) * (4 : Rational)⁻¹ = (1 / 2 : Rational) := by decide +kernel
                  calc
                    2 * (L * ((8 : Rational)⁻¹ * ((4 : Rational)⁻¹ * (expBound 2 + expBound 6)⁻¹)) * expBound 2 +
                        expBound 6 * (L * ((8 : Rational)⁻¹ * ((4 : Rational)⁻¹ * (expBound 2 + expBound 6)⁻¹))))
                        = (2 * (4 : Rational)⁻¹) * (L * (8 : Rational)⁻¹) *
                            ((expBound 2 + expBound 6) * (expBound 2 + expBound 6)⁻¹) := by ring1
                    _ = (1 / 2 : Rational) * (L * (8 : Rational)⁻¹) * 1 := by rw [hc, hEc]
                    _ = (1 / 2 : Rational) * (L * (8 : Rational)⁻¹) := by ring1
                rw [hCeq]
                have hhalf := Arithmetic.mul_le_mul_of_nonneg_right_direct
                  (by decide +kernel : (1 / 2 : Rational) ≤ 1)
                  (Field.div_pos_direct hLpos (by decide +kernel : (0 : Rational) < 8)).le
                calc (1 / 2 : Rational) * (L / 8) ≤ 1 * (L / 8) := hhalf
                  _ = L / 8 := by ring1
              exact hmul2.trans h4le
            have hinnerNn : 0 ≤ ((2 : Nat) : Rational) *
                (((6 : Rational) ^ N / (factorial N : Rational)) * expBound 2 +
                  expBound (4 + 2) * ((2 : Rational) ^ N / (factorial N : Rational))) := by
              have h6nn : 0 ≤ (6 : Rational) ^ N / (factorial N : Rational) :=
                Field.div_nonneg_direct (Arithmetic.pow_nonneg_direct (by decide +kernel) N)
                  (natCast_pos (factorial_pos N)).le
              have h2nn : 0 ≤ (2 : Rational) ^ N / (factorial N : Rational) :=
                Field.div_nonneg_direct (Arithmetic.pow_nonneg_direct (by decide +kernel) N)
                  (natCast_pos (factorial_pos N)).le
              exact Arithmetic.mul_nonneg_direct (by decide +kernel)
                (add_nonneg_rat
                  (Arithmetic.mul_nonneg_direct h6nn (expBound_pos 2).le)
                  (Arithmetic.mul_nonneg_direct (expBound_pos 6).le h2nn))
            exact hcauchy.trans (Arithmetic.pow_le_pow_direct hinnerNn hinnerLe 2)
          have hErrB_im : -(L / 8) ≤ (truncatedExp (imagUnit * realPoint (r - u)) N -
                truncatedExp (imagUnit * realPoint r) N * truncatedExp (-imagUnit * realPoint u) N).im * fVal ∧
              (truncatedExp (imagUnit * realPoint (r - u)) N -
                truncatedExp (imagUnit * realPoint r) N *
                  truncatedExp (-imagUnit * realPoint u) N).im * fVal ≤ L / 8 := by
            have habs := abs_bound_of_sq_le (Field.div_pos_direct hLpos (by decide +kernel)).le
              ((im_sq_le_normSq _).trans hErrB)
            have h1 := Arithmetic.mul_le_mul_of_nonneg_right_direct habs.1 hf0
            have h2 := Arithmetic.mul_le_mul_of_nonneg_right_direct habs.2 hf0
            have hbound : (L / 8) * fVal ≤ L / 8 := by
              have hm := Arithmetic.mul_le_mul_of_nonneg_left_direct hfLe1
                (Field.div_pos_direct hLpos (by decide +kernel : (0 : Rational) < 8)).le
              calc (L / 8) * fVal ≤ (L / 8) * 1 := hm
                _ = L / 8 := by ring1
            have hnegBound : -(L / 8) ≤ -(L / 8) * fVal := by
              have h := Arithmetic.neg_le_neg_direct hbound
              have halg : -((L / 8) * fVal) = -(L / 8) * fVal := by ring1
              rw [halg] at h
              exact h
            exact ⟨hnegBound.trans h1, h2.trans hbound⟩
          have hSumErrLo : -(L / 4) ≤ ((truncatedExp (imagUnit * realPoint r) N + 1) *
                truncatedExp (-imagUnit * realPoint u) N +
              (truncatedExp (imagUnit * realPoint (r - u)) N -
                truncatedExp (imagUnit * realPoint r) N *
                  truncatedExp (-imagUnit * realPoint u) N)).im * fVal := by
            have hadd := Arithmetic.add_le_add_direct hErrA_im.1 hErrB_im.1
            have hL4 : -(L / 8) + -(L / 8) = -(L / 4) := by
              rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
              have hc : -((8 : Rational)⁻¹) + -((8 : Rational)⁻¹) = -((4 : Rational)⁻¹) := by decide +kernel
              calc -(L * (8 : Rational)⁻¹) + -(L * (8 : Rational)⁻¹)
                  = (-((8 : Rational)⁻¹) + -((8 : Rational)⁻¹)) * L := by ring1
                _ = -((4 : Rational)⁻¹) * L := by rw [hc]
                _ = -(L * (4 : Rational)⁻¹) := by ring1
            have hR4 : ((truncatedExp (imagUnit * realPoint r) N + 1) *
                  truncatedExp (-imagUnit * realPoint u) N).im * fVal +
                (truncatedExp (imagUnit * realPoint (r - u)) N -
                  truncatedExp (imagUnit * realPoint r) N *
                    truncatedExp (-imagUnit * realPoint u) N).im * fVal =
                ((truncatedExp (imagUnit * realPoint r) N + 1) *
                    truncatedExp (-imagUnit * realPoint u) N +
                  (truncatedExp (imagUnit * realPoint (r - u)) N -
                    truncatedExp (imagUnit * realPoint r) N *
                      truncatedExp (-imagUnit * realPoint u) N)).im * fVal := by
              change _ = (_ + _) * fVal
              ring1
            rw [hL4, hR4] at hadd
            exact hadd
          have hSumErrHi : ((truncatedExp (imagUnit * realPoint r) N + 1) *
                truncatedExp (-imagUnit * realPoint u) N +
              (truncatedExp (imagUnit * realPoint (r - u)) N -
                truncatedExp (imagUnit * realPoint r) N *
                  truncatedExp (-imagUnit * realPoint u) N)).im * fVal ≤ L / 4 := by
            have hadd := Arithmetic.add_le_add_direct hErrA_im.2 hErrB_im.2
            have hL4 : L / 8 + L / 8 = L / 4 := by
              rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
              have hc : (8 : Rational)⁻¹ + (8 : Rational)⁻¹ = (4 : Rational)⁻¹ := by decide +kernel
              calc L * (8 : Rational)⁻¹ + L * (8 : Rational)⁻¹
                  = ((8 : Rational)⁻¹ + (8 : Rational)⁻¹) * L := by ring1
                _ = (4 : Rational)⁻¹ * L := by rw [hc]
                _ = L * (4 : Rational)⁻¹ := by ring1
            have hR4 : ((truncatedExp (imagUnit * realPoint r) N + 1) *
                  truncatedExp (-imagUnit * realPoint u) N).im * fVal +
                (truncatedExp (imagUnit * realPoint (r - u)) N -
                  truncatedExp (imagUnit * realPoint r) N *
                    truncatedExp (-imagUnit * realPoint u) N).im * fVal =
                ((truncatedExp (imagUnit * realPoint r) N + 1) *
                    truncatedExp (-imagUnit * realPoint u) N +
                  (truncatedExp (imagUnit * realPoint (r - u)) N -
                    truncatedExp (imagUnit * realPoint r) N *
                      truncatedExp (-imagUnit * realPoint u) N)).im * fVal := by
              change _ = (_ + _) * fVal
              ring1
            rw [hL4, hR4] at hadd
            exact hadd
          exact ⟨hevalPair, hf0, hfMax, hSumErrLo, hSumErrHi⟩
        -- Step 6: Bound `mainInt.im` by splitting `[0, r/2]` into `[0, 1/2]`, `[1/2, 1]`, `[1, r/2]`.
        have hI_all_bounds : ∀ u : Rational, 0 ≤ u → u ≤ r / 2 →
            -(L / 4) ≤ (Evaluation.eval pairPoly (realPoint u)).im ∧
            (Evaluation.eval pairPoly (realPoint u)).im ≤
              2 * expBound 2 * (((16 * b : Nat) : Rational) ^ n / (factorial n : Rational)) + L / 4 := by
          intro u hu0 huHalf
          obtain ⟨heq, hf0, hfMax, hErrLo, hErrHi⟩ := hpairEval u hu0 huHalf
          have hu2 : u ≤ 2 := huHalf.trans hhalfLt2.le
          have hsinLo : 0 ≤ (truncatedExp (imagUnit * realPoint u) N).im := by
            have h := truncatedExp_I_im_lower hu0 hu2 m
            have hu2le6 : u ^ 2 ≤ 6 := by
              have h4 := Arithmetic.pow_le_pow_direct hu0 hu2 2
              have h46 : (2 : Rational) ^ 2 ≤ 6 := by decide +kernel
              exact h4.trans h46
            have hnn : 0 ≤ u * (6 - u ^ 2) / 6 :=
              Field.div_nonneg_direct
                (Arithmetic.mul_nonneg_direct hu0 (Arithmetic.sub_nonneg_direct hu2le6))
                (by decide +kernel)
            exact hnn.trans h
          have hsinHi : (truncatedExp (imagUnit * realPoint u) N).im ≤ expBound 2 := by
            have hIu : normSq (imagUnit * realPoint u) ≤ (2 : Rational) ^ 2 := by
              rw [Norm.Basic.normSq_mul, RationalEmbedding.normSq_realPoint]
              have hI1 : normSq imagUnit = 1 := by decide +kernel
              rw [hI1]
              have hsq := Arithmetic.pow_le_pow_direct hu0 hu2 2
              have hu2eq : 1 * u ^ 2 = u ^ 2 := by ring1
              rw [hu2eq]; exact hsq
            have hT := truncatedExp_normSq_le_expBound hIu N
            exact (abs_bound_of_sq_le (expBound_pos 2).le ((im_sq_le_normSq _).trans hT)).2
          rw [heq]
          constructor
          · have hmainNn : 0 ≤ 2 * (truncatedExp (imagUnit * realPoint u) N).im *
                ((u * ((a : Rational) - (b : Rational) * u)) ^ n / (factorial n : Rational)) :=
              Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide +kernel) hsinLo) hf0
            have hadd := Arithmetic.add_le_add_direct hmainNn hErrLo
            have hL0 : 0 + -(L / 4) = -(L / 4) := by ring1
            have hR0 : 2 * (truncatedExp (imagUnit * realPoint u) N).im *
                  ((u * ((a : Rational) - (b : Rational) * u)) ^ n / (factorial n : Rational)) +
                ((truncatedExp (imagUnit * realPoint r) N + 1) *
                    truncatedExp (-imagUnit * realPoint u) N +
                  (truncatedExp (imagUnit * realPoint (r - u)) N -
                    truncatedExp (imagUnit * realPoint r) N *
                      truncatedExp (-imagUnit * realPoint u) N)).im *
                  ((u * ((a : Rational) - (b : Rational) * u)) ^ n / (factorial n : Rational)) =
                (2 * (truncatedExp (imagUnit * realPoint u) N).im +
                  ((truncatedExp (imagUnit * realPoint r) N + 1) *
                      truncatedExp (-imagUnit * realPoint u) N +
                    (truncatedExp (imagUnit * realPoint (r - u)) N -
                      truncatedExp (imagUnit * realPoint r) N *
                        truncatedExp (-imagUnit * realPoint u) N)).im) *
                  ((u * ((a : Rational) - (b : Rational) * u)) ^ n / (factorial n : Rational)) := by ring1
            rw [hL0, hR0] at hadd
            exact hadd
          · have h2sin : 2 * (truncatedExp (imagUnit * realPoint u) N).im ≤ 2 * expBound 2 :=
              Arithmetic.mul_le_mul_of_nonneg_left_direct hsinHi (by decide +kernel)
            have hprod := Arithmetic.mul_le_mul_direct h2sin hfMax hf0
              (Arithmetic.mul_pos_direct (by decide +kernel) (expBound_pos 2)).le
            have hadd := Arithmetic.add_le_add_direct hprod hErrHi
            have hR0 : 2 * (truncatedExp (imagUnit * realPoint u) N).im *
                  ((u * ((a : Rational) - (b : Rational) * u)) ^ n / (factorial n : Rational)) +
                ((truncatedExp (imagUnit * realPoint r) N + 1) *
                    truncatedExp (-imagUnit * realPoint u) N +
                  (truncatedExp (imagUnit * realPoint (r - u)) N -
                    truncatedExp (imagUnit * realPoint r) N *
                      truncatedExp (-imagUnit * realPoint u) N)).im *
                  ((u * ((a : Rational) - (b : Rational) * u)) ^ n / (factorial n : Rational)) =
                (2 * (truncatedExp (imagUnit * realPoint u) N).im +
                  ((truncatedExp (imagUnit * realPoint r) N + 1) *
                      truncatedExp (-imagUnit * realPoint u) N +
                    (truncatedExp (imagUnit * realPoint (r - u)) N -
                      truncatedExp (imagUnit * realPoint r) N *
                        truncatedExp (-imagUnit * realPoint u) N)).im) *
                  ((u * ((a : Rational) - (b : Rational) * u)) ^ n / (factorial n : Rational)) := by ring1
            rw [hR0] at hadd
            exact hadd
        -- On `[1/2, 1] ⊆ [0, r/2]`, `2 * S_N(u) * f(u) ≥ 2 * L`!
        have hMidLo : ∀ u : Rational, (1 / 2 : Rational) ≤ u → u ≤ 1 →
            2 * L - L / 4 ≤ (Evaluation.eval pairPoly (realPoint u)).im := by
          intro u huHalf1 hu1
          have hu0 : 0 ≤ u := (by decide +kernel : (0 : Rational) ≤ 1 / 2).trans huHalf1
          have huHalf : u ≤ r / 2 := hu1.trans hhalfGt1.le
          have hu2 : u ≤ 2 := hu1.trans (by decide +kernel)
          obtain ⟨heq, _, _, hErrLo, _⟩ := hpairEval u hu0 huHalf
          have hsinGe : (1 / 3 : Rational) ≤ (truncatedExp (imagUnit * realPoint u) N).im := by
            have h := truncatedExp_I_im_lower hu0 hu2 m
            have hu2le1 : u ^ 2 ≤ 1 := by
              have hsq := Arithmetic.pow_le_pow_direct hu0 hu1 2
              have h1sq : (1 : Rational) ^ 2 = 1 := by decide +kernel
              rw [h1sq] at hsq
              exact hsq
            have h5le : (5 : Rational) ≤ 6 - u ^ 2 := by
              have hsub := Arithmetic.sub_le_sub_left_direct hu2le1 6
              have h61 : (6 : Rational) - 1 = 5 := by decide +kernel
              rw [h61] at hsub
              exact hsub
            have hprod := Arithmetic.mul_le_mul_direct huHalf1 h5le (by decide +kernel : (0 : Rational) ≤ 5) hu0
            have hdiv := Arithmetic.mul_le_mul_of_nonneg_right_direct hprod
              (by decide +kernel : (0 : Rational) ≤ (6 : Rational)⁻¹)
            have h13 : (1 / 3 : Rational) ≤ (1 / 2 : Rational) * 5 * (6 : Rational)⁻¹ := by decide +kernel
            rw [Fraction.Field.div_eq_mul_inv_direct] at h
            exact (h13.trans hdiv).trans h
          have habuGe1 : (1 : Rational) ≤ (a : Rational) - (b : Rational) * u := by
            have hbuLeB : (b : Rational) * u ≤ (b : Rational) := by
              have hm := Arithmetic.mul_le_mul_of_nonneg_left_direct hu1 hbPos.le
              calc (b : Rational) * u ≤ (b : Rational) * 1 := hm
                _ = (b : Rational) := by ring1
            have hsub := Arithmetic.sub_le_sub_left_direct hbuLeB (a : Rational)
            have hab1 : (1 : Rational) ≤ (a : Rational) - (b : Rational) := by
              have hnat : b + 1 ≤ a :=
                Nat.le_trans (Nat.succ_le_succ (Nat.le_mul_of_pos_left b (by decide : 0 < 2))) hlo
              have hrat := natCast_le hnat
              rw [NatCast.add] at hrat
              have h1 := Arithmetic.sub_le_sub_right_direct hrat (b : Rational)
              have hL1 : ((b : Rational) + (1 : Nat)) - (b : Rational) = 1 := by ring1
              rw [hL1] at h1
              exact h1
            exact hab1.trans hsub
          have hfGe : (1 / ((2 ^ n * factorial n : Nat) : Rational)) ≤
              (u * ((a : Rational) - (b : Rational) * u)) ^ n / (factorial n : Rational) := by
            have hprod : (1 / 2 : Rational) ≤ u * ((a : Rational) - (b : Rational) * u) := by
              have h := Arithmetic.mul_le_mul_direct huHalf1 habuGe1 (by decide +kernel) hu0
              have h1 : (1 / 2 : Rational) * 1 = (1 / 2 : Rational) := by ring1
              rw [h1] at h
              exact h
            have hpow := Arithmetic.pow_le_pow_direct (by decide +kernel : (0 : Rational) ≤ 1 / 2) hprod n
            have hhalfPow : (1 / 2 : Rational) ^ n = 1 / ((2 ^ n : Nat) : Rational) := by
              induction n with
              | zero => decide +kernel
              | succ k ihk =>
                  rw [pow_succ, ihk, Nat.pow_succ, NatCast.mul, Fraction.Field.div_eq_mul_inv_direct,
                    Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
                    Fraction.Field.one_mul, Fraction.Field.one_mul, Fraction.Field.one_mul,
                    Fraction.Field.inv_mul_direct]
                  rfl
            rw [hhalfPow] at hpow
            have hinv0 : (0 : Rational) ≤ (factorial n : Rational)⁻¹ := by
              have h := (Field.div_pos_direct (by decide +kernel : (0 : Rational) < 1)
                (natCast_pos (factorial_pos n))).le
              rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.one_mul] at h
              exact h
            have hm := Arithmetic.mul_le_mul_of_nonneg_right_direct hpow hinv0
            have hlhsEq : (1 / ((2 ^ n : Nat) : Rational)) * (factorial n : Rational)⁻¹ =
                1 / ((2 ^ n * factorial n : Nat) : Rational) := by
              rw [NatCast.mul, Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
                Fraction.Field.one_mul, Fraction.Field.one_mul, Fraction.Field.inv_mul_direct]
            rw [hlhsEq, ← Fraction.Field.div_eq_mul_inv_direct] at hm
            exact hm
          have h2L : 2 * L ≤ 2 * (truncatedExp (imagUnit * realPoint u) N).im *
              ((u * ((a : Rational) - (b : Rational) * u)) ^ n / (factorial n : Rational)) := by
            have h2s : (2 / 3 : Rational) ≤ 2 * (truncatedExp (imagUnit * realPoint u) N).im := by
              have hm := Arithmetic.mul_le_mul_of_nonneg_left_direct hsinGe (by decide +kernel : (0 : Rational) ≤ 2)
              have h23 : (2 : Rational) * (1 / 3 : Rational) = (2 / 3 : Rational) := by decide +kernel
              rw [h23] at hm
              exact hm
            have hprod := Arithmetic.mul_le_mul_direct h2s hfGe
              (Field.div_pos_direct (by decide +kernel)
                (natCast_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (factorial_pos n)))).le
              ((by decide +kernel : (0 : Rational) ≤ 2 / 3).trans h2s)
            have h2Leq : (2 / 3 : Rational) * (1 / ((2 ^ n * factorial n : Nat) : Rational)) = 2 * L := by
              dsimp only [L]
              rw [NatCast.mul (2 ^ n) (factorial n), NatCast.mul (3 * 2 ^ n) (factorial n),
                NatCast.mul 3 (2 ^ n),
                Fraction.Field.div_eq_mul_inv_direct 2 3,
                Fraction.Field.div_eq_mul_inv_direct 1,
                Fraction.Field.div_eq_mul_inv_direct 1,
                Fraction.Field.one_mul, Fraction.Field.one_mul,
                Fraction.Field.inv_mul_direct, Fraction.Field.inv_mul_direct, Fraction.Field.inv_mul_direct]
              have h3c : ((3 : Nat) : Rational) = 3 := by decide +kernel
              rw [h3c]
              ring1
            rw [h2Leq] at hprod
            exact hprod
          rw [heq]
          have hadd := Arithmetic.add_le_add_direct h2L hErrLo
          have hL0 : 2 * L + -(L / 4) = 2 * L - L / 4 := by ring1
          have hR0 : 2 * (truncatedExp (imagUnit * realPoint u) N).im *
                ((u * ((a : Rational) - (b : Rational) * u)) ^ n / (factorial n : Rational)) +
              ((truncatedExp (imagUnit * realPoint r) N + 1) *
                  truncatedExp (-imagUnit * realPoint u) N +
                (truncatedExp (imagUnit * realPoint (r - u)) N -
                  truncatedExp (imagUnit * realPoint r) N *
                    truncatedExp (-imagUnit * realPoint u) N)).im *
                ((u * ((a : Rational) - (b : Rational) * u)) ^ n / (factorial n : Rational)) =
              (2 * (truncatedExp (imagUnit * realPoint u) N).im +
                ((truncatedExp (imagUnit * realPoint r) N + 1) *
                    truncatedExp (-imagUnit * realPoint u) N +
                  (truncatedExp (imagUnit * realPoint (r - u)) N -
                    truncatedExp (imagUnit * realPoint r) N *
                      truncatedExp (-imagUnit * realPoint u) N)).im) *
                ((u * ((a : Rational) - (b : Rational) * u)) ^ n / (factorial n : Rational)) := by ring1
          rw [hL0, hR0] at hadd
          exact hadd
        -- Apply `definiteIntegral_im_bounds` on `[0, r/2]` and on `[0, 1/2]`, `[1/2, 1]`, `[1, r/2]`.
        let Uall : Rational :=
          2 * expBound 2 * (((16 * b : Nat) : Rational) ^ n / (factorial n : Rational)) + L / 4
        have hUpperInt : mainInt.im ≤ (1 / 4 : Rational) + L / 2 := by
          rw [hmainEq]
          have hbnds := definiteIntegral_im_bounds pairPoly
            (a := (0 : Rational)) (b := r / 2)
            ((by decide +kernel : (0 : Rational) ≤ 1).trans hhalfGt1.le)
            hI_all_bounds
          have hUallNn : 0 ≤ Uall := by
            have h1 := Arithmetic.mul_nonneg_direct
              (Arithmetic.mul_pos_direct (by decide +kernel : (0 : Rational) < 2) (expBound_pos 2)).le
              (Field.div_nonneg_direct (Arithmetic.pow_nonneg_direct (natCast_le (Nat.zero_le (16 * b))) n)
                (natCast_pos (factorial_pos n)).le)
            exact add_nonneg_rat h1 (Field.div_pos_direct hLpos (by decide +kernel : (0 : Rational) < 4)).le
          have hmul2 := Arithmetic.mul_le_mul_of_nonneg_right_direct hhalfLt2.le hUallNn
          have h0r : (r / 2 - 0) * Uall = (r / 2) * Uall := by ring1
          rw [h0r] at hbnds
          have h2U : 2 * Uall ≤ (1 / 4 : Rational) + L / 2 := by
            dsimp only [Uall]
            have hdeg := nivenDegree_upper_bound b
            have hadd := Arithmetic.add_le_add_right_direct hdeg (L / 2)
            have halg : 2 * (2 * expBound 2 * (((16 * b : Nat) : Rational) ^ n / (factorial n : Rational)) + L / 4) =
                4 * expBound 2 * (((16 * b : Nat) : Rational) ^ n / (factorial n : Rational)) + L / 2 := by
              rw [Fraction.Field.div_eq_mul_inv_direct L 4, Fraction.Field.div_eq_mul_inv_direct L 2]
              have hc : (2 : Rational) * (4 : Rational)⁻¹ = (2 : Rational)⁻¹ := by decide +kernel
              calc 2 * (2 * expBound 2 * (((16 * b : Nat) : Rational) ^ n / (factorial n : Rational)) +
                    L * (4 : Rational)⁻¹)
                  = 4 * expBound 2 * (((16 * b : Nat) : Rational) ^ n / (factorial n : Rational)) +
                    (2 * (4 : Rational)⁻¹) * L := by ring1
                _ = 4 * expBound 2 * (((16 * b : Nat) : Rational) ^ n / (factorial n : Rational)) +
                    (2 : Rational)⁻¹ * L := by rw [hc]
                _ = _ := by ring1
            rw [halg]
            exact hadd
          exact (hbnds.2.trans hmul2).trans h2U
        have hLowerInt : L / 2 ≤ mainInt.im := by
          rw [hmainEq]
          have hcat1 := Integral.definiteIntegral_concat pairPoly 0 (realPoint (1 / 2)) (realPoint (r / 2))
          have hcat2 := Integral.definiteIntegral_concat pairPoly (realPoint (1 / 2)) (realPoint 1) (realPoint (r / 2))
          rw [hcat2] at hcat1
          have hsplitIm : (Integral.definiteIntegral pairPoly 0 (realPoint (r / 2))).im =
              (Integral.definiteIntegral pairPoly 0 (realPoint (1 / 2))).im +
              ((Integral.definiteIntegral pairPoly (realPoint (1 / 2)) (realPoint 1)).im +
                (Integral.definiteIntegral pairPoly (realPoint 1) (realPoint (r / 2))).im) := by
            rw [hcat1]; rfl
          rw [hsplitIm]
          have h1 := (definiteIntegral_im_bounds pairPoly (a := (0 : Rational)) (b := (1 / 2 : Rational))
            (by decide +kernel)
            (fun u hu0 hu1 =>
              hI_all_bounds u hu0
                (hu1.trans ((by decide +kernel : (1 / 2 : Rational) ≤ 1).trans hhalfGt1.le)))).1
          have h2 := (definiteIntegral_im_bounds pairPoly (a := (1 / 2 : Rational)) (b := (1 : Rational))
            (by decide +kernel)
            (fun u hu0 hu1 => ⟨hMidLo u hu0 hu1,
              (hI_all_bounds u ((by decide +kernel : (0 : Rational) ≤ 1 / 2).trans hu0)
                (hu1.trans hhalfGt1.le)).2⟩)).1
          have h3 := (definiteIntegral_im_bounds pairPoly (a := (1 : Rational)) (b := r / 2)
            hhalfGt1.le
            (fun u hu0 hu1 => hI_all_bounds u ((by decide +kernel : (0 : Rational) ≤ 1).trans hu0) hu1)).1
          have hsum := Arithmetic.add_le_add_direct h1 (Arithmetic.add_le_add_direct h2 h3)
          have hlhs : ((1 / 2 : Rational) - 0) * (-(L / 4)) +
              (((1 : Rational) - 1 / 2) * (2 * L - L / 4) + (r / 2 - 1) * (-(L / 4))) =
              L - (r / 2) * (L / 4) := by
            have hhalf2 : ((1 : Rational) - 1 / 2) * 2 = 1 := by decide +kernel
            calc
              ((1 / 2 : Rational) - 0) * (-(L / 4)) +
                  (((1 : Rational) - 1 / 2) * (2 * L - L / 4) + (r / 2 - 1) * (-(L / 4)))
                  = (((1 : Rational) - 1 / 2) * 2) * L - (r / 2) * (L / 4) := by ring1
              _ = 1 * L - (r / 2) * (L / 4) := by rw [hhalf2]
              _ = L - (r / 2) * (L / 4) := by ring1
          rw [hlhs] at hsum
          have hsubGe : L / 2 ≤ L - (r / 2) * (L / 4) := by
            have hmul := Arithmetic.mul_le_mul_of_nonneg_right_direct hhalfLt2.le
              (Field.div_pos_direct hLpos (by decide +kernel : (0 : Rational) < 4)).le
            have hsub := Arithmetic.sub_le_sub_left_direct hmul L
            have hL2 : L - 2 * (L / 4) = L / 2 := by
              rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
              have hc : (1 : Rational) - 2 * (4 : Rational)⁻¹ = (2 : Rational)⁻¹ := by decide +kernel
              calc L - 2 * (L * (4 : Rational)⁻¹)
                  = (1 - 2 * (4 : Rational)⁻¹) * L := by ring1
                _ = (2 : Rational)⁻¹ * L := by rw [hc]
                _ = L * (2 : Rational)⁻¹ := by ring1
            rw [hL2] at hsub
            exact hsub
          exact hsubGe.trans hsum
        -- Step 7: Final contradiction `0 < 2 * Z < 1`!
        have h2Zpos : (0 : Rational) < ((2 * Z : Int) : Rational) := by
          rw [h2Zeq]
          have hsub1 := Arithmetic.sub_le_sub_direct hLowerInt htailBound.2
          have hsub2 := Arithmetic.sub_le_sub_direct hsub1 hbdryBound.2
          have hL8 : L / 2 - L / 8 - L / 4 = L / 8 := by
            rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
              Fraction.Field.div_eq_mul_inv_direct]
            have hc : (2 : Rational)⁻¹ - (8 : Rational)⁻¹ - (4 : Rational)⁻¹ = (8 : Rational)⁻¹ := by
              decide +kernel
            calc L * (2 : Rational)⁻¹ - L * (8 : Rational)⁻¹ - L * (4 : Rational)⁻¹
                = ((2 : Rational)⁻¹ - (8 : Rational)⁻¹ - (4 : Rational)⁻¹) * L := by ring1
              _ = (8 : Rational)⁻¹ * L := by rw [hc]
              _ = L * (8 : Rational)⁻¹ := by ring1
          rw [hL8] at hsub2
          exact lt_of_lt_of_le (Field.div_pos_direct hLpos (by decide +kernel)) hsub2
        have h2Zlt1 : ((2 * Z : Int) : Rational) < 1 := by
          rw [h2Zeq]
          have hsub1 := Arithmetic.sub_le_sub_direct hUpperInt htailBound.1
          have hsub2 := Arithmetic.sub_le_sub_direct hsub1 hbdryBound.1
          have hLleThird : L ≤ (1 / 3 : Rational) := by
            dsimp only [L]
            have h3le : (3 : Rational) ≤ ((3 * 2 ^ n * factorial n : Nat) : Rational) := by
              have hnat : 3 ≤ 3 * (2 ^ n * factorial n) :=
                Nat.le_mul_of_pos_right 3 (Nat.mul_pos (Nat.pow_pos (by decide)) (factorial_pos n))
              rw [← Nat.mul_assoc] at hnat
              exact natCast_le hnat
            exact Field.div_le_div_of_nonneg_left_direct (by decide +kernel) (by decide +kernel) h3le
          have hsumEq : (1 / 4 : Rational) + L / 2 - -(L / 8) - -(L / 4) =
              (1 / 4 : Rational) + (7 / 8 : Rational) * L := by
            rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
              Fraction.Field.div_eq_mul_inv_direct]
            have hc : (2 : Rational)⁻¹ + (8 : Rational)⁻¹ + (4 : Rational)⁻¹ = (7 / 8 : Rational) := by
              decide +kernel
            calc (1 / 4 : Rational) + L * (2 : Rational)⁻¹ - -(L * (8 : Rational)⁻¹) - -(L * (4 : Rational)⁻¹)
                = (1 / 4 : Rational) + ((2 : Rational)⁻¹ + (8 : Rational)⁻¹ + (4 : Rational)⁻¹) * L := by ring1
              _ = (1 / 4 : Rational) + (7 / 8 : Rational) * L := by rw [hc]
          rw [hsumEq] at hsub2
          have hlt1 : (1 / 4 : Rational) + (7 / 8 : Rational) * L < 1 := by
            have hm := Arithmetic.mul_le_mul_of_nonneg_left_direct hLleThird
              (by decide +kernel : (0 : Rational) ≤ 7 / 8)
            have hadd := add_le_add_left_rat hm (1 / 4 : Rational)
            have hconst : (1 / 4 : Rational) + (7 / 8 : Rational) * (1 / 3 : Rational) < 1 := by
              decide +kernel
            exact lt_of_le_of_lt hadd hconst
          exact lt_of_le_of_lt hsub2 hlt1
        exact int_not_strictly_between_zero_one (2 * Z) h2Zpos h2Zlt1

end

/-! ## Public irrationality theorems and `Division.Prepared` certificates -/

private def polygonDiffApprox (q : Rational) : ApproximationData where
  sample stage := Polygon.sample stage - realPoint q
  radiusSq := Polygon.approximation.radiusSq
  radiusSq_nonneg := Polygon.approximation.radiusSq_nonneg
  later_close := by
    intro earlier later ordered
    have hsub : (Polygon.sample later - realPoint q) - (Polygon.sample earlier - realPoint q) =
        Polygon.sample later - Polygon.sample earlier := by ring1
    rw [hsub]
    exact Polygon.approximation.later_close ordered
  refineIndex := Polygon.approximation.refineIndex
  refineIndex_ge := Polygon.approximation.refineIndex_ge
  refineIndex_accurate := Polygon.approximation.refineIndex_accurate
  centerBound := 2 * (16 + normSq (realPoint q))
  centerBound_nonneg :=
    Arithmetic.mul_nonneg_direct (by decide +kernel)
      (add_nonneg_rat (by decide +kernel) (Norm.Basic.normSq_nonneg _))
  sample_bounded := by
    intro stage
    have hsplit : Polygon.sample stage - realPoint q = Polygon.sample stage + (-realPoint q) := by ring1
    rw [hsplit]
    have htri := Norm.Bounds.normSq_add_le_two (Polygon.sample stage) (-realPoint q)
    rw [Norm.Basic.normSq_neg] at htri
    have hsum := Arithmetic.add_le_add_right_direct (Polygon.sample_bounded stage) (normSq (realPoint q))
    exact htri.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct hsum (by decide +kernel))

private def neg_exact_equivalent (point : Canonical) :
    NamedEquivalent
      (CoherentNamed.Coherence.exact (-point)).name
      (CoherentNamed.neg (CoherentNamed.Coherence.exact point)).name := by
  refine ⟨fun leftStart rightStart _target positive => ?_⟩
  refine ⟨leftStart, rightStart, Nat.le_refl leftStart, Nat.le_refl rightStart, ?_⟩
  intro _ _ _ _
  change normSq ((-point) - (-point)) < _
  have h0 : (-point) - (-point) = 0 := by ring1
  rw [h0, Norm.Basic.normSq_zero]
  exact positive

private def polygonDiffApprox_equivalent (q : Rational) :
    NamedEquivalent
      (CoherentNamed.ofApproximation (polygonDiffApprox q)).name
      (CoherentNamed.sub Polygon.named (CoherentNamed.Coherence.exact (realPoint q))).name := by
  let shifted : CoherentNamed :=
    CoherentNamed.add Polygon.named (CoherentNamed.Coherence.exact (-realPoint q))
  have h1 : NamedEquivalent
      (CoherentNamed.ofApproximation (polygonDiffApprox q)).name
      shifted.name := by
    refine ⟨fun leftStart rightStart target positive => ?_⟩
    have htargetPos : 0 < target / 16 := Field.div_pos_direct positive (by decide +kernel)
    let accTarget : Rational := target / 16
    let lReq := (CoherentNamed.ofApproximation (polygonDiffApprox q)).coherent.accuracyRequest accTarget
    let rReq := shifted.coherent.accuracyRequest accTarget
    have hlReqPos : 0 < lReq :=
      (CoherentNamed.ofApproximation (polygonDiffApprox q)).coherent.accuracyRequest_pos htargetPos
    have hrReqPos : 0 < rReq := shifted.coherent.accuracyRequest_pos htargetPos
    let lIdx := firstQuarterBelow 1 leftStart lReq
    let rIdx := firstQuarterBelow 1 rightStart rReq
    refine ⟨lIdx, rIdx,
      firstQuarterBelow_ge 1 leftStart lReq,
      firstQuarterBelow_ge 1 rightStart rReq, ?_⟩
    intro lLater rLater hlOrd hrOrd
    have hlRef : Process.Sampling.refinementTarget lLater < lReq :=
      (quarterRadius_antitone (by decide +kernel) hlOrd).trans_lt
        (firstQuarterBelow_accurate 1 (by decide +kernel) leftStart lReq hlReqPos)
    have hrRef : Process.Sampling.refinementTarget rLater < rReq :=
      (quarterRadius_antitone (by decide +kernel) hrOrd).trans_lt
        (firstQuarterBelow_accurate 1 (by decide +kernel) rightStart rReq hrReqPos)
    let ls := Process.Sampling.stateAt (CoherentNamed.ofApproximation (polygonDiffApprox q)).name.process
      (CoherentNamed.ofApproximation (polygonDiffApprox q)).name.state lLater
    let rs := Process.Sampling.stateAt shifted.name.process shifted.name.state rLater
    have hlAllow : (CoherentNamed.ofApproximation (polygonDiffApprox q)).coherent.allowance ls < accTarget :=
      Process.Coherence.Basic.Coherent.stateAt_allowance_lt _ _ lLater accTarget htargetPos hlRef
    have hrAllow : shifted.coherent.allowance rs < accTarget :=
      Process.Coherence.Basic.Coherent.stateAt_allowance_lt _ _ rLater accTarget htargetPos hrRef
    let wl := (Name.Sampling.approximation (CoherentNamed.ofApproximation (polygonDiffApprox q)).name).sample lLater
    let wr := (Name.Sampling.approximation shifted.name).sample rLater
    have hwlEq : wl = Polygon.sample (Equivalence.Sampling.emittedSampleIndex (polygonDiffApprox q) lLater) -
        realPoint q :=
      Equivalence.Sampling.emittedSample_eq (polygonDiffApprox q) lLater
    let lStage := Equivalence.Sampling.emittedSampleIndex (polygonDiffApprox q) lLater
    have hwrPoss : shifted.name.process.Possible rs wr :=
      (shifted.name.process.witness rs).property
    obtain ⟨wPoly, wExact, hwPoly, hwExact, hwrSum⟩ := hwrPoss
    have hwExactEq : wExact = -realPoint q := hwExact
    have hwlPolyPoss : Polygon.named.name.process.Possible (show Polygon.approximation.toProcess.State from lStage)
        (Polygon.sample lStage) :=
      (Polygon.named.name.process.witness lStage).property
    have hclosePoly := Polygon.named.coherent.possible_close hwlPolyPoss hwPoly
    have hdiffEq : wl - wr = Polygon.sample lStage - wPoly := by
      rw [hwlEq, hwrSum, hwExactEq]
      ring1
    rw [hdiffEq]
    have hPolyAllowL : Polygon.named.coherent.allowance lStage < accTarget := hlAllow
    have hPolyAllowR : Polygon.named.coherent.allowance rs.1 ≤ shifted.coherent.allowance rs := by
      change Polygon.named.coherent.allowance rs.1 ≤
        2 * (Polygon.named.coherent.allowance rs.1 + (0 : Rational))
      have hnn := Polygon.named.coherent.allowance_nonneg rs.1
      have h12 := Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide +kernel : (1 : Rational) ≤ 2) hnn
      calc Polygon.named.coherent.allowance rs.1
          = 1 * Polygon.named.coherent.allowance rs.1 := by ring1
        _ ≤ 2 * Polygon.named.coherent.allowance rs.1 := h12
        _ = 2 * (Polygon.named.coherent.allowance rs.1 + 0) := by ring1
    have hSumLt : Polygon.named.coherent.allowance lStage + Polygon.named.coherent.allowance rs.1 <
        accTarget + accTarget :=
      Arithmetic.add_lt_add_direct hPolyAllowL (lt_of_le_of_lt hPolyAllowR hrAllow)
    have h4mul := Arithmetic.mul_lt_mul_of_pos_left_direct (by decide +kernel : (0 : Rational) < 4) hSumLt
    have hrhs : 4 * (accTarget + accTarget) < target := by
      dsimp only [accTarget]
      rw [Fraction.Field.div_eq_mul_inv_direct]
      have h8 : (4 : Rational) * ((16 : Rational)⁻¹ + (16 : Rational)⁻¹) = (1 / 2 : Rational) := by decide +kernel
      calc 4 * (target * (16 : Rational)⁻¹ + target * (16 : Rational)⁻¹)
          = (4 * ((16 : Rational)⁻¹ + (16 : Rational)⁻¹)) * target := by ring1
        _ = (1 / 2 : Rational) * target := by rw [h8]
        _ < 1 * target := Arithmetic.mul_lt_mul_of_pos_right_direct (by decide +kernel) positive
        _ = target := by ring1
    exact (hclosePoly.trans_lt h4mul).trans hrhs
  have h2 : NamedEquivalent shifted.name
      (CoherentNamed.sub Polygon.named (CoherentNamed.Coherence.exact (realPoint q))).name :=
    Name.Coherent.Arithmetic.Sum.Congruence.coherentAdd_respects
      Polygon.named Polygon.named
      (CoherentNamed.Coherence.exact (-realPoint q))
      (CoherentNamed.neg (CoherentNamed.Coherence.exact (realPoint q)))
      (NamedEquivalent.refl Polygon.named.name)
      (neg_exact_equivalent (realPoint q))
  exact h1.trans h2

private theorem emittedSampleIndex_polygonDiff_ge (q : Rational) (k : Nat) :
    k ≤ Equivalence.Sampling.emittedSampleIndex (polygonDiffApprox q) k := by
  let stage := Equivalence.Sampling.emittedSampleIndex (polygonDiffApprox q) k
  have hacc := Process.Sampling.stateAt_accurate (polygonDiffApprox q).toProcess
    (show (polygonDiffApprox q).toProcess.State from (0 : Nat)) k
  change quarterRadius 4 stage < quarterRadius 1 k at hacc
  cases Nat.decLe k stage with
  | isTrue h => exact h
  | isFalse hnot =>
      exfalso
      have hle : stage ≤ k := by omega0
      have hant := quarterRadius_antitone (by decide +kernel : (0 : Rational) ≤ 1) hle
      have h14 : quarterRadius 1 stage ≤ quarterRadius 4 stage := by
        rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
        exact Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide +kernel : (1 : Rational) ≤ 4)
          (Arithmetic.pow_nonneg_direct (by decide +kernel) stage)
      exact (not_le_of_gt hacc) (hant.trans h14)

public section

/-- Quantitative irrationality of `π` on dyadic inscribed-polygon areas for any ratio `a / b` (`0 < b`). -/
theorem polygon_area_sub_ratio_eventually_ge (a : Int) (b : Nat) (hb : 0 < b) :
    ∃ stage0 : Nat, ∀ stage : Nat, stage0 ≤ stage →
      piIrrationalityMarginSq b ≤
        normSq (realPoint (UnitCircle.Polygon.area (Rational.Pi.Polygon.dyadicExtra stage)) -
          realPoint ((a : Rational) / (b : Rational))) := by
  let q : Rational := (a : Rational) / (b : Rational)
  have hmarginLeQuarter : piIrrationalityMarginSq b ≤ (1 / 4 : Rational) := by
    unfold piIrrationalityMarginSq
    have h1 := Arithmetic.pow_le_pow_direct (piIrrationalityDelta_pos b).le (piIrrationalityDelta_le_half b) 2
    have hq4 : (1 / 2 : Rational) ^ 2 = (1 / 4 : Rational) := by decide +kernel
    rw [hq4] at h1
    exact h1
  cases Basic.le_total q 2 with
  | inl hqLe2 =>
      refine ⟨2, ?_⟩
      intro stage hstage
      rw [normSq_realPoint_sub]
      have hlo := (polygon_area_tight_bounds hstage).1
      have hgap : (1 / 2 : Rational) ≤
          UnitCircle.Polygon.area (Rational.Pi.Polygon.dyadicExtra stage) - q := by
        have h := Arithmetic.sub_le_sub_direct hlo hqLe2
        have hhalf : (5 / 2 : Rational) - 2 = (1 / 2 : Rational) := by decide +kernel
        rw [hhalf] at h
        exact h
      have hsq := Arithmetic.pow_le_pow_direct (by decide +kernel : (0 : Rational) ≤ 1 / 2) hgap 2
      have hq4 : (1 / 2 : Rational) ^ 2 = (1 / 4 : Rational) := by decide +kernel
      rw [hq4] at hsq
      exact hmarginLeQuarter.trans hsq
  | inr h2Leq =>
      cases Basic.le_total 4 q with
      | inl h4Leq =>
          refine ⟨2, ?_⟩
          intro stage hstage
          rw [normSq_realPoint_sub]
          have hhi := (polygon_area_tight_bounds hstage).2
          have hgap : (1 / 2 : Rational) ≤
              q - UnitCircle.Polygon.area (Rational.Pi.Polygon.dyadicExtra stage) := by
            have h := Arithmetic.sub_le_sub_direct h4Leq hhi
            have hhalf : (4 : Rational) - (7 / 2 : Rational) = (1 / 2 : Rational) := by decide +kernel
            rw [hhalf] at h
            exact h
          have hsq := Arithmetic.pow_le_pow_direct (by decide +kernel : (0 : Rational) ≤ 1 / 2) hgap 2
          have hq4 : (1 / 2 : Rational) ^ 2 = (1 / 4 : Rational) := by decide +kernel
          have hsym : (q - UnitCircle.Polygon.area (Rational.Pi.Polygon.dyadicExtra stage)) ^ 2 =
              (UnitCircle.Polygon.area (Rational.Pi.Polygon.dyadicExtra stage) - q) ^ 2 := by ring1
          rw [hq4, hsym] at hsq
          exact hmarginLeQuarter.trans hsq
      | inr hqLe4 =>
          by_cases hq2 : q = 2
          · refine ⟨2, ?_⟩
            intro stage hstage
            rw [normSq_realPoint_sub]
            change piIrrationalityMarginSq b ≤
              (UnitCircle.Polygon.area (Rational.Pi.Polygon.dyadicExtra stage) - q) ^ 2
            rw [hq2]
            have hlo := (polygon_area_tight_bounds hstage).1
            have hgap : (1 / 2 : Rational) ≤
                UnitCircle.Polygon.area (Rational.Pi.Polygon.dyadicExtra stage) - 2 := by
              have h := Arithmetic.sub_le_sub_right_direct hlo 2
              have hhalf : (5 / 2 : Rational) - 2 = (1 / 2 : Rational) := by decide +kernel
              rw [hhalf] at h
              exact h
            have hsq := Arithmetic.pow_le_pow_direct (by decide +kernel : (0 : Rational) ≤ 1 / 2) hgap 2
            have hq4 : (1 / 2 : Rational) ^ 2 = (1 / 4 : Rational) := by decide +kernel
            rw [hq4] at hsq
            exact hmarginLeQuarter.trans hsq
          · by_cases hq4eq : q = 4
            · refine ⟨2, ?_⟩
              intro stage hstage
              rw [normSq_realPoint_sub]
              change piIrrationalityMarginSq b ≤
                (UnitCircle.Polygon.area (Rational.Pi.Polygon.dyadicExtra stage) - q) ^ 2
              rw [hq4eq]
              have hhi := (polygon_area_tight_bounds hstage).2
              have hgap : (1 / 2 : Rational) ≤
                  4 - UnitCircle.Polygon.area (Rational.Pi.Polygon.dyadicExtra stage) := by
                have h := Arithmetic.sub_le_sub_left_direct hhi 4
                have hhalf : (4 : Rational) - (7 / 2 : Rational) = (1 / 2 : Rational) := by decide +kernel
                rw [hhalf] at h
                exact h
              have hsq := Arithmetic.pow_le_pow_direct (by decide +kernel : (0 : Rational) ≤ 1 / 2) hgap 2
              have hq4 : (1 / 2 : Rational) ^ 2 = (1 / 4 : Rational) := by decide +kernel
              have hsym : (4 - UnitCircle.Polygon.area (Rational.Pi.Polygon.dyadicExtra stage)) ^ 2 =
                  (UnitCircle.Polygon.area (Rational.Pi.Polygon.dyadicExtra stage) - 4) ^ 2 := by ring1
              rw [hq4, hsym] at hsq
              exact hmarginLeQuarter.trans hsq
            · have h2ltq : (2 : Rational) < q :=
                ⟨h2Leq, fun h1 => hq2 (Basic.le_antisymm _ _ h1 h2Leq)⟩
              have hqlt4 : q < 4 :=
                ⟨hqLe4, fun h1 => hq4eq (Basic.le_antisymm _ _ hqLe4 h1)⟩
              have hbPos : (0 : Rational) < (b : Rational) := natCast_pos hb
              have haGt2b : (2 : Rational) * (b : Rational) < (a : Rational) :=
                (Field.lt_div_iff_pos hbPos).mp h2ltq
              have haLt4b : (a : Rational) < (4 : Rational) * (b : Rational) :=
                (Field.div_lt_iff_pos hbPos).mp hqlt4
              cases a with
              | negSucc k =>
                  exfalso
                  have hpos : (0 : Rational) < (2 : Rational) * (b : Rational) :=
                    Arithmetic.mul_pos_direct (by decide +kernel) hbPos
                  have hneg : (Int.negSucc k : Rational) ≤ 0 := by
                    change -((k + 1 : Nat) : Rational) ≤ 0
                    have h := Arithmetic.neg_le_neg_direct (natCast_pos (Nat.zero_lt_succ k)).le
                    have h0 : -(0 : Rational) = 0 := by decide +kernel
                    rw [h0] at h
                    exact h
                  exact (not_le_of_gt (lt_trans hpos haGt2b)) hneg
              | ofNat m =>
                  have hloNat : 2 * b < m := by
                    change ((2 : Nat) : Rational) * (b : Rational) < (m : Rational) at haGt2b
                    rw [← NatCast.mul] at haGt2b
                    cases Nat.decLt (2 * b) m with
                    | isTrue h => exact h
                    | isFalse hnot =>
                        have hle : m ≤ 2 * b := by omega0
                        exact False.elim ((not_le_of_gt haGt2b) (natCast_le hle))
                  have hhiNat : m < 4 * b := by
                    change (m : Rational) < ((4 : Nat) : Rational) * (b : Rational) at haLt4b
                    rw [← NatCast.mul] at haLt4b
                    cases Nat.decLt m (4 * b) with
                    | isTrue h => exact h
                    | isFalse hnot =>
                        have hle : 4 * b ≤ m := by omega0
                        exact False.elim ((not_le_of_gt haLt4b) (natCast_le hle))
                  exact pi_irrational_in_range hb hloNat hhiNat

/-- Quantitative irrationality of `π` on dyadic inscribed-polygon areas for any canonical rational `q`. -/
theorem polygon_area_sub_rational_eventually_ge (q : Rational) :
    ∃ stage0 : Nat, ∀ stage : Nat, stage0 ≤ stage →
      piIrrationalityMarginSq q.den ≤
        normSq (realPoint (UnitCircle.Polygon.area (Rational.Pi.Polygon.dyadicExtra stage)) -
          realPoint q) := by
  have h := polygon_area_sub_ratio_eventually_ge q.num q.den q.den_pos
  rw [← rational_eq_num_div_den q] at h
  exact h

/-- Certified `Division.Prepared` witness for `Pi.Polygon.named - q` for any canonical rational `q`. -/
def prepared_pi_polygon_sub_rational (q : Rational) :
    Division.Prepared
      (CoherentNamed.sub Polygon.named (CoherentNamed.Coherence.exact (realPoint q))) := by
  let margin : Rational := piIrrationalityMarginSq q.den / 4
  have hmarginPos : 0 < margin :=
    Field.div_pos_direct (piIrrationalityMarginSq_pos q.den) (by decide +kernel)
  let prepDiff : Division.Prepared (CoherentNamed.ofApproximation (polygonDiffApprox q)) :=
    prepared_of_eventually_apart_fast
      (CoherentNamed.ofApproximation (polygonDiffApprox q))
      (1 / 64 : Rational) (by decide +kernel)
      margin hmarginPos
      (by
        obtain ⟨stage0, hstage0⟩ := polygon_area_sub_rational_eventually_ge q
        refine ⟨stage0, ?_⟩
        intro j hj
        rw [show (CoherentNamed.ofApproximation (polygonDiffApprox q)).name =
            (polygonDiffApprox q).toNamed from rfl,
          Equivalence.Sampling.emittedSample_eq (polygonDiffApprox q) j]
        change 4 * margin ≤ normSq (Polygon.sample (Equivalence.Sampling.emittedSampleIndex (polygonDiffApprox q) j) -
          realPoint q)
        rw [Polygon.sample_eq_area]
        have h4m : 4 * margin = piIrrationalityMarginSq q.den := by
          dsimp only [margin]
          rw [Fraction.Field.mul_comm]
          exact Fraction.Field.div_mul_cancel_of_ne _ 4 (by decide +kernel)
        rw [h4m]
        exact hstage0 _ (Nat.le_trans hj (emittedSampleIndex_polygonDiff_ge q j)))
  exact Division.Prepared.transport prepDiff (polygonDiffApprox_equivalent q)

/-- Certified `Division.Prepared` witness for `Pi.Integral.named - q` for any canonical rational `q`. -/
def prepared_pi_integral_sub_rational (q : Rational) :
    Division.Prepared
      (CoherentNamed.sub Integral.named (CoherentNamed.Coherence.exact (realPoint q))) :=
  Division.Prepared.transport (prepared_pi_polygon_sub_rational q)
    (Name.Coherent.Law.Arithmetic.subtraction_respects
      Polygon.named Integral.named
      (CoherentNamed.Coherence.exact (realPoint q))
      (CoherentNamed.Coherence.exact (realPoint q))
      Comparison.polygon_equivalent_integral
      (NamedEquivalent.refl _)).equivalent

/-- Certified `Division.Prepared` witness for `Pi.Polygon.named - a / b` (`0 < b`). -/
def prepared_pi_polygon_sub_ratio (a : Int) (b : Nat) (_hb : 0 < b) :
    Division.Prepared
      (CoherentNamed.sub Polygon.named
        (CoherentNamed.Coherence.exact (realPoint ((a : Rational) / (b : Rational))))) :=
  prepared_pi_polygon_sub_rational ((a : Rational) / (b : Rational))

/-- Certified `Division.Prepared` witness for `Pi.Integral.named - a / b` (`0 < b`). -/
def prepared_pi_integral_sub_ratio (a : Int) (b : Nat) (_hb : 0 < b) :
    Division.Prepared
      (CoherentNamed.sub Integral.named
        (CoherentNamed.Coherence.exact (realPoint ((a : Rational) / (b : Rational))))) :=
  prepared_pi_integral_sub_rational ((a : Rational) / (b : Rational))

end

end Purelib.NumberTheory.Transcendence.IrrationalityPi

