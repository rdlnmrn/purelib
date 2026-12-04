module

public import Purelib.Approximation.Gaussian.Exponential.Taylor.Basic
public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Gaussian.RationalEmbedding
public import Purelib.Data.Nat.Factorial.Basic
public import Purelib.Data.Rat.Fraction
public import Purelib.NumberTheory.Transcendence.HermiteDivisibility
public import Purelib.Polynomial.Ascending.Gaussian.Arithmetic
public import Purelib.Polynomial.Ascending.Gaussian.Basic
public import Purelib.Polynomial.Ascending.Gaussian.Derivative
public import Purelib.Polynomial.Ascending.Gaussian.Evaluation
public import Purelib.Polynomial.Ascending.Gaussian.Integral
import Purelib.Algebra.FiniteSum.Prefix
import Purelib.Algebra.NatCast
import Purelib.Algebra.Ring.IntCast
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Scale
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Polynomial.Ascending.Gaussian.Coefficient
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Finite Hermite polynomial identity over `ℚ(i)`

Proves Hermite's exact truncated integration-by-parts identity
`truncatedExp x (N + 1) * F(0) - F(x) = ∫_0^x E_{x,N+1}(t) f(t) dt - ∫_0^x ((x-t)^(N+1)/(N+1)!) F(t) dt`
for ascending Gaussian polynomials, together with linear change of variables
`t = x * u` on `[0, 1]` and agreement with `HermiteDivisibility`.
-/

namespace Purelib.NumberTheory.Transcendence.Hermite

open Purelib.Algebra.FiniteSum
open Purelib.Algebra.Ring
open Purelib.Approximation.Gaussian.Exponential.Taylor.Basic (taylorTerm truncatedExp)
open Purelib.Data
open Purelib.Data.Gaussian.RationalEmbedding (realPoint realPoint_re realPoint_im)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Nat.Factorial.Basic (factorial factorial_zero factorial_succ factorial_pos)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Ascending.Gaussian (CoefficientPolynomial)
open Purelib.Polynomial.Ascending

public section

/-- `k`-th formal derivative of an ascending Gaussian polynomial. -/
@[expose] def iterDerivG : Nat → CoefficientPolynomial → CoefficientPolynomial
  | 0, p => p
  | k + 1, p => Gaussian.Derivative.derivative (iterDerivG k p)

/-- Hermite derivative sum `∑_{k=0}^{n} f^(k)` for an ascending Gaussian polynomial. -/
@[expose] def hermiteSumG : Nat → CoefficientPolynomial → CoefficientPolynomial
  | 0, f => f
  | n + 1, f => Gaussian.Arithmetic.add (iterDerivG (n + 1) f) (hermiteSumG n f)

/-- Full Hermite sum of `f` up to `f.coefficients.length`. -/
@[expose] def hermiteSumForG (f : CoefficientPolynomial) : CoefficientPolynomial :=
  hermiteSumG f.coefficients.length f

/-- Linear polynomial `x - t` in ascending Gaussian form. -/
@[expose] def linXSubT (x : Canonical) : CoefficientPolynomial := ⟨[x, -1]⟩

/-- Natural power of an ascending Gaussian polynomial. -/
@[expose] def polyPowG (p : CoefficientPolynomial) : Nat → CoefficientPolynomial
  | 0 => Gaussian.Basic.constant 1
  | n + 1 => Gaussian.Arithmetic.mul (polyPowG p n) p

/-- Scalar reciprocal `1 / (n! : Canonical)`. -/
@[expose] def invFactorialG (n : Nat) : Canonical :=
  realPoint (1 / (factorial n : Rational))

/-- Single reversed Taylor term polynomial `(x - t)^n / n!`. -/
@[expose] def revTaylorTermPoly (x : Canonical) (n : Nat) : CoefficientPolynomial :=
  Gaussian.Arithmetic.scale (invFactorialG n) (polyPowG (linXSubT x) n)

/-- Reversed truncated exponential polynomial `∑_{r=0}^N (x - t)^r / r!`. -/
@[expose] def revTruncatedExpPoly (x : Canonical) : Nat → CoefficientPolynomial
  | 0 => Gaussian.Basic.constant 1
  | N + 1 => Gaussian.Arithmetic.add (revTruncatedExpPoly x N) (revTaylorTermPoly x (N + 1))

/-- Substitute `t ↦ x * u` into an ascending Gaussian polynomial by scaling degree `k` by `x^k`. -/
@[expose] def substScaleCoeffs (x : Canonical) : Nat → List Canonical → List Canonical
  | _, [] => []
  | k, c :: rest => (c * x ^ k) :: substScaleCoeffs x (k + 1) rest

/-- Substitute `t ↦ x * u` into an ascending Gaussian polynomial. -/
@[expose] def substScale (x : Canonical) (p : CoefficientPolynomial) : CoefficientPolynomial :=
  ⟨substScaleCoeffs x 0 p.coefficients⟩

/-! ## Derivative and evaluation laws -/

private theorem length_derivative_le (p : CoefficientPolynomial) :
    (Gaussian.Derivative.derivative p).coefficients.length ≤ p.coefficients.length - 1 := by
  have hlen : ∀ (offset : Nat) (l : List Canonical),
      (Gaussian.Derivative.derivativeFrom offset l).length = l.length := by
    intro offset l
    induction l generalizing offset with
    | nil => rfl
    | cons _ rest ih =>
        change (Gaussian.Derivative.derivativeFrom (offset + 1) rest).length + 1 = rest.length + 1
        rw [ih]
  cases p with
  | mk l =>
      cases l with
      | nil => exact Nat.le_refl 0
      | cons _ rest =>
          change (Gaussian.Derivative.derivativeFrom 1 rest).length ≤ (rest.length + 1) - 1
          rw [hlen 1 rest]
          omega0

private theorem iterDerivG_length_eq_zero (f : CoefficientPolynomial) :
    ∀ k : Nat, f.coefficients.length ≤ k →
      Gaussian.Coefficient.CoefficientwiseEqual (iterDerivG k f) Gaussian.Basic.zero := by
  have hlen : ∀ (k : Nat) (p : CoefficientPolynomial),
      (iterDerivG k p).coefficients.length ≤ p.coefficients.length - k := by
    intro k
    induction k with
    | zero => intro p; exact Nat.le_refl p.coefficients.length
    | succ k ih =>
        intro p
        have h1 : (iterDerivG (k + 1) p).coefficients.length ≤ (iterDerivG k p).coefficients.length - 1 :=
          length_derivative_le (iterDerivG k p)
        have h2 := ih p
        omega0
  intro k hk d
  have h0 : (iterDerivG k f).coefficients.length = 0 := by
    have := hlen k f
    omega0
  cases heq : iterDerivG k f with
  | mk coeffs =>
      rw [heq] at h0
      cases coeffs with
      | nil => rfl
      | cons _ rest =>
          change rest.length + 1 = 0 at h0
          omega0

/-- Exact telescoping law: `F' + f = F` coefficientwise for `F = hermiteSumForG f`. -/
theorem derivative_hermiteSumForG (f : CoefficientPolynomial) :
    Gaussian.Coefficient.CoefficientwiseEqual
      (Gaussian.Arithmetic.add (Gaussian.Derivative.derivative (hermiteSumForG f)) f)
      (hermiteSumForG f) := by
  have htele : ∀ n : Nat,
      Gaussian.Coefficient.CoefficientwiseEqual
        (Gaussian.Arithmetic.add (Gaussian.Derivative.derivative (hermiteSumG n f)) f)
        (Gaussian.Arithmetic.add (iterDerivG (n + 1) f) (hermiteSumG n f)) := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
        intro d
        rw [Gaussian.Arithmetic.coefficient_add, Gaussian.Arithmetic.coefficient_add]
        change Gaussian.Coefficient.coefficient
            (Gaussian.Derivative.derivative
              (Gaussian.Arithmetic.add (iterDerivG (n + 1) f) (hermiteSumG n f))) d +
            Gaussian.Coefficient.coefficient f d =
          Gaussian.Coefficient.coefficient (iterDerivG (n + 2) f) d +
            Gaussian.Coefficient.coefficient
              (Gaussian.Arithmetic.add (iterDerivG (n + 1) f) (hermiteSumG n f)) d
        rw [Gaussian.Derivative.derivative_add _ _ d, Gaussian.Arithmetic.coefficient_add,
          Gaussian.Arithmetic.coefficient_add]
        have hprev := ih d
        rw [Gaussian.Arithmetic.coefficient_add, Gaussian.Arithmetic.coefficient_add] at hprev
        change Gaussian.Coefficient.coefficient (iterDerivG (n + 2) f) d +
            Gaussian.Coefficient.coefficient (Gaussian.Derivative.derivative (hermiteSumG n f)) d +
            Gaussian.Coefficient.coefficient f d = _
        have hassoc :
            Gaussian.Coefficient.coefficient (iterDerivG (n + 2) f) d +
              Gaussian.Coefficient.coefficient (Gaussian.Derivative.derivative (hermiteSumG n f)) d +
              Gaussian.Coefficient.coefficient f d =
            Gaussian.Coefficient.coefficient (iterDerivG (n + 2) f) d +
              (Gaussian.Coefficient.coefficient (Gaussian.Derivative.derivative (hermiteSumG n f)) d +
                Gaussian.Coefficient.coefficient f d) := by ring1
        rw [hassoc, hprev]
  intro d
  change Gaussian.Coefficient.coefficient
      (Gaussian.Arithmetic.add (Gaussian.Derivative.derivative (hermiteSumG f.coefficients.length f)) f) d =
    Gaussian.Coefficient.coefficient (hermiteSumG f.coefficients.length f) d
  rw [htele f.coefficients.length d, Gaussian.Arithmetic.coefficient_add]
  have hzero := iterDerivG_length_eq_zero f (f.coefficients.length + 1) (by omega0) d
  have hzero' : Gaussian.Coefficient.coefficient (iterDerivG (f.coefficients.length + 1) f) d = 0 := by
    rw [hzero]
    cases d <;> rfl
  rw [hzero']
  ring1

theorem eval_linXSubT (x t : Canonical) :
    Gaussian.Evaluation.eval (linXSubT x) t = x - t := by
  change x + t * (-1 + t * 0) = x - t
  ring1

theorem eval_polyPowG (p : CoefficientPolynomial) : ∀ (n : Nat) (t : Canonical),
    Gaussian.Evaluation.eval (polyPowG p n) t = (Gaussian.Evaluation.eval p t) ^ n
  | 0, t => by
      change Gaussian.Evaluation.eval (Gaussian.Basic.constant 1) t = (Gaussian.Evaluation.eval p t) ^ 0
      rw [Gaussian.Evaluation.eval_constant, pow_zero]
  | n + 1, t => by
      change Gaussian.Evaluation.eval (Gaussian.Arithmetic.mul (polyPowG p n) p) t = _
      rw [Gaussian.Evaluation.eval_mul, eval_polyPowG p n t, pow_succ]

theorem eval_revTaylorTermPoly (x : Canonical) (n : Nat) (t : Canonical) :
    Gaussian.Evaluation.eval (revTaylorTermPoly x n) t = taylorTerm (x - t) n := by
  unfold revTaylorTermPoly taylorTerm
  rw [Gaussian.Evaluation.eval_scale, eval_polyPowG, eval_linXSubT]
  unfold invFactorialG
  apply Data.Gaussian.Basic.ext
  · rw [Data.Gaussian.Basic.mul_re, Data.Gaussian.Scale.scale_re, realPoint_re, realPoint_im]
    ring1
  · rw [Data.Gaussian.Basic.mul_im, Data.Gaussian.Scale.scale_im, realPoint_re, realPoint_im]
    ring1

theorem eval_revTruncatedExpPoly (x : Canonical) : ∀ (N : Nat) (t : Canonical),
    Gaussian.Evaluation.eval (revTruncatedExpPoly x N) t = truncatedExp (x - t) N
  | 0, t => by
      change Gaussian.Evaluation.eval (Gaussian.Basic.constant 1) t = 1
      exact Gaussian.Evaluation.eval_constant 1 t
  | N + 1, t => by
      unfold revTruncatedExpPoly
      rw [Gaussian.Evaluation.eval_add, eval_revTruncatedExpPoly x N t,
        eval_revTaylorTermPoly x (N + 1) t,
        Purelib.Approximation.Gaussian.Exponential.Taylor.Basic.truncatedExp_succ]

private theorem coeff_mul_constant_left (c : Canonical) (p : CoefficientPolynomial) (d : Nat) :
    Gaussian.Coefficient.coefficient (Gaussian.Arithmetic.mul (Gaussian.Basic.constant c) p) d =
      c * Gaussian.Coefficient.coefficient p d := by
  change Gaussian.Coefficient.coefficient
      (Gaussian.Arithmetic.add (Gaussian.Arithmetic.scale c p)
        (Gaussian.Arithmetic.shift (Gaussian.Arithmetic.mul ⟨[]⟩ p))) d = _
  rw [Gaussian.Arithmetic.coefficient_add, Gaussian.Arithmetic.coefficient_scale]
  cases d with
  | zero =>
      rw [Gaussian.Arithmetic.coefficient_shift_zero]
      ring1
  | succ d =>
      rw [Gaussian.Arithmetic.coefficient_shift_succ]
      have h0 : Gaussian.Coefficient.coefficient (Gaussian.Arithmetic.mul ⟨[]⟩ p) d = 0 := by
        cases d <;> rfl
      rw [h0]
      ring1

private theorem prefixSum_scale_left (c : Canonical) :
    ∀ (m : Nat) (g : Nat → Canonical),
      Prefix.prefixSum m (fun i => c * g i) = c * Prefix.prefixSum m g
  | 0, _ => by change (0 : Canonical) = c * 0; ring1
  | m + 1, g => by
      rw [Prefix.prefixSum_succ, Prefix.prefixSum_succ, prefixSum_scale_left c m (fun i => g (i + 1))]
      ring1

private theorem derivative_linXSubT (x : Canonical) :
    Gaussian.Coefficient.CoefficientwiseEqual
      (Gaussian.Derivative.derivative (linXSubT x)) (Gaussian.Basic.constant (-1)) := by
  intro k
  cases k with
  | zero => change (1 : Canonical) * (-1) = -1; ring1
  | succ k => cases k <;> rfl

private theorem derivative_polyPowG_linXSubT (x : Canonical) : ∀ n : Nat,
    Gaussian.Coefficient.CoefficientwiseEqual
      (Gaussian.Derivative.derivative (polyPowG (linXSubT x) (n + 1)))
      (Gaussian.Arithmetic.scale (-((n + 1 : Nat) : Canonical)) (polyPowG (linXSubT x) n))
  | 0 => by
      intro d
      have h1 : Gaussian.Coefficient.CoefficientwiseEqual
          (polyPowG (linXSubT x) 1) (linXSubT x) := by
        intro k
        change Gaussian.Coefficient.coefficient
            (Gaussian.Arithmetic.mul (Gaussian.Basic.constant 1) (linXSubT x)) k = _
        rw [coeff_mul_constant_left]
        ring1
      rw [Gaussian.Derivative.coefficientwise_derivative h1 d, derivative_linXSubT x d,
        Gaussian.Arithmetic.coefficient_scale]
      cases d with
      | zero =>
          change (-1 : Canonical) = -((1 : Nat) : Canonical) * (1 : Canonical)
          rw [Nat.cast_one]
          ring1
      | succ d =>
          change (0 : Canonical) = -((1 : Nat) : Canonical) * 0
          ring1
  | n + 1 => by
      intro d
      change Gaussian.Coefficient.coefficient
          (Gaussian.Derivative.derivative
            (Gaussian.Arithmetic.mul (polyPowG (linXSubT x) (n + 1)) (linXSubT x))) d = _
      rw [Gaussian.Derivative.derivative_mul _ _ d, Gaussian.Arithmetic.coefficient_add]
      have h1 : Gaussian.Coefficient.coefficient
          (Gaussian.Arithmetic.mul
            (Gaussian.Derivative.derivative (polyPowG (linXSubT x) (n + 1))) (linXSubT x)) d =
          -((n + 1 : Nat) : Canonical) *
            Gaussian.Coefficient.coefficient (polyPowG (linXSubT x) (n + 1)) d := by
        change Gaussian.Coefficient.coefficient
            (Gaussian.Arithmetic.mul
              (Gaussian.Derivative.derivative (polyPowG (linXSubT x) (n + 1))) (linXSubT x)) d =
          -((n + 1 : Nat) : Canonical) *
            Gaussian.Coefficient.coefficient
              (Gaussian.Arithmetic.mul (polyPowG (linXSubT x) n) (linXSubT x)) d
        rw [Gaussian.Arithmetic.coefficient_mul, Gaussian.Arithmetic.coefficient_mul,
          ← prefixSum_scale_left]
        apply Prefix.prefixSum_congr
        intro i _
        rw [derivative_polyPowG_linXSubT x n i, Gaussian.Arithmetic.coefficient_scale]
        ring1
      have h2 : Gaussian.Coefficient.coefficient
          (Gaussian.Arithmetic.mul
            (polyPowG (linXSubT x) (n + 1)) (Gaussian.Derivative.derivative (linXSubT x))) d =
          (-1 : Canonical) *
            Gaussian.Coefficient.coefficient (polyPowG (linXSubT x) (n + 1)) d := by
        rw [Gaussian.Arithmetic.coefficient_mul_comm]
        have hrep : Gaussian.Coefficient.coefficient
            (Gaussian.Arithmetic.mul
              (Gaussian.Derivative.derivative (linXSubT x)) (polyPowG (linXSubT x) (n + 1))) d =
            Gaussian.Coefficient.coefficient
              (Gaussian.Arithmetic.mul (Gaussian.Basic.constant (-1)) (polyPowG (linXSubT x) (n + 1))) d := by
          rw [Gaussian.Arithmetic.coefficient_mul, Gaussian.Arithmetic.coefficient_mul]
          apply Prefix.prefixSum_congr
          intro i _
          rw [derivative_linXSubT x i]
        rw [hrep, coeff_mul_constant_left]
      rw [h1, h2, Gaussian.Arithmetic.coefficient_scale, Nat.cast_succ (n + 1)]
      ring1

private theorem natCast_eq_realPoint_direct : ∀ m : Nat,
    (m : Canonical) = realPoint (m : Rational)
  | 0 => rfl
  | m + 1 => by
      rw [Nat.cast_succ, Nat.cast_succ, natCast_eq_realPoint_direct m]
      apply Data.Gaussian.Basic.ext
      · rw [Data.Gaussian.Basic.add_re, realPoint_re, realPoint_re]
        rfl
      · rw [Data.Gaussian.Basic.add_im, realPoint_im, realPoint_im]
        change (0 : Rational) + 0 = 0
        ring1

private theorem invFactorialG_succ_mul (n : Nat) :
    invFactorialG (n + 1) * ((n + 1 : Nat) : Canonical) = invFactorialG n := by
  unfold invFactorialG
  have hposN : (0 : Rational) < (factorial n : Rational) :=
    Fraction.Cast.Order.natCast_pos_direct (factorial_pos n)
  have hneN : (factorial n : Rational) ≠ 0 := ne_of_gt hposN
  have hneProd : (factorial n : Rational) * ((n + 1 : Nat) : Rational) ≠ 0 := by
    have hposF : (0 : Rational) < (factorial (n + 1) : Rational) :=
      Fraction.Cast.Order.natCast_pos_direct (factorial_pos (n + 1))
    rw [factorial_succ, Purelib.Algebra.NatCast.mul] at hposF
    exact ne_of_gt hposF
  have hrat : (1 / (factorial (n + 1) : Rational)) * ((n + 1 : Nat) : Rational) =
      1 / (factorial n : Rational) := by
    rw [factorial_succ, Purelib.Algebra.NatCast.mul]
    have hstep : ((1 / ((factorial n : Rational) * ((n + 1 : Nat) : Rational))) *
        ((n + 1 : Nat) : Rational)) * (factorial n : Rational) =
        (1 / (factorial n : Rational)) * (factorial n : Rational) := by
      have hL : ((1 / ((factorial n : Rational) * ((n + 1 : Nat) : Rational))) *
          ((n + 1 : Nat) : Rational)) * (factorial n : Rational) = 1 := by
        calc
          ((1 / ((factorial n : Rational) * ((n + 1 : Nat) : Rational))) *
              ((n + 1 : Nat) : Rational)) * (factorial n : Rational)
              = (1 / ((factorial n : Rational) * ((n + 1 : Nat) : Rational))) *
                  ((factorial n : Rational) * ((n + 1 : Nat) : Rational)) := by ring1
          _ = 1 := Fraction.Field.div_mul_cancel_of_ne 1 _ hneProd
      rw [hL, Fraction.Field.div_mul_cancel_of_ne 1 _ hneN]
    exact Fraction.Field.mul_right_cancel_of_ne hneN hstep
  rw [natCast_eq_realPoint_direct (n + 1)]
  apply Data.Gaussian.Basic.ext
  · rw [Data.Gaussian.Basic.mul_re, realPoint_re, realPoint_re, realPoint_re, realPoint_im, realPoint_im, hrat]
    ring1
  · rw [Data.Gaussian.Basic.mul_im, realPoint_im, realPoint_re, realPoint_re, realPoint_im, realPoint_im]
    ring1

/-- Derivative of `revTaylorTermPoly x (n + 1)` equals `- revTaylorTermPoly x n`. -/
theorem derivative_revTaylorTermPoly (x : Canonical) (n : Nat) :
    Gaussian.Coefficient.CoefficientwiseEqual
      (Gaussian.Derivative.derivative (revTaylorTermPoly x (n + 1)))
      (Gaussian.Arithmetic.scale (-1) (revTaylorTermPoly x n)) := by
  intro d
  unfold revTaylorTermPoly
  rw [Gaussian.Derivative.derivative_scale _ _ d, Gaussian.Arithmetic.coefficient_scale,
    derivative_polyPowG_linXSubT x n d, Gaussian.Arithmetic.coefficient_scale,
    Gaussian.Arithmetic.coefficient_scale, Gaussian.Arithmetic.coefficient_scale]
  have h1 : invFactorialG (n + 1) * (-((n + 1 : Nat) : Canonical) *
      Gaussian.Coefficient.coefficient (polyPowG (linXSubT x) n) d) =
      -(invFactorialG (n + 1) * ((n + 1 : Nat) : Canonical)) *
        Gaussian.Coefficient.coefficient (polyPowG (linXSubT x) n) d := by ring1
  rw [h1, invFactorialG_succ_mul]
  ring1

/-- Derivative of `revTruncatedExpPoly x (N + 1)` equals `- revTruncatedExpPoly x N`. -/
theorem derivative_revTruncatedExpPoly (x : Canonical) : ∀ N : Nat,
    Gaussian.Coefficient.CoefficientwiseEqual
      (Gaussian.Derivative.derivative (revTruncatedExpPoly x (N + 1)))
      (Gaussian.Arithmetic.scale (-1) (revTruncatedExpPoly x N))
  | 0 => by
      intro d
      change Gaussian.Coefficient.coefficient
          (Gaussian.Derivative.derivative
            (Gaussian.Arithmetic.add (Gaussian.Basic.constant 1) (revTaylorTermPoly x 1))) d = _
      rw [Gaussian.Derivative.derivative_add _ _ d, Gaussian.Arithmetic.coefficient_add,
        derivative_revTaylorTermPoly x 0 d, Gaussian.Arithmetic.coefficient_scale]
      have hconst : Gaussian.Coefficient.coefficient
          (Gaussian.Derivative.derivative (Gaussian.Basic.constant 1)) d = 0 := by
        cases d <;> rfl
      rw [hconst]
      have h0 : Gaussian.Coefficient.coefficient (revTaylorTermPoly x 0) d =
          Gaussian.Coefficient.coefficient (Gaussian.Basic.constant 1) d := by
        unfold revTaylorTermPoly polyPowG
        rw [Gaussian.Arithmetic.coefficient_scale]
        have hinv0 : invFactorialG 0 = 1 := by
          unfold invFactorialG
          have : (1 : Rational) / (factorial 0 : Rational) = 1 := by decide +kernel
          rw [this]
          rfl
        rw [hinv0]
        ring1
      rw [h0, Gaussian.Arithmetic.coefficient_scale]
      change 0 + -1 * Gaussian.Coefficient.coefficient (Gaussian.Basic.constant 1) d =
        -1 * Gaussian.Coefficient.coefficient (Gaussian.Basic.constant 1) d
      ring1
  | N + 1 => by
      intro d
      change Gaussian.Coefficient.coefficient
          (Gaussian.Derivative.derivative
            (Gaussian.Arithmetic.add (revTruncatedExpPoly x (N + 1)) (revTaylorTermPoly x (N + 2)))) d = _
      rw [Gaussian.Derivative.derivative_add _ _ d, Gaussian.Arithmetic.coefficient_add,
        derivative_revTruncatedExpPoly x N d, derivative_revTaylorTermPoly x (N + 1) d,
        Gaussian.Arithmetic.coefficient_scale, Gaussian.Arithmetic.coefficient_scale,
        Gaussian.Arithmetic.coefficient_scale]
      change -1 * Gaussian.Coefficient.coefficient (revTruncatedExpPoly x N) d +
          -1 * Gaussian.Coefficient.coefficient (revTaylorTermPoly x (N + 1)) d =
        -1 * Gaussian.Coefficient.coefficient
          (Gaussian.Arithmetic.add (revTruncatedExpPoly x N) (revTaylorTermPoly x (N + 1))) d
      rw [Gaussian.Arithmetic.coefficient_add]
      ring1

private theorem truncatedExp_zero_input : ∀ k : Nat, truncatedExp 0 k = 1
  | 0 => rfl
  | k + 1 => by
      rw [Purelib.Approximation.Gaussian.Exponential.Taylor.Basic.truncatedExp_succ,
        truncatedExp_zero_input k]
      change 1 + Data.Gaussian.Scale.scale (1 / (factorial (k + 1) : Rational)) ((0 : Canonical) ^ (k + 1)) = 1
      have hpow0 : (0 : Canonical) ^ (k + 1) = 0 := by
        rw [pow_succ]
        exact Data.Gaussian.Basic.mul_zero ((0 : Canonical) ^ k)
      rw [hpow0]
      have hsc0 : Data.Gaussian.Scale.scale (1 / (factorial (k + 1) : Rational)) (0 : Canonical) = 0 := by
        apply Data.Gaussian.Basic.ext
        · rw [Data.Gaussian.Scale.scale_re, Data.Gaussian.Basic.zero_re, Fraction.Field.mul_zero_direct]
        · rw [Data.Gaussian.Scale.scale_im, Data.Gaussian.Basic.zero_im, Fraction.Field.mul_zero_direct]
      rw [hsc0]
      exact Data.Gaussian.Basic.add_zero 1

private theorem hermite_deriv_identity (f : CoefficientPolynomial) (x : Canonical) (N : Nat) :
    Gaussian.Coefficient.CoefficientwiseEqual
      (Gaussian.Derivative.derivative
        (Gaussian.Arithmetic.scale (-1)
          (Gaussian.Arithmetic.mul (revTruncatedExpPoly x (N + 1)) (hermiteSumForG f))))
      (Gaussian.Arithmetic.add
        (Gaussian.Arithmetic.mul (revTruncatedExpPoly x (N + 1)) f)
        (Gaussian.Arithmetic.scale (-1)
          (Gaussian.Arithmetic.mul (revTaylorTermPoly x (N + 1)) (hermiteSumForG f)))) := by
  intro d
  let F := hermiteSumForG f
  let E := revTruncatedExpPoly x (N + 1)
  rw [Gaussian.Derivative.derivative_scale _ _ d, Gaussian.Arithmetic.coefficient_scale,
    Gaussian.Derivative.derivative_mul E F d, Gaussian.Arithmetic.coefficient_add]
  have hE' : Gaussian.Coefficient.coefficient
      (Gaussian.Arithmetic.mul (Gaussian.Derivative.derivative E) F) d =
      -(Gaussian.Coefficient.coefficient (Gaussian.Arithmetic.mul (revTruncatedExpPoly x N) F) d) := by
    rw [Gaussian.Arithmetic.coefficient_mul, Gaussian.Arithmetic.coefficient_mul]
    have hneg := prefixSum_scale_left (-1) (d + 1)
      (fun i => Gaussian.Coefficient.coefficient (revTruncatedExpPoly x N) i *
        Gaussian.Coefficient.coefficient F (d - i))
    have hgoal :
        Prefix.prefixSum (d + 1) (fun i =>
          Gaussian.Coefficient.coefficient (Gaussian.Derivative.derivative E) i *
            Gaussian.Coefficient.coefficient F (d - i)) =
        Prefix.prefixSum (d + 1) (fun i =>
          (-1 : Canonical) * (Gaussian.Coefficient.coefficient (revTruncatedExpPoly x N) i *
            Gaussian.Coefficient.coefficient F (d - i))) := by
      apply Prefix.prefixSum_congr
      intro i _
      rw [derivative_revTruncatedExpPoly x N i, Gaussian.Arithmetic.coefficient_scale]
      ring1
    rw [hgoal, hneg]
    ring1
  have hF' : Gaussian.Coefficient.coefficient (Gaussian.Arithmetic.mul E (Gaussian.Derivative.derivative F)) d +
      Gaussian.Coefficient.coefficient (Gaussian.Arithmetic.mul E f) d =
      Gaussian.Coefficient.coefficient (Gaussian.Arithmetic.mul E F) d := by
    rw [← Gaussian.Arithmetic.coefficient_mul_add_right]
    rw [Gaussian.Arithmetic.coefficient_mul, Gaussian.Arithmetic.coefficient_mul]
    apply Prefix.prefixSum_congr
    intro i _
    rw [derivative_hermiteSumForG f (d - i)]
  have hEsplit : Gaussian.Coefficient.coefficient (Gaussian.Arithmetic.mul E F) d =
      Gaussian.Coefficient.coefficient (Gaussian.Arithmetic.mul (revTruncatedExpPoly x N) F) d +
      Gaussian.Coefficient.coefficient (Gaussian.Arithmetic.mul (revTaylorTermPoly x (N + 1)) F) d :=
    Gaussian.Arithmetic.coefficient_mul_add_left (revTruncatedExpPoly x N) (revTaylorTermPoly x (N + 1)) F d
  rw [hE', Gaussian.Arithmetic.coefficient_add, Gaussian.Arithmetic.coefficient_scale]
  have hF'sub : Gaussian.Coefficient.coefficient (Gaussian.Arithmetic.mul E (Gaussian.Derivative.derivative F)) d =
      Gaussian.Coefficient.coefficient (Gaussian.Arithmetic.mul E F) d -
        Gaussian.Coefficient.coefficient (Gaussian.Arithmetic.mul E f) d := by
    rw [← hF']
    ring1
  rw [hF'sub, hEsplit]
  ring1

/-- **Exact Finite Hermite Identity** over `Canonical`:
for every Gaussian polynomial `f`, point `x`, and truncation depth `N`,
`truncatedExp x (N + 1) * F(0) - F(x)` equals the exact polynomial integral of
`E_{x,N+1}(t) * f(t)` minus the truncation defect integral `((x-t)^(N+1)/(N+1)!) * F(t)`. -/
theorem hermite_truncated_identity (f : CoefficientPolynomial) (x : Canonical) (N : Nat) :
    truncatedExp x (N + 1) * Gaussian.Evaluation.eval (hermiteSumForG f) 0 -
      Gaussian.Evaluation.eval (hermiteSumForG f) x =
    Gaussian.Integral.definiteIntegral
      (Gaussian.Arithmetic.mul (revTruncatedExpPoly x (N + 1)) f) 0 x -
    Gaussian.Integral.definiteIntegral
      (Gaussian.Arithmetic.mul (revTaylorTermPoly x (N + 1)) (hermiteSumForG f)) 0 x := by
  let F := hermiteSumForG f
  let E := revTruncatedExpPoly x (N + 1)
  let P := Gaussian.Arithmetic.scale (-1) (Gaussian.Arithmetic.mul E F)
  have hftc := Gaussian.Integral.definiteIntegral_derivative P 0 x
  have hPx : Gaussian.Evaluation.eval P x = -Gaussian.Evaluation.eval F x := by
    change Gaussian.Evaluation.eval (Gaussian.Arithmetic.scale (-1) (Gaussian.Arithmetic.mul E F)) x = _
    rw [Gaussian.Evaluation.eval_scale, Gaussian.Evaluation.eval_mul, eval_revTruncatedExpPoly]
    have hx0 : x - x = 0 := by ring1
    rw [hx0, truncatedExp_zero_input (N + 1)]
    ring1
  have hP0 : Gaussian.Evaluation.eval P 0 = -(truncatedExp x (N + 1) * Gaussian.Evaluation.eval F 0) := by
    change Gaussian.Evaluation.eval (Gaussian.Arithmetic.scale (-1) (Gaussian.Arithmetic.mul E F)) 0 = _
    rw [Gaussian.Evaluation.eval_scale, Gaussian.Evaluation.eval_mul, eval_revTruncatedExpPoly]
    have hx0 : x - 0 = x := by ring1
    rw [hx0]
    ring1
  have hint := Gaussian.Integral.definiteIntegral_eq_of_coefficientwise (hermite_deriv_identity f x N) 0 x
  have hleft : Gaussian.Integral.definiteIntegral (Gaussian.Derivative.derivative P) 0 x =
      truncatedExp x (N + 1) * Gaussian.Evaluation.eval F 0 - Gaussian.Evaluation.eval F x := by
    rw [hftc, hPx, hP0]
    ring1
  have hright :
      Gaussian.Integral.definiteIntegral
          (Gaussian.Arithmetic.add (Gaussian.Arithmetic.mul E f)
            (Gaussian.Arithmetic.scale (-1) (Gaussian.Arithmetic.mul (revTaylorTermPoly x (N + 1)) F))) 0 x =
        Gaussian.Integral.definiteIntegral (Gaussian.Arithmetic.mul E f) 0 x -
        Gaussian.Integral.definiteIntegral (Gaussian.Arithmetic.mul (revTaylorTermPoly x (N + 1)) F) 0 x := by
    rw [Gaussian.Integral.definiteIntegral_add, Gaussian.Integral.definiteIntegral_scale]
    ring1
  exact hleft.symm.trans (hint.trans hright)

/-! ## Change of variables `t = x * u` on `[0, 1]` -/

private theorem evalCoeffs_substScale (x u : Canonical) :
    ∀ (k : Nat) (l : List Canonical),
      Gaussian.Evaluation.evalCoeffs (substScaleCoeffs x k l) u =
        x ^ k * Gaussian.Evaluation.evalCoeffs l (x * u)
  | _, [] => by
      change (0 : Canonical) = _ * 0
      ring1
  | k, c :: rest => by
      change c * x ^ k + u * Gaussian.Evaluation.evalCoeffs (substScaleCoeffs x (k + 1) rest) u =
        x ^ k * (c + (x * u) * Gaussian.Evaluation.evalCoeffs rest (x * u))
      rw [evalCoeffs_substScale x u (k + 1) rest, pow_succ]
      ring1

/-- `substScale x p` evaluated at `u` equals `p` evaluated at `x * u`. -/
theorem eval_substScale (x : Canonical) (p : CoefficientPolynomial) (u : Canonical) :
    Gaussian.Evaluation.eval (substScale x p) u = Gaussian.Evaluation.eval p (x * u) := by
  change Gaussian.Evaluation.evalCoeffs (substScaleCoeffs x 0 p.coefficients) u =
    Gaussian.Evaluation.evalCoeffs p.coefficients (x * u)
  rw [evalCoeffs_substScale x u 0 p.coefficients, pow_zero]
  ring1

/-- Exact change of variables: `∫_0^x p(t) dt = x * ∫_0^1 p(x * u) du`. -/
theorem definiteIntegral_zero_eq_mul_unit (x : Canonical) (p : CoefficientPolynomial) :
    Gaussian.Integral.definiteIntegral p 0 x =
      x * Gaussian.Integral.definiteIntegral (substScale x p) 0 1 := by
  have hzero : ∀ q : CoefficientPolynomial,
      Gaussian.Evaluation.eval (Gaussian.Antiderivative.antiderivative q) 0 = 0 := by
    intro q
    change (0 : Canonical) + 0 * _ = 0
    ring1
  change Gaussian.Evaluation.eval (Gaussian.Antiderivative.antiderivative p) x -
      Gaussian.Evaluation.eval (Gaussian.Antiderivative.antiderivative p) 0 =
    x * (Gaussian.Evaluation.eval (Gaussian.Antiderivative.antiderivative (substScale x p)) 1 -
      Gaussian.Evaluation.eval (Gaussian.Antiderivative.antiderivative (substScale x p)) 0)
  rw [hzero p, hzero (substScale x p)]
  have hstep : ∀ (k : Nat) (l : List Canonical),
      x ^ k * Gaussian.Evaluation.evalCoeffs
          (Gaussian.Antiderivative.antiderivativeCoefficients k l) x =
        Gaussian.Evaluation.evalCoeffs
          (Gaussian.Antiderivative.antiderivativeCoefficients k (substScaleCoeffs x k l)) 1 := by
    intro k l
    induction l generalizing k with
    | nil =>
        change x ^ k * (0 : Canonical) = 0
        ring1
    | cons c rest ih =>
        change x ^ k * (c / ((k + 1 : Nat) : Canonical) +
            x * Gaussian.Evaluation.evalCoeffs
              (Gaussian.Antiderivative.antiderivativeCoefficients (k + 1) rest) x) =
          (c * x ^ k) / ((k + 1 : Nat) : Canonical) +
            1 * Gaussian.Evaluation.evalCoeffs
              (Gaussian.Antiderivative.antiderivativeCoefficients (k + 1) (substScaleCoeffs x (k + 1) rest)) 1
        rw [← ih (k + 1)]
        have hdiv : x ^ k * (c / ((k + 1 : Nat) : Canonical)) =
            (c * x ^ k) / ((k + 1 : Nat) : Canonical) := by
          change x ^ k * (c * (((k + 1 : Nat) : Canonical)⁻¹)) =
            (c * x ^ k) * (((k + 1 : Nat) : Canonical)⁻¹)
          ring1
        rw [pow_succ]
        calc
          x ^ k * (c / ((k + 1 : Nat) : Canonical) +
              x * Gaussian.Evaluation.evalCoeffs
                (Gaussian.Antiderivative.antiderivativeCoefficients (k + 1) rest) x)
              = x ^ k * (c / ((k + 1 : Nat) : Canonical)) +
                x ^ k * x * Gaussian.Evaluation.evalCoeffs
                  (Gaussian.Antiderivative.antiderivativeCoefficients (k + 1) rest) x := by ring1
          _ = (c * x ^ k) / ((k + 1 : Nat) : Canonical) +
                1 * (x ^ k * x * Gaussian.Evaluation.evalCoeffs
                  (Gaussian.Antiderivative.antiderivativeCoefficients (k + 1) rest) x) := by
                rw [hdiv]; ring1
  have h0 := hstep 0 p.coefficients
  rw [pow_zero] at h0
  change (0 + x * Gaussian.Evaluation.evalCoeffs
      (Gaussian.Antiderivative.antiderivativeCoefficients 0 p.coefficients) x) - 0 =
    x * ((0 + 1 * Gaussian.Evaluation.evalCoeffs
      (Gaussian.Antiderivative.antiderivativeCoefficients 0 (substScaleCoeffs x 0 p.coefficients)) 1) - 0)
  rw [← h0]
  ring1

/-! ## Agreement between integer and Gaussian Hermite sums -/

/-- `hermiteSumG n (toGaussian p)` agrees coefficientwise with `toGaussian (intHermiteSum n p)`. -/
theorem hermiteSumG_toGaussian (p : List Int) : ∀ n : Nat,
    Gaussian.Coefficient.CoefficientwiseEqual
      (hermiteSumG n (HermiteDivisibility.toGaussian p))
      (HermiteDivisibility.toGaussian (HermiteDivisibility.intHermiteSum n p))
  | 0 => fun _ => rfl
  | n + 1 => by
      intro d
      change Gaussian.Coefficient.coefficient
          (Gaussian.Arithmetic.add
            (iterDerivG (n + 1) (HermiteDivisibility.toGaussian p))
            (hermiteSumG n (HermiteDivisibility.toGaussian p))) d =
        Gaussian.Coefficient.coefficient
          (HermiteDivisibility.toGaussian
            (HermiteDivisibility.iadd (HermiteDivisibility.iterDeriv (n + 1) p)
              (HermiteDivisibility.intHermiteSum n p))) d
      rw [Gaussian.Arithmetic.coefficient_add,
        HermiteDivisibility.coeff_toGaussian,
        HermiteDivisibility.coeff_iadd,
        IntCast.add,
        hermiteSumG_toGaussian p n d,
        HermiteDivisibility.coeff_toGaussian]
      congr 1
      have hiter : ∀ k : Nat,
          iterDerivG k (HermiteDivisibility.toGaussian p) =
            Nat.rec (HermiteDivisibility.toGaussian p)
              (fun _ acc => Gaussian.Derivative.derivative acc) k := by
        intro k
        induction k with
        | zero => rfl
        | succ k ihk => exact congrArg Gaussian.Derivative.derivative ihk
      rw [hiter (n + 1)]
      exact (HermiteDivisibility.iterDeriv_toGaussian (n + 1) p d).trans
        (HermiteDivisibility.coeff_toGaussian _ d)

end

end Purelib.NumberTheory.Transcendence.Hermite
