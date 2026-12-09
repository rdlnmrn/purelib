module

import Purelib.Algebra.NatCast
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Gaussian.Norm.Power
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring
public import Purelib.Algebra.Radical.Elimination
public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Data.Rat.Fraction

/-!
# Constructive complex ball values over Gaussian rationals

Defines `BallValue`, a quotient-free constructive representation of complex
numbers by Cauchy-consistent Gaussian-rational approximators, equips it with
`BallValue.ringEval : RingEval BallValue`, quantitative `NormSqLe`/`NormSqGe`
predicates, the constructive Drazin zero/nonzero dichotomy, and algebraic
root-of-unity separation.
-/

public section

namespace Purelib.Algebra.Radical

open Purelib.Data
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg normSq_zero normSq_one normSq_mul normSq_neg normSq_pos)
open Purelib.Data.Gaussian.Norm.Bounds (normSq_add_le_two)
open Purelib.Data.Gaussian.Norm.Power (normSq_pow)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Field (div_eq_mul_inv_direct mul_inv_cancel div_mul_cancel_of_ne)
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)
open Purelib.Data.Rat.Fraction.Order.Basic renaming
  le_max_left → rat_le_max_left,
  le_max_right → rat_le_max_right,
  min_le_left → rat_min_le_left,
  min_le_right → rat_min_le_right,
  lt_min → rat_lt_min,
  max_eq_left → rat_max_eq_left,
  min_eq_right → rat_min_eq_right,
  lt_iff_zero_lt_sub → rat_lt_iff_zero_lt_sub
open Purelib.Data.Rat.Fraction.Order.Arithmetic
  (add_le_add_direct mul_nonneg_direct mul_pos_direct mul_le_mul_of_nonneg_left_direct
   mul_le_mul_of_nonneg_right_direct mul_le_mul_direct pow_nonneg_direct pow_le_pow_direct
   sq_nonneg_direct le_of_sub_nonneg_direct le_of_mul_le_mul_right_direct sub_nonneg_direct
   add_lt_add_right_direct mul_lt_mul_of_pos_right_direct)
open Purelib.Data.Rat.Fraction.Order.Field (div_le_iff_pos le_div_iff_pos inv_pos_direct)
open Purelib.Algebra.Radical.Elimination (RingEval)

set_option genInjectivity false in
/-- Constructive complex ball value represented by an arbitrary-precision Gaussian-rational
approximator with explicit squared-norm Cauchy modulus `normSq (approx e1 - approx e2) ≤ 2 (e1 + e2)`. -/
structure BallValue where
  /-- Rational approximator returning a Gaussian rational within squared radius `eps`. -/
  approx : (eps : Rational) → 0 < eps → Canonical
  /-- Explicit squared-norm Cauchy consistency across any two positive requests. -/
  cauchy : ∀ (e1 e2 : Rational) (h1 : 0 < e1) (h2 : 0 < e2),
    normSq (approx e1 h1 - approx e2 h2) ≤ 2 * (e1 + e2)

namespace BallValue

/-! ## Elementary rational and Gaussian squared-norm helpers -/

/-- Strictly positive rational quotient of two positive rationals. -/
theorem div_pos_direct {a b : Rational} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  have hMul : 0 < a * b⁻¹ := mul_pos_direct ha (inv_pos_direct hb)
  rwa [← div_eq_mul_inv_direct] at hMul

/-- Left-factor cancellation for weak rational inequalities. -/
theorem le_of_mul_le_mul_left_direct {c a b : Rational} (h : c * a ≤ c * b) (hc : 0 < c) : a ≤ b := by
  rw [_root_.mul_comm c a, _root_.mul_comm c b] at h
  exact le_of_mul_le_mul_right_direct h hc

/-- Cancel a common right factor from a denominator product: `(a / (b * c)) * c = a / b`. -/
theorem div_mul_right_cancel {a b c : Rational} (hb : b ≠ 0) (hc : c ≠ 0) :
    (a / (b * c)) * c = a / b := by
  have hbc : b * c ≠ 0 := by
    intro h0
    have h1 := congrArg (fun u => b⁻¹ * u) h0
    have hL : b⁻¹ * (b * c) = c := by
      calc b⁻¹ * (b * c) = (b * b⁻¹) * c := by ring1
      _ = 1 * c := by rw [mul_inv_cancel b hb]
      _ = c := by ring1
    have hR : b⁻¹ * (0 : Rational) = 0 := by ring1
    exact hc (hL.symm.trans (h1.trans hR))
  have h1 : b * ((a / (b * c)) * c) = b * (a / b) := by
    calc b * ((a / (b * c)) * c) = (a / (b * c)) * (b * c) := by ring1
    _ = a := div_mul_cancel_of_ne a (b * c) hbc
    _ = (a / b) * b := (div_mul_cancel_of_ne a b hb).symm
    _ = b * (a / b) := by ring1
  have h2 := congrArg (fun u => b⁻¹ * u) h1
  have hL : b⁻¹ * (b * ((a / (b * c)) * c)) = (a / (b * c)) * c := by
    calc b⁻¹ * (b * ((a / (b * c)) * c)) = (b * b⁻¹) * ((a / (b * c)) * c) := by ring1
    _ = 1 * ((a / (b * c)) * c) := by rw [mul_inv_cancel b hb]
    _ = (a / (b * c)) * c := by ring1
  have hR : b⁻¹ * (b * (a / b)) = a / b := by
    calc b⁻¹ * (b * (a / b)) = (b * b⁻¹) * (a / b) := by ring1
    _ = 1 * (a / b) := by rw [mul_inv_cancel b hb]
    _ = a / b := by ring1
  exact hL.symm.trans (h2.trans hR)

/-- Cancel a common left factor from a denominator product: `c * (a / (b * c)) = a / b`. -/
theorem mul_div_left_cancel {a b c : Rational} (hb : b ≠ 0) (hc : c ≠ 0) :
    c * (a / (b * c)) = a / b := by
  rw [_root_.mul_comm c]; exact div_mul_right_cancel hb hc

/-- Rational identity `x / 2 + x / 2 = x`. -/
theorem half_add_half (x : Rational) : x / 2 + x / 2 = x := by
  rw [div_eq_mul_inv_direct]
  have h : (2 : Rational)⁻¹ + (2 : Rational)⁻¹ = 1 := by decide +kernel
  calc x * (2 : Rational)⁻¹ + x * (2 : Rational)⁻¹ = x * ((2 : Rational)⁻¹ + (2 : Rational)⁻¹) := by ring1
  _ = x * 1 := by rw [h]
  _ = x := by ring1

/-- Rational identity `x / 4 + x / 4 = x / 2`. -/
theorem quarter_add_quarter (x : Rational) : x / 4 + x / 4 = x / 2 := by
  rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
  have h : (4 : Rational)⁻¹ + (4 : Rational)⁻¹ = (2 : Rational)⁻¹ := by decide +kernel
  calc x * (4 : Rational)⁻¹ + x * (4 : Rational)⁻¹ = x * ((4 : Rational)⁻¹ + (4 : Rational)⁻¹) := by ring1
  _ = x * (2 : Rational)⁻¹ := by rw [h]

/-- Subtraction of zero in `Canonical` without `propext`. -/
private theorem canonical_sub_zero (u : Canonical) : u - 0 = u := by
  apply Canonical.ext <;>
    simp only [Gaussian.Basic.sub_re, Gaussian.Basic.sub_im,
      Gaussian.Basic.zero_re, Gaussian.Basic.zero_im] <;> ring1

/-- Weighted parallelogram bound `|u + v|² ≤ (1 + t) |u|² + (1 + t⁻¹) |v|²` for `0 < t`. -/
theorem normSq_add_le_weighted (u v : Canonical) {t : Rational} (ht : 0 < t) :
    normSq (u + v) ≤ (1 + t) * normSq u + (1 + t⁻¹) * normSq v := by
  have htNe : t ≠ 0 := ht.ne'
  have hDiff : 0 ≤ (t * u.re - v.re) ^ 2 + (t * u.im - v.im) ^ 2 :=
    add_le_add_direct (sq_nonneg_direct _) (sq_nonneg_direct _)
  have hInv : t * t⁻¹ = 1 := mul_inv_cancel t htNe
  have hr : t * (1 + t⁻¹) = t + 1 := by
    calc t * (1 + t⁻¹) = t + t * t⁻¹ := by ring1
    _ = t + 1 := by rw [hInv]
  have hId : t * ((1 + t) * normSq u + (1 + t⁻¹) * normSq v - normSq (u + v)) =
      (t * u.re - v.re) ^ 2 + (t * u.im - v.im) ^ 2 := by
    calc
      t * ((1 + t) * normSq u + (1 + t⁻¹) * normSq v - normSq (u + v))
          = t * (1 + t) * normSq u + (t * (1 + t⁻¹)) * normSq v - t * normSq (u + v) := by ring1
      _ = t * (1 + t) * normSq u + (t + 1) * normSq v - t * normSq (u + v) := by rw [hr]
      _ = t * (1 + t) * (u.re ^ 2 + u.im ^ 2) + (t + 1) * (v.re ^ 2 + v.im ^ 2) -
            t * ((u.re + v.re) ^ 2 + (u.im + v.im) ^ 2) := rfl
      _ = (t * u.re - v.re) ^ 2 + (t * u.im - v.im) ^ 2 := by ring1
  have hScaled : t * 0 ≤ t * ((1 + t) * normSq u + (1 + t⁻¹) * normSq v - normSq (u + v)) := by
    have hz : t * (0 : Rational) = 0 := by ring1
    rw [hz, hId]; exact hDiff
  exact le_of_sub_nonneg_direct (le_of_mul_le_mul_left_direct hScaled ht)

/-- Three-term squared-norm bound `|a + b + c|² ≤ 3 (|a|² + |b|² + |c|²)`. -/
theorem normSq_add3_le (a b c : Canonical) :
    normSq (a + b + c) ≤ 3 * (normSq a + normSq b + normSq c) := by
  have hDiff : 0 ≤ (a.re - b.re) ^ 2 + (b.re - c.re) ^ 2 + (c.re - a.re) ^ 2 +
      ((a.im - b.im) ^ 2 + (b.im - c.im) ^ 2 + (c.im - a.im) ^ 2) :=
    add_le_add_direct
      (add_le_add_direct (add_le_add_direct (sq_nonneg_direct _) (sq_nonneg_direct _)) (sq_nonneg_direct _))
      (add_le_add_direct (add_le_add_direct (sq_nonneg_direct _) (sq_nonneg_direct _)) (sq_nonneg_direct _))
  have hId : 3 * (normSq a + normSq b + normSq c) - normSq (a + b + c) =
      (a.re - b.re) ^ 2 + (b.re - c.re) ^ 2 + (c.re - a.re) ^ 2 +
      ((a.im - b.im) ^ 2 + (b.im - c.im) ^ 2 + (c.im - a.im) ^ 2) := by
    change 3 * ((a.re ^ 2 + a.im ^ 2) + (b.re ^ 2 + b.im ^ 2) + (c.re ^ 2 + c.im ^ 2)) -
        (((a.re + b.re) + c.re) ^ 2 + ((a.im + b.im) + c.im) ^ 2) = _
    ring1
  exact le_of_sub_nonneg_direct (by rw [hId]; exact hDiff)

/-- Four-term squared-norm bound `|a + b + c + d|² ≤ 4 (|a|² + |b|² + |c|² + |d|²)`. -/
theorem normSq_add4_le (a b c d : Canonical) :
    normSq (a + b + c + d) ≤ 4 * (normSq a + normSq b + normSq c + normSq d) := by
  have eq : a + b + c + d = (a + b) + (c + d) := by
    apply Canonical.ext <;> simp only [Gaussian.Basic.add_re, Gaussian.Basic.add_im] <;> ring1
  rw [eq]
  calc
    normSq ((a + b) + (c + d)) ≤ 2 * (normSq (a + b) + normSq (c + d)) := normSq_add_le_two _ _
    _ ≤ 2 * (2 * (normSq a + normSq b) + 2 * (normSq c + normSq d)) :=
        mul_le_mul_of_nonneg_left_direct
          (add_le_add_direct (normSq_add_le_two a b) (normSq_add_le_two c d)) (by decide +kernel)
    _ = 4 * (normSq a + normSq b + normSq c + normSq d) := by ring1

/-- Symmetry of squared-norm difference: `normSq (a - b) = normSq (b - a)`. -/
theorem normSq_sub_comm (a b : Canonical) : normSq (a - b) = normSq (b - a) := by
  have h : a - b = -(b - a) := by
    ring1
  rw [h, normSq_neg]

/-! ## Bounds and equivalence relation on `BallValue` -/

/-- Approximations at equal positive rational requests are identical. -/
theorem approx_congr (x : BallValue) {e1 e2 : Rational} (h1 : 0 < e1) (h2 : 0 < e2) (hEq : e1 = e2) :
    x.approx e1 h1 = x.approx e2 h2 := by
  subst hEq; rfl

/-- Uniform upper bound on `normSq (x.approx e he)` for all `0 < e ≤ 1`, always at least `1`. -/
@[expose] def bound (x : BallValue) : Rational :=
  max 1 (2 * normSq (x.approx 1 (by decide +kernel)) + 8)

/-- `x.bound` is always at least `1`. -/
theorem one_le_bound (x : BallValue) : (1 : Rational) ≤ x.bound :=
  rat_le_max_left _ _

/-- `x.bound` is strictly positive. -/
theorem bound_pos (x : BallValue) : (0 : Rational) < x.bound :=
  lt_of_lt_of_le (by decide +kernel : (0 : Rational) < 1) x.one_le_bound

/-- For every `0 < e ≤ 1`, `normSq (x.approx e he) ≤ x.bound`. -/
theorem normSq_approx_le_bound (x : BallValue) {e : Rational} (he : 0 < e) (hle : e ≤ 1) :
    normSq (x.approx e he) ≤ x.bound := by
  have hEq : x.approx e he = x.approx 1 (by decide +kernel) + (x.approx e he - x.approx 1 (by decide +kernel)) := by
    ring1
  have hCauchy := x.cauchy e 1 he (by decide +kernel)
  have hSum : e + 1 ≤ 2 := by
    calc e + 1 ≤ 1 + 1 := add_le_add_direct hle (le_refl _)
    _ = 2 := by decide +kernel
  calc
    normSq (x.approx e he)
        = normSq (x.approx 1 (by decide +kernel) + (x.approx e he - x.approx 1 (by decide +kernel))) := by rw [← hEq]
    _ ≤ 2 * (normSq (x.approx 1 (by decide +kernel)) +
          normSq (x.approx e he - x.approx 1 (by decide +kernel))) := normSq_add_le_two _ _
    _ ≤ 2 * (normSq (x.approx 1 (by decide +kernel)) + 2 * (e + 1)) :=
        mul_le_mul_of_nonneg_left_direct (add_le_add_direct (le_refl _) hCauchy) (by decide +kernel)
    _ ≤ 2 * (normSq (x.approx 1 (by decide +kernel)) + 2 * 2) :=
        mul_le_mul_of_nonneg_left_direct
          (add_le_add_direct (le_refl _) (mul_le_mul_of_nonneg_left_direct hSum (by decide +kernel)))
          (by decide +kernel)
    _ = 2 * normSq (x.approx 1 (by decide +kernel)) + 8 := by ring1
    _ ≤ x.bound := rat_le_max_right _ _

/-- Equivalence of two `BallValue`s: `normSq (x.approx e - y.approx e) ≤ 32 * e` for all `e > 0`. -/
@[expose] def ApproxEq (x y : BallValue) : Prop :=
  ∀ (e : Rational) (he : 0 < e), normSq (x.approx e he - y.approx e he) ≤ 32 * e

/-- Exact embedding of a Gaussian rational into `BallValue`. -/
@[expose] def ofGaussian (c : Canonical) : BallValue where
  approx _ _ := c
  cauchy e1 e2 h1 h2 := by
    rw [Gaussian.Basic.sub_self, normSq_zero]
    exact mul_nonneg_direct (by decide +kernel) (add_le_add_direct h1.le h2.le)

/-- Zero `BallValue`. -/
@[expose] def zero : BallValue := ofGaussian 0

/-- Unit `BallValue`. -/
@[expose] def one : BallValue := ofGaussian 1

/-- Zero predicate on `BallValue`. -/
@[expose] def IsZero (x : BallValue) : Prop := ApproxEq x zero

/-- Any two `BallValue`s whose approximations come arbitrarily close at small scales are `ApproxEq`. -/
theorem approxEq_of_limit {x y : BallValue}
    (hLim : ∀ (tol : Rational), 0 < tol →
      ∃ (d : Rational) (hd : 0 < d), d ≤ tol ∧ normSq (x.approx d hd - y.approx d hd) ≤ tol) :
    ApproxEq x y := by
  intro e he
  obtain ⟨d, hd, hdLe, hClose⟩ := hLim e he
  have hSplit : x.approx e he - y.approx e he =
      (x.approx e he - x.approx d hd) + (x.approx d hd - y.approx d hd) + (y.approx d hd - y.approx e he) := by
    ring1
  have hED : e + d ≤ 2 * e := by
    calc e + d ≤ e + e := add_le_add_direct (le_refl _) hdLe
    _ = 2 * e := by ring1
  have hDE : d + e ≤ 2 * e := by
    calc d + e ≤ e + e := add_le_add_direct hdLe (le_refl _)
    _ = 2 * e := by ring1
  have b1 : normSq (x.approx e he - x.approx d hd) ≤ 4 * e := by
    calc normSq (x.approx e he - x.approx d hd) ≤ 2 * (e + d) := x.cauchy e d he hd
    _ ≤ 2 * (2 * e) := mul_le_mul_of_nonneg_left_direct hED (by decide +kernel)
    _ = 4 * e := by ring1
  have b2 : normSq (y.approx d hd - y.approx e he) ≤ 4 * e := by
    calc normSq (y.approx d hd - y.approx e he) ≤ 2 * (d + e) := y.cauchy d e hd he
    _ ≤ 2 * (2 * e) := mul_le_mul_of_nonneg_left_direct hDE (by decide +kernel)
    _ = 4 * e := by ring1
  calc
    normSq (x.approx e he - y.approx e he)
        = normSq ((x.approx e he - x.approx d hd) + (x.approx d hd - y.approx d hd) +
            (y.approx d hd - y.approx e he)) := by rw [← hSplit]
    _ ≤ 3 * (normSq (x.approx e he - x.approx d hd) + normSq (x.approx d hd - y.approx d hd) +
          normSq (y.approx d hd - y.approx e he)) := normSq_add3_le _ _ _
    _ ≤ 3 * (4 * e + e + 4 * e) :=
        mul_le_mul_of_nonneg_left_direct (add_le_add_direct (add_le_add_direct b1 hClose) b2) (by decide +kernel)
    _ = 27 * e := by ring1
    _ ≤ 32 * e := mul_le_mul_of_nonneg_right_direct (by decide +kernel) he.le

/-- Reflexivity of `ApproxEq`. -/
theorem approxEq_refl (x : BallValue) : ApproxEq x x := by
  intro e he
  rw [Gaussian.Basic.sub_self, normSq_zero]
  exact mul_nonneg_direct (by decide +kernel) he.le

/-- Symmetry of `ApproxEq`. -/
theorem approxEq_symm {x y : BallValue} (h : ApproxEq x y) : ApproxEq y x := by
  intro e he
  rw [normSq_sub_comm]
  exact h e he

/-- Transitivity of `ApproxEq`. -/
theorem approxEq_trans {x y z : BallValue} (hxy : ApproxEq x y) (hyz : ApproxEq y z) : ApproxEq x z := by
  apply approxEq_of_limit
  intro tol hTol
  let d : Rational := tol / 128
  have hd : 0 < d := div_pos_direct hTol (by decide +kernel)
  have hdLe : d ≤ tol := (div_le_iff_pos (by decide +kernel : (0 : Rational) < 128)).mpr (by
    calc tol = tol * 1 := by ring1
    _ ≤ tol * 128 := mul_le_mul_of_nonneg_left_direct (by decide +kernel) hTol.le)
  refine ⟨d, hd, hdLe, ?_⟩
  have hSplit : x.approx d hd - z.approx d hd =
      (x.approx d hd - y.approx d hd) + (y.approx d hd - z.approx d hd) := by
    ring1
  calc
    normSq (x.approx d hd - z.approx d hd)
        = normSq ((x.approx d hd - y.approx d hd) + (y.approx d hd - z.approx d hd)) := by rw [← hSplit]
    _ ≤ 2 * (normSq (x.approx d hd - y.approx d hd) + normSq (y.approx d hd - z.approx d hd)) :=
        normSq_add_le_two _ _
    _ ≤ 2 * (32 * d + 32 * d) :=
        mul_le_mul_of_nonneg_left_direct (add_le_add_direct (hxy d hd) (hyz d hd)) (by decide +kernel)
    _ = 128 * (tol / 128) := by ring1
    _ = tol := by rw [mul_comm, div_mul_cancel_of_ne tol 128 (by decide +kernel)]

/-- Constructive double-negation stability of `IsZero`. -/
theorem isZero_of_not_not {x : BallValue} (h : ¬ ¬ IsZero x) : IsZero x := by
  intro e he
  by_cases hLe : normSq (x.approx e he - zero.approx e he) ≤ 32 * e
  · exact hLe
  · exfalso
    exact h (fun hz => hLe (hz e he))

/-! ## Arithmetic operations on `BallValue` -/

/-- Addition of two `BallValue`s. -/
@[expose] def add (x y : BallValue) : BallValue where
  approx e he := x.approx (e / 4) (div_pos_direct he (by decide +kernel)) +
    y.approx (e / 4) (div_pos_direct he (by decide +kernel))
  cauchy e1 e2 h1 h2 := by
    have he1 : 0 < e1 / 4 := div_pos_direct h1 (by decide +kernel)
    have he2 : 0 < e2 / 4 := div_pos_direct h2 (by decide +kernel)
    have hSplit :
        (x.approx (e1 / 4) he1 + y.approx (e1 / 4) he1) -
          (x.approx (e2 / 4) he2 + y.approx (e2 / 4) he2) =
        (x.approx (e1 / 4) he1 - x.approx (e2 / 4) he2) +
          (y.approx (e1 / 4) he1 - y.approx (e2 / 4) he2) := by
      ring1
    have h1' : (4 : Rational) * (e1 / 4) = e1 := by
      rw [mul_comm, div_mul_cancel_of_ne e1 4 (by decide +kernel)]
    have h2' : (4 : Rational) * (e2 / 4) = e2 := by
      rw [mul_comm, div_mul_cancel_of_ne e2 4 (by decide +kernel)]
    calc
      normSq ((x.approx (e1 / 4) he1 + y.approx (e1 / 4) he1) -
          (x.approx (e2 / 4) he2 + y.approx (e2 / 4) he2))
          = normSq ((x.approx (e1 / 4) he1 - x.approx (e2 / 4) he2) +
              (y.approx (e1 / 4) he1 - y.approx (e2 / 4) he2)) := by rw [← hSplit]
      _ ≤ 2 * (normSq (x.approx (e1 / 4) he1 - x.approx (e2 / 4) he2) +
            normSq (y.approx (e1 / 4) he1 - y.approx (e2 / 4) he2)) := normSq_add_le_two _ _
      _ ≤ 2 * (2 * (e1 / 4 + e2 / 4) + 2 * (e1 / 4 + e2 / 4)) :=
          mul_le_mul_of_nonneg_left_direct
            (add_le_add_direct (x.cauchy (e1 / 4) (e2 / 4) he1 he2) (y.cauchy (e1 / 4) (e2 / 4) he1 he2))
            (by decide +kernel)
      _ = 2 * (4 * (e1 / 4) + 4 * (e2 / 4)) := by ring1
      _ = 2 * (e1 + e2) := by rw [h1', h2']

/-- Negation of a `BallValue`. -/
@[expose] def neg (x : BallValue) : BallValue where
  approx e he := - x.approx e he
  cauchy e1 e2 h1 h2 := by
    have hEq : -x.approx e1 h1 - -x.approx e2 h2 = -(x.approx e1 h1 - x.approx e2 h2) := by
      ring1
    rw [hEq, normSq_neg]
    exact x.cauchy e1 e2 h1 h2

/-- Subtraction of two `BallValue`s. -/
@[expose] def sub (x y : BallValue) : BallValue := add x (neg y)

/-- Precision scale factor for `BallValue.mul`. -/
@[expose] def mulScale (x y : BallValue) : Rational :=
  4 * (x.bound + y.bound)

/-- `mulScale` is strictly positive. -/
theorem mulScale_pos (x y : BallValue) : 0 < mulScale x y :=
  mul_pos_direct (by decide +kernel) (lt_trans x.bound_pos (by
    have h0 : x.bound + 0 < x.bound + y.bound := by
      rw [add_comm x.bound 0, add_comm x.bound y.bound]
      exact add_lt_add_right_direct y.bound_pos x.bound
    rwa [add_zero] at h0))

/-- `mulScale` is at least `1`. -/
theorem mulScale_ge_one (x y : BallValue) : (1 : Rational) ≤ mulScale x y := by
  unfold mulScale
  have hSum : (2 : Rational) ≤ x.bound + y.bound := by
    calc (2 : Rational) = 1 + 1 := by decide +kernel
    _ ≤ x.bound + y.bound := add_le_add_direct x.one_le_bound y.one_le_bound
  calc (1 : Rational) ≤ 4 * 2 := by decide +kernel
  _ ≤ 4 * (x.bound + y.bound) := mul_le_mul_of_nonneg_left_direct hSum (by decide +kernel)

/-- Multiplication of two `BallValue`s. -/
@[expose] def mul (x y : BallValue) : BallValue where
  approx e he :=
    let d := min 1 (e / mulScale x y)
    have hd : 0 < d := rat_lt_min (by decide +kernel) (div_pos_direct he (mulScale_pos x y))
    x.approx d hd * y.approx d hd
  cauchy e1 e2 h1 h2 := by
    let S := mulScale x y
    have hSPos : 0 < S := mulScale_pos x y
    let d1 := min 1 (e1 / S)
    let d2 := min 1 (e2 / S)
    have hd1 : 0 < d1 := rat_lt_min (by decide +kernel) (div_pos_direct h1 hSPos)
    have hd2 : 0 < d2 := rat_lt_min (by decide +kernel) (div_pos_direct h2 hSPos)
    have hSplit :
        x.approx d1 hd1 * y.approx d1 hd1 - x.approx d2 hd2 * y.approx d2 hd2 =
        (x.approx d1 hd1 - x.approx d2 hd2) * y.approx d1 hd1 +
          x.approx d2 hd2 * (y.approx d1 hd1 - y.approx d2 hd2) := by
      ring1
    have hT1 : normSq ((x.approx d1 hd1 - x.approx d2 hd2) * y.approx d1 hd1) ≤
        2 * (d1 + d2) * y.bound := by
      rw [normSq_mul]
      exact mul_le_mul_direct (x.cauchy d1 d2 hd1 hd2) (y.normSq_approx_le_bound hd1 (rat_min_le_left _ _))
        (normSq_nonneg _) (mul_nonneg_direct (by decide +kernel) (add_le_add_direct hd1.le hd2.le))
    have hT2 : normSq (x.approx d2 hd2 * (y.approx d1 hd1 - y.approx d2 hd2)) ≤
        x.bound * (2 * (d1 + d2)) := by
      rw [normSq_mul]
      exact mul_le_mul_direct (x.normSq_approx_le_bound hd2 (rat_min_le_left _ _))
        (y.cauchy d1 d2 hd1 hd2) (normSq_nonneg _) x.bound_pos.le
    have hSumD : d1 + d2 ≤ (e1 + e2) / S := by
      have hAdd := add_le_add_direct (rat_min_le_right 1 (e1 / S)) (rat_min_le_right 1 (e2 / S))
      have hDivAdd : e1 / S + e2 / S = (e1 + e2) / S := by
        rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct, div_eq_mul_inv_direct]; ring1
      rwa [hDivAdd] at hAdd
    calc
      normSq (x.approx d1 hd1 * y.approx d1 hd1 - x.approx d2 hd2 * y.approx d2 hd2)
          = normSq ((x.approx d1 hd1 - x.approx d2 hd2) * y.approx d1 hd1 +
              x.approx d2 hd2 * (y.approx d1 hd1 - y.approx d2 hd2)) := by rw [← hSplit]
      _ ≤ 2 * (normSq ((x.approx d1 hd1 - x.approx d2 hd2) * y.approx d1 hd1) +
            normSq (x.approx d2 hd2 * (y.approx d1 hd1 - y.approx d2 hd2))) := normSq_add_le_two _ _
      _ ≤ 2 * (2 * (d1 + d2) * y.bound + x.bound * (2 * (d1 + d2))) :=
          mul_le_mul_of_nonneg_left_direct (add_le_add_direct hT1 hT2) (by decide +kernel)
      _ = S * (d1 + d2) := by change _ = (4 * (x.bound + y.bound)) * (d1 + d2); ring1
      _ ≤ S * ((e1 + e2) / S) := mul_le_mul_of_nonneg_left_direct hSumD hSPos.le
      _ = e1 + e2 := by rw [mul_comm, div_mul_cancel_of_ne (e1 + e2) S hSPos.ne']
      _ ≤ 2 * (e1 + e2) := by
          have hNonneg : 0 ≤ e1 + e2 := add_le_add_direct h1.le h2.le
          calc e1 + e2 = 1 * (e1 + e2) := by ring1
          _ ≤ 2 * (e1 + e2) := mul_le_mul_of_nonneg_right_direct (by decide +kernel) hNonneg

/-- Natural power on `BallValue`. -/
@[expose] def pow (x : BallValue) : Nat → BallValue
  | 0 => one
  | k + 1 => mul (pow x k) x

/-! ## Approximation-tracking bounds -/

private theorem cauchy_le_four_mul (x : BallValue) {e1 e2 M : Rational} (h1 : 0 < e1) (h2 : 0 < e2)
    (hle1 : e1 ≤ M) (hle2 : e2 ≤ M) :
    normSq (x.approx e1 h1 - x.approx e2 h2) ≤ 4 * M := by
  calc
    normSq (x.approx e1 h1 - x.approx e2 h2) ≤ 2 * (e1 + e2) := x.cauchy e1 e2 h1 h2
    _ ≤ 2 * (M + M) := mul_le_mul_of_nonneg_left_direct (add_le_add_direct hle1 hle2) (by decide +kernel)
    _ = 4 * M := by ring1

/-- `add x y` evaluated at `d` approximates `x.approx d + y.approx d` within `16 * d`. -/
theorem normSq_add_approx_sub (x y : BallValue) {d : Rational} (hd : 0 < d) :
    normSq ((add x y).approx d hd - (x.approx d hd + y.approx d hd)) ≤ 16 * d := by
  have hd4 : 0 < d / 4 := div_pos_direct hd (by decide +kernel)
  have hd4Le : d / 4 ≤ d := (div_le_iff_pos (by decide +kernel : (0 : Rational) < 4)).mpr (by
    calc d = d * 1 := by ring1
    _ ≤ d * 4 := mul_le_mul_of_nonneg_left_direct (by decide +kernel) hd.le)
  have hSplit : (add x y).approx d hd - (x.approx d hd + y.approx d hd) =
      (x.approx (d / 4) hd4 - x.approx d hd) + (y.approx (d / 4) hd4 - y.approx d hd) := by
    change (x.approx (d / 4) hd4 + y.approx (d / 4) hd4) - (x.approx d hd + y.approx d hd) = _
    ring1
  calc
    normSq ((add x y).approx d hd - (x.approx d hd + y.approx d hd))
        = normSq ((x.approx (d / 4) hd4 - x.approx d hd) + (y.approx (d / 4) hd4 - y.approx d hd)) := by rw [← hSplit]
    _ ≤ 2 * (normSq (x.approx (d / 4) hd4 - x.approx d hd) +
          normSq (y.approx (d / 4) hd4 - y.approx d hd)) := normSq_add_le_two _ _
    _ ≤ 2 * (4 * d + 4 * d) :=
        mul_le_mul_of_nonneg_left_direct
          (add_le_add_direct (cauchy_le_four_mul x hd4 hd hd4Le (le_refl _))
            (cauchy_le_four_mul y hd4 hd hd4Le (le_refl _))) (by decide +kernel)
    _ = 16 * d := by ring1

/-- `mul x y` evaluated at `d ≤ 1` approximates `x.approx d * y.approx d` within `8 * (x.bound + y.bound) * d`. -/
theorem normSq_mul_approx_sub (x y : BallValue) {d : Rational} (hd : 0 < d) (hdLe1 : d ≤ 1) :
    normSq ((mul x y).approx d hd - x.approx d hd * y.approx d hd) ≤ 8 * (x.bound + y.bound) * d := by
  let S := mulScale x y
  have hSPos : 0 < S := mulScale_pos x y
  let d' := min 1 (d / S)
  have hd' : 0 < d' := rat_lt_min (by decide +kernel) (div_pos_direct hd hSPos)
  have hd'Le1 : d' ≤ 1 := rat_min_le_left _ _
  have hd'LeD : d' ≤ d := (rat_min_le_right _ _).trans ((div_le_iff_pos hSPos).mpr (by
    calc d = d * 1 := by ring1
    _ ≤ d * S := mul_le_mul_of_nonneg_left_direct (mulScale_ge_one x y) hd.le))
  have hSplit : (mul x y).approx d hd - x.approx d hd * y.approx d hd =
      (x.approx d' hd' - x.approx d hd) * y.approx d' hd' +
        x.approx d hd * (y.approx d' hd' - y.approx d hd) := by
    change x.approx d' hd' * y.approx d' hd' - x.approx d hd * y.approx d hd = _
    ring1
  have hT1 : normSq ((x.approx d' hd' - x.approx d hd) * y.approx d' hd') ≤ 4 * d * y.bound := by
    rw [normSq_mul]
    exact mul_le_mul_direct (cauchy_le_four_mul x hd' hd hd'LeD (le_refl _))
      (y.normSq_approx_le_bound hd' hd'Le1) (normSq_nonneg _) (mul_nonneg_direct (by decide +kernel) hd.le)
  have hT2 : normSq (x.approx d hd * (y.approx d' hd' - y.approx d hd)) ≤ x.bound * (4 * d) := by
    rw [normSq_mul]
    exact mul_le_mul_direct (x.normSq_approx_le_bound hd hdLe1)
      (cauchy_le_four_mul y hd' hd hd'LeD (le_refl _)) (normSq_nonneg _) x.bound_pos.le
  calc
    normSq ((mul x y).approx d hd - x.approx d hd * y.approx d hd)
        = normSq ((x.approx d' hd' - x.approx d hd) * y.approx d' hd' +
            x.approx d hd * (y.approx d' hd' - y.approx d hd)) := by rw [← hSplit]
    _ ≤ 2 * (normSq ((x.approx d' hd' - x.approx d hd) * y.approx d' hd') +
          normSq (x.approx d hd * (y.approx d' hd' - y.approx d hd))) := normSq_add_le_two _ _
    _ ≤ 2 * (4 * d * y.bound + x.bound * (4 * d)) :=
        mul_le_mul_of_nonneg_left_direct (add_le_add_direct hT1 hT2) (by decide +kernel)
    _ = 8 * (x.bound + y.bound) * d := by ring1

private theorem pick_small_scale {K tol : Rational} (hK : 1 ≤ K) (hTol : 0 < tol) :
    let d := min 1 (tol / K)
    0 < d ∧ d ≤ 1 ∧ d ≤ tol ∧ K * d ≤ tol := by
  have hKPos : 0 < K := lt_of_lt_of_le (by decide +kernel : (0 : Rational) < 1) hK
  refine ⟨rat_lt_min (by decide +kernel) (div_pos_direct hTol hKPos), rat_min_le_left _ _, ?_, ?_⟩
  · exact (rat_min_le_right _ _).trans ((div_le_iff_pos hKPos).mpr (by
      calc tol = tol * 1 := by ring1
      _ ≤ tol * K := mul_le_mul_of_nonneg_left_direct hK hTol.le))
  · calc K * min 1 (tol / K) ≤ K * (tol / K) :=
        mul_le_mul_of_nonneg_left_direct (rat_min_le_right _ _) hKPos.le
    _ = tol := by rw [mul_comm, div_mul_cancel_of_ne tol K hKPos.ne']

/-! ## Ring laws for `BallValue` up to `ApproxEq` -/

/-- Addition congruence for `ApproxEq`. -/
theorem add_congr {a1 a2 b1 b2 : BallValue} (ha : ApproxEq a1 a2) (hb : ApproxEq b1 b2) :
    ApproxEq (add a1 b1) (add a2 b2) := by
  apply approxEq_of_limit
  intro tol hTol
  obtain ⟨hd, _, hdLe, hKd⟩ := pick_small_scale (by decide +kernel : (1 : Rational) ≤ 256) hTol
  let d := min 1 (tol / 256)
  refine ⟨d, hd, hdLe, ?_⟩
  have hd4 : 0 < d / 4 := div_pos_direct hd (by decide +kernel)
  have hSplit : (add a1 b1).approx d hd - (add a2 b2).approx d hd =
      (a1.approx (d / 4) hd4 - a2.approx (d / 4) hd4) +
        (b1.approx (d / 4) hd4 - b2.approx (d / 4) hd4) := by
    change (a1.approx (d / 4) hd4 + b1.approx (d / 4) hd4) -
        (a2.approx (d / 4) hd4 + b2.approx (d / 4) hd4) = _
    ring1
  calc
    normSq ((add a1 b1).approx d hd - (add a2 b2).approx d hd)
        = normSq ((a1.approx (d / 4) hd4 - a2.approx (d / 4) hd4) +
            (b1.approx (d / 4) hd4 - b2.approx (d / 4) hd4)) := by rw [← hSplit]
    _ ≤ 2 * (normSq (a1.approx (d / 4) hd4 - a2.approx (d / 4) hd4) +
          normSq (b1.approx (d / 4) hd4 - b2.approx (d / 4) hd4)) := normSq_add_le_two _ _
    _ ≤ 2 * (32 * (d / 4) + 32 * (d / 4)) :=
        mul_le_mul_of_nonneg_left_direct (add_le_add_direct (ha (d / 4) hd4) (hb (d / 4) hd4)) (by decide +kernel)
    _ = 32 * (4 * (d / 4)) := by ring1
    _ = 32 * d := by rw [mul_comm 4, div_mul_cancel_of_ne d 4 (by decide +kernel)]
    _ ≤ 256 * d := mul_le_mul_of_nonneg_right_direct (by decide +kernel) hd.le
    _ ≤ tol := hKd

/-- Negation congruence for `ApproxEq`. -/
theorem neg_congr {a1 a2 : BallValue} (ha : ApproxEq a1 a2) : ApproxEq (neg a1) (neg a2) := by
  intro e he
  have hEq : (neg a1).approx e he - (neg a2).approx e he = -(a1.approx e he - a2.approx e he) := by
    change -a1.approx e he - -a2.approx e he = _
    ring1
  rw [hEq, normSq_neg]
  exact ha e he

/-- Subtraction congruence for `ApproxEq`. -/
theorem sub_congr {a1 a2 b1 b2 : BallValue} (ha : ApproxEq a1 a2) (hb : ApproxEq b1 b2) :
    ApproxEq (sub a1 b1) (sub a2 b2) :=
  add_congr ha (neg_congr hb)

/-- Multiplication congruence for `ApproxEq`. -/
theorem mul_congr {a1 a2 b1 b2 : BallValue} (ha : ApproxEq a1 a2) (hb : ApproxEq b1 b2) :
    ApproxEq (mul a1 b1) (mul a2 b2) := by
  apply approxEq_of_limit
  intro tol hTol
  let B := a1.bound + a2.bound + b1.bound + b2.bound
  let K : Rational := 256 * B
  have hKGe1 : (1 : Rational) ≤ K := by
    have hB : (1 : Rational) ≤ B := by
      have h0 : 0 ≤ a2.bound + b1.bound + b2.bound :=
        add_nonneg (add_nonneg a2.bound_pos.le b1.bound_pos.le) b2.bound_pos.le
      calc (1 : Rational) ≤ a1.bound := a1.one_le_bound
      _ = a1.bound + 0 := by ring1
      _ ≤ a1.bound + (a2.bound + b1.bound + b2.bound) := add_le_add_direct (le_refl _) h0
      _ = B := by ring1
    calc (1 : Rational) ≤ 256 * 1 := by decide +kernel
    _ ≤ 256 * B := mul_le_mul_of_nonneg_left_direct hB (by decide +kernel)
  obtain ⟨hd, hdLe1, hdLe, hKd⟩ := pick_small_scale hKGe1 hTol
  let d := min 1 (tol / K)
  refine ⟨d, hd, hdLe, ?_⟩
  have hSplit : (mul a1 b1).approx d hd - (mul a2 b2).approx d hd =
      ((mul a1 b1).approx d hd - a1.approx d hd * b1.approx d hd) +
      (a1.approx d hd - a2.approx d hd) * b1.approx d hd +
      a2.approx d hd * (b1.approx d hd - b2.approx d hd) +
      (a2.approx d hd * b2.approx d hd - (mul a2 b2).approx d hd) := by
    ring1
  have t1 := normSq_mul_approx_sub a1 b1 hd hdLe1
  have t4 : normSq (a2.approx d hd * b2.approx d hd - (mul a2 b2).approx d hd) ≤ 8 * (a2.bound + b2.bound) * d := by
    rw [normSq_sub_comm]; exact normSq_mul_approx_sub a2 b2 hd hdLe1
  have t2 : normSq ((a1.approx d hd - a2.approx d hd) * b1.approx d hd) ≤ 32 * d * b1.bound := by
    rw [normSq_mul]
    exact mul_le_mul_direct (ha d hd) (b1.normSq_approx_le_bound hd hdLe1) (normSq_nonneg _)
      (mul_nonneg_direct (by decide +kernel) hd.le)
  have t3 : normSq (a2.approx d hd * (b1.approx d hd - b2.approx d hd)) ≤ a2.bound * (32 * d) := by
    rw [normSq_mul]
    exact mul_le_mul_direct (a2.normSq_approx_le_bound hd hdLe1) (hb d hd) (normSq_nonneg _) a2.bound_pos.le
  have hSum : 8 * (a1.bound + b1.bound) * d + 32 * d * b1.bound + a2.bound * (32 * d) +
      8 * (a2.bound + b2.bound) * d ≤ 64 * B * d := by
    have hDiff : 0 ≤ (56 * a1.bound + 24 * a2.bound + 24 * b1.bound + 56 * b2.bound) * d :=
      mul_nonneg_direct
        (add_nonneg
          (add_nonneg
            (add_nonneg (mul_nonneg_direct (by decide +kernel) a1.bound_pos.le)
              (mul_nonneg_direct (by decide +kernel) a2.bound_pos.le))
            (mul_nonneg_direct (by decide +kernel) b1.bound_pos.le))
          (mul_nonneg_direct (by decide +kernel) b2.bound_pos.le))
        hd.le
    apply le_of_sub_nonneg_direct
    have hId : 64 * B * d - (8 * (a1.bound + b1.bound) * d + 32 * d * b1.bound + a2.bound * (32 * d) +
        8 * (a2.bound + b2.bound) * d) =
        (56 * a1.bound + 24 * a2.bound + 24 * b1.bound + 56 * b2.bound) * d := by
      change 64 * (a1.bound + a2.bound + b1.bound + b2.bound) * d - _ = _; ring1
    rw [hId]; exact hDiff
  calc
    normSq ((mul a1 b1).approx d hd - (mul a2 b2).approx d hd)
        ≤ 4 * (8 * (a1.bound + b1.bound) * d + 32 * d * b1.bound + a2.bound * (32 * d) +
            8 * (a2.bound + b2.bound) * d) := by
          rw [hSplit]
          exact (normSq_add4_le _ _ _ _).trans
            (mul_le_mul_of_nonneg_left_direct
              (add_le_add_direct (add_le_add_direct (add_le_add_direct t1 t2) t3) t4) (by decide +kernel))
    _ ≤ 4 * (64 * B * d) := mul_le_mul_of_nonneg_left_direct hSum (by decide +kernel)
    _ = K * d := by change _ = (256 * B) * d; ring1
    _ ≤ tol := hKd

/-- Associativity of `add`. -/
theorem add_assoc (x y z : BallValue) : ApproxEq (add (add x y) z) (add x (add y z)) := by
  apply approxEq_of_limit
  intro tol hTol
  obtain ⟨hd, _, hdLe, hKd⟩ := pick_small_scale (by decide +kernel : (1 : Rational) ≤ 256) hTol
  let d := min 1 (tol / 256)
  refine ⟨d, hd, hdLe, ?_⟩
  have hSplit : (add (add x y) z).approx d hd - (add x (add y z)).approx d hd =
      ((add (add x y) z).approx d hd - ((add x y).approx d hd + z.approx d hd)) +
      ((add x y).approx d hd - (x.approx d hd + y.approx d hd)) +
      ((x.approx d hd + (add y z).approx d hd) - (add x (add y z)).approx d hd) +
      ((y.approx d hd + z.approx d hd) - (add y z).approx d hd) := by
    ring1
  have t1 := normSq_add_approx_sub (add x y) z hd
  have t2 := normSq_add_approx_sub x y hd
  have t3 : normSq ((x.approx d hd + (add y z).approx d hd) - (add x (add y z)).approx d hd) ≤ 16 * d := by
    rw [normSq_sub_comm]; exact normSq_add_approx_sub x (add y z) hd
  have t4 : normSq ((y.approx d hd + z.approx d hd) - (add y z).approx d hd) ≤ 16 * d := by
    rw [normSq_sub_comm]; exact normSq_add_approx_sub y z hd
  calc
    normSq ((add (add x y) z).approx d hd - (add x (add y z)).approx d hd)
        ≤ 4 * (16 * d + 16 * d + 16 * d + 16 * d) := by
          rw [hSplit]
          exact (normSq_add4_le _ _ _ _).trans
            (mul_le_mul_of_nonneg_left_direct
              (add_le_add_direct (add_le_add_direct (add_le_add_direct t1 t2) t3) t4) (by decide +kernel))
    _ = 256 * d := by ring1
    _ ≤ tol := hKd

/-- Commutativity of `add`. -/
theorem add_comm (x y : BallValue) : ApproxEq (add x y) (add y x) := by
  intro e he
  have hEq : (add x y).approx e he - (add y x).approx e he = 0 := by
    change (x.approx _ _ + y.approx _ _) - (y.approx _ _ + x.approx _ _) = 0
    ring1
  rw [hEq, normSq_zero]
  exact mul_nonneg_direct (by decide +kernel) he.le

/-- Left additive identity `0 + x ≈ x`. -/
theorem zero_add (x : BallValue) : ApproxEq (add zero x) x := by
  apply approxEq_of_limit
  intro tol hTol
  obtain ⟨hd, _, hdLe, hKd⟩ := pick_small_scale (by decide +kernel : (1 : Rational) ≤ 16) hTol
  let d := min 1 (tol / 16)
  refine ⟨d, hd, hdLe, ?_⟩
  have hEq : (add zero x).approx d hd - x.approx d hd =
      (add zero x).approx d hd - (zero.approx d hd + x.approx d hd) := by
    change _ = _ - (0 + x.approx d hd)
    rw [Gaussian.Basic.zero_add]
  rw [hEq]
  exact (normSq_add_approx_sub zero x hd).trans hKd

/-- Additive inverse `-x + x ≈ 0`. -/
theorem neg_add_cancel (x : BallValue) : ApproxEq (add (neg x) x) zero := by
  intro e he
  have hEq : (add (neg x) x).approx e he - zero.approx e he = 0 := by
    change (-x.approx _ _ + x.approx _ _) - 0 = 0
    ring1
  rw [hEq, normSq_zero]
  exact mul_nonneg_direct (by decide +kernel) he.le

/-- Associativity of `mul`. -/
theorem mul_assoc (x y z : BallValue) : ApproxEq (mul (mul x y) z) (mul x (mul y z)) := by
  apply approxEq_of_limit
  intro tol hTol
  let K : Rational := 32 * ((mul x y).bound + z.bound + (x.bound + y.bound) * z.bound +
      x.bound * (y.bound + z.bound) + (x.bound + (mul y z).bound))
  have hKGe1 : (1 : Rational) ≤ K := by
    have h0 : 0 ≤ z.bound + (x.bound + y.bound) * z.bound + x.bound * (y.bound + z.bound) +
        (x.bound + (mul y z).bound) :=
      add_nonneg
        (add_nonneg
          (add_nonneg z.bound_pos.le
            (mul_nonneg_direct (add_nonneg x.bound_pos.le y.bound_pos.le) z.bound_pos.le))
          (mul_nonneg_direct x.bound_pos.le (add_nonneg y.bound_pos.le z.bound_pos.le)))
        (add_nonneg x.bound_pos.le (mul y z).bound_pos.le)
    have hGe1 : (1 : Rational) ≤ (mul x y).bound + z.bound + (x.bound + y.bound) * z.bound +
        x.bound * (y.bound + z.bound) + (x.bound + (mul y z).bound) := by
      calc (1 : Rational) ≤ (mul x y).bound := (mul x y).one_le_bound
      _ = (mul x y).bound + 0 := by ring1
      _ ≤ (mul x y).bound + (z.bound + (x.bound + y.bound) * z.bound + x.bound * (y.bound + z.bound) +
            (x.bound + (mul y z).bound)) := add_le_add_direct (le_refl _) h0
      _ = _ := by ring1
    calc (1 : Rational) ≤ 32 * 1 := by decide +kernel
    _ ≤ 32 * _ := mul_le_mul_of_nonneg_left_direct hGe1 (by decide +kernel)
  obtain ⟨hd, hdLe1, hdLe, hKd⟩ := pick_small_scale hKGe1 hTol
  let d := min 1 (tol / K)
  refine ⟨d, hd, hdLe, ?_⟩
  have hSplit : (mul (mul x y) z).approx d hd - (mul x (mul y z)).approx d hd =
      ((mul (mul x y) z).approx d hd - (mul x y).approx d hd * z.approx d hd) +
      ((mul x y).approx d hd - x.approx d hd * y.approx d hd) * z.approx d hd +
      x.approx d hd * (y.approx d hd * z.approx d hd - (mul y z).approx d hd) +
      (x.approx d hd * (mul y z).approx d hd - (mul x (mul y z)).approx d hd) := by
    ring1
  have t1 := normSq_mul_approx_sub (mul x y) z hd hdLe1
  have t2 : normSq (((mul x y).approx d hd - x.approx d hd * y.approx d hd) * z.approx d hd) ≤
      8 * (x.bound + y.bound) * d * z.bound := by
    rw [normSq_mul]
    exact mul_le_mul_direct (normSq_mul_approx_sub x y hd hdLe1) (z.normSq_approx_le_bound hd hdLe1)
      (normSq_nonneg _) (mul_nonneg_direct (mul_nonneg_direct (by decide +kernel)
        (add_le_add_direct x.bound_pos.le y.bound_pos.le)) hd.le)
  have t3 : normSq (x.approx d hd * (y.approx d hd * z.approx d hd - (mul y z).approx d hd)) ≤
      x.bound * (8 * (y.bound + z.bound) * d) := by
    rw [normSq_mul, normSq_sub_comm]
    exact mul_le_mul_direct (x.normSq_approx_le_bound hd hdLe1) (normSq_mul_approx_sub y z hd hdLe1)
      (normSq_nonneg _) x.bound_pos.le
  have t4 : normSq (x.approx d hd * (mul y z).approx d hd - (mul x (mul y z)).approx d hd) ≤
      8 * (x.bound + (mul y z).bound) * d := by
    rw [normSq_sub_comm]; exact normSq_mul_approx_sub x (mul y z) hd hdLe1
  calc
    normSq ((mul (mul x y) z).approx d hd - (mul x (mul y z)).approx d hd)
        ≤ 4 * (8 * ((mul x y).bound + z.bound) * d + 8 * (x.bound + y.bound) * d * z.bound +
            x.bound * (8 * (y.bound + z.bound) * d) + 8 * (x.bound + (mul y z).bound) * d) := by
          rw [hSplit]
          exact (normSq_add4_le _ _ _ _).trans
            (mul_le_mul_of_nonneg_left_direct
              (add_le_add_direct (add_le_add_direct (add_le_add_direct t1 t2) t3) t4) (by decide +kernel))
    _ = K * d := by change _ = (32 * _) * d; ring1
    _ ≤ tol := hKd

/-- Commutativity of `mul`. -/
theorem mul_comm (x y : BallValue) : ApproxEq (mul x y) (mul y x) := by
  apply approxEq_of_limit
  intro tol hTol
  let K : Rational := 32 * (x.bound + y.bound)
  have hKGe1 : (1 : Rational) ≤ K := by
    have hS : (1 : Rational) ≤ x.bound + y.bound :=
      x.one_le_bound.trans (by
        calc x.bound = x.bound + 0 := by ring1
        _ ≤ x.bound + y.bound := add_le_add_direct (le_refl _) y.bound_pos.le)
    calc (1 : Rational) ≤ 32 * 1 := by decide +kernel
    _ ≤ 32 * (x.bound + y.bound) := mul_le_mul_of_nonneg_left_direct hS (by decide +kernel)
  obtain ⟨hd, hdLe1, hdLe, hKd⟩ := pick_small_scale hKGe1 hTol
  let d := min 1 (tol / K)
  refine ⟨d, hd, hdLe, ?_⟩
  have hSplit : (mul x y).approx d hd - (mul y x).approx d hd =
      ((mul x y).approx d hd - x.approx d hd * y.approx d hd) +
      (y.approx d hd * x.approx d hd - (mul y x).approx d hd) := by
    ring1
  have t1 := normSq_mul_approx_sub x y hd hdLe1
  have t2 : normSq (y.approx d hd * x.approx d hd - (mul y x).approx d hd) ≤ 8 * (y.bound + x.bound) * d := by
    rw [normSq_sub_comm]; exact normSq_mul_approx_sub y x hd hdLe1
  calc
    normSq ((mul x y).approx d hd - (mul y x).approx d hd)
        ≤ 2 * (8 * (x.bound + y.bound) * d + 8 * (y.bound + x.bound) * d) := by
          rw [hSplit]
          exact (normSq_add_le_two _ _).trans
            (mul_le_mul_of_nonneg_left_direct (add_le_add_direct t1 t2) (by decide +kernel))
    _ = K * d := by change _ = (32 * (x.bound + y.bound)) * d; ring1
    _ ≤ tol := hKd

/-- Left multiplicative identity `1 * x ≈ x`. -/
theorem one_mul (x : BallValue) : ApproxEq (mul one x) x := by
  apply approxEq_of_limit
  intro tol hTol
  let K : Rational := 8 * (one.bound + x.bound)
  have hKGe1 : (1 : Rational) ≤ K := by
    have hS : (1 : Rational) ≤ one.bound + x.bound :=
      one.one_le_bound.trans (by
        calc one.bound = one.bound + 0 := by ring1
        _ ≤ one.bound + x.bound := add_le_add_direct (le_refl _) x.bound_pos.le)
    calc (1 : Rational) ≤ 8 * 1 := by decide +kernel
    _ ≤ 8 * (one.bound + x.bound) := mul_le_mul_of_nonneg_left_direct hS (by decide +kernel)
  obtain ⟨hd, hdLe1, hdLe, hKd⟩ := pick_small_scale hKGe1 hTol
  let d := min 1 (tol / K)
  refine ⟨d, hd, hdLe, ?_⟩
  have hEq : (mul one x).approx d hd - x.approx d hd =
      (mul one x).approx d hd - one.approx d hd * x.approx d hd := by
    change _ = _ - 1 * x.approx d hd
    rw [Gaussian.Basic.one_mul]
  rw [hEq]
  exact (normSq_mul_approx_sub one x hd hdLe1).trans hKd

/-- Left distributivity `x * (y + z) ≈ x * y + x * z`. -/
theorem left_distrib (x y z : BallValue) : ApproxEq (mul x (add y z)) (add (mul x y) (mul x z)) := by
  apply approxEq_of_limit
  intro tol hTol
  let K : Rational := 64 * ((x.bound + (add y z).bound) + 2 * x.bound +
      (x.bound + y.bound) + (x.bound + z.bound) + 2)
  have hKGe1 : (1 : Rational) ≤ K := by
    have h0 : 0 ≤ (x.bound + (add y z).bound) + 2 * x.bound + (x.bound + y.bound) + (x.bound + z.bound) :=
      add_nonneg
        (add_nonneg
          (add_nonneg (add_nonneg x.bound_pos.le (add y z).bound_pos.le)
            (mul_nonneg_direct (by decide +kernel) x.bound_pos.le))
          (add_nonneg x.bound_pos.le y.bound_pos.le))
        (add_nonneg x.bound_pos.le z.bound_pos.le)
    have hPos : (2 : Rational) ≤ (x.bound + (add y z).bound) + 2 * x.bound +
        (x.bound + y.bound) + (x.bound + z.bound) + 2 := by
      calc (2 : Rational) = 0 + 2 := by ring1
      _ ≤ _ := add_le_add_direct h0 (le_refl _)
    calc (1 : Rational) ≤ 64 * 2 := by decide +kernel
    _ ≤ 64 * _ := mul_le_mul_of_nonneg_left_direct hPos (by decide +kernel)
  obtain ⟨hd, hdLe1, hdLe, hKd⟩ := pick_small_scale hKGe1 hTol
  let d := min 1 (tol / K)
  refine ⟨d, hd, hdLe, ?_⟩
  have hSplit : (mul x (add y z)).approx d hd - (add (mul x y) (mul x z)).approx d hd =
      ((mul x (add y z)).approx d hd - x.approx d hd * (add y z).approx d hd) +
      x.approx d hd * ((add y z).approx d hd - (y.approx d hd + z.approx d hd)) +
      ((x.approx d hd * y.approx d hd - (mul x y).approx d hd) +
        (x.approx d hd * z.approx d hd - (mul x z).approx d hd)) +
      (((mul x y).approx d hd + (mul x z).approx d hd) - (add (mul x y) (mul x z)).approx d hd) := by
    ring1
  have t1 := normSq_mul_approx_sub x (add y z) hd hdLe1
  have t2 : normSq (x.approx d hd * ((add y z).approx d hd - (y.approx d hd + z.approx d hd))) ≤
      x.bound * (16 * d) := by
    rw [normSq_mul]
    exact mul_le_mul_direct (x.normSq_approx_le_bound hd hdLe1) (normSq_add_approx_sub y z hd)
      (normSq_nonneg _) x.bound_pos.le
  have t3a : normSq (x.approx d hd * y.approx d hd - (mul x y).approx d hd) ≤ 8 * (x.bound + y.bound) * d := by
    rw [normSq_sub_comm]; exact normSq_mul_approx_sub x y hd hdLe1
  have t3b : normSq (x.approx d hd * z.approx d hd - (mul x z).approx d hd) ≤ 8 * (x.bound + z.bound) * d := by
    rw [normSq_sub_comm]; exact normSq_mul_approx_sub x z hd hdLe1
  have t3 : normSq ((x.approx d hd * y.approx d hd - (mul x y).approx d hd) +
        (x.approx d hd * z.approx d hd - (mul x z).approx d hd)) ≤
      2 * (8 * (x.bound + y.bound) * d + 8 * (x.bound + z.bound) * d) :=
    (normSq_add_le_two _ _).trans (mul_le_mul_of_nonneg_left_direct (add_le_add_direct t3a t3b) (by decide +kernel))
  have t4 : normSq (((mul x y).approx d hd + (mul x z).approx d hd) - (add (mul x y) (mul x z)).approx d hd) ≤
      16 * d := by
    rw [normSq_sub_comm]; exact normSq_add_approx_sub (mul x y) (mul x z) hd
  have hBound : 4 * (8 * (x.bound + (add y z).bound) * d + x.bound * (16 * d) +
      2 * (8 * (x.bound + y.bound) * d + 8 * (x.bound + z.bound) * d) + 16 * d) ≤ K * d := by
    have hDiff : 0 ≤ (32 * (x.bound + (add y z).bound) + 64 * x.bound + 64) * d :=
      mul_nonneg_direct
        (add_nonneg
          (add_nonneg
            (mul_nonneg_direct (by decide +kernel) (add_nonneg x.bound_pos.le (add y z).bound_pos.le))
            (mul_nonneg_direct (by decide +kernel) x.bound_pos.le))
          (by decide +kernel))
        hd.le
    apply le_of_sub_nonneg_direct
    have hId : K * d -
        4 * (8 * (x.bound + (add y z).bound) * d + x.bound * (16 * d) +
          2 * (8 * (x.bound + y.bound) * d + 8 * (x.bound + z.bound) * d) + 16 * d) =
        (32 * (x.bound + (add y z).bound) + 64 * x.bound + 64) * d := by
      change (64 * ((x.bound + (add y z).bound) + 2 * x.bound +
          (x.bound + y.bound) + (x.bound + z.bound) + 2)) * d - _ = _; ring1
    rw [hId]; exact hDiff
  calc
    normSq ((mul x (add y z)).approx d hd - (add (mul x y) (mul x z)).approx d hd)
        ≤ 4 * (8 * (x.bound + (add y z).bound) * d + x.bound * (16 * d) +
            2 * (8 * (x.bound + y.bound) * d + 8 * (x.bound + z.bound) * d) + 16 * d) := by
          rw [hSplit]
          exact (normSq_add4_le _ _ _ _).trans
            (mul_le_mul_of_nonneg_left_direct
              (add_le_add_direct (add_le_add_direct (add_le_add_direct t1 t2) t3) t4) (by decide +kernel))
    _ ≤ K * d := hBound
    _ ≤ tol := hKd

/-- `ofGaussian` preserves addition. -/
theorem ofGaussian_add (c1 c2 : Canonical) :
    ApproxEq (ofGaussian (c1 + c2)) (add (ofGaussian c1) (ofGaussian c2)) := by
  intro e he
  change normSq ((c1 + c2) - (c1 + c2)) ≤ 32 * e
  rw [Gaussian.Basic.sub_self, normSq_zero]
  exact mul_nonneg_direct (by decide +kernel) he.le

/-- `ofGaussian` preserves negation. -/
theorem ofGaussian_neg (c : Canonical) :
    ApproxEq (ofGaussian (-c)) (neg (ofGaussian c)) := by
  intro e he
  change normSq (-c - -c) ≤ 32 * e
  rw [Gaussian.Basic.sub_self, normSq_zero]
  exact mul_nonneg_direct (by decide +kernel) he.le

/-- `ofGaussian` preserves multiplication. -/
theorem ofGaussian_mul (c1 c2 : Canonical) :
    ApproxEq (ofGaussian (c1 * c2)) (mul (ofGaussian c1) (ofGaussian c2)) := by
  intro e he
  change normSq (c1 * c2 - c1 * c2) ≤ 32 * e
  rw [Gaussian.Basic.sub_self, normSq_zero]
  exact mul_nonneg_direct (by decide +kernel) he.le

/-- `ofGaussian` maps nonzero Gaussian rationals to nonzero `BallValue`s. -/
theorem ofGaussian_ne_zero {c : Canonical} (hc : c ≠ 0) : ¬ IsZero (ofGaussian c) := by
  intro hz
  have hcPos : 0 < normSq c := normSq_pos hc
  let e := normSq c / 64
  have he : 0 < e := div_pos_direct hcPos (by decide +kernel)
  have hLe := hz e he
  change normSq (c - 0) ≤ 32 * (normSq c / 64) at hLe
  rw [canonical_sub_zero] at hLe
  have hScaled := mul_le_mul_of_nonneg_left_direct hLe (by decide +kernel : (0 : Rational) ≤ 64)
  have hRhs : 64 * (32 * (normSq c / 64)) = 32 * normSq c := by
    calc 64 * (32 * (normSq c / 64)) = 32 * ((normSq c / 64) * 64) := by ring1
    _ = 32 * normSq c := by rw [div_mul_cancel_of_ne _ 64 (by decide +kernel)]
  rw [hRhs] at hScaled
  have hLt : 32 * normSq c < 64 * normSq c :=
    mul_lt_mul_of_pos_right_direct (by decide +kernel : (32 : Rational) < 64) hcPos
  exact (not_le_of_gt hLt) hScaled

/-- Constructive zero-product cancellation for `BallValue` without choice or Markov's principle:
`¬ IsZero x → IsZero (mul x y) → IsZero y`. -/
theorem zero_of_mul_zero_of_ne_zero {x y : BallValue} (hx : ¬ IsZero x) (hxy : IsZero (mul x y)) :
    IsZero y := by
  apply isZero_of_not_not
  intro hy
  apply hx
  intro e he
  by_cases hLe : normSq (x.approx e he - zero.approx e he) ≤ 32 * e
  · exact hLe
  · exfalso
    apply hy
    have hGt : 32 * e < normSq (x.approx e he) := by
      change ¬ normSq (x.approx e he - 0) ≤ 32 * e at hLe
      rw [canonical_sub_zero] at hLe
      exact lt_of_not_ge hLe
    have hLower : ∀ {d : Rational} (hd : 0 < d), d ≤ e → 12 * e ≤ normSq (x.approx d hd) := by
      intro d hd hdLe
      have hSplit : x.approx e he = x.approx d hd + (x.approx e he - x.approx d hd) := by
        ring1
      have hED : e + d ≤ 2 * e := by
        calc e + d ≤ e + e := add_le_add_direct (le_refl _) hdLe
        _ = 2 * e := by ring1
      have hStep : normSq (x.approx e he) ≤ 2 * normSq (x.approx d hd) + 8 * e := by
        calc
          normSq (x.approx e he)
              = normSq (x.approx d hd + (x.approx e he - x.approx d hd)) := by rw [← hSplit]
          _ ≤ 2 * (normSq (x.approx d hd) + normSq (x.approx e he - x.approx d hd)) := normSq_add_le_two _ _
          _ ≤ 2 * (normSq (x.approx d hd) + 2 * (e + d)) :=
              mul_le_mul_of_nonneg_left_direct (add_le_add_direct (le_refl _) (x.cauchy e d he hd)) (by decide +kernel)
          _ ≤ 2 * (normSq (x.approx d hd) + 2 * (2 * e)) :=
              mul_le_mul_of_nonneg_left_direct
                (add_le_add_direct (le_refl _) (mul_le_mul_of_nonneg_left_direct hED (by decide +kernel)))
                (by decide +kernel)
          _ = 2 * normSq (x.approx d hd) + 8 * e := by ring1
      have hSub : 24 * e ≤ 2 * normSq (x.approx d hd) := by
        apply le_of_sub_nonneg_direct
        have h1 : 0 ≤ 2 * normSq (x.approx d hd) + 8 * e - 32 * e :=
          sub_nonneg_direct (hGt.le.trans hStep)
        have hEq : 2 * normSq (x.approx d hd) - 24 * e = 2 * normSq (x.approx d hd) + 8 * e - 32 * e := by ring1
        rw [hEq]; exact h1
      have h2 : (2 : Rational) * (12 * e) ≤ 2 * normSq (x.approx d hd) := by
        calc (2 : Rational) * (12 * e) = 24 * e := by ring1
        _ ≤ 2 * normSq (x.approx d hd) := hSub
      exact le_of_mul_le_mul_left_direct h2 (by decide +kernel)
    apply approxEq_of_limit
    intro tol hTol
    let B := x.bound + y.bound
    let C : Rational := 64 + 16 * B
    have hCPos : 0 < C := by
      have hB : 0 ≤ B := add_nonneg x.bound_pos.le y.bound_pos.le
      calc (0 : Rational) < 64 := by decide +kernel
      _ = 64 + 0 := by ring1
      _ ≤ 64 + 16 * B := add_le_add_direct (le_refl _) (mul_nonneg_direct (by decide +kernel) hB)
    let d := min (min 1 e) (min tol ((12 * e * tol) / C))
    have hd : 0 < d :=
      rat_lt_min (rat_lt_min (by decide +kernel) he)
        (rat_lt_min hTol (div_pos_direct (mul_pos_direct (mul_pos_direct (by decide +kernel) he) hTol) hCPos))
    have hdLe1 : d ≤ 1 := (rat_min_le_left _ _).trans (rat_min_le_left _ _)
    have hdLeE : d ≤ e := (rat_min_le_left _ _).trans (rat_min_le_right _ _)
    have hdLeTol : d ≤ tol := (rat_min_le_right _ _).trans (rat_min_le_left _ _)
    have hdLeDiv : d ≤ (12 * e * tol) / C := (rat_min_le_right _ _).trans (rat_min_le_right _ _)
    refine ⟨d, hd, hdLeTol, ?_⟩
    change normSq (y.approx d hd - 0) ≤ tol
    rw [canonical_sub_zero]
    have hMulSmall : normSq ((mul x y).approx d hd) ≤ 32 * d := by
      have hZ := hxy d hd
      change normSq ((mul x y).approx d hd - 0) ≤ 32 * d at hZ
      rwa [canonical_sub_zero] at hZ
    have hProdSmall : normSq (x.approx d hd * y.approx d hd) ≤ C * d := by
      have hSplit : x.approx d hd * y.approx d hd =
          (mul x y).approx d hd + (x.approx d hd * y.approx d hd - (mul x y).approx d hd) := by
        ring1
      have hDiff : normSq (x.approx d hd * y.approx d hd - (mul x y).approx d hd) ≤ 8 * B * d := by
        rw [normSq_sub_comm]; exact normSq_mul_approx_sub x y hd hdLe1
      calc
        normSq (x.approx d hd * y.approx d hd)
            = normSq ((mul x y).approx d hd + (x.approx d hd * y.approx d hd - (mul x y).approx d hd)) := by
              rw [← hSplit]
        _ ≤ 2 * (normSq ((mul x y).approx d hd) + normSq (x.approx d hd * y.approx d hd - (mul x y).approx d hd)) :=
            normSq_add_le_two _ _
        _ ≤ 2 * (32 * d + 8 * B * d) :=
            mul_le_mul_of_nonneg_left_direct (add_le_add_direct hMulSmall hDiff) (by decide +kernel)
        _ = C * d := by change _ = (64 + 16 * B) * d; ring1
    have hProdLe : normSq (x.approx d hd) * normSq (y.approx d hd) ≤ 12 * e * tol := by
      rw [← normSq_mul]
      calc normSq (x.approx d hd * y.approx d hd) ≤ C * d := hProdSmall
      _ ≤ C * ((12 * e * tol) / C) := mul_le_mul_of_nonneg_left_direct hdLeDiv hCPos.le
      _ = 12 * e * tol := by rw [_root_.mul_comm, div_mul_cancel_of_ne _ C hCPos.ne']
    exact le_of_mul_le_mul_left_direct
      ((mul_le_mul_of_nonneg_right_direct (hLower hd hdLeE) (normSq_nonneg _)).trans hProdLe)
      (mul_pos_direct (by decide +kernel) he)

/-- `RingEval` instance on `BallValue`. -/
@[expose] def ringEval : RingEval BallValue where
  toEvalStructure :=
    { ofGaussian := ofGaussian
      add := add
      neg := neg
      sub := sub
      mul := mul
      pow := pow
      eqv := ApproxEq
      isZero := IsZero }
  equivalence :=
    { eqv_refl := approxEq_refl
      eqv_symm := approxEq_symm
      eqv_trans := approxEq_trans
      isZero_iff := fun _ => Iff.rfl
      isZero_of_not_not := isZero_of_not_not
      add_congr := add_congr
      neg_congr := neg_congr
      sub_congr := sub_congr
      mul_congr := mul_congr }
  arithmetic :=
    { additive :=
        { add_assoc := add_assoc
          add_comm := add_comm
          zero_add := zero_add
          neg_add_cancel := neg_add_cancel
          sub_eq_add_neg := fun _ _ => approxEq_refl _ }
      multiplicative :=
        { mul_assoc := mul_assoc
          mul_comm := mul_comm
          one_mul := one_mul
          left_distrib := left_distrib
          pow_zero := fun _ => approxEq_refl _
          pow_succ := fun _ _ => approxEq_refl _ } }
  embedding :=
    { ofGaussian_add := ofGaussian_add
      ofGaussian_neg := ofGaussian_neg
      ofGaussian_mul := ofGaussian_mul
      ofGaussian_ne_zero := ofGaussian_ne_zero
      zero_of_mul_zero_of_ne_zero := zero_of_mul_zero_of_ne_zero }

/-! ## Quantitative `NormSqLe` and `NormSqGe` predicates -/

/-- Quantitative upper bound `|x|² ≤ B` on a `BallValue`. -/
@[expose] def NormSqLe (x : BallValue) (B : Rational) : Prop :=
  ∀ (tol : Rational), 0 < tol →
    ∃ (δ : Rational), 0 < δ ∧ ∀ (e : Rational) (he : 0 < e), e ≤ δ → normSq (x.approx e he) ≤ B + tol

/-- Quantitative lower bound `eta ≤ |x|²` on a `BallValue`. -/
@[expose] def NormSqGe (x : BallValue) (eta : Rational) : Prop :=
  ∀ (tol : Rational), 0 < tol →
    ∃ (δ : Rational), 0 < δ ∧ ∀ (e : Rational) (he : 0 < e), e ≤ δ → eta ≤ normSq (x.approx e he) + tol

/-- Monotonicity of `NormSqLe` in the upper bound. -/
theorem NormSqLe.mono {x : BallValue} {B1 B2 : Rational} (h : NormSqLe x B1) (hLe : B1 ≤ B2) :
    NormSqLe x B2 := fun tol hTol =>
  let ⟨δ, hδ, hB⟩ := h tol hTol
  ⟨δ, hδ, fun e he hle => (hB e he hle).trans (add_le_add_direct hLe (le_refl _))⟩

/-- Monotonicity of `NormSqGe` in the lower bound. -/
theorem NormSqGe.mono {x : BallValue} {e1 e2 : Rational} (h : NormSqGe x e2) (hLe : e1 ≤ e2) :
    NormSqGe x e1 := fun tol hTol =>
  let ⟨δ, hδ, hB⟩ := h tol hTol
  ⟨δ, hδ, fun e he hle => hLe.trans (hB e he hle)⟩

/-- `NormSqLe` is invariant under `ApproxEq` without constant loss. -/
theorem NormSqLe.congr {x y : BallValue} {B : Rational} (hEq : ApproxEq x y) (hx : NormSqLe x B) :
    NormSqLe y B := by
  intro tol hTol
  have hBNonneg : 0 ≤ B := by
    by_cases hNeg : 0 ≤ B
    · exact hNeg
    · exfalso
      have hBLt : B < 0 := lt_of_not_ge hNeg
      have hNegPos : 0 < -B := by
        have h0 := (rat_lt_iff_zero_lt_sub B 0).mp hBLt
        have hSub : (0 : Rational) - B = -B := by ring1
        rwa [hSub] at h0
      have hHalf : 0 < (-B) / 2 := div_pos_direct hNegPos (by decide +kernel)
      obtain ⟨δ, hδ, hB⟩ := hx ((-B) / 2) hHalf
      have h1 := (normSq_nonneg (x.approx δ hδ)).trans (hB δ hδ (le_refl _))
      have h2 : B + (-B) / 2 < 0 := by
        have hId : B + (-B) / 2 = -((-B) / 2) := by
          have hH := half_add_half (-B)
          calc B + (-B) / 2 = -(-B) + (-B) / 2 := by ring1
          _ = -((-B) / 2 + (-B) / 2) + (-B) / 2 := by rw [hH]
          _ = -((-B) / 2) := by ring1
        rw [hId]
        apply (rat_lt_iff_zero_lt_sub _ 0).mpr
        have hId2 : 0 - -((-B) / 2) = (-B) / 2 := by ring1
        rw [hId2]; exact hHalf
      exact not_le_of_gt h2 h1
  let B1 := B + 1
  have hB1Pos : 0 < B1 := by
    calc (0 : Rational) < 1 := by decide +kernel
    _ = 0 + 1 := by ring1
    _ ≤ B + 1 := add_le_add_direct hBNonneg (le_refl _)
  let t := min 1 (tol / (4 * B1))
  have ht : 0 < t := rat_lt_min (by decide +kernel) (div_pos_direct hTol (mul_pos_direct (by decide +kernel) hB1Pos))
  have htLe1 : t ≤ 1 := rat_min_le_left _ _
  have htLe : t ≤ tol / (4 * B1) := rat_min_le_right _ _
  have hTol8 : 0 < tol / 8 := div_pos_direct hTol (by decide +kernel)
  obtain ⟨δ0, hδ0, hX⟩ := hx (tol / 8) hTol8
  let c := 1 + t⁻¹
  have hcPos : 0 < c := by
    calc (0 : Rational) < 1 := by decide +kernel
    _ = 1 + 0 := by ring1
    _ ≤ 1 + t⁻¹ := add_le_add_direct (le_refl _) (inv_pos_direct ht).le
  let δ := min δ0 (tol / (128 * c))
  have hδ : 0 < δ := rat_lt_min hδ0 (div_pos_direct hTol (mul_pos_direct (by decide +kernel) hcPos))
  refine ⟨δ, hδ, fun e he hle => ?_⟩
  have hSplit : y.approx e he = x.approx e he + (y.approx e he - x.approx e he) := by
    ring1
  have hDiff : normSq (y.approx e he - x.approx e he) ≤ 32 * e := by
    rw [normSq_sub_comm]; exact hEq e he
  have hTB : t * B ≤ tol / 4 := by
    have hBLe : B ≤ B1 := by
      calc B = B + 0 := by ring1
      _ ≤ B + 1 := add_le_add_direct (le_refl _) (by decide +kernel)
    calc t * B ≤ t * B1 := mul_le_mul_of_nonneg_left_direct hBLe ht.le
    _ ≤ (tol / (4 * B1)) * B1 := mul_le_mul_of_nonneg_right_direct htLe hB1Pos.le
    _ = tol / 4 := div_mul_right_cancel (by decide +kernel) hB1Pos.ne'
  have hT2 : (1 + t) * (tol / 8) ≤ tol / 4 := by
    have hLe2 : 1 + t ≤ 2 := by
      calc 1 + t ≤ 1 + 1 := add_le_add_direct (le_refl _) htLe1
      _ = 2 := by decide +kernel
    calc (1 + t) * (tol / 8) ≤ 2 * (tol / 8) := mul_le_mul_of_nonneg_right_direct hLe2 hTol8.le
    _ = tol / 4 := by
        rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
        have h28 : (2 : Rational) * (8 : Rational)⁻¹ = (4 : Rational)⁻¹ := by decide +kernel
        calc 2 * (tol * (8 : Rational)⁻¹) = tol * (2 * (8 : Rational)⁻¹) := by ring1
        _ = tol * (4 : Rational)⁻¹ := by rw [h28]
  have hP1 : (1 + t) * normSq (x.approx e he) ≤ B + tol / 2 := by
    calc
      (1 + t) * normSq (x.approx e he) ≤ (1 + t) * (B + tol / 8) :=
          mul_le_mul_of_nonneg_left_direct (hX e he (hle.trans (rat_min_le_left _ _)))
            (add_nonneg (by decide +kernel) ht.le)
      _ = B + t * B + (1 + t) * (tol / 8) := by ring1
      _ ≤ B + tol / 4 + tol / 4 := add_le_add_direct (add_le_add_direct (le_refl _) hTB) hT2
      _ = B + (tol / 4 + tol / 4) := by ring1
      _ = B + tol / 2 := by rw [quarter_add_quarter]
  have hP2 : c * normSq (y.approx e he - x.approx e he) ≤ tol / 2 := by
    have hCancel : c * (tol / (128 * c)) = tol / 128 := mul_div_left_cancel (by decide +kernel) hcPos.ne'
    have h32Le : (32 : Rational) * (128 : Rational)⁻¹ ≤ (2 : Rational)⁻¹ := by decide +kernel
    calc
      c * normSq (y.approx e he - x.approx e he) ≤ c * (32 * e) :=
          mul_le_mul_of_nonneg_left_direct hDiff hcPos.le
      _ ≤ c * (32 * (tol / (128 * c))) :=
          mul_le_mul_of_nonneg_left_direct
            (mul_le_mul_of_nonneg_left_direct (hle.trans (rat_min_le_right _ _)) (by decide +kernel)) hcPos.le
      _ = 32 * (c * (tol / (128 * c))) := by ring1
      _ = 32 * (tol / 128) := by rw [hCancel]
      _ = (32 * (128 : Rational)⁻¹) * tol := by rw [div_eq_mul_inv_direct]; ring1
      _ ≤ (2 : Rational)⁻¹ * tol := mul_le_mul_of_nonneg_right_direct h32Le hTol.le
      _ = tol / 2 := by rw [div_eq_mul_inv_direct]; ring1
  calc
    normSq (y.approx e he) = normSq (x.approx e he + (y.approx e he - x.approx e he)) := by rw [← hSplit]
    _ ≤ (1 + t) * normSq (x.approx e he) + c * normSq (y.approx e he - x.approx e he) :=
        normSq_add_le_weighted _ _ ht
    _ ≤ (B + tol / 2) + tol / 2 := add_le_add_direct hP1 hP2
    _ = B + (tol / 2 + tol / 2) := by ring1
    _ = B + tol := by rw [half_add_half]

/-- `NormSqGe` is invariant under `ApproxEq` without constant loss. -/
theorem NormSqGe.congr {x y : BallValue} {eta : Rational} (hEq : ApproxEq x y) (hx : NormSqGe x eta) :
    NormSqGe y eta := by
  intro tol hTol
  let B := y.bound
  let t := min 1 (tol / (4 * B))
  have ht : 0 < t :=
    rat_lt_min (by decide +kernel) (div_pos_direct hTol (mul_pos_direct (by decide +kernel) y.bound_pos))
  have htLe : t ≤ tol / (4 * B) := rat_min_le_right _ _
  have hTol4 : 0 < tol / 4 := div_pos_direct hTol (by decide +kernel)
  obtain ⟨δ0, hδ0, hX⟩ := hx (tol / 4) hTol4
  let c := 1 + t⁻¹
  have hcPos : 0 < c := by
    calc (0 : Rational) < 1 := by decide +kernel
    _ = 1 + 0 := by ring1
    _ ≤ 1 + t⁻¹ := add_le_add_direct (le_refl _) (inv_pos_direct ht).le
  let δ := min (min 1 δ0) (tol / (128 * c))
  have hδ : 0 < δ := rat_lt_min (rat_lt_min (by decide +kernel) hδ0)
    (div_pos_direct hTol (mul_pos_direct (by decide +kernel) hcPos))
  refine ⟨δ, hδ, fun e he hle => ?_⟩
  have hle1 : e ≤ 1 := (hle.trans (rat_min_le_left _ _)).trans (rat_min_le_left _ _)
  have hle0 : e ≤ δ0 := (hle.trans (rat_min_le_left _ _)).trans (rat_min_le_right _ _)
  have hleC : e ≤ tol / (128 * c) := hle.trans (rat_min_le_right _ _)
  have hSplit : x.approx e he = y.approx e he + (x.approx e he - y.approx e he) := by
    ring1
  have hTY : t * normSq (y.approx e he) ≤ tol / 4 := by
    calc t * normSq (y.approx e he) ≤ t * B := mul_le_mul_of_nonneg_left_direct (y.normSq_approx_le_bound he hle1) ht.le
    _ ≤ (tol / (4 * B)) * B := mul_le_mul_of_nonneg_right_direct htLe y.bound_pos.le
    _ = tol / 4 := div_mul_right_cancel (by decide +kernel) y.bound_pos.ne'
  have hDiff : c * normSq (x.approx e he - y.approx e he) ≤ tol / 4 := by
    have hCancel : c * (tol / (128 * c)) = tol / 128 := mul_div_left_cancel (by decide +kernel) hcPos.ne'
    have h32Eq : (32 : Rational) * (128 : Rational)⁻¹ = (4 : Rational)⁻¹ := by decide +kernel
    calc
      c * normSq (x.approx e he - y.approx e he) ≤ c * (32 * e) :=
          mul_le_mul_of_nonneg_left_direct (hEq e he) hcPos.le
      _ ≤ c * (32 * (tol / (128 * c))) :=
          mul_le_mul_of_nonneg_left_direct (mul_le_mul_of_nonneg_left_direct hleC (by decide +kernel)) hcPos.le
      _ = 32 * (c * (tol / (128 * c))) := by ring1
      _ = 32 * (tol / 128) := by rw [hCancel]
      _ = (32 * (128 : Rational)⁻¹) * tol := by rw [div_eq_mul_inv_direct]; ring1
      _ = tol / 4 := by rw [h32Eq, div_eq_mul_inv_direct]; ring1
  have h34 : tol / 4 + tol / 4 + tol / 4 ≤ tol := by
    rw [div_eq_mul_inv_direct]
    have hC : (4 : Rational)⁻¹ + (4 : Rational)⁻¹ + (4 : Rational)⁻¹ ≤ 1 := by decide +kernel
    calc tol * (4 : Rational)⁻¹ + tol * (4 : Rational)⁻¹ + tol * (4 : Rational)⁻¹
        = tol * ((4 : Rational)⁻¹ + (4 : Rational)⁻¹ + (4 : Rational)⁻¹) := by ring1
    _ ≤ tol * 1 := mul_le_mul_of_nonneg_left_direct hC hTol.le
    _ = tol := by ring1
  calc
    eta ≤ normSq (x.approx e he) + tol / 4 := hX e he hle0
    _ = normSq (y.approx e he + (x.approx e he - y.approx e he)) + tol / 4 := by rw [← hSplit]
    _ ≤ ((1 + t) * normSq (y.approx e he) + c * normSq (x.approx e he - y.approx e he)) + tol / 4 :=
        add_le_add_direct (normSq_add_le_weighted _ _ ht) (le_refl _)
    _ = normSq (y.approx e he) +
          (t * normSq (y.approx e he) + c * normSq (x.approx e he - y.approx e he) + tol / 4) := by ring1
    _ ≤ normSq (y.approx e he) + (tol / 4 + tol / 4 + tol / 4) :=
        add_le_add_direct (le_refl _) (add_le_add_direct (add_le_add_direct hTY hDiff) (le_refl _))
    _ ≤ normSq (y.approx e he) + tol := add_le_add_direct (le_refl _) h34

/-- `NormSqLe` for an exact Gaussian rational. -/
theorem NormSqLe.ofGaussian (c : Canonical) : NormSqLe (ofGaussian c) (normSq c) :=
  fun tol hTol => ⟨1, by decide +kernel, fun _ _ _ => by
    change normSq c ≤ normSq c + tol
    calc normSq c = normSq c + 0 := by ring1
    _ ≤ normSq c + tol := add_le_add_direct (le_refl _) hTol.le⟩

/-- `NormSqGe` for an exact Gaussian rational. -/
theorem NormSqGe.ofGaussian (c : Canonical) : NormSqGe (ofGaussian c) (normSq c) :=
  fun tol hTol => ⟨1, by decide +kernel, fun _ _ _ => by
    change normSq c ≤ normSq c + tol
    calc normSq c = normSq c + 0 := by ring1
    _ ≤ normSq c + tol := add_le_add_direct (le_refl _) hTol.le⟩

/-- `NormSqLe` for zero. -/
theorem NormSqLe.zero : NormSqLe zero 0 := by
  have h := NormSqLe.ofGaussian 0; rwa [normSq_zero] at h

/-- `NormSqLe` for one. -/
theorem NormSqLe.one : NormSqLe one 1 := by
  have h := NormSqLe.ofGaussian 1; rwa [normSq_one] at h

/-- `NormSqLe` for negation. -/
theorem NormSqLe.neg {x : BallValue} {B : Rational} (hx : NormSqLe x B) : NormSqLe (neg x) B :=
  fun tol hTol =>
    let ⟨δ, hδ, hB⟩ := hx tol hTol
    ⟨δ, hδ, fun e he hle => by change normSq (-x.approx e he) ≤ B + tol; rw [normSq_neg]; exact hB e he hle⟩

/-- `NormSqLe` for addition (`|x + y|² ≤ 2 (A + B)`). -/
theorem NormSqLe.add {x y : BallValue} {A B : Rational} (hx : NormSqLe x A) (hy : NormSqLe y B) :
    NormSqLe (BallValue.add x y) (2 * (A + B)) := by
  intro tol hTol
  have hTol4 : 0 < tol / 4 := div_pos_direct hTol (by decide +kernel)
  obtain ⟨δx, hδx, hX⟩ := hx (tol / 4) hTol4
  obtain ⟨δy, hδy, hY⟩ := hy (tol / 4) hTol4
  let δ := 4 * min δx δy
  have hδ : 0 < δ := mul_pos_direct (by decide +kernel) (rat_lt_min hδx hδy)
  refine ⟨δ, hδ, fun e he hle => ?_⟩
  have he4 : 0 < e / 4 := div_pos_direct he (by decide +kernel)
  have hleMin : e / 4 ≤ min δx δy := (div_le_iff_pos (by decide +kernel : (0 : Rational) < 4)).mpr (by
    calc e ≤ 4 * min δx δy := hle
    _ = min δx δy * 4 := by ring1)
  have h4 : 2 * (tol / 4 + tol / 4) = tol := by
    rw [quarter_add_quarter, _root_.mul_comm 2, div_mul_cancel_of_ne tol 2 (by decide +kernel)]
  calc
    normSq ((BallValue.add x y).approx e he)
        ≤ 2 * (normSq (x.approx (e / 4) he4) + normSq (y.approx (e / 4) he4)) := normSq_add_le_two _ _
    _ ≤ 2 * ((A + tol / 4) + (B + tol / 4)) :=
        mul_le_mul_of_nonneg_left_direct
          (add_le_add_direct (hX _ he4 (hleMin.trans (rat_min_le_left _ _)))
            (hY _ he4 (hleMin.trans (rat_min_le_right _ _)))) (by decide +kernel)
    _ = 2 * (A + B) + 2 * (tol / 4 + tol / 4) := by ring1
    _ = 2 * (A + B) + tol := by rw [h4]

/-- `NormSqLe` for subtraction (`|x - y|² ≤ 2 (A + B)`). -/
theorem NormSqLe.sub {x y : BallValue} {A B : Rational} (hx : NormSqLe x A) (hy : NormSqLe y B) :
    NormSqLe (sub x y) (2 * (A + B)) :=
  NormSqLe.add hx (NormSqLe.neg hy)

/-- `NormSqLe` for multiplication (`|x * y|² ≤ A * B`). -/
theorem NormSqLe.mul {x y : BallValue} {A B : Rational} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hx : NormSqLe x A) (hy : NormSqLe y B) : NormSqLe (mul x y) (A * B) := by
  intro tol hTol
  have hDenPos : 0 < A + B + 1 := by
    calc (0 : Rational) < 1 := by decide +kernel
    _ = 0 + 1 := by ring1
    _ ≤ (A + B) + 1 := add_le_add_direct (add_nonneg hA hB) (le_refl _)
  let s := min 1 (tol / (A + B + 1))
  have hs : 0 < s := rat_lt_min (by decide +kernel) (div_pos_direct hTol hDenPos)
  obtain ⟨δx, hδx, hX⟩ := hx s hs
  obtain ⟨δy, hδy, hY⟩ := hy s hs
  let S := mulScale x y
  have hSPos : 0 < S := mulScale_pos x y
  let δ := S * min δx δy
  have hδ : 0 < δ := mul_pos_direct hSPos (rat_lt_min hδx hδy)
  refine ⟨δ, hδ, fun e he hle => ?_⟩
  let d := min 1 (e / S)
  have hd : 0 < d := rat_lt_min (by decide +kernel) (div_pos_direct he hSPos)
  have hdLe : d ≤ min δx δy := (rat_min_le_right _ _).trans ((div_le_iff_pos hSPos).mpr (by
    calc e ≤ S * min δx δy := hle
    _ = min δx δy * S := by ring1))
  have hS2 : s * s ≤ s := by
    calc s * s ≤ s * 1 := mul_le_mul_of_nonneg_left_direct (rat_min_le_left _ _) hs.le
    _ = s := by ring1
  have hProd : (A + s) * (B + s) ≤ A * B + tol := by
    calc
      (A + s) * (B + s) = A * B + (A + B) * s + s * s := by ring1
      _ ≤ A * B + (A + B) * s + s := add_le_add_direct (le_refl _) hS2
      _ = A * B + (A + B + 1) * s := by ring1
      _ ≤ A * B + (A + B + 1) * (tol / (A + B + 1)) :=
          add_le_add_direct (le_refl _) (mul_le_mul_of_nonneg_left_direct (rat_min_le_right _ _) hDenPos.le)
      _ = A * B + tol := by rw [_root_.mul_comm (A + B + 1), div_mul_cancel_of_ne tol (A + B + 1) hDenPos.ne']
  change normSq (x.approx d hd * y.approx d hd) ≤ A * B + tol
  rw [normSq_mul]
  exact (mul_le_mul_direct (hX d hd (hdLe.trans (rat_min_le_left _ _)))
    (hY d hd (hdLe.trans (rat_min_le_right _ _))) (normSq_nonneg _) (add_nonneg hA hs.le)).trans hProd

/-- `NormSqGe` for multiplication (`a * b ≤ |x * y|²`). -/
theorem NormSqGe.mul {x y : BallValue} {a b : Rational} (_ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : NormSqGe x a) (hy : NormSqGe y b) : NormSqGe (mul x y) (a * b) := by
  intro tol hTol
  let M := x.bound + y.bound + 1
  have hMPos : 0 < M := by
    calc (0 : Rational) < 1 := by decide +kernel
    _ = 0 + 1 := by ring1
    _ ≤ (x.bound + y.bound) + 1 := add_le_add_direct (add_nonneg x.bound_pos.le y.bound_pos.le) (le_refl _)
  let s := min 1 (tol / M)
  have hs : 0 < s := rat_lt_min (by decide +kernel) (div_pos_direct hTol hMPos)
  obtain ⟨δx, hδx, hX⟩ := hx s hs
  obtain ⟨δy, hδy, hY⟩ := hy s hs
  let S := mulScale x y
  have hSPos : 0 < S := mulScale_pos x y
  let δ := S * min δx δy
  have hδ : 0 < δ := mul_pos_direct hSPos (rat_lt_min hδx hδy)
  refine ⟨δ, hδ, fun e he hle => ?_⟩
  let d := min 1 (e / S)
  have hd : 0 < d := rat_lt_min (by decide +kernel) (div_pos_direct he hSPos)
  have hdLe1 : d ≤ 1 := rat_min_le_left _ _
  have hdLe : d ≤ min δx δy := (rat_min_le_right _ _).trans ((div_le_iff_pos hSPos).mpr (by
    calc e ≤ S * min δx δy := hle
    _ = min δx δy * S := by ring1))
  have hSumLe : normSq (x.approx d hd) + normSq (y.approx d hd) + s ≤ M :=
    add_le_add_direct (add_le_add_direct (x.normSq_approx_le_bound hd hdLe1) (y.normSq_approx_le_bound hd hdLe1))
      (rat_min_le_left _ _)
  have hSProd : s * (normSq (x.approx d hd) + normSq (y.approx d hd) + s) ≤ tol := by
    calc s * (normSq (x.approx d hd) + normSq (y.approx d hd) + s) ≤ s * M :=
          mul_le_mul_of_nonneg_left_direct hSumLe hs.le
    _ ≤ (tol / M) * M := mul_le_mul_of_nonneg_right_direct (rat_min_le_right _ _) hMPos.le
    _ = tol := div_mul_cancel_of_ne tol M hMPos.ne'
  change a * b ≤ normSq (x.approx d hd * y.approx d hd) + tol
  rw [normSq_mul]
  calc
    a * b ≤ (normSq (x.approx d hd) + s) * (normSq (y.approx d hd) + s) :=
        mul_le_mul_direct (hX d hd (hdLe.trans (rat_min_le_left _ _)))
          (hY d hd (hdLe.trans (rat_min_le_right _ _))) hb (add_nonneg (normSq_nonneg _) hs.le)
    _ = normSq (x.approx d hd) * normSq (y.approx d hd) +
          s * (normSq (x.approx d hd) + normSq (y.approx d hd) + s) := by ring1
    _ ≤ normSq (x.approx d hd) * normSq (y.approx d hd) + tol := add_le_add_direct (le_refl _) hSProd

/-- `NormSqLe` for natural powers. -/
theorem NormSqLe.pow {x : BallValue} {B : Rational} (hB : 0 ≤ B) (hx : NormSqLe x B) :
    (k : Nat) → NormSqLe (pow x k) (B ^ k)
  | 0 => by rw [pow_zero]; exact NormSqLe.one
  | k + 1 => by rw [pow_succ]; exact NormSqLe.mul (pow_nonneg_direct hB k) hB (NormSqLe.pow hB hx k) hx

/-- `NormSqGe` for natural powers. -/
theorem NormSqGe.pow {x : BallValue} {a : Rational} (ha : 0 ≤ a) (hx : NormSqGe x a) :
    (k : Nat) → NormSqGe (pow x k) (a ^ k)
  | 0 => by rw [pow_zero]; have h := NormSqGe.ofGaussian 1; rwa [normSq_one] at h
  | k + 1 => by rw [pow_succ]; exact NormSqGe.mul (pow_nonneg_direct ha k) ha (NormSqGe.pow ha hx k) hx

/-- Positive `NormSqGe` implies `¬ IsZero`. -/
theorem not_isZero_of_normSqGe {x : BallValue} {eta : Rational} (hEta : 0 < eta) (hGe : NormSqGe x eta) :
    ¬ IsZero x := by
  intro hz
  obtain ⟨δ, hδ, hB⟩ := hGe (eta / 4) (div_pos_direct hEta (by decide +kernel))
  let e := min δ (eta / 128)
  have he : 0 < e := rat_lt_min hδ (div_pos_direct hEta (by decide +kernel))
  have h1 := hB e he (rat_min_le_left _ _)
  have h2 := hz e he
  change normSq (x.approx e he - 0) ≤ 32 * e at h2
  rw [canonical_sub_zero] at h2
  have h3 : 32 * e ≤ eta / 4 := by
    have h32 : (32 : Rational) * (128 : Rational)⁻¹ = (4 : Rational)⁻¹ := by decide +kernel
    calc 32 * e ≤ 32 * (eta / 128) := mul_le_mul_of_nonneg_left_direct (rat_min_le_right _ _) (by decide +kernel)
    _ = eta * (32 * (128 : Rational)⁻¹) := by rw [div_eq_mul_inv_direct]; ring1
    _ = eta / 4 := by rw [h32, div_eq_mul_inv_direct]
  have hLe : eta ≤ eta / 2 := by
    rw [← quarter_add_quarter eta]
    exact h1.trans (add_le_add_direct (h2.trans h3) (le_refl _))
  have hLt : eta / 2 < eta := by
    rw [div_eq_mul_inv_direct]
    calc eta * (2 : Rational)⁻¹ = (2 : Rational)⁻¹ * eta := by ring1
    _ < 1 * eta := mul_lt_mul_of_pos_right_direct (by decide +kernel) hEta
    _ = eta := by ring1
  exact not_le_of_gt hLt hLe

/-- Contradiction between `NormSqLe x B` and `NormSqGe x eta` whenever `B < eta`. -/
theorem false_of_normSqLe_and_normSqGe {x : BallValue} {B eta : Rational} (hLt : B < eta)
    (hLe : NormSqLe x B) (hGe : NormSqGe x eta) : False := by
  have hGap : 0 < eta - B := (rat_lt_iff_zero_lt_sub B eta).mp hLt
  have hG4 : 0 < (eta - B) / 4 := div_pos_direct hGap (by decide +kernel)
  obtain ⟨δ1, hδ1, h1⟩ := hLe ((eta - B) / 4) hG4
  obtain ⟨δ2, hδ2, h2⟩ := hGe ((eta - B) / 4) hG4
  let e := min δ1 δ2
  have he : 0 < e := rat_lt_min hδ1 hδ2
  have hComb : eta ≤ B + (eta - B) / 2 := by
    rw [← quarter_add_quarter (eta - B)]
    calc eta ≤ normSq (x.approx e he) + (eta - B) / 4 := h2 e he (rat_min_le_right _ _)
    _ ≤ (B + (eta - B) / 4) + (eta - B) / 4 := add_le_add_direct (h1 e he (rat_min_le_left _ _)) (le_refl _)
    _ = B + ((eta - B) / 4 + (eta - B) / 4) := by ring1
  have hStrict : B + (eta - B) / 2 < eta := by
    apply (rat_lt_iff_zero_lt_sub _ eta).mpr
    have hId : eta - (B + (eta - B) / 2) = (eta - B) * (1 - (2 : Rational)⁻¹) := by
      rw [div_eq_mul_inv_direct]; ring1
    rw [hId]
    exact mul_pos_direct hGap (by decide +kernel)
  exact not_le_of_gt hStrict hComb

/-- `(pow x k).approx e` tracks `(x.approx e) ^ k` arbitrarily closely as `e → 0`. -/
theorem pow_approx_close (x : BallValue) : (k : Nat) →
    ∀ (tol : Rational), 0 < tol →
      ∃ (δ : Rational), 0 < δ ∧ ∀ (e : Rational) (he : 0 < e), e ≤ δ →
        normSq ((pow x k).approx e he - (x.approx e he) ^ k) ≤ tol
  | 0, tol, hTol => ⟨1, by decide +kernel, fun e he _ => by
      change normSq (1 - (x.approx e he) ^ 0) ≤ tol
      rw [pow_zero, Gaussian.Basic.sub_self, normSq_zero]; exact hTol.le⟩
  | k + 1, tol, hTol => by
      have hTol4 : 0 < tol / (4 * x.bound) := div_pos_direct hTol (mul_pos_direct (by decide +kernel) x.bound_pos)
      obtain ⟨δk, hδk, hK⟩ := pow_approx_close x k (tol / (4 * x.bound)) hTol4
      let C := 32 * ((pow x k).bound + x.bound)
      have hCPos : 0 < C := mul_pos_direct (by decide +kernel)
        (by calc (0 : Rational) < (pow x k).bound := (pow x k).bound_pos
            _ = (pow x k).bound + 0 := by ring1
            _ ≤ (pow x k).bound + x.bound := add_le_add_direct (le_refl _) x.bound_pos.le)
      let δ := min (min 1 δk) (tol / C)
      have hδ : 0 < δ := rat_lt_min (rat_lt_min (by decide +kernel) hδk) (div_pos_direct hTol hCPos)
      refine ⟨δ, hδ, fun e he hle => ?_⟩
      have hle1 : e ≤ 1 := (hle.trans (rat_min_le_left _ _)).trans (rat_min_le_left _ _)
      have hleK : e ≤ δk := (hle.trans (rat_min_le_left _ _)).trans (rat_min_le_right _ _)
      have hleC : e ≤ tol / C := hle.trans (rat_min_le_right _ _)
      have hSplit : (mul (pow x k) x).approx e he - (x.approx e he) ^ (k + 1) =
          ((mul (pow x k) x).approx e he - (pow x k).approx e he * x.approx e he) +
          ((pow x k).approx e he - (x.approx e he) ^ k) * x.approx e he := by
        rw [pow_succ]
        ring1
      have hT1 : 2 * normSq ((mul (pow x k) x).approx e he - (pow x k).approx e he * x.approx e he) ≤ tol / 2 := by
        have h16 : (32 : Rational) * (2 : Rational)⁻¹ = 16 := by decide +kernel
        have hEq : 2 * (8 * ((pow x k).bound + x.bound) * e) = (C * e) / 2 := by
          rw [div_eq_mul_inv_direct]
          change _ = (32 * ((pow x k).bound + x.bound) * e) * (2 : Rational)⁻¹
          calc 2 * (8 * ((pow x k).bound + x.bound) * e) = 16 * (((pow x k).bound + x.bound) * e) := by ring1
          _ = (32 * (2 : Rational)⁻¹) * (((pow x k).bound + x.bound) * e) := by rw [h16]
          _ = (32 * ((pow x k).bound + x.bound) * e) * (2 : Rational)⁻¹ := by ring1
        calc
          2 * normSq ((mul (pow x k) x).approx e he - (pow x k).approx e he * x.approx e he)
              ≤ 2 * (8 * ((pow x k).bound + x.bound) * e) :=
                mul_le_mul_of_nonneg_left_direct (normSq_mul_approx_sub (pow x k) x he hle1) (by decide +kernel)
          _ = (C * e) / 2 := hEq
          _ ≤ (C * (tol / C)) / 2 := by
              rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
              exact mul_le_mul_of_nonneg_right_direct (mul_le_mul_of_nonneg_left_direct hleC hCPos.le)
                (by decide +kernel)
          _ = tol / 2 := by rw [_root_.mul_comm C, div_mul_cancel_of_ne tol C hCPos.ne']
      have hT2 : 2 * normSq (((pow x k).approx e he - (x.approx e he) ^ k) * x.approx e he) ≤ tol / 2 := by
        rw [normSq_mul]
        have hP := mul_le_mul_direct (hK e he hleK) (x.normSq_approx_le_bound he hle1) (normSq_nonneg _) hTol4.le
        have hEq : 2 * ((tol / (4 * x.bound)) * x.bound) = tol / 2 := by
          rw [div_mul_right_cancel (by decide +kernel) x.bound_pos.ne']
          rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
          have h24 : (2 : Rational) * (4 : Rational)⁻¹ = (2 : Rational)⁻¹ := by decide +kernel
          calc 2 * (tol * (4 : Rational)⁻¹) = tol * (2 * (4 : Rational)⁻¹) := by ring1
          _ = tol * (2 : Rational)⁻¹ := by rw [h24]
        calc
          2 * (normSq ((pow x k).approx e he - (x.approx e he) ^ k) * normSq (x.approx e he))
              ≤ 2 * ((tol / (4 * x.bound)) * x.bound) := mul_le_mul_of_nonneg_left_direct hP (by decide +kernel)
          _ = tol / 2 := hEq
      change normSq ((mul (pow x k) x).approx e he - (x.approx e he) ^ (k + 1)) ≤ tol
      rw [hSplit]
      calc
        normSq (((mul (pow x k) x).approx e he - (pow x k).approx e he * x.approx e he) +
            ((pow x k).approx e he - (x.approx e he) ^ k) * x.approx e he)
            ≤ 2 * (normSq ((mul (pow x k) x).approx e he - (pow x k).approx e he * x.approx e he) +
              normSq (((pow x k).approx e he - (x.approx e he) ^ k) * x.approx e he)) := normSq_add_le_two _ _
        _ = 2 * normSq ((mul (pow x k) x).approx e he - (pow x k).approx e he * x.approx e he) +
            2 * normSq (((pow x k).approx e he - (x.approx e he) ^ k) * x.approx e he) := by ring1
        _ ≤ tol / 2 + tol / 2 := add_le_add_direct hT1 hT2
        _ = tol := half_add_half tol

private theorem le_pow_of_one_le {u : Rational} (hu : 1 ≤ u) : (d : Nat) → 1 ≤ d → u ≤ u ^ d
  | 0, h => nomatch h
  | 1, _ => by rw [pow_one]
  | d + 2, _ => by
      have ih := le_pow_of_one_le hu (d + 1) (Nat.succ_pos d)
      have huPos : 0 ≤ u := (by decide +kernel : (0 : Rational) ≤ 1).trans hu
      rw [pow_succ]
      calc u = u * 1 := by ring1
      _ ≤ u ^ (d + 1) * u := mul_le_mul_direct ih hu (by decide +kernel) (pow_nonneg_direct huPos _)

private theorem pow_le_of_le_one {u : Rational} (h0 : 0 ≤ u) (hu : u ≤ 1) : (d : Nat) → 1 ≤ d → u ^ d ≤ u
  | 0, h => nomatch h
  | 1, _ => by rw [pow_one]
  | d + 2, _ => by
      have ih := pow_le_of_le_one h0 hu (d + 1) (Nat.succ_pos d)
      rw [pow_succ]
      calc u ^ (d + 1) * u ≤ u * 1 := mul_le_mul_direct ih hu h0 h0
      _ = u := by ring1

/-- Annulus upper bound: `NormSqLe (pow x d) M` (`1 ≤ d`, `0 ≤ M`) implies `NormSqLe x (max 1 M)`. -/
theorem normSqLe_of_pow_le {x : BallValue} {d : Nat} (hd : 1 ≤ d) {M : Rational} (hM : 0 ≤ M)
    (hPow : NormSqLe (pow x d) M) : NormSqLe x (max 1 M) := by
  intro tol hTol
  let M1 := M + 1
  have hM1Pos : 0 < M1 := by
    calc (0 : Rational) < 1 := by decide +kernel
    _ = 0 + 1 := by ring1
    _ ≤ M + 1 := add_le_add_direct hM (le_refl _)
  let t := min 1 (tol / (4 * M1))
  have ht : 0 < t := rat_lt_min (by decide +kernel) (div_pos_direct hTol (mul_pos_direct (by decide +kernel) hM1Pos))
  have htLe1 : t ≤ 1 := rat_min_le_left _ _
  have htLe : t ≤ tol / (4 * M1) := rat_min_le_right _ _
  have hTol8 : 0 < tol / 8 := div_pos_direct hTol (by decide +kernel)
  obtain ⟨δp, hδp, hP⟩ := hPow (tol / 8) hTol8
  let c := 1 + t⁻¹
  have hcPos : 0 < c := by
    calc (0 : Rational) < 1 := by decide +kernel
    _ = 1 + 0 := by ring1
    _ ≤ 1 + t⁻¹ := add_le_add_direct (le_refl _) (inv_pos_direct ht).le
  obtain ⟨δc, hδc, hC⟩ := pow_approx_close x d (tol / (2 * c))
    (div_pos_direct hTol (mul_pos_direct (by decide +kernel) hcPos))
  let δ := min δp δc
  refine ⟨δ, rat_lt_min hδp hδc, fun e he hle => ?_⟩
  have hPowLe : normSq (x.approx e he) ^ d ≤ M + tol := by
    have hSplit : (x.approx e he) ^ d = (pow x d).approx e he + ((x.approx e he) ^ d - (pow x d).approx e he) := by
      ring1
    have hDiff : normSq ((x.approx e he) ^ d - (pow x d).approx e he) ≤ tol / (2 * c) := by
      rw [normSq_sub_comm]; exact hC e he (hle.trans (rat_min_le_right _ _))
    have hTM : t * M ≤ tol / 4 := by
      have hMLe : M ≤ M1 := by
        calc M = M + 0 := by ring1
        _ ≤ M + 1 := add_le_add_direct (le_refl _) (by decide +kernel)
      calc t * M ≤ t * M1 := mul_le_mul_of_nonneg_left_direct hMLe ht.le
      _ ≤ (tol / (4 * M1)) * M1 := mul_le_mul_of_nonneg_right_direct htLe hM1Pos.le
      _ = tol / 4 := div_mul_right_cancel (by decide +kernel) hM1Pos.ne'
    have hT2 : (1 + t) * (tol / 8) ≤ tol / 4 := by
      have hLe2 : 1 + t ≤ 2 := by
        calc 1 + t ≤ 1 + 1 := add_le_add_direct (le_refl _) htLe1
        _ = 2 := by decide +kernel
      calc (1 + t) * (tol / 8) ≤ 2 * (tol / 8) := mul_le_mul_of_nonneg_right_direct hLe2 hTol8.le
      _ = tol / 4 := by
          rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
          have h28 : (2 : Rational) * (8 : Rational)⁻¹ = (4 : Rational)⁻¹ := by decide +kernel
          calc 2 * (tol * (8 : Rational)⁻¹) = tol * (2 * (8 : Rational)⁻¹) := by ring1
          _ = tol * (4 : Rational)⁻¹ := by rw [h28]
    have hP1 : (1 + t) * normSq ((pow x d).approx e he) ≤ M + tol / 2 := by
      calc
        (1 + t) * normSq ((pow x d).approx e he) ≤ (1 + t) * (M + tol / 8) :=
            mul_le_mul_of_nonneg_left_direct (hP e he (hle.trans (rat_min_le_left _ _)))
              (add_nonneg (by decide +kernel) ht.le)
        _ = M + t * M + (1 + t) * (tol / 8) := by ring1
        _ ≤ M + tol / 4 + tol / 4 := add_le_add_direct (add_le_add_direct (le_refl _) hTM) hT2
        _ = M + (tol / 4 + tol / 4) := by ring1
        _ = M + tol / 2 := by rw [quarter_add_quarter]
    have hP2 : c * normSq ((x.approx e he) ^ d - (pow x d).approx e he) ≤ tol / 2 := by
      calc c * normSq ((x.approx e he) ^ d - (pow x d).approx e he) ≤ c * (tol / (2 * c)) :=
            mul_le_mul_of_nonneg_left_direct hDiff hcPos.le
      _ = tol / 2 := mul_div_left_cancel (by decide +kernel) hcPos.ne'
    rw [← normSq_pow]
    calc
      normSq ((x.approx e he) ^ d)
          = normSq ((pow x d).approx e he + ((x.approx e he) ^ d - (pow x d).approx e he)) := by rw [← hSplit]
      _ ≤ (1 + t) * normSq ((pow x d).approx e he) + c * normSq ((x.approx e he) ^ d - (pow x d).approx e he) :=
          normSq_add_le_weighted _ _ ht
      _ ≤ (M + tol / 2) + tol / 2 := add_le_add_direct hP1 hP2
      _ = M + (tol / 2 + tol / 2) := by ring1
      _ = M + tol := by rw [half_add_half]
  by_cases h1 : normSq (x.approx e he) ≤ 1
  · calc normSq (x.approx e he) ≤ 1 := h1
    _ ≤ max 1 M := rat_le_max_left _ _
    _ = max 1 M + 0 := by ring1
    _ ≤ max 1 M + tol := add_le_add_direct (le_refl _) hTol.le
  · calc normSq (x.approx e he) ≤ normSq (x.approx e he) ^ d := le_pow_of_one_le (lt_of_not_ge h1).le d hd
    _ ≤ M + tol := hPowLe
    _ ≤ max 1 M + tol := add_le_add_direct (rat_le_max_right _ _) (le_refl _)

/-- Annulus lower bound: `NormSqGe (pow x d) m` (`1 ≤ d`, `0 < m`) implies `NormSqGe x (min 1 m)`. -/
theorem normSqGe_of_pow_ge {x : BallValue} {d : Nat} (hd : 1 ≤ d) {m : Rational} (_hm : 0 < m)
    (hPow : NormSqGe (pow x d) m) : NormSqGe x (min 1 m) := by
  intro tol hTol
  let B := x.bound ^ d
  have hBPos : 0 < B := lt_of_lt_of_le (by decide +kernel : (0 : Rational) < 1) (by
    have h1 := pow_le_pow_direct (by decide +kernel : (0 : Rational) ≤ 1) x.one_le_bound d
    rwa [one_pow] at h1)
  let t := min 1 (tol / (4 * B))
  have ht : 0 < t := rat_lt_min (by decide +kernel) (div_pos_direct hTol (mul_pos_direct (by decide +kernel) hBPos))
  have htLe : t ≤ tol / (4 * B) := rat_min_le_right _ _
  obtain ⟨δp, hδp, hP⟩ := hPow (tol / 4) (div_pos_direct hTol (by decide +kernel))
  let c := 1 + t⁻¹
  have hcPos : 0 < c := by
    calc (0 : Rational) < 1 := by decide +kernel
    _ = 1 + 0 := by ring1
    _ ≤ 1 + t⁻¹ := add_le_add_direct (le_refl _) (inv_pos_direct ht).le
  obtain ⟨δc, hδc, hC⟩ := pow_approx_close x d (tol / (4 * c))
    (div_pos_direct hTol (mul_pos_direct (by decide +kernel) hcPos))
  let δ := min (min 1 δp) δc
  refine ⟨δ, rat_lt_min (rat_lt_min (by decide +kernel) hδp) hδc, fun e he hle => ?_⟩
  have hle1 : e ≤ 1 := (hle.trans (rat_min_le_left _ _)).trans (rat_min_le_left _ _)
  have hleP : e ≤ δp := (hle.trans (rat_min_le_left _ _)).trans (rat_min_le_right _ _)
  have hleC : e ≤ δc := hle.trans (rat_min_le_right _ _)
  have hPowGe : m ≤ normSq (x.approx e he) ^ d + tol := by
    have hSplit : (pow x d).approx e he = (x.approx e he) ^ d + ((pow x d).approx e he - (x.approx e he) ^ d) := by
      ring1
    have hLeB : normSq ((x.approx e he) ^ d) ≤ B := by
      rw [normSq_pow]; exact pow_le_pow_direct (normSq_nonneg _) (x.normSq_approx_le_bound he hle1) d
    have hTB : t * normSq ((x.approx e he) ^ d) ≤ tol / 4 := by
      calc t * normSq ((x.approx e he) ^ d) ≤ t * B := mul_le_mul_of_nonneg_left_direct hLeB ht.le
      _ ≤ (tol / (4 * B)) * B := mul_le_mul_of_nonneg_right_direct htLe hBPos.le
      _ = tol / 4 := div_mul_right_cancel (by decide +kernel) hBPos.ne'
    have hDiff : c * normSq ((pow x d).approx e he - (x.approx e he) ^ d) ≤ tol / 4 := by
      calc c * normSq ((pow x d).approx e he - (x.approx e he) ^ d) ≤ c * (tol / (4 * c)) :=
            mul_le_mul_of_nonneg_left_direct (hC e he hleC) hcPos.le
      _ = tol / 4 := mul_div_left_cancel (by decide +kernel) hcPos.ne'
    have h34 : tol / 4 + tol / 4 + tol / 4 ≤ tol := by
      rw [div_eq_mul_inv_direct]
      have hC' : (4 : Rational)⁻¹ + (4 : Rational)⁻¹ + (4 : Rational)⁻¹ ≤ 1 := by decide +kernel
      calc tol * (4 : Rational)⁻¹ + tol * (4 : Rational)⁻¹ + tol * (4 : Rational)⁻¹
          = tol * ((4 : Rational)⁻¹ + (4 : Rational)⁻¹ + (4 : Rational)⁻¹) := by ring1
      _ ≤ tol * 1 := mul_le_mul_of_nonneg_left_direct hC' hTol.le
      _ = tol := by ring1
    rw [← normSq_pow]
    calc
      m ≤ normSq ((pow x d).approx e he) + tol / 4 := hP e he hleP
      _ = normSq ((x.approx e he) ^ d + ((pow x d).approx e he - (x.approx e he) ^ d)) + tol / 4 := by rw [← hSplit]
      _ ≤ ((1 + t) * normSq ((x.approx e he) ^ d) + c * normSq ((pow x d).approx e he - (x.approx e he) ^ d)) +
            tol / 4 := add_le_add_direct (normSq_add_le_weighted _ _ ht) (le_refl _)
      _ = normSq ((x.approx e he) ^ d) +
            (t * normSq ((x.approx e he) ^ d) +
              c * normSq ((pow x d).approx e he - (x.approx e he) ^ d) + tol / 4) := by ring1
      _ ≤ normSq ((x.approx e he) ^ d) + (tol / 4 + tol / 4 + tol / 4) :=
            add_le_add_direct (le_refl _) (add_le_add_direct (add_le_add_direct hTB hDiff) (le_refl _))
      _ ≤ normSq ((x.approx e he) ^ d) + tol := add_le_add_direct (le_refl _) h34
  by_cases h1 : 1 ≤ normSq (x.approx e he)
  · calc min 1 m ≤ 1 := rat_min_le_left _ _
    _ ≤ normSq (x.approx e he) := h1
    _ = normSq (x.approx e he) + 0 := by ring1
    _ ≤ normSq (x.approx e he) + tol := add_le_add_direct (le_refl _) hTol.le
  · calc min 1 m ≤ m := rat_min_le_right _ _
    _ ≤ normSq (x.approx e he) ^ d + tol := hPowGe
    _ ≤ normSq (x.approx e he) + tol :=
        add_le_add_direct (pow_le_of_le_one (normSq_nonneg _) (lt_of_not_ge h1).le d hd) (le_refl _)

/-! ## Drazin quantitative gap, dichotomy, weighted sums, and root-of-unity separation -/

/-- Drazin gap lower bound: if `x * y ≈ c`, `|y|² ≤ M` (`0 < M`), then `|x|² ≥ |c|² / M`. -/
theorem normSqGe_of_mul_eqv_ofGaussian {x y : BallValue} {c : Canonical} {M : Rational}
    (hEq : ApproxEq (mul x y) (ofGaussian c)) (hy : NormSqLe y M) (hMPos : 0 < M) :
    NormSqGe x (normSq c / M) := by
  intro tol hTol
  have hProdGe : NormSqGe (mul x y) (normSq c) :=
    NormSqGe.congr (approxEq_symm hEq) (NormSqGe.ofGaussian c)
  have hCMNonneg : 0 ≤ normSq c / M := by
    rw [div_eq_mul_inv_direct]; exact mul_nonneg_direct (normSq_nonneg c) (inv_pos_direct hMPos).le
  have hDenPos : 0 < 2 * (normSq c / M + 1) := by
    calc (0 : Rational) < 2 * 1 := by decide +kernel
    _ = 2 * (0 + 1) := by ring1
    _ ≤ 2 * (normSq c / M + 1) := mul_le_mul_of_nonneg_left_direct (add_le_add_direct hCMNonneg (le_refl _))
        (by decide +kernel)
  let s := min (M / 2) ((tol * M) / (2 * (normSq c / M + 1)))
  have hs : 0 < s := rat_lt_min (div_pos_direct hMPos (by decide +kernel))
    (div_pos_direct (mul_pos_direct hTol hMPos) hDenPos)
  obtain ⟨δy, hδy, hY⟩ := hy s hs
  obtain ⟨δp, hδp, hP⟩ := hProdGe s hs
  let S := mulScale x y
  have hSPos : 0 < S := mulScale_pos x y
  let δ := min δy (min (δp / S) 1)
  refine ⟨δ, rat_lt_min hδy (rat_lt_min (div_pos_direct hδp hSPos) (by decide +kernel)), fun e he hle => ?_⟩
  have hleY : e ≤ δy := hle.trans (rat_min_le_left _ _)
  have hleP : S * e ≤ δp := by
    have h1 : e ≤ δp / S := (hle.trans (rat_min_le_right _ _)).trans (rat_min_le_left _ _)
    have h2 := (le_div_iff_pos hSPos).mp h1
    rwa [_root_.mul_comm] at h2
  have hle1 : e ≤ 1 := (hle.trans (rat_min_le_right _ _)).trans (rat_min_le_right _ _)
  have hSePos : 0 < S * e := mul_pos_direct hSPos he
  have hDVal : min 1 ((S * e) / S) = e := by
    have hDiv : (S * e) / S = e := by
      rw [_root_.mul_comm, div_eq_mul_inv_direct, _root_.mul_assoc, mul_inv_cancel S hSPos.ne', _root_.mul_one]
    rw [hDiv]
    exact rat_min_eq_right hle1
  have hPGe := hP (S * e) hSePos hleP
  have hProdEq : (mul x y).approx (S * e) hSePos = x.approx e he * y.approx e he := by
    change x.approx (min 1 ((S * e) / S)) _ * y.approx (min 1 ((S * e) / S)) _ = x.approx e he * y.approx e he
    rw [approx_congr x _ he hDVal, approx_congr y _ he hDVal]
  rw [hProdEq, normSq_mul] at hPGe
  have hMSPos : 0 < M + s := by
    calc (0 : Rational) < M := hMPos
    _ = M + 0 := by ring1
    _ ≤ M + s := add_le_add_direct (le_refl _) hs.le
  have hStep : normSq c ≤ normSq (x.approx e he) * (M + s) + s :=
    hPGe.trans (add_le_add_direct (mul_le_mul_of_nonneg_left_direct (hY e he hleY) (normSq_nonneg _)) (le_refl _))
  have hTolBound : (normSq c / M + 1) * s ≤ tol * M := by
    have h1 := mul_le_mul_of_nonneg_left_direct
      (rat_min_le_right (M / 2) ((tol * M) / (2 * (normSq c / M + 1)))) hDenPos.le
    have h2 : 2 * (normSq c / M + 1) * ((tol * M) / (2 * (normSq c / M + 1))) = tol * M := by
      rw [_root_.mul_comm]; exact div_mul_cancel_of_ne (tol * M) (2 * (normSq c / M + 1)) hDenPos.ne'
    rw [h2] at h1
    have hNN : 0 ≤ (normSq c / M + 1) * s := mul_nonneg_direct (add_nonneg hCMNonneg (by decide +kernel)) hs.le
    calc (normSq c / M + 1) * s = 1 * ((normSq c / M + 1) * s) := by ring1
    _ ≤ 2 * ((normSq c / M + 1) * s) := mul_le_mul_of_nonneg_right_direct (by decide +kernel) hNN
    _ = 2 * (normSq c / M + 1) * s := by ring1
    _ ≤ tol * M := h1
  have hTolMS : tol * M ≤ tol * (M + s) :=
    mul_le_mul_of_nonneg_left_direct (by
      calc M = M + 0 := by ring1
      _ ≤ M + s := add_le_add_direct (le_refl _) hs.le) hTol.le
  have hScaled : (normSq c / M) * (M + s) ≤ (normSq (x.approx e he) + tol) * (M + s) := by
    calc
      (normSq c / M) * (M + s) = (normSq c / M) * M + (normSq c / M) * s := by ring1
      _ = normSq c + (normSq c / M) * s := by rw [div_mul_cancel_of_ne _ M hMPos.ne']
      _ ≤ (normSq (x.approx e he) * (M + s) + s) + (normSq c / M) * s := add_le_add_direct hStep (le_refl _)
      _ = normSq (x.approx e he) * (M + s) + (normSq c / M + 1) * s := by ring1
      _ ≤ normSq (x.approx e he) * (M + s) + tol * M := add_le_add_direct (le_refl _) hTolBound
      _ ≤ normSq (x.approx e he) * (M + s) + tol * (M + s) := add_le_add_direct (le_refl _) hTolMS
      _ = (normSq (x.approx e he) + tol) * (M + s) := by ring1
  exact le_of_mul_le_mul_right_direct hScaled hMSPos

/-- Constructive decidable zero/nonzero dichotomy for any `BallValue` satisfying a positive gap
`¬ IsZero x → NormSqGe x gap`. -/
def decideZeroOrGap {x : BallValue} {gap : Rational} (hGap : 0 < gap)
    (hDich : ¬ IsZero x → NormSqGe x gap) : PSum (IsZero x) (NormSqGe x gap) := by
  let e0 := gap / 128
  have he0 : 0 < e0 := div_pos_direct hGap (by decide +kernel)
  if hSmall : normSq (x.approx e0 he0) ≤ gap / 2 then
    refine PSum.inl (isZero_of_not_not fun hNz => ?_)
    have hGe := hDich hNz
    have hLe : NormSqLe x (7 * gap / 8) := by
      intro tol hTol
      refine ⟨e0, he0, fun e he hle => ?_⟩
      have hSplit : x.approx e he = x.approx e0 he0 + (x.approx e he - x.approx e0 he0) := by
        ring1
      have hW := normSq_add_le_weighted (x.approx e0 he0) (x.approx e he - x.approx e0 he0)
        (by decide +kernel : (0 : Rational) < 1 / 4)
      have hC := cauchy_le_four_mul x he he0 hle (le_refl _)
      have h14 : (1 + (1 / 4 : Rational)) * (gap / 2) + (1 + (1 / 4 : Rational)⁻¹) * (4 * (gap / 128)) ≤
          7 * gap / 8 := by
        rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct, div_eq_mul_inv_direct]
        have hCoeff : (1 + (1 / 4 : Rational)) * (2 : Rational)⁻¹ +
            (1 + (1 / 4 : Rational)⁻¹) * (4 * (128 : Rational)⁻¹) ≤ 7 * (8 : Rational)⁻¹ := by decide +kernel
        calc (1 + (1 / 4 : Rational)) * (gap * (2 : Rational)⁻¹) +
              (1 + (1 / 4 : Rational)⁻¹) * (4 * (gap * (128 : Rational)⁻¹))
            = ((1 + (1 / 4 : Rational)) * (2 : Rational)⁻¹ +
                (1 + (1 / 4 : Rational)⁻¹) * (4 * (128 : Rational)⁻¹)) * gap := by ring1
        _ ≤ (7 * (8 : Rational)⁻¹) * gap := mul_le_mul_of_nonneg_right_direct hCoeff hGap.le
        _ = 7 * gap * (8 : Rational)⁻¹ := by ring1
      have hStep : normSq (x.approx e he) ≤ 7 * gap / 8 := by
        calc
          normSq (x.approx e he)
              = normSq (x.approx e0 he0 + (x.approx e he - x.approx e0 he0)) := by rw [← hSplit]
          _ ≤ (1 + (1 / 4 : Rational)) * normSq (x.approx e0 he0) +
                (1 + (1 / 4 : Rational)⁻¹) * normSq (x.approx e he - x.approx e0 he0) := hW
          _ ≤ (1 + (1 / 4 : Rational)) * (gap / 2) + (1 + (1 / 4 : Rational)⁻¹) * (4 * e0) :=
              add_le_add_direct
                (mul_le_mul_of_nonneg_left_direct hSmall (by decide +kernel))
                (mul_le_mul_of_nonneg_left_direct hC (by decide +kernel))
          _ ≤ 7 * gap / 8 := h14
      calc normSq (x.approx e he) ≤ 7 * gap / 8 := hStep
      _ = 7 * gap / 8 + 0 := by ring1
      _ ≤ 7 * gap / 8 + tol := add_le_add_direct (le_refl _) hTol.le
    have hLt : 7 * gap / 8 < gap := by
      rw [div_eq_mul_inv_direct]
      calc 7 * gap * (8 : Rational)⁻¹ = (7 * (8 : Rational)⁻¹) * gap := by ring1
      _ < 1 * gap := mul_lt_mul_of_pos_right_direct (by decide +kernel) hGap
      _ = gap := by ring1
    exact false_of_normSqLe_and_normSqGe hLt hLe hGe
  else
    refine PSum.inr (hDich fun hz => hSmall ?_)
    have hZ := hz e0 he0
    change normSq (x.approx e0 he0 - 0) ≤ 32 * e0 at hZ
    rw [canonical_sub_zero] at hZ
    have h32 : 32 * e0 ≤ gap / 2 := by
      change 32 * (gap / 128) ≤ gap / 2
      rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
      have hC : (32 : Rational) * (128 : Rational)⁻¹ ≤ (2 : Rational)⁻¹ := by decide +kernel
      calc 32 * (gap * (128 : Rational)⁻¹) = (32 * (128 : Rational)⁻¹) * gap := by ring1
      _ ≤ (2 : Rational)⁻¹ * gap := mul_le_mul_of_nonneg_right_direct hC hGap.le
      _ = gap * (2 : Rational)⁻¹ := by ring1
    exact hZ.trans h32

/-- Weighted parallelogram bound on `NormSqLe`:
`|x + y|² ≤ (1 + t) A + (1 + t⁻¹) B` for `0 < t`. -/
theorem NormSqLe.add_weighted {x y : BallValue} {A B t : Rational} (ht : 0 < t)
    (hx : NormSqLe x A) (hy : NormSqLe y B) :
    NormSqLe (BallValue.add x y) ((1 + t) * A + (1 + t⁻¹) * B) := by
  intro tol hTol
  let c1 := 1 + t
  let c2 := 1 + t⁻¹
  have hc1Pos : 0 < c1 := by
    calc (0 : Rational) < 1 := by decide +kernel
    _ = 1 + 0 := by ring1
    _ ≤ 1 + t := add_le_add_direct (le_refl _) ht.le
  have hc2Pos : 0 < c2 := by
    calc (0 : Rational) < 1 := by decide +kernel
    _ = 1 + 0 := by ring1
    _ ≤ 1 + t⁻¹ := add_le_add_direct (le_refl _) (inv_pos_direct ht).le
  obtain ⟨δx, hδx, hX⟩ := hx (tol / (2 * c1)) (div_pos_direct hTol (mul_pos_direct (by decide +kernel) hc1Pos))
  obtain ⟨δy, hδy, hY⟩ := hy (tol / (2 * c2)) (div_pos_direct hTol (mul_pos_direct (by decide +kernel) hc2Pos))
  let δ := 4 * min δx δy
  refine ⟨δ, mul_pos_direct (by decide +kernel) (rat_lt_min hδx hδy), fun e he hle => ?_⟩
  have he4 : 0 < e / 4 := div_pos_direct he (by decide +kernel)
  have hleMin : e / 4 ≤ min δx δy := (div_le_iff_pos (by decide +kernel : (0 : Rational) < 4)).mpr (by
    calc e ≤ 4 * min δx δy := hle
    _ = min δx δy * 4 := by ring1)
  have hS1 : c1 * (tol / (2 * c1)) = tol / 2 := mul_div_left_cancel (by decide +kernel) hc1Pos.ne'
  have hS2 : c2 * (tol / (2 * c2)) = tol / 2 := mul_div_left_cancel (by decide +kernel) hc2Pos.ne'
  calc
    normSq ((BallValue.add x y).approx e he)
        ≤ c1 * normSq (x.approx (e / 4) he4) + c2 * normSq (y.approx (e / 4) he4) :=
          normSq_add_le_weighted _ _ ht
    _ ≤ c1 * (A + tol / (2 * c1)) + c2 * (B + tol / (2 * c2)) :=
        add_le_add_direct
          (mul_le_mul_of_nonneg_left_direct (hX _ he4 (hleMin.trans (rat_min_le_left _ _))) hc1Pos.le)
          (mul_le_mul_of_nonneg_left_direct (hY _ he4 (hleMin.trans (rat_min_le_right _ _))) hc2Pos.le)
    _ = c1 * A + c2 * B + (c1 * (tol / (2 * c1)) + c2 * (tol / (2 * c2))) := by ring1
    _ = c1 * A + c2 * B + (tol / 2 + tol / 2) := by rw [hS1, hS2]
    _ = (1 + t) * A + (1 + t⁻¹) * B + tol := by rw [half_add_half]

/-- Sharp Cauchy–Schwarz bound on `ringEval.sumFin`:
if every term satisfies `NormSqLe (f i) B`, their sum satisfies `NormSqLe _ (m^2 * B)`. -/
theorem NormSqLe.sumFin {B : Rational} (hB : 0 ≤ B) :
    {m : Nat} → {f : Fin m → BallValue} → (∀ i, NormSqLe (f i) B) →
    NormSqLe (ringEval.sumFin f) (((m : Nat) : Rational) ^ 2 * B)
  | 0, _, _ => by
      have h0 : ((0 : Nat) : Rational) ^ 2 * B = 0 := by rw [Nat.cast_zero]; ring1
      rw [h0]; exact NormSqLe.zero
  | 1, f, hf => by
      have h1 : ((1 : Nat) : Rational) ^ 2 * B = B := by rw [Nat.cast_one]; ring1
      rw [h1]
      have hEq : ApproxEq (f 0) (ringEval.sumFin f) := approxEq_symm (ringEval.add_zero (f 0))
      exact NormSqLe.congr hEq (hf 0)
  | m + 2, f, hf => by
      have ih := NormSqLe.sumFin hB (m := m + 1) (f := fun k => f k.succ) (fun k => hf k.succ)
      let t : Rational := ((m + 1 : Nat) : Rational)
      have htPos : 0 < t := natCast_pos_direct (Nat.succ_pos m)
      have hStep := NormSqLe.add_weighted htPos (hf 0) ih
      have hCastSucc : ((m + 2 : Nat) : Rational) = t + 1 := by
        have h := Purelib.Algebra.NatCast.add (R := Rational) (m + 1) 1
        rw [Nat.cast_one] at h; exact h
      have hId : (1 + t) * B + (1 + t⁻¹) * (t ^ 2 * B) = ((m + 2 : Nat) : Rational) ^ 2 * B := by
        rw [hCastSucc]
        have hTInv : t⁻¹ * t ^ 2 = t := by
          rw [pow_two, ← _root_.mul_assoc, _root_.mul_comm t⁻¹ t, mul_inv_cancel t htPos.ne', _root_.one_mul]
        calc (1 + t) * B + (1 + t⁻¹) * (t ^ 2 * B) = (1 + t) * B + t ^ 2 * B + (t⁻¹ * t ^ 2) * B := by ring1
        _ = (1 + t) * B + t ^ 2 * B + t * B := by rw [hTInv]
        _ = (t + 1) ^ 2 * B := by ring1
      rw [hId] at hStep
      exact hStep

/-- `x - x ≈ 0`. -/
theorem sub_self (x : BallValue) : ApproxEq (sub x x) zero :=
  approxEq_trans (add_comm x (neg x)) (neg_add_cancel x)

/-- `x - 0 ≈ x`. -/
theorem sub_zero (x : BallValue) : ApproxEq (sub x zero) x := by
  have hNeg0 : ApproxEq (neg zero) zero := by
    have h := approxEq_symm (ofGaussian_neg 0)
    have h0 : (-0 : Canonical) = 0 := by
      apply Canonical.ext <;>
        simp only [Gaussian.Basic.neg_re, Gaussian.Basic.neg_im,
          Gaussian.Basic.zero_re, Gaussian.Basic.zero_im] <;> ring1
    rwa [h0] at h
  exact approxEq_trans (add_congr (approxEq_refl x) hNeg0) (ringEval.add_zero x)

/-- `-(a - b) ≈ b - a`. -/
theorem neg_sub (a b : BallValue) : ApproxEq (neg (sub a b)) (sub b a) :=
  approxEq_trans (ringEval.neg_add a (neg b))
    (approxEq_trans (add_congr (approxEq_refl (neg a)) (ringEval.neg_neg b)) (add_comm (neg a) b))

private def geomSum (w : BallValue) (k : Nat) : BallValue :=
  ringEval.sumFin (fun i : Fin k => pow w i.val)

private theorem one_sub_mul_geomSum (w : BallValue) : (k : Nat) →
    ApproxEq (mul (sub one w) (geomSum w k)) (sub one (pow w k))
  | 0 => approxEq_trans (ringEval.mul_zero _) (approxEq_symm (sub_self one))
  | k + 1 => by
      have ih := one_sub_mul_geomSum w k
      have hGeom : ApproxEq (geomSum w (k + 1)) (add one (mul w (geomSum w k))) := by
        change ApproxEq (add (pow w 0) (ringEval.sumFin fun i : Fin k => pow w (i.val + 1)))
          (add one (mul w (ringEval.sumFin fun i : Fin k => pow w i.val)))
        exact add_congr (approxEq_refl one)
          (approxEq_trans (ringEval.sumFin_congr fun i => mul_comm (pow w i.val) w)
            (ringEval.sumFin_mul_left w _))
      have s1 := approxEq_trans (mul_congr (approxEq_refl _) hGeom) (left_distrib (sub one w) one _)
      have s2 := add_congr (ringEval.mul_one (sub one w))
        (approxEq_trans (approxEq_symm (mul_assoc (sub one w) w (geomSum w k)))
          (approxEq_trans (mul_congr (mul_comm (sub one w) w) (approxEq_refl _))
            (approxEq_trans (mul_assoc w (sub one w) (geomSum w k))
              (mul_congr (approxEq_refl w) ih))))
      have s3 : ApproxEq (add (sub one w) (mul w (sub one (pow w k)))) (sub one (pow w (k + 1))) := by
        have hDist := approxEq_trans (left_distrib w one (neg (pow w k)))
          (add_congr (ringEval.mul_one w) (ringEval.mul_neg w (pow w k)))
        have hStep := approxEq_trans (add_congr (approxEq_refl (sub one w)) hDist)
          (approxEq_trans (add_assoc one (neg w) (add w (neg (mul w (pow w k)))))
            (add_congr (approxEq_refl one)
              (approxEq_trans (approxEq_symm (add_assoc (neg w) w (neg (mul w (pow w k)))))
                (approxEq_trans (add_congr (neg_add_cancel w) (approxEq_refl _))
                  (zero_add (neg (mul w (pow w k))))))))
        exact approxEq_trans hStep (add_congr (approxEq_refl one) (neg_congr (mul_comm w (pow w k))))
      exact approxEq_trans s1 (approxEq_trans s2 s3)

private theorem two_mul_tri (n : Nat) : 2 * ((n * (n - 1)) / 2) = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      cases n with
      | zero => rfl
      | succ k =>
          have hStep : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring1
          have hDiv : ((k + 1) * k + 2 * (k + 1)) / 2 = ((k + 1) * k) / 2 + (k + 1) :=
            Nat.add_mul_div_left ((k + 1) * k) (k + 1) (by decide : 0 < 2)
          change 2 * (((k + 2) * (k + 1)) / 2) = (k + 2) * (k + 1)
          rw [hStep, hDiv]
          have ih' : 2 * (((k + 1) * k) / 2) = (k + 1) * k := ih
          calc 2 * (((k + 1) * k) / 2 + (k + 1)) = 2 * (((k + 1) * k) / 2) + 2 * (k + 1) := by ring1
          _ = (k + 1) * k + 2 * (k + 1) := by rw [ih']

private theorem geomSum_sum_normSqLe {w : BallValue} (hLe1 : NormSqLe w 1) :
    ∀ m : Nat, NormSqLe (ringEval.sumFin fun k : Fin m => geomSum w k.val)
      ((((m * (m - 1)) / 2 : Nat) : Rational) ^ 2) := by
  intro m
  induction m with
  | zero =>
      change NormSqLe zero (((0 : Nat) : Rational) ^ 2)
      rw [Nat.cast_zero]; have hz : (0 : Rational) ^ 2 = 0 := by ring1
      rw [hz]; exact NormSqLe.zero
  | succ m ih =>
      have hSnoc : ∀ {N : Nat} (g : Fin (N + 1) → BallValue),
          ApproxEq (add (ringEval.sumFin fun k : Fin N => g k.castSucc) (g ⟨N, Nat.lt_succ_self N⟩))
            (ringEval.sumFin g) := by
        intro N; induction N with
        | zero =>
            intro g
            change ApproxEq (add zero (g ⟨0, Nat.lt_succ_self 0⟩)) (add (g 0) zero)
            exact approxEq_trans (zero_add _) (approxEq_symm (ringEval.add_zero _))
        | succ N ihN =>
            intro g
            change ApproxEq
              (add (add (g 0) (ringEval.sumFin fun k : Fin N => g k.succ.castSucc))
                (g ⟨N + 1, Nat.lt_succ_self (N + 1)⟩))
              (add (g 0) (ringEval.sumFin fun k : Fin (N + 1) => g k.succ))
            exact approxEq_trans (add_assoc _ _ _) (add_congr (approxEq_refl _) (ihN (fun k => g k.succ)))
      have hLast := hSnoc (fun k : Fin (m + 1) => geomSum w k.val)
      have hGeomLe : NormSqLe (geomSum w m) (((m : Nat) : Rational) ^ 2) := by
        have h := NormSqLe.sumFin (by decide +kernel : (0 : Rational) ≤ 1) (m := m) (f := fun i : Fin m => pow w i.val)
          (fun i => by have hp := NormSqLe.pow (by decide +kernel : (0 : Rational) ≤ 1) hLe1 i.val; rwa [one_pow] at hp)
        rwa [_root_.mul_one] at h
      cases m with
      | zero =>
          have h0 : (((1 * 0) / 2 : Nat) : Rational) ^ 2 = 0 := by rw [Nat.cast_zero]; ring1
          rw [h0]
          exact NormSqLe.congr (approxEq_trans (approxEq_symm (zero_add zero)) hLast) NormSqLe.zero
      | succ m =>
          cases m with
          | zero =>
              have h1 : (((2 * 1) / 2 : Nat) : Rational) ^ 2 = 1 := by
                change ((1 : Nat) : Rational) ^ 2 = 1; rw [Nat.cast_one]; ring1
              rw [h1]
              have hPrevZ : ApproxEq (ringEval.sumFin fun k : Fin 1 => geomSum w k.val) zero := zero_add zero
              have hEq1 : ApproxEq (geomSum w 1) (ringEval.sumFin fun k : Fin 2 => geomSum w k.val) :=
                approxEq_trans (approxEq_symm (zero_add _))
                  (approxEq_trans (add_congr (approxEq_symm hPrevZ) (approxEq_refl _)) hLast)
              have hG1 : NormSqLe (geomSum w 1) 1 := by
                have h := hGeomLe; rw [Nat.cast_one] at h
                have h1' : (1 : Rational) ^ 2 = 1 := by ring1
                rwa [h1'] at h
              exact NormSqLe.congr hEq1 hG1
          | succ m =>
              let n1 : Nat := ((m + 2) * (m + 1)) / 2
              let n2 : Nat := m + 2
              have h1 : 2 * n1 = (m + 2) * (m + 1) := two_mul_tri (m + 2)
              have hNext : 2 * (((m + 3) * (m + 2)) / 2) = (m + 3) * (m + 2) := two_mul_tri (m + 3)
              have hSumNat : n1 + n2 = ((m + 3) * (m + 2)) / 2 := by
                have h2 : 2 * (n1 + n2) = (m + 3) * (m + 2) := by
                  calc 2 * (n1 + n2) = 2 * n1 + 2 * (m + 2) := by ring1
                  _ = (m + 2) * (m + 1) + 2 * (m + 2) := by rw [h1]
                  _ = (m + 3) * (m + 2) := by ring1
                exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (h2.trans hNext.symm)
              have hN1Pos : 0 < n1 := by
                have hGe2 : 2 * 1 ≤ 2 * n1 := by
                  rw [h1]; exact Nat.mul_le_mul (Nat.le_add_left 2 m) (Nat.le_add_left 1 m)
                exact Nat.le_of_mul_le_mul_left hGe2 (by decide : 0 < 2)
              let r1 : Rational := (n1 : Rational)
              let r2 : Rational := (n2 : Rational)
              have hr1Pos : 0 < r1 := natCast_pos_direct hN1Pos
              have hr2Pos : 0 < r2 := natCast_pos_direct (Nat.succ_pos _)
              let t : Rational := r2 / r1
              have htPos : 0 < t := div_pos_direct hr2Pos hr1Pos
              have hW := NormSqLe.add_weighted htPos ih hGeomLe
              have hBoundEq : (1 + t) * r1 ^ 2 + (1 + t⁻¹) * r2 ^ 2 = (r1 + r2) ^ 2 := by
                have hT1 : t * r1 ^ 2 = r1 * r2 := by
                  change (r2 / r1) * r1 ^ 2 = r1 * r2
                  rw [pow_two, ← _root_.mul_assoc, div_mul_cancel_of_ne r2 r1 hr1Pos.ne', _root_.mul_comm]
                have hInvT : t⁻¹ = r1 / r2 := by
                  have hProd : t * (r1 / r2) = 1 := by
                    change (r2 / r1) * (r1 / r2) = 1
                    rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
                    calc r2 * r1⁻¹ * (r1 * r2⁻¹) = (r1 * r1⁻¹) * (r2 * r2⁻¹) := by ring1
                    _ = 1 * 1 := by rw [mul_inv_cancel r1 hr1Pos.ne', mul_inv_cancel r2 hr2Pos.ne']
                    _ = 1 := by ring1
                  have hL := mul_inv_cancel t htPos.ne'
                  have hEq := congrArg (fun u => t⁻¹ * u) (hL.trans hProd.symm)
                  have hLL : t⁻¹ * (t * t⁻¹) = t⁻¹ := by
                    calc t⁻¹ * (t * t⁻¹) = (t * t⁻¹) * t⁻¹ := by ring1
                    _ = 1 * t⁻¹ := by rw [hL]
                    _ = t⁻¹ := by ring1
                  have hRR : t⁻¹ * (t * (r1 / r2)) = r1 / r2 := by
                    calc t⁻¹ * (t * (r1 / r2)) = (t * t⁻¹) * (r1 / r2) := by ring1
                    _ = 1 * (r1 / r2) := by rw [hL]
                    _ = r1 / r2 := by ring1
                  exact hLL.symm.trans (hEq.trans hRR)
                have hT2 : t⁻¹ * r2 ^ 2 = r1 * r2 := by
                  rw [hInvT, pow_two, ← _root_.mul_assoc, div_mul_cancel_of_ne r1 r2 hr2Pos.ne']
                calc (1 + t) * r1 ^ 2 + (1 + t⁻¹) * r2 ^ 2 = r1 ^ 2 + t * r1 ^ 2 + r2 ^ 2 + t⁻¹ * r2 ^ 2 := by ring1
                _ = r1 ^ 2 + r1 * r2 + r2 ^ 2 + r1 * r2 := by rw [hT1, hT2]
                _ = (r1 + r2) ^ 2 := by ring1
              have hCastSum : r1 + r2 = ((((m + 3) * (m + 2)) / 2 : Nat) : Rational) := by
                rw [← hSumNat]; exact (Purelib.Algebra.NatCast.add (R := Rational) n1 n2).symm
              have hFinal : NormSqLe (add (ringEval.sumFin fun k : Fin (m + 2) => geomSum w k.val) (geomSum w (m + 2)))
                  (((((m + 3) * (m + 2)) / 2 : Nat) : Rational) ^ 2) := by
                rw [← hCastSum, ← hBoundEq]; exact hW
              exact NormSqLe.congr hLast hFinal

/-- Squared norm of a natural number embedded in `Canonical`. -/
theorem natCast_normSq (k : Nat) : normSq ((k : Nat) : Canonical) = ((k : Nat) : Rational) ^ 2 := by
  have hRe : (((k : Nat) : Canonical).re) = ((k : Nat) : Rational) := by
    induction k with
    | zero => rfl
    | succ m ih =>
        rw [Purelib.Algebra.NatCast.add (R := Canonical) m 1, Purelib.Algebra.NatCast.add (R := Rational) m 1,
          Nat.cast_one, Nat.cast_one]
        change (((m : Nat) : Canonical).re + 1) = ((m : Nat) : Rational) + 1; rw [ih]
  have hIm : (((k : Nat) : Canonical).im) = 0 := by
    clear hRe
    induction k with
    | zero => rfl
    | succ m ih =>
        rw [Purelib.Algebra.NatCast.add (R := Canonical) m 1, Nat.cast_one]
        change (((m : Nat) : Canonical).im + 0) = 0; rw [ih, add_zero]
  change (((k : Nat) : Canonical).re) ^ 2 + (((k : Nat) : Canonical).im) ^ 2 = _
  rw [hRe, hIm]; ring1

/-- Algebraic root-of-unity separation lemma:
for any `d ≥ 2`, if `w ^ d ≈ 1` and `¬ (w ≈ 1)`, then `NormSqGe (sub w one) (4 / (d - 1)^2)`. -/
theorem root_of_unity_sep {d : Nat} (hd : 2 ≤ d) {w : BallValue}
    (hPow : ApproxEq (pow w d) one) (hNe : ¬ ApproxEq w one) :
    NormSqGe (sub w one) (4 / (((d - 1 : Nat) : Rational) ^ 2)) := by
  have hd1 : 1 ≤ d := Nat.le_trans (by decide : 1 ≤ 2) hd
  have hLe1 : NormSqLe w 1 := by
    have h1 := normSqLe_of_pow_le hd1 (by decide +kernel : (0 : Rational) ≤ 1)
      (NormSqLe.congr (approxEq_symm hPow) NormSqLe.one)
    have hMax : max (1 : Rational) 1 = 1 := rat_max_eq_left (le_refl _)
    rwa [hMax] at h1
  have hGeomZero : IsZero (geomSum w d) := by
    have h1SubNz : ¬ IsZero (sub one w) := fun hz => hNe (approxEq_symm (ringEval.eqv_of_sub_zero hz))
    have hProdZero : IsZero (mul (sub one w) (geomSum w d)) :=
      approxEq_trans (one_sub_mul_geomSum w d)
        (approxEq_trans (sub_congr (approxEq_refl one) hPow) (sub_self one))
    exact zero_of_mul_zero_of_ne_zero h1SubNz hProdZero
  let S : BallValue := ringEval.sumFin (fun k : Fin d => geomSum w k.val)
  have hProdD : ApproxEq (mul (sub one w) S) (ofGaussian ((d : Nat) : Canonical)) := by
    have h1 : ApproxEq (mul (sub one w) S) (ringEval.sumFin fun k : Fin d => sub one (pow w k.val)) :=
      approxEq_trans (approxEq_symm (ringEval.sumFin_mul_left (sub one w) _))
        (ringEval.sumFin_congr fun k => one_sub_mul_geomSum w k.val)
    have hSplit : ∀ {m : Nat} (f g : Fin m → BallValue),
        ApproxEq (ringEval.sumFin fun k : Fin m => sub (f k) (g k))
          (sub (ringEval.sumFin f) (ringEval.sumFin g)) := by
      intro m; induction m with
      | zero => intro _ _; exact approxEq_symm (sub_self zero)
      | succ m ih =>
          intro f g
          change ApproxEq (add (sub (f 0) (g 0)) (ringEval.sumFin fun k : Fin m => sub (f k.succ) (g k.succ)))
            (sub (add (f 0) (ringEval.sumFin fun k => f k.succ)) (add (g 0) (ringEval.sumFin fun k => g k.succ)))
          have s1 := add_congr (approxEq_refl (sub (f 0) (g 0))) (ih (fun k => f k.succ) (fun k => g k.succ))
          have rearr : ∀ a b c d : BallValue,
              ApproxEq (add (sub a b) (sub c d)) (sub (add a c) (add b d)) := by
            intro a b c d
            have r1 := add_assoc a (neg b) (add c (neg d))
            have r2 : ApproxEq (add (neg b) (add c (neg d))) (add c (add (neg b) (neg d))) :=
              approxEq_trans (approxEq_symm (add_assoc (neg b) c (neg d)))
                (approxEq_trans (add_congr (add_comm (neg b) c) (approxEq_refl _))
                  (add_assoc c (neg b) (neg d)))
            have r3 := approxEq_trans r1 (approxEq_trans (add_congr (approxEq_refl a) r2)
              (approxEq_symm (add_assoc a c (add (neg b) (neg d)))))
            exact approxEq_trans r3 (add_congr (approxEq_refl _) (approxEq_symm (ringEval.neg_add b d)))
          exact approxEq_trans s1 (rearr _ _ _ _)
    have hSumOne : ∀ m : Nat, ApproxEq (ringEval.sumFin fun _ : Fin m => one) (ofGaussian ((m : Nat) : Canonical)) := by
      intro m; induction m with
      | zero =>
          change ApproxEq (ofGaussian 0) (ofGaussian ((0 : Nat) : Canonical))
          rw [Nat.cast_zero]; exact approxEq_refl _
      | succ m ih =>
          change ApproxEq (add one (ringEval.sumFin fun _ : Fin m => one)) (ofGaussian ((m + 1 : Nat) : Canonical))
          have hCast : ((m + 1 : Nat) : Canonical) = 1 + ((m : Nat) : Canonical) := by
            have h := Purelib.Algebra.NatCast.add (R := Canonical) m 1
            rw [Nat.cast_one] at h; rw [h, _root_.add_comm]
          rw [hCast]
          exact approxEq_trans (add_congr (approxEq_refl one) ih) (approxEq_symm (ofGaussian_add 1 _))
    exact approxEq_trans h1 (approxEq_trans (hSplit (fun _ : Fin d => one) (fun k : Fin d => pow w k.val))
      (approxEq_trans (sub_congr (hSumOne d) hGeomZero) (sub_zero _)))
  let M : Rational := ((((d * (d - 1)) / 2 : Nat) : Rational) ^ 2)
  have hMVal : M = (((d : Nat) : Rational) * (((d - 1 : Nat) : Rational)) / 2) ^ 2 := by
    have h1 : 2 * ((d * (d - 1)) / 2) = d * (d - 1) := two_mul_tri d
    have hCast : (2 : Rational) * (((d * (d - 1)) / 2 : Nat) : Rational) =
        ((d : Nat) : Rational) * ((d - 1 : Nat) : Rational) := by
      have hL := Purelib.Algebra.NatCast.mul (R := Rational) 2 ((d * (d - 1)) / 2)
      have hR := Purelib.Algebra.NatCast.mul (R := Rational) d (d - 1)
      have h2 : ((2 : Nat) : Rational) = 2 := by decide +kernel
      rw [← h2, ← hL, h1, hR]
    have hDiv : (((d * (d - 1)) / 2 : Nat) : Rational) =
        ((d : Nat) : Rational) * ((d - 1 : Nat) : Rational) / 2 := by
      rw [← hCast, _root_.mul_comm (2 : Rational), div_eq_mul_inv_direct, _root_.mul_assoc,
        mul_inv_cancel 2 (by decide +kernel), _root_.mul_one]
    change (((d * (d - 1)) / 2 : Nat) : Rational) ^ 2 = _
    rw [hDiv]
  have hdPos : 0 < ((d : Nat) : Rational) := natCast_pos_direct (Nat.lt_of_lt_of_le (by decide : 0 < 2) hd)
  have hd1Pos : 0 < ((d - 1 : Nat) : Rational) := natCast_pos_direct (Nat.sub_pos_of_lt hd)
  have hMPos : 0 < M := by
    rw [hMVal, pow_two]
    have hPos := div_pos_direct (mul_pos_direct hdPos hd1Pos) (by decide +kernel : (0 : Rational) < 2)
    exact mul_pos_direct hPos hPos
  have hGap := normSqGe_of_mul_eqv_ofGaussian hProdD (geomSum_sum_normSqLe hLe1 d) hMPos
  have hNormD : normSq ((d : Nat) : Canonical) = ((d : Nat) : Rational) ^ 2 := natCast_normSq d
  have hRatioEq : normSq ((d : Nat) : Canonical) / M = 4 / (((d - 1 : Nat) : Rational) ^ 2) := by
    rw [hNormD, hMVal]
    let rd : Rational := ((d : Nat) : Rational)
    let rd1 : Rational := ((d - 1 : Nat) : Rational)
    have hDenPos : 0 < (rd * rd1 / 2) ^ 2 := by rw [← hMVal]; exact hMPos
    have hRd1SqPos : 0 < rd1 ^ 2 := by rw [pow_two]; exact mul_pos_direct hd1Pos hd1Pos
    have hCross : rd ^ 2 * rd1 ^ 2 = 4 * (rd * rd1 / 2) ^ 2 := by
      rw [div_eq_mul_inv_direct]
      have h44 : (4 : Rational) * ((2 : Rational)⁻¹ * (2 : Rational)⁻¹) = 1 := by decide +kernel
      calc rd ^ 2 * rd1 ^ 2 = 1 * (rd ^ 2 * rd1 ^ 2) := by ring1
      _ = (4 * ((2 : Rational)⁻¹ * (2 : Rational)⁻¹)) * (rd ^ 2 * rd1 ^ 2) := by rw [h44]
      _ = 4 * (rd * rd1 * (2 : Rational)⁻¹) ^ 2 := by ring1
    have hMul : (rd ^ 2 / (rd * rd1 / 2) ^ 2) * (rd1 ^ 2 * (rd * rd1 / 2) ^ 2) =
        (4 / rd1 ^ 2) * (rd1 ^ 2 * (rd * rd1 / 2) ^ 2) := by
      calc
        (rd ^ 2 / (rd * rd1 / 2) ^ 2) * (rd1 ^ 2 * (rd * rd1 / 2) ^ 2)
            = ((rd ^ 2 / (rd * rd1 / 2) ^ 2) * (rd * rd1 / 2) ^ 2) * rd1 ^ 2 := by ring1
        _ = rd ^ 2 * rd1 ^ 2 := by rw [div_mul_cancel_of_ne _ _ hDenPos.ne']
        _ = 4 * (rd * rd1 / 2) ^ 2 := hCross
        _ = ((4 / rd1 ^ 2) * rd1 ^ 2) * (rd * rd1 / 2) ^ 2 := by
            rw [div_mul_cancel_of_ne 4 (rd1 ^ 2) hRd1SqPos.ne']
        _ = (4 / rd1 ^ 2) * (rd1 ^ 2 * (rd * rd1 / 2) ^ 2) := by ring1
    have hProdNe : rd1 ^ 2 * (rd * rd1 / 2) ^ 2 ≠ 0 := (mul_pos_direct hRd1SqPos hDenPos).ne'
    have hCancel := congrArg (fun u => u * (rd1 ^ 2 * (rd * rd1 / 2) ^ 2)⁻¹) hMul
    rw [_root_.mul_assoc, mul_inv_cancel _ hProdNe, _root_.mul_one,
      _root_.mul_assoc, mul_inv_cancel _ hProdNe, _root_.mul_one] at hCancel
    exact hCancel
  rw [hRatioEq] at hGap
  have hGeNeg : NormSqGe (neg (sub one w)) (4 / (((d - 1 : Nat) : Rational) ^ 2)) := by
    intro tol hTol
    obtain ⟨δ, hδ, hB⟩ := hGap tol hTol
    exact ⟨δ, hδ, fun e he hle => by
      change _ ≤ normSq (-(sub one w).approx e he) + tol
      rw [normSq_neg]; exact hB e he hle⟩
  exact NormSqGe.congr (neg_sub one w) hGeNeg

/-! ## Shared algebraic subtraction and Gaussian embedding norm bounds -/

/-- Left distributivity of multiplication over subtraction on `BallValue`. -/
theorem mul_sub (a b c : BallValue) : ApproxEq (mul a (sub b c)) (sub (mul a b) (mul a c)) :=
  approxEq_trans (ringEval.arithmetic.left_distrib a b (neg c))
    (add_congr (approxEq_refl _) (ringEval.mul_neg a c))

/-- Right distributivity of multiplication over subtraction on `BallValue`. -/
theorem sub_mul (a b c : BallValue) : ApproxEq (mul (sub a b) c) (sub (mul a c) (mul b c)) :=
  approxEq_trans (mul_comm (sub a b) c)
    (approxEq_trans (mul_sub c a b) (sub_congr (mul_comm c a) (mul_comm c b)))

/-- Bilinear product difference identity `(a2 - a1) * b2 + a1 * (b2 - b1) ≈ a2 * b2 - a1 * b1`. -/
theorem mul_sub_mul (a1 a2 b1 b2 : BallValue) :
    ApproxEq (add (mul (sub a2 a1) b2) (mul a1 (sub b2 b1))) (sub (mul a2 b2) (mul a1 b1)) := by
  have s1 : ApproxEq (mul (sub a2 a1) b2) (sub (mul a2 b2) (mul a1 b2)) := sub_mul a2 a1 b2
  have s2 : ApproxEq (mul a1 (sub b2 b1)) (sub (mul a1 b2) (mul a1 b1)) := mul_sub a1 b2 b1
  have s3 : ApproxEq (add (sub (mul a2 b2) (mul a1 b2)) (sub (mul a1 b2) (mul a1 b1)))
      (sub (mul a2 b2) (mul a1 b1)) := by
    have t1 := add_assoc (mul a2 b2) (neg (mul a1 b2)) (add (mul a1 b2) (neg (mul a1 b1)))
    have t2 : ApproxEq (add (neg (mul a1 b2)) (add (mul a1 b2) (neg (mul a1 b1)))) (neg (mul a1 b1)) :=
      approxEq_trans (approxEq_symm (add_assoc _ _ _))
        (approxEq_trans (add_congr (neg_add_cancel _) (approxEq_refl _)) (zero_add _))
    exact approxEq_trans t1 (add_congr (approxEq_refl _) t2)
  exact approxEq_trans (add_congr s1 s2) s3

/-- Exact squared-norm upper bound for a constant Gaussian-rational `BallValue`. -/
theorem normSqLe_ofGaussian (c : Canonical) : NormSqLe (ofGaussian c) (normSq c) := by
  intro tol hTol
  refine ⟨1, by decide +kernel, fun _ _ _ => ?_⟩
  change normSq c ≤ normSq c + tol
  calc normSq c = normSq c + 0 := by ring1
  _ ≤ normSq c + tol := add_le_add_direct (le_refl _) hTol.le

/-- Exact squared-norm upper bound for the difference of two Gaussian-rational `BallValue`s. -/
theorem normSqLe_ofGaussian_sub (c1 c2 : Canonical) :
    NormSqLe (sub (ofGaussian c1) (ofGaussian c2)) (normSq (c1 - c2)) := by
  have hEq : ApproxEq (ofGaussian (c1 - c2)) (sub (ofGaussian c1) (ofGaussian c2)) := by
    rw [Purelib.Data.Gaussian.Basic.sub_eq_add_neg]
    exact approxEq_trans (ofGaussian_add c1 (-c2))
      (add_congr (approxEq_refl _) (ofGaussian_neg c2))
  exact NormSqLe.congr hEq (normSqLe_ofGaussian (c1 - c2))

end BallValue
end Purelib.Algebra.Radical
