module

import Purelib.Algebra.Galois.Correspondence
public import Purelib.Algebra.Galois.Criterion
public import Purelib.Algebra.Galois.CyclotomicRadical
public import Purelib.Algebra.Galois.ExplicitAlgebra
public import Purelib.Algebra.Galois.SplittingField
public import Purelib.Algebra.Radical.BallValue
public import Purelib.Algebra.Radical.Sufficiency
public import Purelib.Algebra.Radical.Syntax
public import Purelib.Data.Fin.Bijection.Derived
public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Rat.Fraction
public import Purelib.Polynomial.Dense.Basic
public import Purelib.Polynomial.Dense.Derivative
public import Purelib.Polynomial.Dense.GCD
import Purelib.Algebra.Field.ExplicitField
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.Galois.BallValue
import Purelib.Algebra.Galois.Factorizer
import Purelib.Algebra.Galois.Gaussian
import Purelib.Algebra.Galois.KummerDescent
import Purelib.Algebra.Galois.RadicalClosure
import Purelib.Algebra.Galois.RadicalNecessity
import Purelib.Algebra.Galois.TragerNorm
import Purelib.Algebra.Radical.Elimination
import Purelib.Approximation.Gaussian.Process.Sampling
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Division.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box
import Purelib.Polynomial.Dense.Gaussian.Coprime.Basic
import Purelib.Polynomial.Dense.Gaussian.GCD
import Purelib.Polynomial.Dense.Gaussian.Squarefree.Basic
import Purelib.Polynomial.Dense.Multiplication
import Purelib.Polynomial.Dense.RootBound
import Purelib.Polynomial.Winding.Box.Residual
import Purelib.RootIsolation.FTA.Squarefree.Basic
import Purelib.RootIsolation.FTA.Squarefree.Build
import Purelib.RootIsolation.Track.Approximation.Process
import Purelib.RootIsolation.Track.Approximation.Sampling
import Purelib.RootIsolation.Track.Basic
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Constructive Complex Conjugation on Galois Extensions of `ℚ`

Provides:
1. `ballConj`: complex conjugation on constructive `BallValue`, preserving `BallValue.ringEval`
   operations and rational polynomial evaluation.
2. `ballReal_pos_of_real_product_pos` and `real_sum_sq_five_zero`: real-part sign and vanishing
   lemmas for constructive `BallValue`s.
3. `fta_root_ballValue`: constructive Fundamental Theorem of Algebra root in `BallValue` for
   every squarefree rational polynomial of positive degree (via `BoxFTA.proveDegreeGtOne`).
4. `galois_complex_conjugation`: every finite Galois extension `(L, G)` over `ℚ` admits a
   constructive complex embedding `φ : L → BallValue` and an explicit Galois automorphism
   `σ_conj : Fin G.order` implementing complex conjugation `φ(σ_conj x) ≈ ballConj (φ x)`.
-/

public section

namespace Purelib.Algebra.Galois

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_succ sumFin_congr sumFin_add sumFin_ite_eq)
open Purelib.Algebra.Radical (BallValue RadicalFormula combineEnv)
open Purelib.Algebra.Radical.Sufficiency
open Purelib.Approximation.Gaussian.Process.Sampling (witnessAt witnessAt_later_close)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Approximation.Rational.Geometric.Search (firstQuarterBelow firstQuarterBelow_accurate)
open Purelib.Data.Fin.Bijection (Action derivedAt)
open Purelib.Data.Gaussian.Basic (Canonical conj conj_add conj_mul conj_conj)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg normSq_zero normSq_mul normSq_neg normSq_conj)
open Purelib.Data.Gaussian.Norm.Bounds (normSq_add_le_two)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Field (div_eq_mul_inv_direct div_mul_cancel_of_ne mul_inv_cancel)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
  (add_le_add_direct mul_nonneg_direct mul_pos_direct mul_le_mul_of_nonneg_left_direct
   mul_le_mul_of_nonneg_right_direct mul_le_mul_direct sq_nonneg_direct le_of_sub_nonneg_direct
   sub_nonneg_direct)
open Purelib.Data.Rat.Fraction.Order.Basic (lt_iff_zero_lt_sub)
open Purelib.Data.Rat.Fraction.Order.Field (div_le_iff_pos)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Derivative
  (derivative derivativeStep derivative_normalize)
open Purelib.Polynomial.Dense.GCD
  (gcd leftCoefficient rightCoefficient gcd_eval_identity gcd_isZero_false)
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (denseLipschitzBound denseLipschitzBound_pos)
open Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box (largeSquareBox)
open Purelib.Polynomial.Dense.Gaussian.Squarefree.Basic (SquarefreeCertificate)
open Purelib.Polynomial.Dense.RootBound.Extensionality (nodup_zeros_length_lt_degreeCount)
open Purelib.RootIsolation.FTA.Squarefree.Build.BoxFTA (proveDegreeGtOne)
open Purelib.RootIsolation.Track.Basic (WindingOneTrack)

/-! ## Section 1: Complex Conjugation and Real-Part Estimates on `BallValue` -/

private theorem rat_min_le_left_cc (a b : Rational) : min a b ≤ a :=
  Purelib.Data.Rat.Fraction.Order.Basic.min_le_left a b

private theorem rat_min_le_right_cc (a b : Rational) : min a b ≤ b :=
  Purelib.Data.Rat.Fraction.Order.Basic.min_le_right a b

private theorem rat_lt_min_cc {a b c : Rational} (ha : a < b) (hb : a < c) : a < min b c :=
  Purelib.Data.Rat.Fraction.Order.Basic.lt_min ha hb

private theorem rat_le_total_cc (a b : Rational) : a ≤ b ∨ b ≤ a :=
  Purelib.Data.Rat.Fraction.Order.Basic.le_total a b

private theorem conj_sub_cc (x y : Canonical) : conj (x - y) = conj x - conj y := by
  apply Canonical.ext
  · rfl
  · change -(x.im - y.im) = -x.im - (-y.im); ring1

/-- Complex conjugation on constructive `BallValue`s. -/
@[expose] def ballConj (z : BallValue) : BallValue where
  approx e he := conj (z.approx e he)
  cauchy e1 e2 h1 h2 := by
    rw [← conj_sub_cc, normSq_conj]
    exact z.cauchy e1 e2 h1 h2

/-- Conjugation preserves the uniform `BallValue.bound`. -/
theorem ballConj_bound (z : BallValue) : (ballConj z).bound = z.bound := by
  unfold BallValue.bound ballConj
  dsimp only
  rw [normSq_conj]

/-- Conjugation preserves `BallValue.mulScale`. -/
theorem ballConj_mulScale (x y : BallValue) :
    BallValue.mulScale (ballConj x) (ballConj y) = BallValue.mulScale x y := by
  unfold BallValue.mulScale
  rw [ballConj_bound, ballConj_bound]

/-- Conjugation preserves `BallValue.ofGaussian` pointwise. -/
theorem ballConj_ofGaussian (c : Canonical) :
    BallValue.ApproxEq (ballConj (BallValue.ofGaussian c)) (BallValue.ofGaussian (conj c)) :=
  BallValue.approxEq_refl _

/-- Conjugation fixes embedded rational numbers. -/
theorem ballConj_ofRat (q : Rational) :
    BallValue.ApproxEq (ballConj (BallValue.ofGaussian ⟨q, 0⟩)) (BallValue.ofGaussian ⟨q, 0⟩) := by
  have hC : conj ⟨q, 0⟩ = ⟨q, 0⟩ := by
    apply Canonical.ext
    · rfl
    · change -(0 : Rational) = 0; ring1
  rw [← hC]; exact ballConj_ofGaussian ⟨q, 0⟩

/-- Conjugation commutes with `BallValue.add`. -/
theorem ballConj_add (x y : BallValue) :
    BallValue.ApproxEq (ballConj (BallValue.add x y)) (BallValue.add (ballConj x) (ballConj y)) := by
  intro e he
  have hEq : (ballConj (BallValue.add x y)).approx e he =
      (BallValue.add (ballConj x) (ballConj y)).approx e he :=
    conj_add _ _
  rw [hEq, sub_self, normSq_zero]
  exact mul_nonneg_direct (by decide +kernel) he.le

/-- Conjugation commutes with `BallValue.neg`. -/
theorem ballConj_neg (x : BallValue) :
    BallValue.ApproxEq (ballConj (BallValue.neg x)) (BallValue.neg (ballConj x)) := by
  intro e he
  have hEq : (ballConj (BallValue.neg x)).approx e he = (BallValue.neg (ballConj x)).approx e he := by
    apply Canonical.ext
    · change -(x.approx e he).re = -(x.approx e he).re; rfl
    · change -(-(x.approx e he).im) = -(-(x.approx e he).im); rfl
  rw [hEq, sub_self, normSq_zero]
  exact mul_nonneg_direct (by decide +kernel) he.le

/-- Conjugation commutes with `BallValue.sub`. -/
theorem ballConj_sub (x y : BallValue) :
    BallValue.ApproxEq (ballConj (BallValue.sub x y)) (BallValue.sub (ballConj x) (ballConj y)) :=
  BallValue.approxEq_trans (ballConj_add x (BallValue.neg y))
    (BallValue.ringEval.equivalence.add_congr (BallValue.approxEq_refl _) (ballConj_neg y))

/-- Conjugation commutes with `BallValue.mul`. -/
theorem ballConj_mul (x y : BallValue) :
    BallValue.ApproxEq (ballConj (BallValue.mul x y)) (BallValue.mul (ballConj x) (ballConj y)) := by
  intro e he
  have hS := ballConj_mulScale x y
  have hEq : (ballConj (BallValue.mul x y)).approx e he =
      (BallValue.mul (ballConj x) (ballConj y)).approx e he := by
    have hD : min 1 (e / BallValue.mulScale x y) = min 1 (e / BallValue.mulScale (ballConj x) (ballConj y)) := by
      rw [hS]
    have hX := BallValue.approx_congr x
      (rat_lt_min_cc (by decide +kernel)
        (BallValue.div_pos_direct he (BallValue.mulScale_pos x y)))
      (rat_lt_min_cc (by decide +kernel)
        (BallValue.div_pos_direct he (BallValue.mulScale_pos (ballConj x) (ballConj y)))) hD
    have hY := BallValue.approx_congr y
      (rat_lt_min_cc (by decide +kernel)
        (BallValue.div_pos_direct he (BallValue.mulScale_pos x y)))
      (rat_lt_min_cc (by decide +kernel)
        (BallValue.div_pos_direct he (BallValue.mulScale_pos (ballConj x) (ballConj y)))) hD
    change conj (x.approx (min 1 (e / BallValue.mulScale x y)) _ *
        y.approx (min 1 (e / BallValue.mulScale x y)) _) =
      conj (x.approx (min 1 (e / BallValue.mulScale (ballConj x) (ballConj y))) _) *
        conj (y.approx (min 1 (e / BallValue.mulScale (ballConj x) (ballConj y))) _)
    rw [conj_mul, hX, hY]
  rw [hEq, sub_self, normSq_zero]
  exact mul_nonneg_direct (by decide +kernel) he.le

/-- Conjugation respects `BallValue.ApproxEq`. -/
theorem ballConj_congr {x y : BallValue} (h : BallValue.ApproxEq x y) :
    BallValue.ApproxEq (ballConj x) (ballConj y) := by
  intro e he
  change normSq (conj (x.approx e he) - conj (y.approx e he)) ≤ 32 * e
  rw [← conj_sub_cc, normSq_conj]
  exact h e he

/-- Conjugation is an involution on `BallValue`. -/
theorem ballConj_ballConj (x : BallValue) :
    BallValue.ApproxEq (ballConj (ballConj x)) x := by
  intro e he
  change normSq (conj (conj (x.approx e he)) - x.approx e he) ≤ 32 * e
  rw [conj_conj, sub_self, normSq_zero]
  exact mul_nonneg_direct (by decide +kernel) he.le

/-- Conjugation commutes with evaluating a rational polynomial `f ∈ ℚ[X]` in `BallValue`. -/
theorem ballConj_evalPolyInRingEval (f : DensePolynomial Rational) (z : BallValue) :
    BallValue.ApproxEq (ballConj (evalPolyInRingEval BallValue.ringEval f z))
      (evalPolyInRingEval BallValue.ringEval f (ballConj z)) := by
  have hGo : ∀ (cs : List Rational) (a1 a2 : BallValue),
      BallValue.ApproxEq (ballConj a1) a2 →
      BallValue.ApproxEq
        (ballConj (cs.foldl (fun acc c => BallValue.add (BallValue.mul acc z) (BallValue.ofGaussian ⟨c, 0⟩)) a1))
        (cs.foldl (fun acc c => BallValue.add (BallValue.mul acc (ballConj z)) (BallValue.ofGaussian ⟨c, 0⟩)) a2) := by
    intro cs
    induction cs with
    | nil => intro _ _ h; exact h
    | cons c rest ih =>
        intro a1 a2 hAcc
        apply ih
        exact BallValue.approxEq_trans (ballConj_add _ _)
          (BallValue.ringEval.equivalence.add_congr
            (BallValue.approxEq_trans (ballConj_mul a1 z)
              (BallValue.ringEval.equivalence.mul_congr hAcc (BallValue.approxEq_refl _)))
            (ballConj_ofRat c))
  exact hGo f.coeffs (BallValue.ofGaussian 0) (BallValue.ofGaussian 0) (ballConj_ofRat 0)

/-! ### Approximation-closeness helpers for `BallValue` operations -/

private theorem add_approx_close (x y : BallValue) {tol : Rational} (hTol : 0 < tol) :
    ∃ δ : Rational, 0 < δ ∧ ∀ (e : Rational) (he : 0 < e), e ≤ δ →
      normSq ((BallValue.add x y).approx e he - (x.approx e he + y.approx e he)) ≤ tol := by
  refine ⟨tol / 16, BallValue.div_pos_direct hTol (by decide +kernel), fun e he hle => ?_⟩
  have he4 : 0 < e / 4 := BallValue.div_pos_direct he (by decide +kernel)
  have hSplit : (BallValue.add x y).approx e he - (x.approx e he + y.approx e he) =
      (x.approx (e / 4) he4 - x.approx e he) + (y.approx (e / 4) he4 - y.approx e he) := by
    change (x.approx (e / 4) he4 + y.approx (e / 4) he4) - (x.approx e he + y.approx e he) = _
    ring1
  have hSum : e / 4 + e ≤ 2 * e := by
    have h4 : e / 4 ≤ e := (div_le_iff_pos (by decide +kernel : (0 : Rational) < 4)).mpr (by
      calc e = e * 1 := by ring1
        _ ≤ e * 4 := mul_le_mul_of_nonneg_left_direct (by decide +kernel) he.le)
    calc e / 4 + e ≤ e + e := add_le_add_direct h4 (le_refl _)
      _ = 2 * e := by ring1
  calc normSq ((BallValue.add x y).approx e he - (x.approx e he + y.approx e he))
      = normSq ((x.approx (e / 4) he4 - x.approx e he) + (y.approx (e / 4) he4 - y.approx e he)) := by rw [← hSplit]
    _ ≤ 2 * (normSq (x.approx (e / 4) he4 - x.approx e he) +
          normSq (y.approx (e / 4) he4 - y.approx e he)) := normSq_add_le_two _ _
    _ ≤ 2 * (2 * (e / 4 + e) + 2 * (e / 4 + e)) :=
        mul_le_mul_of_nonneg_left_direct
          (add_le_add_direct (x.cauchy (e / 4) e he4 he) (y.cauchy (e / 4) e he4 he)) (by decide +kernel)
    _ ≤ 2 * (2 * (2 * e) + 2 * (2 * e)) :=
        mul_le_mul_of_nonneg_left_direct
          (add_le_add_direct
            (mul_le_mul_of_nonneg_left_direct hSum (by decide +kernel))
            (mul_le_mul_of_nonneg_left_direct hSum (by decide +kernel))) (by decide +kernel)
    _ = 16 * e := by ring1
    _ ≤ 16 * (tol / 16) := mul_le_mul_of_nonneg_left_direct hle (by decide +kernel)
    _ = tol := by rw [mul_comm, div_mul_cancel_of_ne tol 16 (by decide +kernel)]

private theorem mul_approx_close (x y : BallValue) {tol : Rational} (hTol : 0 < tol) :
    ∃ δ : Rational, 0 < δ ∧ ∀ (e : Rational) (he : 0 < e), e ≤ δ →
      normSq ((BallValue.mul x y).approx e he - x.approx e he * y.approx e he) ≤ tol := by
  let B := x.bound + y.bound
  have hBPos : 0 < B := lt_of_lt_of_le x.bound_pos (by
    calc x.bound = x.bound + 0 := by ring1
      _ ≤ x.bound + y.bound := add_le_add_direct (le_refl _) y.bound_pos.le)
  let δ := min 1 (tol / (8 * B))
  have hδPos : 0 < δ := rat_lt_min_cc (by decide +kernel)
    (BallValue.div_pos_direct hTol (mul_pos_direct (by decide +kernel) hBPos))
  refine ⟨δ, hδPos, fun e he hle => ?_⟩
  have he1 : e ≤ 1 := le_trans hle (rat_min_le_left_cc _ _)
  let d := min 1 (e / BallValue.mulScale x y)
  have hdPos : 0 < d := rat_lt_min_cc (by decide +kernel)
    (BallValue.div_pos_direct he (BallValue.mulScale_pos x y))
  have hdLeE : d ≤ e := by
    have hSGe : (1 : Rational) ≤ BallValue.mulScale x y := BallValue.mulScale_ge_one x y
    have hDivLe : e / BallValue.mulScale x y ≤ e := (div_le_iff_pos (BallValue.mulScale_pos x y)).mpr (by
      calc e = e * 1 := by ring1
        _ ≤ e * BallValue.mulScale x y := mul_le_mul_of_nonneg_left_direct hSGe he.le)
    exact le_trans (rat_min_le_right_cc _ _) hDivLe
  have hSplit : (BallValue.mul x y).approx e he - x.approx e he * y.approx e he =
      (x.approx d hdPos - x.approx e he) * y.approx d hdPos +
        x.approx e he * (y.approx d hdPos - y.approx e he) := by
    change x.approx d hdPos * y.approx d hdPos - x.approx e he * y.approx e he = _
    ring1
  have hDE : d + e ≤ 2 * e := by
    calc d + e ≤ e + e := add_le_add_direct hdLeE (le_refl _)
      _ = 2 * e := by ring1
  have hT1 : normSq ((x.approx d hdPos - x.approx e he) * y.approx d hdPos) ≤ 4 * e * y.bound := by
    rw [normSq_mul]
    have h1 : normSq (x.approx d hdPos - x.approx e he) ≤ 4 * e :=
      le_trans (x.cauchy d e hdPos he) (by
        calc 2 * (d + e) ≤ 2 * (2 * e) := mul_le_mul_of_nonneg_left_direct hDE (by decide +kernel)
          _ = 4 * e := by ring1)
    exact mul_le_mul_direct h1 (y.normSq_approx_le_bound hdPos (rat_min_le_left_cc _ _))
      (normSq_nonneg _) (mul_nonneg_direct (by decide +kernel) he.le)
  have hT2 : normSq (x.approx e he * (y.approx d hdPos - y.approx e he)) ≤ x.bound * (4 * e) := by
    rw [normSq_mul]
    have h2 : normSq (y.approx d hdPos - y.approx e he) ≤ 4 * e :=
      le_trans (y.cauchy d e hdPos he) (by
        calc 2 * (d + e) ≤ 2 * (2 * e) := mul_le_mul_of_nonneg_left_direct hDE (by decide +kernel)
          _ = 4 * e := by ring1)
    exact mul_le_mul_direct (x.normSq_approx_le_bound he he1) h2 (normSq_nonneg _) x.bound_pos.le
  have hB8Ne : (8 : Rational) * B ≠ 0 := (mul_pos_direct (by decide +kernel) hBPos).ne'
  calc normSq ((BallValue.mul x y).approx e he - x.approx e he * y.approx e he)
      = normSq ((x.approx d hdPos - x.approx e he) * y.approx d hdPos +
          x.approx e he * (y.approx d hdPos - y.approx e he)) := by rw [← hSplit]
    _ ≤ 2 * (normSq ((x.approx d hdPos - x.approx e he) * y.approx d hdPos) +
          normSq (x.approx e he * (y.approx d hdPos - y.approx e he))) := normSq_add_le_two _ _
    _ ≤ 2 * (4 * e * y.bound + x.bound * (4 * e)) :=
        mul_le_mul_of_nonneg_left_direct (add_le_add_direct hT1 hT2) (by decide +kernel)
    _ = (8 * B) * e := by dsimp only [B]; ring1
    _ ≤ (8 * B) * (tol / (8 * B)) :=
        mul_le_mul_of_nonneg_left_direct (le_trans hle (rat_min_le_right_cc _ _))
          (mul_pos_direct (by decide +kernel) hBPos).le
    _ = tol := by rw [mul_comm, div_mul_cancel_of_ne tol (8 * B) hB8Ne]

/-- Map a rational polynomial `f ∈ ℚ[X]` to a Gaussian-rational polynomial `DensePolynomial Canonical`. -/
@[expose] def ratToGaussPoly (f : DensePolynomial Rational) : DensePolynomial Canonical :=
  ⟨f.coeffs.map fun q => ⟨q, 0⟩⟩

private theorem evalPolyInRingEval_approx_close (f : DensePolynomial Rational) (z : BallValue)
    {tol : Rational} (hTol : 0 < tol) :
    ∃ δ : Rational, 0 < δ ∧ ∀ (e : Rational) (he : 0 < e), e ≤ δ →
      normSq ((evalPolyInRingEval BallValue.ringEval f z).approx e he -
        (ratToGaussPoly f).eval (z.approx e he)) ≤ tol := by
  have hGo : ∀ (cs : List Rational) (accB : BallValue) (accFn : (e : Rational) → 0 < e → Canonical),
      (∀ (t : Rational), 0 < t → ∃ δ : Rational, 0 < δ ∧ ∀ (e : Rational) (he : 0 < e), e ≤ δ →
        normSq (accB.approx e he - accFn e he) ≤ t) →
      ∀ (t : Rational), 0 < t → ∃ δ : Rational, 0 < δ ∧ ∀ (e : Rational) (he : 0 < e), e ≤ δ →
        normSq ((cs.foldl (fun a c => BallValue.add (BallValue.mul a z)
          (BallValue.ofGaussian ⟨c, 0⟩)) accB).approx e he -
          (cs.map fun q => (⟨q, 0⟩ : Canonical)).foldl (fun a c => a * z.approx e he + c) (accFn e he)) ≤ t := by
    intro cs
    induction cs with
    | nil => intro _ _ hAcc t hT; exact hAcc t hT
    | cons c rest ih =>
        intro accB accFn hAcc t hT
        apply ih (BallValue.add (BallValue.mul accB z) (BallValue.ofGaussian ⟨c, 0⟩))
          (fun e he => accFn e he * z.approx e he + ⟨c, 0⟩) _ t hT
        intro s hS
        have hS9 : 0 < s / 9 := BallValue.div_pos_direct hS (by decide +kernel)
        obtain ⟨δ1, hδ1, hAdd⟩ := add_approx_close (BallValue.mul accB z) (BallValue.ofGaussian ⟨c, 0⟩) hS9
        obtain ⟨δ2, hδ2, hMul⟩ := mul_approx_close accB z hS9
        have hS9B : 0 < (s / 9) / z.bound := BallValue.div_pos_direct hS9 z.bound_pos
        obtain ⟨δ3, hδ3, hA⟩ := hAcc ((s / 9) / z.bound) hS9B
        let δ := min 1 (min δ1 (min δ2 δ3))
        have hδ : 0 < δ := rat_lt_min_cc (by decide +kernel) (rat_lt_min_cc hδ1 (rat_lt_min_cc hδ2 hδ3))
        refine ⟨δ, hδ, fun e he hle => ?_⟩
        have he1 : e ≤ 1 := le_trans hle (rat_min_le_left_cc _ _)
        have heδ1 : e ≤ δ1 := le_trans (le_trans hle (rat_min_le_right_cc _ _)) (rat_min_le_left_cc _ _)
        have heδ2 : e ≤ δ2 :=
          le_trans (le_trans (le_trans hle (rat_min_le_right_cc _ _)) (rat_min_le_right_cc _ _))
            (rat_min_le_left_cc _ _)
        have heδ3 : e ≤ δ3 :=
          le_trans (le_trans (le_trans hle (rat_min_le_right_cc _ _)) (rat_min_le_right_cc _ _))
            (rat_min_le_right_cc _ _)
        have hSplit : (BallValue.add (BallValue.mul accB z) (BallValue.ofGaussian ⟨c, 0⟩)).approx e he -
            (accFn e he * z.approx e he + ⟨c, 0⟩) =
            ((BallValue.add (BallValue.mul accB z) (BallValue.ofGaussian ⟨c, 0⟩)).approx e he -
              ((BallValue.mul accB z).approx e he + ⟨c, 0⟩)) +
            ((BallValue.mul accB z).approx e he - accB.approx e he * z.approx e he) +
            ((accB.approx e he - accFn e he) * z.approx e he) := by
          ring1
        have hTerm3 : normSq ((accB.approx e he - accFn e he) * z.approx e he) ≤ s / 9 := by
          rw [normSq_mul]
          calc normSq (accB.approx e he - accFn e he) * normSq (z.approx e he)
              ≤ ((s / 9) / z.bound) * z.bound :=
                  mul_le_mul_direct (hA e he heδ3) (z.normSq_approx_le_bound he he1)
                    (normSq_nonneg _) hS9B.le
            _ = s / 9 := div_mul_cancel_of_ne (s / 9) z.bound z.bound_pos.ne'
        calc normSq ((BallValue.add (BallValue.mul accB z) (BallValue.ofGaussian ⟨c, 0⟩)).approx e he -
              (accFn e he * z.approx e he + ⟨c, 0⟩))
            = normSq (((BallValue.add (BallValue.mul accB z) (BallValue.ofGaussian ⟨c, 0⟩)).approx e he -
                ((BallValue.mul accB z).approx e he + ⟨c, 0⟩)) +
              ((BallValue.mul accB z).approx e he - accB.approx e he * z.approx e he) +
              ((accB.approx e he - accFn e he) * z.approx e he)) := by rw [← hSplit]
          _ ≤ 3 * (normSq _ + normSq _ + normSq _) := BallValue.normSq_add3_le _ _ _
          _ ≤ 3 * (s / 9 + s / 9 + s / 9) :=
              mul_le_mul_of_nonneg_left_direct
                (add_le_add_direct (add_le_add_direct (hAdd e he heδ1) (hMul e he heδ2)) hTerm3)
                (by decide +kernel)
          _ = 9 * (s / 9) := by ring1
          _ = s := by rw [mul_comm, div_mul_cancel_of_ne s 9 (by decide +kernel)]
  exact hGo f.coeffs (BallValue.ofGaussian 0) (fun _ _ => 0)
    (fun t hT => ⟨1, by decide +kernel, fun _ _ _ => by
      change normSq ((0 : Canonical) - 0) ≤ t
      rw [sub_self, normSq_zero]; exact hT.le⟩)
    tol hTol

/-- If `x` is real (`ballConj x ≈ x`) and `x * |u|² * |v|² ≈ c` for a strictly positive rational `c > 0`,
then `(x.approx e he).re > 0` for all sufficiently small `e > 0`. -/
theorem ballReal_pos_of_real_product_pos (x u v : BallValue) {c : Rational} (hcPos : 0 < c)
    (hProd : BallValue.ApproxEq
      (BallValue.mul x (BallValue.mul (BallValue.mul u (ballConj u)) (BallValue.mul v (ballConj v))))
      (BallValue.ofGaussian ⟨c, 0⟩)) :
    ∃ δ : Rational, 0 < δ ∧ ∀ (e : Rational) (he : 0 < e), e ≤ δ → 0 < (x.approx e he).re := by
  let uu := BallValue.mul u (ballConj u)
  let vv := BallValue.mul v (ballConj v)
  let uv := BallValue.mul uu vv
  let prod := BallValue.mul x uv
  -- Target accuracy `t = (c / 2)^2 / 32` so the composite error at scale `e` is `< (c / 2)^2`!
  let halfSq := (c / 2) ^ 2
  have hHalfPos : 0 < c / 2 := BallValue.div_pos_direct hcPos (by decide +kernel)
  have hHalfSqPos : 0 < halfSq := by dsimp only [halfSq]; rw [pow_two]; exact mul_pos_direct hHalfPos hHalfPos
  have hT6 : 0 < halfSq / 18 := BallValue.div_pos_direct hHalfSqPos (by decide +kernel)
  -- Track closeness of `prod.approx e` to `x.approx e * (normSq (u.approx e) * normSq (v.approx e))`:
  obtain ⟨δ1, hδ1, hMulX⟩ := mul_approx_close x uv hT6
  have hT6X : 0 < (halfSq / 18) / x.bound := BallValue.div_pos_direct hT6 x.bound_pos
  have hT6X9 : 0 < (halfSq / 18) / x.bound / 9 := BallValue.div_pos_direct hT6X (by decide +kernel)
  obtain ⟨δ2, hδ2, hMulUV⟩ := mul_approx_close uu vv hT6X9
  have hT6XU : 0 < ((halfSq / 18) / x.bound / 9) / vv.bound :=
    BallValue.div_pos_direct hT6X9 vv.bound_pos
  obtain ⟨δ3, hδ3, hMulU⟩ := mul_approx_close u (ballConj u) hT6XU
  have hU2Pos : 0 < u.bound * u.bound := mul_pos_direct u.bound_pos u.bound_pos
  have hT6XV : 0 < ((halfSq / 18) / x.bound / 9) / (u.bound * u.bound) :=
    BallValue.div_pos_direct hT6X9 hU2Pos
  obtain ⟨δ4, hδ4, hMulV⟩ := mul_approx_close v (ballConj v) hT6XV
  let δ5 := halfSq / (18 * 32)
  have hδ5 : 0 < δ5 := BallValue.div_pos_direct hHalfSqPos (by decide +kernel)
  let δ := min 1 (min δ1 (min δ2 (min δ3 (min δ4 δ5))))
  have hδ : 0 < δ := rat_lt_min_cc (by decide +kernel)
    (rat_lt_min_cc hδ1 (rat_lt_min_cc hδ2 (rat_lt_min_cc hδ3 (rat_lt_min_cc hδ4 hδ5))))
  refine ⟨δ, hδ, fun e he hle => ?_⟩
  have he1 : e ≤ 1 := le_trans hle (rat_min_le_left_cc _ _)
  have hR1 := le_trans hle (rat_min_le_right_cc _ _)
  have heδ1 : e ≤ δ1 := le_trans hR1 (rat_min_le_left_cc _ _)
  have hR2 := le_trans hR1 (rat_min_le_right_cc _ _)
  have heδ2 : e ≤ δ2 := le_trans hR2 (rat_min_le_left_cc _ _)
  have hR3 := le_trans hR2 (rat_min_le_right_cc _ _)
  have heδ3 : e ≤ δ3 := le_trans hR3 (rat_min_le_left_cc _ _)
  have hR4 := le_trans hR3 (rat_min_le_right_cc _ _)
  have heδ4 : e ≤ δ4 := le_trans hR4 (rat_min_le_left_cc _ _)
  have heδ5 : e ≤ δ5 := le_trans hR4 (rat_min_le_right_cc _ _)
  let a := x.approx e he
  let wu := u.approx e he
  let wv := v.approx e he
  let realVal : Canonical := a * ((wu * conj wu) * (wv * conj wv))
  have hConjProd : ∀ w : Canonical, w * conj w = ⟨normSq w, 0⟩ := fun w => by
    apply Canonical.ext
    · change w.re * w.re - w.im * (-w.im) = w.re ^ 2 + w.im ^ 2; ring1
    · change w.re * (-w.im) + w.im * w.re = 0; ring1
  have hRealRe : realVal.re = a.re * (normSq wu * normSq wv) := by
    dsimp only [realVal]
    rw [hConjProd wu, hConjProd wv]
    change a.re * (normSq wu * normSq wv - 0 * 0) - a.im * (normSq wu * 0 + 0 * normSq wv) = _
    ring1
  have hUVDiff : normSq (uv.approx e he - (wu * conj wu) * (wv * conj wv)) ≤
      (halfSq / 18) / x.bound := by
    have hSplit : uv.approx e he - (wu * conj wu) * (wv * conj wv) =
        (uv.approx e he - uu.approx e he * vv.approx e he) +
        ((uu.approx e he - wu * conj wu) * vv.approx e he) +
        ((wu * conj wu) * (vv.approx e he - wv * conj wv)) := by ring1
    have hB2 := hMulUV e he heδ2
    have hB3 : normSq ((uu.approx e he - wu * conj wu) * vv.approx e he) ≤ (halfSq / 18) / x.bound / 9 := by
      rw [normSq_mul]
      calc normSq (uu.approx e he - wu * conj wu) * normSq (vv.approx e he)
          ≤ (((halfSq / 18) / x.bound / 9) / vv.bound) * vv.bound :=
              mul_le_mul_direct (hMulU e he heδ3) (vv.normSq_approx_le_bound he he1)
                (normSq_nonneg _) hT6XU.le
        _ = (halfSq / 18) / x.bound / 9 := div_mul_cancel_of_ne _ vv.bound vv.bound_pos.ne'
    have hB4 : normSq ((wu * conj wu) * (vv.approx e he - wv * conj wv)) ≤
        (halfSq / 18) / x.bound / 9 := by
      rw [normSq_mul, normSq_mul, normSq_conj]
      have hWuB : normSq wu * normSq wu ≤ u.bound * u.bound :=
        mul_le_mul_direct (u.normSq_approx_le_bound he he1) (u.normSq_approx_le_bound he he1)
          (normSq_nonneg _) u.bound_pos.le
      calc (normSq wu * normSq wu) * normSq (vv.approx e he - wv * conj wv)
          ≤ (u.bound * u.bound) * (((halfSq / 18) / x.bound / 9) / (u.bound * u.bound)) :=
              mul_le_mul_direct hWuB (hMulV e he heδ4) (normSq_nonneg _) hU2Pos.le
        _ = (halfSq / 18) / x.bound / 9 := by
            rw [mul_comm]; exact div_mul_cancel_of_ne _ (u.bound * u.bound) hU2Pos.ne'
    calc normSq (uv.approx e he - (wu * conj wu) * (wv * conj wv))
        = normSq _ := by rw [← hSplit]
      _ ≤ 3 * (normSq _ + normSq _ + normSq _) := BallValue.normSq_add3_le _ _ _
      _ ≤ 3 * (((halfSq / 18) / x.bound / 9) + ((halfSq / 18) / x.bound / 9) + ((halfSq / 18) / x.bound / 9)) :=
          mul_le_mul_of_nonneg_left_direct (add_le_add_direct (add_le_add_direct hB2 hB3) hB4) (by decide +kernel)
      _ = 9 * ((halfSq / 18) / x.bound / 9) := by ring1
      _ = (halfSq / 18) / x.bound := by rw [mul_comm, div_mul_cancel_of_ne _ 9 (by decide +kernel)]
  have hRealClose : normSq (realVal - ⟨c, 0⟩) ≤ halfSq / 2 := by
    have hD1 : normSq (prod.approx e he - ⟨c, 0⟩) ≤ halfSq / 18 := by
      calc normSq (prod.approx e he - ⟨c, 0⟩) ≤ 32 * e := hProd e he
        _ ≤ 32 * (halfSq / (18 * 32)) := mul_le_mul_of_nonneg_left_direct heδ5 (by decide +kernel)
        _ = halfSq / 18 := BallValue.mul_div_left_cancel (by decide +kernel) (by decide +kernel)
    have hD2 : normSq (prod.approx e he - a * uv.approx e he) ≤ halfSq / 18 := hMulX e he heδ1
    have hD3 : normSq (a * uv.approx e he - realVal) ≤ halfSq / 18 := by
      have hEq : a * uv.approx e he - realVal = a * (uv.approx e he - (wu * conj wu) * (wv * conj wv)) := by
        dsimp only [realVal]; ring1
      rw [hEq, normSq_mul]
      calc normSq a * normSq (uv.approx e he - (wu * conj wu) * (wv * conj wv))
          ≤ x.bound * ((halfSq / 18) / x.bound) :=
              mul_le_mul_direct (x.normSq_approx_le_bound he he1) hUVDiff (normSq_nonneg _) x.bound_pos.le
        _ = halfSq / 18 := by rw [mul_comm]; exact div_mul_cancel_of_ne _ x.bound x.bound_pos.ne'
    have hSplit : realVal - ⟨c, 0⟩ =
        (prod.approx e he - ⟨c, 0⟩) + (-(prod.approx e he - a * uv.approx e he)) +
        (-(a * uv.approx e he - realVal)) := by
      ring1
    calc normSq (realVal - ⟨c, 0⟩)
        = normSq _ := by rw [← hSplit]
      _ ≤ 3 * (normSq (prod.approx e he - ⟨c, 0⟩) + normSq (-(prod.approx e he - a * uv.approx e he)) +
            normSq (-(a * uv.approx e he - realVal))) := BallValue.normSq_add3_le _ _ _
      _ = 3 * (normSq (prod.approx e he - ⟨c, 0⟩) + normSq (prod.approx e he - a * uv.approx e he) +
            normSq (a * uv.approx e he - realVal)) := by rw [normSq_neg, normSq_neg]
      _ ≤ 3 * (halfSq / 18 + halfSq / 18 + halfSq / 18) :=
          mul_le_mul_of_nonneg_left_direct (add_le_add_direct (add_le_add_direct hD1 hD2) hD3) (by decide +kernel)
      _ = 9 * (halfSq / 18) := by ring1
      _ = halfSq / 2 := by
          rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
          have hC : (9 : Rational) * (18 : Rational)⁻¹ = (2 : Rational)⁻¹ := by decide +kernel
          calc 9 * (halfSq * (18 : Rational)⁻¹) = halfSq * (9 * (18 : Rational)⁻¹) := by ring1
            _ = halfSq * (2 : Rational)⁻¹ := by rw [hC]
  -- From `normSq (realVal - ⟨c, 0⟩) ≤ halfSq / 2 < (c / 2)^2`, deduce `realVal.re > 0`!
  have hRePos : 0 < realVal.re := by
    have hSqLe : (realVal.re - c) ^ 2 ≤ halfSq / 2 := by
      have h1 : (realVal.re - c) ^ 2 ≤ (realVal.re - c) ^ 2 + (realVal.im - 0) ^ 2 := by
        calc (realVal.re - c) ^ 2 = (realVal.re - c) ^ 2 + 0 := by ring1
          _ ≤ (realVal.re - c) ^ 2 + (realVal.im - 0) ^ 2 := add_le_add_direct (le_refl _) (sq_nonneg_direct _)
      exact le_trans h1 hRealClose
    have hSqLt : (realVal.re - c) ^ 2 < (c / 2) ^ 2 :=
      lt_of_le_of_lt hSqLe (by
        have hSub : halfSq - halfSq / 2 = halfSq / 2 := by
          have := BallValue.half_add_half halfSq
          calc halfSq - halfSq / 2 = (halfSq / 2 + halfSq / 2) - halfSq / 2 := by rw [this]
            _ = halfSq / 2 := by ring1
        exact (lt_iff_zero_lt_sub _ _).mpr
          (by rw [hSub]; exact BallValue.div_pos_direct hHalfSqPos (by decide +kernel)))
    cases rat_le_total_cc realVal.re 0 with
    | inr hPos =>
        -- Check strictness: if `realVal.re = 0`, `(-c)^2 < (c/2)^2`, contradiction!
        cases rat_le_total_cc (c / 2) realVal.re with
        | inl hGe => exact lt_of_lt_of_le hHalfPos hGe
        | inr hLe =>
            exfalso
            have hDiffGe : c / 2 ≤ c - realVal.re := by
              have h1 := sub_nonneg_direct hLe
              have h2 : c - realVal.re - c / 2 = c / 2 - realVal.re := by
                have := BallValue.half_add_half c
                calc c - realVal.re - c / 2 = (c / 2 + c / 2) - realVal.re - c / 2 := by rw [this]
                  _ = c / 2 - realVal.re := by ring1
              exact le_of_sub_nonneg_direct (by rw [h2]; exact h1)
            have hSqGe : (c / 2) ^ 2 ≤ (realVal.re - c) ^ 2 := by
              have hEq : (realVal.re - c) ^ 2 = (c - realVal.re) ^ 2 := by ring1
              rw [hEq, pow_two, pow_two]
              exact mul_le_mul_direct hDiffGe hDiffGe hHalfPos.le (le_trans hHalfPos.le hDiffGe)
            exact (not_le_of_gt hSqLt) hSqGe
    | inl hLe0 =>
        exfalso
        have hDiffGe : c / 2 ≤ c - realVal.re := by
          have h1 : 0 ≤ -realVal.re := by
            have := sub_nonneg_direct hLe0
            have hEq : (0 : Rational) - realVal.re = -realVal.re := by ring1
            rwa [hEq] at this
          have h2 : c / 2 + 0 ≤ c / 2 + (c / 2 + (-realVal.re)) :=
            add_le_add_direct (le_refl _) (add_le_add_direct hHalfPos.le h1)
          have hL : c / 2 + 0 = c / 2 := by ring1
          have hR : c / 2 + (c / 2 + (-realVal.re)) = c - realVal.re := by
            have := BallValue.half_add_half c
            calc c / 2 + (c / 2 + -realVal.re) = (c / 2 + c / 2) - realVal.re := by ring1
              _ = c - realVal.re := by rw [this]
          rwa [hL, hR] at h2
        have hSqGe : (c / 2) ^ 2 ≤ (realVal.re - c) ^ 2 := by
          have hEq : (realVal.re - c) ^ 2 = (c - realVal.re) ^ 2 := by ring1
          rw [hEq, pow_two, pow_two]
          exact mul_le_mul_direct hDiffGe hDiffGe hHalfPos.le (le_trans hHalfPos.le hDiffGe)
        exact (not_le_of_gt hSqLt) hSqGe
  rw [hRealRe] at hRePos
  have hNN : 0 ≤ normSq wu * normSq wv := mul_nonneg_direct (normSq_nonneg _) (normSq_nonneg _)
  cases rat_le_total_cc a.re 0 with
  | inl hLe0 =>
      exfalso
      have hNegProd : a.re * (normSq wu * normSq wv) ≤ 0 := by
        have h1 := mul_le_mul_of_nonneg_right_direct hLe0 hNN
        have h0 : (0 : Rational) * (normSq wu * normSq wv) = 0 := by ring1
        rwa [h0] at h1
      exact (not_le_of_gt hRePos) hNegProd
  | inr hGe0 =>
      by_cases ha0 : a.re = 0
      · rw [ha0] at hRePos
        have h0 : (0 : Rational) * (normSq wu * normSq wv) = 0 := by ring1
        rw [h0] at hRePos; exact False.elim (not_le_of_gt hRePos (le_refl 0))
      · exact lt_of_le_of_ne hGe0 (Ne.symm ha0)

private theorem rat_le_sum5_cc (f : Fin 5 → Rational) (hNN : ∀ i : Fin 5, 0 ≤ f i) (idx : Fin 5) :
    f idx ≤ f 0 + f 1 + f 2 + f 3 + f 4 := by
  have hNN2 : ∀ a b : Rational, 0 ≤ a → 0 ≤ b → 0 ≤ a + b := fun a b ha hb => by
    have h := add_le_add_direct ha hb
    have h0 : (0 : Rational) + 0 = 0 := by ring1
    rwa [h0] at h
  have hAdd : ∀ x y : Rational, 0 ≤ y → x ≤ x + y := fun x y hy => by
    have h := add_le_add_direct (le_refl x) hy
    have h0 : x + 0 = x := by ring1
    rwa [h0] at h
  have h0 := hNN 0; have h1 := hNN 1; have h2 := hNN 2; have h3 := hNN 3; have h4 := hNN 4
  match idx with
  | ⟨0, _⟩ =>
      have h := hAdd (f 0) (f 1 + f 2 + f 3 + f 4) (hNN2 _ _ (hNN2 _ _ (hNN2 _ _ h1 h2) h3) h4)
      have hEq : f 0 + (f 1 + f 2 + f 3 + f 4) = f 0 + f 1 + f 2 + f 3 + f 4 := by ring1
      rwa [hEq] at h
  | ⟨1, _⟩ =>
      have h := hAdd (f 1) (f 0 + f 2 + f 3 + f 4) (hNN2 _ _ (hNN2 _ _ (hNN2 _ _ h0 h2) h3) h4)
      have hEq : f 1 + (f 0 + f 2 + f 3 + f 4) = f 0 + f 1 + f 2 + f 3 + f 4 := by ring1
      rwa [hEq] at h
  | ⟨2, _⟩ =>
      have h := hAdd (f 2) (f 0 + f 1 + f 3 + f 4) (hNN2 _ _ (hNN2 _ _ (hNN2 _ _ h0 h1) h3) h4)
      have hEq : f 2 + (f 0 + f 1 + f 3 + f 4) = f 0 + f 1 + f 2 + f 3 + f 4 := by ring1
      rwa [hEq] at h
  | ⟨3, _⟩ =>
      have h := hAdd (f 3) (f 0 + f 1 + f 2 + f 4) (hNN2 _ _ (hNN2 _ _ (hNN2 _ _ h0 h1) h2) h4)
      have hEq : f 3 + (f 0 + f 1 + f 2 + f 4) = f 0 + f 1 + f 2 + f 3 + f 4 := by ring1
      rwa [hEq] at h
  | ⟨4, _⟩ =>
      have h := hAdd (f 4) (f 0 + f 1 + f 2 + f 3) (hNN2 _ _ (hNN2 _ _ (hNN2 _ _ h0 h1) h2) h3)
      have hEq : f 4 + (f 0 + f 1 + f 2 + f 3) = f 0 + f 1 + f 2 + f 3 + f 4 := by ring1
      rwa [hEq] at h

/-- If 5 real `BallValue`s `r_0, ..., r_4` (`ballConj r_i ≈ r_i`) satisfy `∑ r_i^2 ≈ 0`,
then every `r_i` is zero (`BallValue.IsZero (r_i)`). -/
theorem real_sum_sq_five_zero (r : Fin 5 → BallValue)
    (hReal : ∀ i : Fin 5, BallValue.ApproxEq (ballConj (r i)) (r i))
    (hSum0 : BallValue.IsZero
      (BallValue.add (BallValue.mul (r 0) (r 0))
        (BallValue.add (BallValue.mul (r 1) (r 1))
          (BallValue.add (BallValue.mul (r 2) (r 2))
            (BallValue.add (BallValue.mul (r 3) (r 3)) (BallValue.mul (r 4) (r 4))))))) :
    ∀ i : Fin 5, BallValue.IsZero (r i) := by
  intro idx
  apply BallValue.approxEq_of_limit
  intro tol hTol
  -- Let `s := tol / 2`. We will bound `∑ normSq (r_i.approx e) ≤ tol` for small `e`!
  let sumB := BallValue.add (BallValue.mul (r 0) (r 0))
    (BallValue.add (BallValue.mul (r 1) (r 1))
      (BallValue.add (BallValue.mul (r 2) (r 2))
        (BallValue.add (BallValue.mul (r 3) (r 3)) (BallValue.mul (r 4) (r 4)))))
  -- At small `e`, `normSq (sumB.approx e - ∑ (r_i.approx e)^2) ≤ (tol/4)^2` and `normSq (sumB.approx e) ≤ (tol/4)^2`,
  -- so `|(∑ (r_i.approx e)^2).re| ≤ tol/2`, while `2 * ∑ (r_i.approx e).im^2 ≤ tol/2`,
  -- hence `normSq (r_idx.approx e) ≤ ∑ normSq (r_i.approx e) ≤ tol`!
  let q := min tol 1
  have hqPos : 0 < q := rat_lt_min_cc hTol (by decide +kernel)
  let t4 := (q / 4) ^ 2
  have ht4Pos : 0 < t4 := by
    dsimp only [t4]; rw [pow_two]
    exact mul_pos_direct (BallValue.div_pos_direct hqPos (by decide +kernel))
      (BallValue.div_pos_direct hqPos (by decide +kernel))
  -- Use `t_step := t4 / 200` for each of the 4 adds + 5 muls + sumB zero error:
  let ts := t4 / 200
  have htsPos : 0 < ts := BallValue.div_pos_direct ht4Pos (by decide +kernel)
  let s3 := BallValue.add (BallValue.mul (r 3) (r 3)) (BallValue.mul (r 4) (r 4))
  let s2 := BallValue.add (BallValue.mul (r 2) (r 2)) s3
  let s1 := BallValue.add (BallValue.mul (r 1) (r 1)) s2
  obtain ⟨dA0, hdA0, hA0⟩ := add_approx_close (BallValue.mul (r 0) (r 0)) s1 htsPos
  obtain ⟨dA1, hdA1, hA1⟩ := add_approx_close (BallValue.mul (r 1) (r 1)) s2 htsPos
  obtain ⟨dA2, hdA2, hA2⟩ := add_approx_close (BallValue.mul (r 2) (r 2)) s3 htsPos
  obtain ⟨dA3, hdA3, hA3⟩ := add_approx_close (BallValue.mul (r 3) (r 3)) (BallValue.mul (r 4) (r 4)) htsPos
  obtain ⟨dM0, hdM0, hM0⟩ := mul_approx_close (r 0) (r 0) htsPos
  obtain ⟨dM1, hdM1, hM1⟩ := mul_approx_close (r 1) (r 1) htsPos
  obtain ⟨dM2, hdM2, hM2⟩ := mul_approx_close (r 2) (r 2) htsPos
  obtain ⟨dM3, hdM3, hM3⟩ := mul_approx_close (r 3) (r 3) htsPos
  obtain ⟨dM4, hdM4, hM4⟩ := mul_approx_close (r 4) (r 4) htsPos
  let dZero := ts / 32
  have hdZero : 0 < dZero := BallValue.div_pos_direct htsPos (by decide +kernel)
  let dIm := q / 160
  have hdIm : 0 < dIm := BallValue.div_pos_direct hqPos (by decide +kernel)
  let d := min q (min dZero (min dIm (min (min dA0 (min dA1 (min dA2 dA3)))
    (min dM0 (min dM1 (min dM2 (min dM3 dM4)))))))
  have hdPos : 0 < d := rat_lt_min_cc hqPos (rat_lt_min_cc hdZero (rat_lt_min_cc hdIm
    (rat_lt_min_cc (rat_lt_min_cc hdA0 (rat_lt_min_cc hdA1 (rat_lt_min_cc hdA2 hdA3)))
      (rat_lt_min_cc hdM0 (rat_lt_min_cc hdM1 (rat_lt_min_cc hdM2 (rat_lt_min_cc hdM3 hdM4)))))))
  have hdLeQ : d ≤ q := rat_min_le_left_cc _ _
  have hdLeTol : d ≤ tol := le_trans hdLeQ (rat_min_le_left_cc _ _)
  refine ⟨d, hdPos, hdLeTol, ?_⟩
  have h1 : d ≤ min dZero (min dIm (min (min dA0 (min dA1 (min dA2 dA3)))
      (min dM0 (min dM1 (min dM2 (min dM3 dM4)))))) := rat_min_le_right_cc q _
  have hdZeroLe : d ≤ dZero := le_trans h1 (rat_min_le_left_cc _ _)
  have h2 := le_trans h1 (rat_min_le_right_cc _ _)
  have hdImLe : d ≤ dIm := le_trans h2 (rat_min_le_left_cc _ _)
  have h3 := le_trans h2 (rat_min_le_right_cc _ _)
  have hAs := le_trans h3 (rat_min_le_left_cc _ _)
  have hMs := le_trans h3 (rat_min_le_right_cc _ _)
  have hdA0Le : d ≤ dA0 := le_trans hAs (rat_min_le_left_cc _ _)
  have hdA1Le : d ≤ dA1 := le_trans (le_trans hAs (rat_min_le_right_cc _ _)) (rat_min_le_left_cc _ _)
  have hdA2Le : d ≤ dA2 :=
    le_trans (le_trans (le_trans hAs (rat_min_le_right_cc _ _)) (rat_min_le_right_cc _ _)) (rat_min_le_left_cc _ _)
  have hdA3Le : d ≤ dA3 :=
    le_trans (le_trans (le_trans hAs (rat_min_le_right_cc _ _)) (rat_min_le_right_cc _ _)) (rat_min_le_right_cc _ _)
  have hdM0Le : d ≤ dM0 := le_trans hMs (rat_min_le_left_cc _ _)
  have hdM1Le : d ≤ dM1 := le_trans (le_trans hMs (rat_min_le_right_cc _ _)) (rat_min_le_left_cc _ _)
  have hdM2Le : d ≤ dM2 :=
    le_trans (le_trans (le_trans hMs (rat_min_le_right_cc _ _)) (rat_min_le_right_cc _ _)) (rat_min_le_left_cc _ _)
  have hdM34 := le_trans (le_trans (le_trans hMs (rat_min_le_right_cc _ _)) (rat_min_le_right_cc _ _))
    (rat_min_le_right_cc _ _)
  have hdM3Le : d ≤ dM3 := le_trans hdM34 (rat_min_le_left_cc _ _)
  have hdM4Le : d ≤ dM4 := le_trans hdM34 (rat_min_le_right_cc _ _)
  -- Step A: For each `i`, `2 * (r i |>.approx d hdPos).im ^ 2 ≤ q / 10`!
  have hImBound : ∀ i : Fin 5, 2 * ((r i).approx d hdPos).im ^ 2 ≤ q / 10 := by
    intro i
    have hR := hReal i d hdPos
    have hSub : (ballConj (r i)).approx d hdPos - (r i).approx d hdPos = ⟨0, -2 * ((r i).approx d hdPos).im⟩ := by
      apply Canonical.ext
      · change ((r i).approx d hdPos).re - ((r i).approx d hdPos).re = 0; ring1
      · change -((r i).approx d hdPos).im - ((r i).approx d hdPos).im = -2 * ((r i).approx d hdPos).im; ring1
    rw [hSub] at hR
    have hSq : normSq (⟨0, -2 * ((r i).approx d hdPos).im⟩ : Canonical) = 4 * ((r i).approx d hdPos).im ^ 2 := by
      change 0 ^ 2 + (-2 * ((r i).approx d hdPos).im) ^ 2 = _; ring1
    rw [hSq] at hR
    calc 2 * ((r i).approx d hdPos).im ^ 2
        = (4 * ((r i).approx d hdPos).im ^ 2) / 2 := by
            rw [div_eq_mul_inv_direct]
            have hH : (4 : Rational) * (2 : Rational)⁻¹ = 2 := by decide +kernel
            calc 2 * ((r i).approx d hdPos).im ^ 2
                = ((4 : Rational) * (2 : Rational)⁻¹) * ((r i).approx d hdPos).im ^ 2 := by rw [hH]
              _ = (4 * ((r i).approx d hdPos).im ^ 2) * (2 : Rational)⁻¹ := by ring1
      _ ≤ (32 * d) / 2 := by
            rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
            exact mul_le_mul_of_nonneg_right_direct hR (by decide +kernel)
      _ ≤ (32 * (q / 160)) / 2 := by
            rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
            exact mul_le_mul_of_nonneg_right_direct
              (mul_le_mul_of_nonneg_left_direct hdImLe (by decide +kernel)) (by decide +kernel)
      _ = q / 10 := by
          rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct,
            div_eq_mul_inv_direct]
          have hC : (32 : Rational) * (160 : Rational)⁻¹ * (2 : Rational)⁻¹ = (10 : Rational)⁻¹ := by decide +kernel
          calc 32 * (q * (160 : Rational)⁻¹) * (2 : Rational)⁻¹
              = q * (32 * (160 : Rational)⁻¹ * (2 : Rational)⁻¹) := by ring1
            _ = q * (10 : Rational)⁻¹ := by rw [hC]
  -- Step B: Bound `normSq (∑ (r_i.approx d)^2) ≤ t4 = (q / 4)^2`!
  let w0 := (r 0).approx d hdPos
  let w1 := (r 1).approx d hdPos
  let w2 := (r 2).approx d hdPos
  let w3 := (r 3).approx d hdPos
  let w4 := (r 4).approx d hdPos
  let sumW : Canonical := w0 * w0 + (w1 * w1 + (w2 * w2 + (w3 * w3 + w4 * w4)))
  have hSumWNorm : normSq sumW ≤ t4 := by
    -- Express `sumW = sumB.approx d - e0 - e1 - e2 - e3 - e4 - m0 - m1 - m2 - m3 - m4` (10 terms, each `≤ ts`)!
    -- Grouping into 3 + 3 + 4 with `normSq_add4_le` and `normSq_add3_le` gives `≤ 160 * ts ≤ 200 * ts = t4`!
    let eZ := sumB.approx d hdPos
    let eA0 := sumB.approx d hdPos - ((BallValue.mul (r 0) (r 0)).approx d hdPos +
      (BallValue.add (BallValue.mul (r 1) (r 1))
        (BallValue.add (BallValue.mul (r 2) (r 2))
          (BallValue.add (BallValue.mul (r 3) (r 3)) (BallValue.mul (r 4) (r 4))))).approx d hdPos)
    let eA1 := (BallValue.add (BallValue.mul (r 1) (r 1))
      (BallValue.add (BallValue.mul (r 2) (r 2))
        (BallValue.add (BallValue.mul (r 3) (r 3)) (BallValue.mul (r 4) (r 4))))).approx d hdPos -
      ((BallValue.mul (r 1) (r 1)).approx d hdPos +
        (BallValue.add (BallValue.mul (r 2) (r 2))
          (BallValue.add (BallValue.mul (r 3) (r 3)) (BallValue.mul (r 4) (r 4)))).approx d hdPos)
    let eA2 := (BallValue.add (BallValue.mul (r 2) (r 2))
      (BallValue.add (BallValue.mul (r 3) (r 3)) (BallValue.mul (r 4) (r 4)))).approx d hdPos -
      ((BallValue.mul (r 2) (r 2)).approx d hdPos +
        (BallValue.add (BallValue.mul (r 3) (r 3)) (BallValue.mul (r 4) (r 4))).approx d hdPos)
    let eA3 := (BallValue.add (BallValue.mul (r 3) (r 3)) (BallValue.mul (r 4) (r 4))).approx d hdPos -
      ((BallValue.mul (r 3) (r 3)).approx d hdPos + (BallValue.mul (r 4) (r 4)).approx d hdPos)
    let eM0 := (BallValue.mul (r 0) (r 0)).approx d hdPos - w0 * w0
    let eM1 := (BallValue.mul (r 1) (r 1)).approx d hdPos - w1 * w1
    let eM2 := (BallValue.mul (r 2) (r 2)).approx d hdPos - w2 * w2
    let eM3 := (BallValue.mul (r 3) (r 3)).approx d hdPos - w3 * w3
    let eM4 := (BallValue.mul (r 4) (r 4)).approx d hdPos - w4 * w4
    have hId : sumW = (eZ + (-eA0) + (-eA1)) + ((-eA2) + (-eA3) + (-eM0)) + ((-eM1) + (-eM2) + (-eM3) + (-eM4)) := by
      dsimp only [sumW, eZ, eA0, eA1, eA2, eA3, eM0, eM1, eM2, eM3, eM4]; ring1
    have hEZ : normSq eZ ≤ ts := by
      have hz := hSum0 d hdPos
      have hSub0 : eZ - 0 = eZ := by ring1
      change normSq (eZ - 0) ≤ 32 * d at hz
      rw [hSub0] at hz
      calc normSq eZ ≤ 32 * d := hz
        _ ≤ 32 * (ts / 32) := mul_le_mul_of_nonneg_left_direct hdZeroLe (by decide +kernel)
        _ = ts := by rw [mul_comm, div_mul_cancel_of_ne ts 32 (by decide +kernel)]
    have hG1 : normSq (eZ + (-eA0) + (-eA1)) ≤ 9 * ts := by
      calc normSq (eZ + (-eA0) + (-eA1))
          ≤ 3 * (normSq eZ + normSq (-eA0) + normSq (-eA1)) := BallValue.normSq_add3_le _ _ _
        _ = 3 * (normSq eZ + normSq eA0 + normSq eA1) := by rw [normSq_neg, normSq_neg]
        _ ≤ 3 * (ts + ts + ts) :=
            mul_le_mul_of_nonneg_left_direct
              (add_le_add_direct (add_le_add_direct hEZ (hA0 d hdPos hdA0Le)) (hA1 d hdPos hdA1Le))
              (by decide +kernel)
        _ = 9 * ts := by ring1
    have hG2 : normSq ((-eA2) + (-eA3) + (-eM0)) ≤ 9 * ts := by
      calc normSq ((-eA2) + (-eA3) + (-eM0))
          ≤ 3 * (normSq (-eA2) + normSq (-eA3) + normSq (-eM0)) := BallValue.normSq_add3_le _ _ _
        _ = 3 * (normSq eA2 + normSq eA3 + normSq eM0) := by rw [normSq_neg, normSq_neg, normSq_neg]
        _ ≤ 3 * (ts + ts + ts) :=
            mul_le_mul_of_nonneg_left_direct
              (add_le_add_direct (add_le_add_direct (hA2 d hdPos hdA2Le) (hA3 d hdPos hdA3Le)) (hM0 d hdPos hdM0Le))
              (by decide +kernel)
        _ = 9 * ts := by ring1
    have hG3 : normSq ((-eM1) + (-eM2) + (-eM3) + (-eM4)) ≤ 16 * ts := by
      calc normSq ((-eM1) + (-eM2) + (-eM3) + (-eM4))
          ≤ 4 * (normSq (-eM1) + normSq (-eM2) + normSq (-eM3) + normSq (-eM4)) := BallValue.normSq_add4_le _ _ _ _
        _ = 4 * (normSq eM1 + normSq eM2 + normSq eM3 + normSq eM4) := by
            rw [normSq_neg, normSq_neg, normSq_neg, normSq_neg]
        _ ≤ 4 * (ts + ts + ts + ts) :=
            mul_le_mul_of_nonneg_left_direct
              (add_le_add_direct (add_le_add_direct (add_le_add_direct (hM1 d hdPos hdM1Le) (hM2 d hdPos hdM2Le))
                (hM3 d hdPos hdM3Le)) (hM4 d hdPos hdM4Le)) (by decide +kernel)
        _ = 16 * ts := by ring1
    calc normSq sumW
        = normSq ((eZ + (-eA0) + (-eA1)) + ((-eA2) + (-eA3) + (-eM0)) +
            ((-eM1) + (-eM2) + (-eM3) + (-eM4))) := by rw [hId]
      _ ≤ 3 * (normSq (eZ + (-eA0) + (-eA1)) + normSq ((-eA2) + (-eA3) + (-eM0)) +
            normSq ((-eM1) + (-eM2) + (-eM3) + (-eM4))) := BallValue.normSq_add3_le _ _ _
      _ ≤ 3 * (9 * ts + 9 * ts + 16 * ts) :=
          mul_le_mul_of_nonneg_left_direct (add_le_add_direct (add_le_add_direct hG1 hG2) hG3) (by decide +kernel)
      _ = 102 * ts := by ring1
      _ ≤ 200 * ts := mul_le_mul_of_nonneg_right_direct (by decide +kernel) htsPos.le
      _ = t4 := by dsimp only [ts]; rw [mul_comm, div_mul_cancel_of_ne t4 200 (by decide +kernel)]
  -- From `sumW.re ^ 2 ≤ normSq sumW ≤ (q / 4)^2`, deduce `sumW.re ≤ q / 4`!
  have hReLe : sumW.re ≤ q / 4 := by
    cases rat_le_total_cc sumW.re (q / 4) with
    | inl h => exact h
    | inr hGe =>
        have hSqGe : (q / 4) ^ 2 ≤ sumW.re ^ 2 := by
          rw [pow_two, pow_two]
          have hq4 := (BallValue.div_pos_direct hqPos (by decide +kernel : (0 : Rational) < 4)).le
          exact mul_le_mul_direct hGe hGe hq4 (le_trans hq4 hGe)
        have hReSqLe : sumW.re ^ 2 ≤ (q / 4) ^ 2 :=
          le_trans (by
            calc sumW.re ^ 2 = sumW.re ^ 2 + 0 := by ring1
              _ ≤ sumW.re ^ 2 + sumW.im ^ 2 := add_le_add_direct (le_refl _) (sq_nonneg_direct _)) hSumWNorm
        have hEqSq : sumW.re ^ 2 = (q / 4) ^ 2 := le_antisymm hReSqLe hSqGe
        have hDiff : (sumW.re - q / 4) * (sumW.re + q / 4) = 0 := by
          calc (sumW.re - q / 4) * (sumW.re + q / 4) = sumW.re ^ 2 - (q / 4) ^ 2 := by ring1
            _ = 0 := by rw [hEqSq]; ring1
        have hSumPos : 0 < sumW.re + q / 4 := by
          have hq4 := BallValue.div_pos_direct hqPos (by decide +kernel : (0 : Rational) < 4)
          have h1 : q / 4 + q / 4 ≤ sumW.re + q / 4 := add_le_add_direct hGe (le_refl _)
          exact lt_of_lt_of_le (lt_of_lt_of_le hq4 (by
            calc q / 4 = q / 4 + 0 := by ring1
              _ ≤ q / 4 + q / 4 := add_le_add_direct (le_refl _) hq4.le)) h1
        have hZero : sumW.re - q / 4 = 0 := by
          by_cases h : sumW.re - q / 4 = 0
          · exact h
          · exfalso
            have hInv := mul_inv_cancel (sumW.re + q / 4) hSumPos.ne'
            have h0 := congrArg (fun u => u * (sumW.re + q / 4)⁻¹) hDiff
            have hL : (sumW.re - q / 4) * (sumW.re + q / 4) * (sumW.re + q / 4)⁻¹ = sumW.re - q / 4 := by
              rw [mul_assoc, hInv, mul_one]
            have hR : (0 : Rational) * (sumW.re + q / 4)⁻¹ = 0 := by ring1
            exact h (hL.symm.trans (h0.trans hR))
        have hEq : sumW.re = q / 4 := by
          calc sumW.re = (sumW.re - q / 4) + q / 4 := by ring1
            _ = 0 + q / 4 := by rw [hZero]
            _ = q / 4 := by ring1
        exact le_of_eq hEq
  -- Identity: `∑ normSq w_i = sumW.re + 2 * ∑ w_i.im ^ 2`!
  have hTotal : normSq w0 + normSq w1 + normSq w2 + normSq w3 + normSq w4 =
      sumW.re + (2 * w0.im ^ 2 + 2 * w1.im ^ 2 + 2 * w2.im ^ 2 + 2 * w3.im ^ 2 + 2 * w4.im ^ 2) := by
    change (w0.re ^ 2 + w0.im ^ 2) + (w1.re ^ 2 + w1.im ^ 2) + (w2.re ^ 2 + w2.im ^ 2) +
        (w3.re ^ 2 + w3.im ^ 2) + (w4.re ^ 2 + w4.im ^ 2) =
      ((w0.re * w0.re - w0.im * w0.im) + ((w1.re * w1.re - w1.im * w1.im) +
        ((w2.re * w2.re - w2.im * w2.im) + ((w3.re * w3.re - w3.im * w3.im) +
          (w4.re * w4.re - w4.im * w4.im))))) + _
    ring1
  have hLeIdx : normSq ((r idx).approx d hdPos) ≤ normSq w0 + normSq w1 + normSq w2 + normSq w3 + normSq w4 :=
    rat_le_sum5_cc (fun i => normSq ((r i).approx d hdPos)) (fun i => normSq_nonneg _) idx
  have hSub0 : (r idx).approx d hdPos - BallValue.zero.approx d hdPos = (r idx).approx d hdPos := by
    change (r idx).approx d hdPos - 0 = _; ring1
  rw [hSub0]
  calc normSq ((r idx).approx d hdPos)
      ≤ normSq w0 + normSq w1 + normSq w2 + normSq w3 + normSq w4 := hLeIdx
    _ = sumW.re + (2 * w0.im ^ 2 + 2 * w1.im ^ 2 + 2 * w2.im ^ 2 + 2 * w3.im ^ 2 + 2 * w4.im ^ 2) := hTotal
    _ ≤ q / 4 + (q / 10 + q / 10 + q / 10 + q / 10 + q / 10) :=
        add_le_add_direct hReLe
          (add_le_add_direct (add_le_add_direct (add_le_add_direct (add_le_add_direct (hImBound 0) (hImBound 1))
            (hImBound 2)) (hImBound 3)) (hImBound 4))
    _ ≤ q := by
        have hEq : q / 4 + (q / 10 + q / 10 + q / 10 + q / 10 + q / 10) = (3 / 4 : Rational) * q := by
          rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct,
            div_eq_mul_inv_direct]
          have hC : (4 : Rational)⁻¹ + ((10 : Rational)⁻¹ + (10 : Rational)⁻¹ + (10 : Rational)⁻¹ +
              (10 : Rational)⁻¹ + (10 : Rational)⁻¹) = 3 * (4 : Rational)⁻¹ := by decide +kernel
          calc q * (4 : Rational)⁻¹ + (q * (10 : Rational)⁻¹ + q * (10 : Rational)⁻¹ + q * (10 : Rational)⁻¹ +
                q * (10 : Rational)⁻¹ + q * (10 : Rational)⁻¹)
              = q * ((4 : Rational)⁻¹ + ((10 : Rational)⁻¹ + (10 : Rational)⁻¹ + (10 : Rational)⁻¹ +
                  (10 : Rational)⁻¹ + (10 : Rational)⁻¹)) := by ring1
            _ = q * (3 * (4 : Rational)⁻¹) := by rw [hC]
            _ = 3 * (4 : Rational)⁻¹ * q := by ring1
        rw [hEq]
        calc (3 / 4 : Rational) * q ≤ 1 * q := mul_le_mul_of_nonneg_right_direct (by decide +kernel) hqPos.le
          _ = q := by ring1
    _ ≤ tol := rat_min_le_left_cc _ _

/-! ## Section 2: Constructive FTA Root in `BallValue` for Squarefree Rational Polynomials -/

private theorem ratToGaussPoly_normalize (p : DensePolynomial Rational) :
    (ratToGaussPoly p).normalize = ratToGaussPoly p.normalize := by
  have hDrop : ∀ cs : List Rational,
      (cs.map fun q => (⟨q, 0⟩ : Canonical)).dropWhile (fun z => decide (z = 0)) =
        (cs.dropWhile (fun q => decide (q = 0))).map fun q => (⟨q, 0⟩ : Canonical) := by
    intro cs
    induction cs with
    | nil => rfl
    | cons a as ih =>
        by_cases ha : a = 0
        · subst ha
          have h1 : decide ((0 : Rational) = 0) = true := by
            cases h : decide ((0 : Rational) = 0) with
            | true => rfl | false => exact False.elim (of_decide_eq_false h rfl)
          have h2 : decide ((⟨0, 0⟩ : Canonical) = 0) = true := by
            cases h : decide ((⟨0, 0⟩ : Canonical) = 0) with
            | true => rfl | false => exact False.elim (of_decide_eq_false h rfl)
          change (match decide ((⟨0, 0⟩ : Canonical) = 0) with
            | true => (as.map fun q => (⟨q, 0⟩ : Canonical)).dropWhile (fun z => decide (z = 0))
            | false => (⟨0, 0⟩ : Canonical) :: as.map fun q => (⟨q, 0⟩ : Canonical)) =
            (match decide ((0 : Rational) = 0) with
            | true => as.dropWhile (fun q => decide (q = 0))
            | false => 0 :: as).map fun q => (⟨q, 0⟩ : Canonical)
          rw [h1, h2]; exact ih
        · have h1 : decide (a = 0) = false := by
            cases h : decide (a = 0) with
            | false => rfl | true => exact False.elim (ha (of_decide_eq_true h))
          have haG : (⟨a, 0⟩ : Canonical) ≠ 0 := fun h => ha (congrArg Canonical.re h)
          have h2 : decide ((⟨a, 0⟩ : Canonical) = 0) = false := by
            cases h : decide ((⟨a, 0⟩ : Canonical) = 0) with
            | false => rfl | true => exact False.elim (haG (of_decide_eq_true h))
          change (match decide ((⟨a, 0⟩ : Canonical) = 0) with
            | true => (as.map fun q => (⟨q, 0⟩ : Canonical)).dropWhile (fun z => decide (z = 0))
            | false => (⟨a, 0⟩ : Canonical) :: as.map fun q => (⟨q, 0⟩ : Canonical)) =
            (match decide (a = 0) with
            | true => as.dropWhile (fun q => decide (q = 0))
            | false => a :: as).map fun q => (⟨q, 0⟩ : Canonical)
          rw [h1, h2]; rfl
  exact DensePolynomial.ext (hDrop p.coeffs)

private theorem ratToGaussPoly_isZero (p : DensePolynomial Rational) :
    (ratToGaussPoly p).isZero = p.isZero := by
  unfold DensePolynomial.isZero
  rw [ratToGaussPoly_normalize]
  change (p.normalize.coeffs.map fun q => (⟨q, 0⟩ : Canonical)).isEmpty = p.normalize.coeffs.isEmpty
  cases p.normalize.coeffs <;> rfl

private theorem ratToGaussPoly_natDegree (p : DensePolynomial Rational) :
    (ratToGaussPoly p).natDegree = p.natDegree := by
  have hLenMap : ∀ (l : List Rational), (l.map fun q => (⟨q, 0⟩ : Canonical)).length = l.length := by
    intro l; induction l with | nil => rfl | cons _ _ ih => exact congrArg Nat.succ ih
  unfold DensePolynomial.natDegree DensePolynomial.degreeCount
  rw [ratToGaussPoly_normalize]
  change (p.normalize.coeffs.map fun q => (⟨q, 0⟩ : Canonical)).length - 1 = p.normalize.coeffs.length - 1
  rw [hLenMap]

private theorem ratToGaussPoly_eval_rat (p : DensePolynomial Rational) (q : Rational) :
    (ratToGaussPoly p).eval ⟨q, 0⟩ = ⟨p.eval q, 0⟩ := by
  have hGo : ∀ (cs : List Rational) (acc : Rational),
      (cs.map fun c => (⟨c, 0⟩ : Canonical)).foldl (fun a c => a * ⟨q, 0⟩ + c) ⟨acc, 0⟩ =
        ⟨cs.foldl (fun a c => a * q + c) acc, 0⟩ := by
    intro cs
    induction cs with
    | nil => intro _; rfl
    | cons c rest ih =>
        intro acc
        change (rest.map fun x => (⟨x, 0⟩ : Canonical)).foldl _ ((⟨acc, 0⟩ : Canonical) * ⟨q, 0⟩ + ⟨c, 0⟩) = _
        have hStep : (⟨acc, 0⟩ : Canonical) * ⟨q, 0⟩ + ⟨c, 0⟩ = ⟨acc * q + c, 0⟩ := by
          apply Canonical.ext
          · change acc * q - 0 * 0 + c = acc * q + c; ring1
          · change acc * 0 + 0 * q + 0 = 0; ring1
        rw [hStep]; exact ih _
  exact hGo p.coeffs 0

private theorem canonical_poly_normalize_eq_of_nat_eval
    {p q : DensePolynomial Canonical}
    (hNat : ∀ k : Nat, p.eval (k : Canonical) = q.eval (k : Canonical)) :
    p.normalize = q.normalize := by
  let diff := p - q
  have hDiffZero : diff.isZero = true := by
    by_cases hz : diff.isZero = true
    · exact hz
    · exfalso
      have hNz : diff.isZero = false := by
        cases h : diff.isZero with | false => rfl | true => exact False.elim (hz h)
      have hNatList : ∀ n : Nat, ∃ pts : List Canonical,
          pts.length = n ∧ pts.Nodup ∧ ∀ z ∈ pts, ∃ k : Nat, k < n ∧ z = (k : Canonical) := by
        intro n
        induction n with
        | zero => exact ⟨[], rfl, List.Pairwise.nil, fun _ h => nomatch h⟩
        | succ n ihn =>
            obtain ⟨pts, hLen, hNodup, hMem⟩ := ihn
            refine ⟨(n : Canonical) :: pts, by rw [List.length_cons, hLen], ?_, ?_⟩
            · apply List.Pairwise.cons _ hNodup
              intro b hb hEq
              obtain ⟨k, hkLt, rfl⟩ := hMem b hb
              have hDiff : ((n - k : Nat) : Canonical) = 0 := by
                have hAdd : (k : Canonical) + ((n - k : Nat) : Canonical) = (n : Canonical) := by
                  have hSum : k + (n - k) = n := by omega0
                  have hCast : ∀ a b : Nat, ((a + b : Nat) : Canonical) = (a : Canonical) + (b : Canonical) := by
                    intro a b
                    induction b with
                    | zero => rw [Nat.add_zero, Nat.cast_zero, add_zero]
                    | succ b ihb => rw [Nat.add_succ, Nat.cast_succ, Nat.cast_succ, ihb, add_assoc]
                  rw [← hCast, hSum]
                calc ((n - k : Nat) : Canonical)
                    = ((k : Canonical) + ((n - k : Nat) : Canonical)) - (k : Canonical) := by ring1
                  _ = (n : Canonical) - (k : Canonical) := by rw [hAdd]
                  _ = (k : Canonical) - (k : Canonical) := by rw [hEq]
                  _ = 0 := by ring1
              exact charZero_canonical (n - k) (by omega0) hDiff
            · intro z hz
              cases hz with
              | head => exact ⟨n, Nat.lt_succ_self n, rfl⟩
              | tail _ ht =>
                  obtain ⟨k, hkLt, rfl⟩ := hMem z ht
                  exact ⟨k, Nat.lt_succ_of_lt hkLt, rfl⟩
      obtain ⟨pts, hLen, hNodup, hMem⟩ := hNatList diff.degreeCount
      have hZeros : ∀ z ∈ pts, diff.eval z = 0 := fun z hz => by
        obtain ⟨k, _, rfl⟩ := hMem z hz
        change (p - q).eval (k : Canonical) = 0
        rw [DensePolynomial.eval_sub, hNat k]; ring1
      have hLt := nodup_zeros_length_lt_degreeCount diff hNz pts hNodup hZeros
      rw [hLen] at hLt
      exact Nat.lt_irrefl _ hLt
  have hDiffNorm : diff.normalize = 0 := DensePolynomial.normalize_eq_zero_of_isZero hDiffZero
  have hEvAll : ∀ z : Canonical, p.eval z = q.eval z := fun z => by
    have h0 : diff.eval z = 0 := by
      rw [← DensePolynomial.eval_normalize diff, hDiffNorm]; exact DensePolynomial.eval_zero z
    change (p - q).eval z = 0 at h0
    rw [DensePolynomial.eval_sub] at h0
    calc p.eval z = (p.eval z - q.eval z) + q.eval z := by ring1
      _ = 0 + q.eval z := by rw [h0]
      _ = q.eval z := zero_add _
  exact charZero_normalize_eq_of_eval_eq charZero_canonical hEvAll

private theorem natCast_canonical_eq (k : Nat) : (k : Canonical) = ⟨(k : Rational), 0⟩ := by
  induction k with
  | zero => rfl
  | succ k ihk =>
      rw [Nat.cast_succ, Nat.cast_succ, ihk]
      apply Canonical.ext
      · rfl
      · change (0 : Rational) + 0 = 0; ring1

private theorem ratToGaussPoly_add (p q : DensePolynomial Rational) (z : Canonical) :
    (ratToGaussPoly (p + q)).eval z = (ratToGaussPoly p + ratToGaussPoly q).eval z := by
  have hNorm : (ratToGaussPoly (p + q)).normalize = (ratToGaussPoly p + ratToGaussPoly q).normalize := by
    apply canonical_poly_normalize_eq_of_nat_eval
    intro k
    rw [natCast_canonical_eq k, ratToGaussPoly_eval_rat, DensePolynomial.eval_add, DensePolynomial.eval_add,
      ratToGaussPoly_eval_rat, ratToGaussPoly_eval_rat]
    apply Canonical.ext
    · rfl
    · change (0 : Rational) = 0 + 0; ring1
  rw [← DensePolynomial.eval_normalize (ratToGaussPoly (p + q)), hNorm, DensePolynomial.eval_normalize]

private theorem ratToGaussPoly_mul (p q : DensePolynomial Rational) (z : Canonical) :
    (ratToGaussPoly (p * q)).eval z = (ratToGaussPoly p * ratToGaussPoly q).eval z := by
  have hNorm : (ratToGaussPoly (p * q)).normalize = (ratToGaussPoly p * ratToGaussPoly q).normalize := by
    apply canonical_poly_normalize_eq_of_nat_eval
    intro k
    rw [natCast_canonical_eq k, ratToGaussPoly_eval_rat, DensePolynomial.eval_mul, DensePolynomial.eval_mul,
      ratToGaussPoly_eval_rat, ratToGaussPoly_eval_rat]
    apply Canonical.ext
    · change p.eval (k : Rational) * q.eval (k : Rational) =
          p.eval (k : Rational) * q.eval (k : Rational) - 0 * 0; ring1
    · change (0 : Rational) = p.eval (k : Rational) * 0 + 0 * q.eval (k : Rational); ring1
  rw [← DensePolynomial.eval_normalize (ratToGaussPoly (p * q)), hNorm, DensePolynomial.eval_normalize]

private theorem ratToGaussPoly_derivative (p : DensePolynomial Rational) (z : Canonical) :
    (ratToGaussPoly (derivative p)).eval z = (derivative (ratToGaussPoly p)).eval z := by
  -- Prove pointwise on `p` by induction on `p.coeffs`: `derivativeState` commutes with `ratToGaussPoly`!
  have hGo : ∀ (cs : List Rational) (p1 p2 : DensePolynomial Rational),
      (ratToGaussPoly (cs.foldl derivativeStep (p1, p2)).1).normalize =
        ((cs.map fun q => (⟨q, 0⟩ : Canonical)).foldl
          derivativeStep (ratToGaussPoly p1, ratToGaussPoly p2)).1.normalize ∧
      (ratToGaussPoly (cs.foldl derivativeStep (p1, p2)).2).normalize =
        ((cs.map fun q => (⟨q, 0⟩ : Canonical)).foldl
          derivativeStep (ratToGaussPoly p1, ratToGaussPoly p2)).2.normalize := by
    intro cs
    induction cs with
    | nil => intro _ _; exact ⟨rfl, rfl⟩
    | cons c rest ih =>
        intro p1 p2
        have hStep1 : (ratToGaussPoly (DensePolynomial.shift 1 p1 + DensePolynomial.constant c)).normalize =
            (DensePolynomial.shift 1 (ratToGaussPoly p1) +
              DensePolynomial.constant (⟨c, 0⟩ : Canonical)).normalize := by
          apply canonical_poly_normalize_eq_of_nat_eval
          intro k
          rw [natCast_canonical_eq k, ratToGaussPoly_eval_rat, DensePolynomial.eval_add, DensePolynomial.eval_add,
            DensePolynomial.eval_shift, DensePolynomial.eval_shift, DensePolynomial.eval_constant,
            DensePolynomial.eval_constant, ratToGaussPoly_eval_rat, pow_one, pow_one]
          apply Canonical.ext
          · change p1.eval (k : Rational) * (k : Rational) + c =
                (p1.eval (k : Rational) * (k : Rational) - 0 * 0) + c; ring1
          · change (0 : Rational) = (p1.eval (k : Rational) * 0 + 0 * (k : Rational)) + 0; ring1
        have hStep2 : (ratToGaussPoly (DensePolynomial.shift 1 p2 + p1)).normalize =
            (DensePolynomial.shift 1 (ratToGaussPoly p2) + ratToGaussPoly p1).normalize := by
          apply canonical_poly_normalize_eq_of_nat_eval
          intro k
          rw [natCast_canonical_eq k, ratToGaussPoly_eval_rat, DensePolynomial.eval_add, DensePolynomial.eval_add,
            DensePolynomial.eval_shift, DensePolynomial.eval_shift, ratToGaussPoly_eval_rat, ratToGaussPoly_eval_rat,
            pow_one, pow_one]
          apply Canonical.ext
          · change p2.eval (k : Rational) * (k : Rational) + p1.eval (k : Rational) =
                (p2.eval (k : Rational) * (k : Rational) - 0 * 0) + p1.eval (k : Rational); ring1
          · change (0 : Rational) = (p2.eval (k : Rational) * 0 + 0 * (k : Rational)) + 0; ring1
        have hCongr : ∀ (ls : List Canonical) (a1 a2 b1 b2 : DensePolynomial Canonical),
            a1.normalize = b1.normalize → a2.normalize = b2.normalize →
            (ls.foldl derivativeStep (a1, a2)).1.normalize =
              (ls.foldl derivativeStep (b1, b2)).1.normalize ∧
            (ls.foldl derivativeStep (a1, a2)).2.normalize =
              (ls.foldl derivativeStep (b1, b2)).2.normalize := by
          intro ls
          induction ls with
          | nil => intro _ _ _ _ h1 h2; exact ⟨h1, h2⟩
          | cons d ds ihd =>
              intro a1 a2 b1 b2 h1 h2
              apply ihd
              · apply canonical_poly_normalize_eq_of_nat_eval; intro k
                rw [DensePolynomial.eval_add, DensePolynomial.eval_add, DensePolynomial.eval_shift,
                  DensePolynomial.eval_shift, ← DensePolynomial.eval_normalize a1, h1, DensePolynomial.eval_normalize]
              · apply canonical_poly_normalize_eq_of_nat_eval; intro k
                rw [DensePolynomial.eval_add, DensePolynomial.eval_add, DensePolynomial.eval_shift,
                  DensePolynomial.eval_shift, ← DensePolynomial.eval_normalize a2, h2, DensePolynomial.eval_normalize,
                  ← DensePolynomial.eval_normalize a1, h1, DensePolynomial.eval_normalize]
        have hRec := ih (DensePolynomial.shift 1 p1 + DensePolynomial.constant c) (DensePolynomial.shift 1 p2 + p1)
        have hC := hCongr (rest.map fun q => (⟨q, 0⟩ : Canonical)) _ _ _ _ hStep1 hStep2
        exact ⟨hRec.1.trans hC.1, hRec.2.trans hC.2⟩
  have hNorm := (hGo p.coeffs 0 0).2
  have hZeroEq : ratToGaussPoly (0 : DensePolynomial Rational) = 0 := rfl
  rw [hZeroEq] at hNorm
  change (ratToGaussPoly (p.coeffs.foldl derivativeStep (0, 0)).2).eval z =
    ((p.coeffs.map fun q => (⟨q, 0⟩ : Canonical)).foldl derivativeStep (0, 0)).2.eval z
  rw [← DensePolynomial.eval_normalize (ratToGaussPoly _), hNorm, DensePolynomial.eval_normalize]

/-- Build a `SquarefreeCertificate` over `Canonical` from a rational squarefree polynomial `m ∈ ℚ[X]`. -/
private def squarefreeCertOfRational (m : DensePolynomial Rational)
    (hmNz : m.isZero = false) (hmSq : (gcd m (derivative m)).natDegree = 0) :
    SquarefreeCertificate (ratToGaussPoly m) := by
  let mG := ratToGaussPoly m
  let res := GCD.extendedGCD mG
    (GCD.derivative mG)
  have hmGNz : mG.isZero = false := (ratToGaussPoly_isZero m).trans hmNz
  let gQ := gcd m (derivative m)
  have hgQNz : gQ.isZero = false := gcd_isZero_false (Or.inl hmNz)
  have hLcQNz : gQ.leadingCoeff ≠ 0 := DensePolynomial.leadingCoeff_ne_zero hgQNz
  have hEvQConst : ∀ x : Rational, gQ.eval x = gQ.leadingCoeff := by
    have hLen : gQ.normalize.coeffs.length = 1 := by
      have h1 := DensePolynomial.natDegree_add_one_eq_degreeCount hgQNz
      have hD : gQ.natDegree = 0 := hmSq
      unfold DensePolynomial.degreeCount at h1; omega0
    cases hCs : gQ.normalize.coeffs with
    | nil => rw [hCs] at hLen; cases hLen
    | cons a0 rest =>
        cases rest with
        | cons _ _ => rw [hCs] at hLen; cases hLen
        | nil =>
            have hLc : gQ.leadingCoeff = a0 := by unfold DensePolynomial.leadingCoeff; rw [hCs]; rfl
            intro x; rw [← DensePolynomial.eval_normalize gQ]
            change gQ.normalize.coeffs.foldl (fun acc c => acc * x + c) 0 = gQ.leadingCoeff
            rw [hCs, hLc]; change 0 * x + a0 = a0; ring1
  let sQ := DensePolynomial.scale gQ.leadingCoeff⁻¹ (leftCoefficient m (derivative m))
  let tQ := DensePolynomial.scale gQ.leadingCoeff⁻¹ (rightCoefficient m (derivative m))
  have hBezQ : ∀ x : Rational, (sQ * m + tQ * derivative m).eval x = 1 := fun x => by
    have hId := gcd_eval_identity m (derivative m) x
    rw [hEvQConst x] at hId
    rw [DensePolynomial.eval_add, DensePolynomial.eval_mul, DensePolynomial.eval_mul,
      DensePolynomial.eval_scale, DensePolynomial.eval_scale]
    calc gQ.leadingCoeff⁻¹ * (leftCoefficient m (derivative m)).eval x * m.eval x +
          gQ.leadingCoeff⁻¹ * (rightCoefficient m (derivative m)).eval x * (derivative m).eval x
        = gQ.leadingCoeff⁻¹ * ((leftCoefficient m (derivative m)).eval x * m.eval x +
            (rightCoefficient m (derivative m)).eval x * (derivative m).eval x) := by ring1
      _ = gQ.leadingCoeff⁻¹ * gQ.leadingCoeff := by rw [← hId]
      _ = 1 := (mul_comm _ _).trans (ExplicitField.mul_inv_cancel _ hLcQNz)
  have hBezG : ∀ z : Canonical, (ratToGaussPoly sQ * mG + ratToGaussPoly tQ * derivative mG).eval z = 1 := by
    have hNorm : (ratToGaussPoly sQ * mG + ratToGaussPoly tQ * derivative mG).normalize =
        (DensePolynomial.constant (1 : Canonical)).normalize := by
      apply canonical_poly_normalize_eq_of_nat_eval
      intro k
      rw [DensePolynomial.eval_add, DensePolynomial.eval_mul, DensePolynomial.eval_mul,
        ← ratToGaussPoly_derivative m, ← DensePolynomial.eval_mul, ← DensePolynomial.eval_mul,
        ← ratToGaussPoly_mul, ← ratToGaussPoly_mul, ← DensePolynomial.eval_add, ← ratToGaussPoly_add,
        natCast_canonical_eq k, ratToGaussPoly_eval_rat, hBezQ (k : Rational), DensePolynomial.eval_constant]
      rfl
    intro z
    rw [← DensePolynomial.eval_normalize, hNorm, DensePolynomial.eval_normalize, DensePolynomial.eval_constant]
  -- Now `res.gcd` divides both `mG` and `derivative mG`, hence divides `constant 1`!
  have hgNz : res.gcd.isZero = false := gcd_isZero_false (Or.inl hmGNz)
  have hgDeg0 : res.gcd.natDegree = 0 := by
    let cof := ratToGaussPoly sQ * res.pFactor + ratToGaussPoly tQ * res.qFactor
    have hOne : ∀ z : Canonical,
        (DensePolynomial.constant (1 : Canonical)).eval z = (res.gcd * cof).eval z := fun z => by
      have h1 := hBezG z
      have hP := res.pIdentity z
      have hQ := res.qIdentity z
      change mG.eval z = res.gcd.eval z * res.pFactor.eval z at hP
      change (derivative mG).eval z = res.gcd.eval z * res.qFactor.eval z at hQ
      rw [DensePolynomial.eval_constant, DensePolynomial.eval_mul]
      dsimp only [cof]
      rw [DensePolynomial.eval_add, DensePolynomial.eval_mul, DensePolynomial.eval_mul]
      rw [DensePolynomial.eval_add, DensePolynomial.eval_mul, DensePolynomial.eval_mul, hP, hQ] at h1
      calc (1 : Canonical) = _ := h1.symm
        _ = res.gcd.eval z * ((ratToGaussPoly sQ).eval z * res.pFactor.eval z +
              (ratToGaussPoly tQ).eval z * res.qFactor.eval z) := by ring1
    have h1Nz : (DensePolynomial.constant (1 : Canonical)).isZero = false := by decide +kernel
    have h1Deg : (DensePolynomial.constant (1 : Canonical)).natDegree = 0 := by decide +kernel
    have hCofNz : cof.isZero = false := by
      cases hc : cof.isZero with
      | false => rfl
      | true =>
          exfalso
          have h0 := hOne 0
          rw [DensePolynomial.eval_constant, DensePolynomial.eval_mul,
            DensePolynomial.eval_eq_zero_of_isZero hc, mul_zero] at h0
          exact (by decide +kernel : (1 : Canonical) ≠ 0) h0
    have hNormEq := charZero_normalize_eq_of_eval_eq charZero_canonical hOne
    have hSum : res.gcd.natDegree + cof.natDegree = 0 := by
      rw [← charZero_natDegree_mul hgNz hCofNz, ← DensePolynomial.natDegree_normalize (res.gcd * cof),
        ← hNormEq, DensePolynomial.natDegree_normalize, h1Deg]
    omega0
  -- Since `res.gcd` is normalized (`res.normalized`), nonzero, and degree `0`, `res.gcd = constant u` with `u ≠ 0`!
  have hLen1 : res.gcd.coeffs.length = 1 := by
    have h1 := DensePolynomial.natDegree_add_one_eq_degreeCount hgNz
    unfold DensePolynomial.degreeCount at h1
    rw [res.normalized, hgDeg0] at h1; omega0
  let u : Canonical := res.gcd.leadingCoeff
  have huNz : u ≠ 0 := DensePolynomial.leadingCoeff_ne_zero hgNz
  have hgEqConst : res.gcd = DensePolynomial.constant u := by
    cases hCs : res.gcd.coeffs with
    | nil => rw [hCs] at hLen1; cases hLen1
    | cons a0 rest =>
        cases rest with
        | cons _ _ => rw [hCs] at hLen1; cases hLen1
        | nil =>
            have huEq : u = a0 := by
              change res.gcd.leadingCoeff = a0
              unfold DensePolynomial.leadingCoeff; rw [res.normalized, hCs]; rfl
            apply DensePolynomial.ext; rw [hCs, huEq]; rfl
  exact
    { result := res
      result_eq := rfl
      unit := u
      unit_ne_zero := huNz
      gcd_eq_constant := hgEqConst
      left := DensePolynomial.scale u⁻¹ res.left
      left_eq := rfl
      right := DensePolynomial.scale u⁻¹ res.right
      right_eq := rfl }

/-- Turn any Paper-I shrinking `WindingOneTrack` into a constructive `BallValue`. -/
private def ballValueOfTrack {p : DensePolynomial Canonical}
    {ambient : Box} (track : WindingOneTrack p ambient) : BallValue where
  approx e _ :=
    witnessAt (Purelib.RootIsolation.Track.Approximation.Process.toProcess track) track.initial
      (firstQuarterBelow 4 0 e)
  cauchy e1 e2 h1 h2 := by
    let P := Purelib.RootIsolation.Track.Approximation.Process.toProcess track
    let k1 := firstQuarterBelow 4 0 e1
    let k2 := firstQuarterBelow 4 0 e2
    by_cases h : k1 ≤ k2
    · rw [BallValue.normSq_sub_comm]
      have hClose := witnessAt_later_close P track.initial h
      have hAcc := firstQuarterBelow_accurate 4 (by decide +kernel) 0 e1 h1
      calc normSq (witnessAt P track.initial k2 - witnessAt P track.initial k1)
          ≤ quarterRadius 4 k1 := hClose
        _ ≤ e1 := hAcc.le
        _ ≤ 2 * (e1 + e2) := by
            have hE : 0 ≤ e1 + 2 * e2 := add_le_add_direct h1.le (mul_nonneg_direct (by decide +kernel) h2.le)
            have hAdd := add_le_add_direct (le_refl e1) hE
            have hL : e1 + 0 = e1 := by ring1
            have hR : e1 + (e1 + 2 * e2) = 2 * (e1 + e2) := by ring1
            rwa [hL, hR] at hAdd
    · have hLe : k2 ≤ k1 := by omega0
      have hClose := witnessAt_later_close P track.initial hLe
      have hAcc := firstQuarterBelow_accurate 4 (by decide +kernel) 0 e2 h2
      calc normSq (witnessAt P track.initial k1 - witnessAt P track.initial k2)
          ≤ quarterRadius 4 k2 := hClose
        _ ≤ e2 := hAcc.le
        _ ≤ 2 * (e1 + e2) := by
            have hE : 0 ≤ 2 * e1 + e2 := add_le_add_direct (mul_nonneg_direct (by decide +kernel) h1.le) h2.le
            have hAdd := add_le_add_direct (le_refl e2) hE
            have hL : e2 + 0 = e2 := by ring1
            have hR : e2 + (2 * e1 + e2) = 2 * (e1 + e2) := by ring1
            rwa [hL, hR] at hAdd

/-- **Constructive FTA Root in `BallValue`**:
Every squarefree rational polynomial `m ∈ ℚ[X]` of positive degree `1 ≤ m.natDegree`
admits a constructive `BallValue` root `z` satisfying
`BallValue.IsZero (evalPolyInRingEval BallValue.ringEval m z)`. -/
theorem fta_root_ballValue (m : DensePolynomial Rational)
    (hmNz : m.isZero = false) (hmDeg : 1 ≤ m.natDegree)
    (hmSq : (gcd m (derivative m)).natDegree = 0) :
    ∃ z : BallValue, BallValue.IsZero (evalPolyInRingEval BallValue.ringEval m z) := by
  by_cases hDeg1 : m.natDegree = 1
  · -- Linear case: exact rational root!
    have hLen : m.normalize.coeffs.length = 2 := by
      have h1 := DensePolynomial.natDegree_add_one_eq_degreeCount hmNz
      unfold DensePolynomial.degreeCount at h1; omega0
    cases hCs : m.normalize.coeffs with
    | nil => rw [hCs] at hLen; cases hLen
    | cons a rest =>
        cases rest with
        | nil => rw [hCs] at hLen; cases hLen
        | cons b rest2 =>
            cases rest2 with
            | cons _ _ => rw [hCs] at hLen; cases hLen
            | nil =>
                have haNz : a ≠ 0 := by
                  have hLc := DensePolynomial.leadingCoeff_ne_zero hmNz
                  have hEqA : m.leadingCoeff = a := by unfold DensePolynomial.leadingCoeff; rw [hCs]; rfl
                  rw [← hEqA]; exact hLc
                let r : Rational := -(b * a⁻¹)
                have hmRoot : m.eval r = 0 := by
                  rw [← DensePolynomial.eval_normalize m]
                  change m.normalize.coeffs.foldl (fun acc c => acc * r + c) 0 = 0
                  rw [hCs]
                  change (0 * r + a) * (-(b * a⁻¹)) + b = 0
                  calc (0 * r + a) * (-(b * a⁻¹)) + b = -(b * (a * a⁻¹)) + b := by ring1
                    _ = -(b * 1) + b := by rw [ExplicitField.mul_inv_cancel a haNz]
                    _ = 0 := by ring1
                refine ⟨BallValue.ofGaussian ⟨r, 0⟩, ?_⟩
                apply BallValue.approxEq_of_limit
                intro tol hTol
                obtain ⟨δ, hδ, hClose⟩ := evalPolyInRingEval_approx_close m (BallValue.ofGaussian ⟨r, 0⟩) hTol
                let d := min δ tol
                have hdPos : 0 < d := rat_lt_min_cc hδ hTol
                refine ⟨d, hdPos, rat_min_le_right_cc _ _, ?_⟩
                have hEv0 : (ratToGaussPoly m).eval ((BallValue.ofGaussian ⟨r, 0⟩).approx d hdPos) = 0 := by
                  change (ratToGaussPoly m).eval ⟨r, 0⟩ = 0
                  rw [ratToGaussPoly_eval_rat, hmRoot]; rfl
                have hC := hClose d hdPos (rat_min_le_left_cc _ _)
                rw [hEv0] at hC; exact hC
  · -- Higher-degree case (`1 < m.natDegree`): invoke constructive Paper-I FTA (`BoxFTA.proveDegreeGtOne`)!
    have hmDegGt1 : 1 < m.natDegree := by omega0
    let mG := ratToGaussPoly m
    have hmGDeg : 1 < mG.natDegree := by rw [ratToGaussPoly_natDegree]; exact hmDegGt1
    have hmGDegPos : 0 < mG.natDegree := by omega0
    let sqCert := squarefreeCertOfRational m hmNz hmSq
    let boxRes := proveDegreeGtOne sqCert hmGDeg
    let ambient := largeSquareBox mG
    let track : WindingOneTrack mG ambient := boxRes.isolation.trackAt ⟨0, hmGDegPos⟩
    let z : BallValue := ballValueOfTrack track
    refine ⟨z, ?_⟩
    apply BallValue.approxEq_of_limit
    intro tol hTol
    have hT4 : 0 < tol / 4 := BallValue.div_pos_direct hTol (by decide +kernel)
    obtain ⟨δ1, hδ1, hPolyClose⟩ := evalPolyInRingEval_approx_close m z hT4
    let L := denseLipschitzBound mG ambient
    have hLPos : 0 < L := denseLipschitzBound_pos mG ambient
    let δ2 := tol / L
    have hδ2 : 0 < δ2 := BallValue.div_pos_direct hTol hLPos
    let d := min tol (min δ1 δ2)
    have hdPos : 0 < d := rat_lt_min_cc hTol (rat_lt_min_cc hδ1 hδ2)
    have hdTol : d ≤ tol := rat_min_le_left_cc _ _
    have hd1 : d ≤ δ1 := le_trans (rat_min_le_right_cc _ _) (rat_min_le_left_cc _ _)
    have hd2 : d ≤ δ2 := le_trans (rat_min_le_right_cc _ _) (rat_min_le_right_cc _ _)
    refine ⟨d, hdPos, hdTol, ?_⟩
    let k := firstQuarterBelow 4 0 d
    let st := Purelib.RootIsolation.Track.Approximation.Sampling.stateAt track k
    have hApproxEq : z.approx d hdPos = st.box.anchor := rfl
    have hRes : normSq (mG.eval (z.approx d hdPos)) ≤ tol / 4 := by
      rw [hApproxEq]
      have hAnchor := Purelib.Polynomial.Winding.Box.Residual.anchor_residual_le_of_quadrupledBoxWinding_ne_zero
        mG hmGDegPos st.refinesAmbient st.proper st.raw.rawWinding_ne
      have hDiag := Purelib.RootIsolation.Track.Approximation.Sampling.diagonal_lt track k
      have hQ1 : Purelib.Approximation.Gaussian.Process.Sampling.refinementTarget k = quarterRadius 4 k / 4 := by
        unfold Purelib.Approximation.Gaussian.Process.Sampling.refinementTarget quarterRadius
        rw [div_eq_mul_inv_direct,
          div_eq_mul_inv_direct,
          div_eq_mul_inv_direct]
        have h4 : (4 : Rational) * (4 : Rational)⁻¹ = 1 := by decide +kernel
        calc (1 : Rational) * ((4 : Rational) ^ k)⁻¹
            = (4 * (4 : Rational)⁻¹) * ((4 : Rational) ^ k)⁻¹ := by rw [h4]
          _ = 4 * ((4 : Rational) ^ k)⁻¹ * (4 : Rational)⁻¹ := by ring1
      have hQ4Lt : quarterRadius 4 k < d := firstQuarterBelow_accurate 4 (by decide +kernel) 0 d hdPos
      have hDiagLe : st.box.diagonalSq ≤ d / 4 := by
        have h1 : st.box.diagonalSq ≤ quarterRadius 4 k / 4 := by rw [← hQ1]; exact hDiag.le
        exact le_trans h1 (mul_le_mul_of_nonneg_right_direct hQ4Lt.le (by decide +kernel))
      calc normSq (mG.eval st.box.anchor)
          ≤ L * st.box.diagonalSq := hAnchor
        _ ≤ L * (d / 4) := mul_le_mul_of_nonneg_left_direct hDiagLe hLPos.le
        _ ≤ L * ((tol / L) / 4) :=
            mul_le_mul_of_nonneg_left_direct (mul_le_mul_of_nonneg_right_direct hd2 (by decide +kernel)) hLPos.le
        _ = tol / 4 := by
            rw [div_eq_mul_inv_direct,
              div_eq_mul_inv_direct,
              div_eq_mul_inv_direct]
            calc L * (tol * L⁻¹ * (4 : Rational)⁻¹) = (L * L⁻¹) * (tol * (4 : Rational)⁻¹) := by ring1
              _ = 1 * (tol * (4 : Rational)⁻¹) := by rw [mul_inv_cancel L hLPos.ne']
              _ = tol * (4 : Rational)⁻¹ := by ring1
    have hClose := hPolyClose d hdPos hd1
    have hSplit : (evalPolyInRingEval BallValue.ringEval m z).approx d hdPos - BallValue.zero.approx d hdPos =
        ((evalPolyInRingEval BallValue.ringEval m z).approx d hdPos - mG.eval (z.approx d hdPos)) +
        mG.eval (z.approx d hdPos) := by
      change (evalPolyInRingEval BallValue.ringEval m z).approx d hdPos - 0 = _; ring1
    calc normSq ((evalPolyInRingEval BallValue.ringEval m z).approx d hdPos - BallValue.zero.approx d hdPos)
        = normSq _ := by rw [← hSplit]
      _ ≤ 2 * (normSq ((evalPolyInRingEval BallValue.ringEval m z).approx d hdPos - mG.eval (z.approx d hdPos)) +
            normSq (mG.eval (z.approx d hdPos))) := normSq_add_le_two _ _
      _ ≤ 2 * (tol / 4 + tol / 4) :=
          mul_le_mul_of_nonneg_left_direct (add_le_add_direct hClose hRes) (by decide +kernel)
      _ = tol / 2 + tol / 2 := by
          have hH := BallValue.quarter_add_quarter tol
          rw [hH]; ring1
      _ = tol := BallValue.half_add_half tol

/-! ## Section 3: Complex Embedding and Complex Conjugation on Galois Extensions of `ℚ` -/

set_option genInjectivity false in
/-- A constructive complex embedding of a finite field extension `L / ℚ` into `BallValue`. -/
structure GaloisComplexEmbedding {N : Nat} (L : FinFieldExt Rational N) where
  /-- Ring homomorphism map `L → BallValue`. -/
  map : AlgElem L.toFinAlgebra → BallValue
  /-- Preserves `0`. -/
  map_zero : BallValue.ApproxEq (map 0) BallValue.zero
  /-- Preserves `1`. -/
  map_one : BallValue.ApproxEq (map 1) BallValue.one
  /-- Preserves addition. -/
  map_add : ∀ x y, BallValue.ApproxEq (map (x + y)) (BallValue.add (map x) (map y))
  /-- Preserves negation. -/
  map_neg : ∀ x, BallValue.ApproxEq (map (-x)) (BallValue.neg (map x))
  /-- Preserves subtraction. -/
  map_sub : ∀ x y, BallValue.ApproxEq (map (x - y)) (BallValue.sub (map x) (map y))
  /-- Preserves multiplication. -/
  map_mul : ∀ x y, BallValue.ApproxEq (map (x * y)) (BallValue.mul (map x) (map y))
  /-- Preserves rational scalars. -/
  map_scalar : ∀ q : Rational, BallValue.ApproxEq (map (AlgElem.scalar q)) (BallValue.ofGaussian ⟨q, 0⟩)

/-- Nonzero elements of `L` map to nonzero `BallValue`s under any `GaloisComplexEmbedding`. -/
theorem GaloisComplexEmbedding.map_ne_zero {N : Nat} {L : FinFieldExt Rational N}
    (φ : GaloisComplexEmbedding L) {x : AlgElem L.toFinAlgebra} (hx : x ≠ 0) :
    ¬ BallValue.IsZero (φ.map x) := by
  intro hx0
  have h1 : BallValue.ApproxEq BallValue.one BallValue.zero := by
    have hInv := ExplicitField.mul_inv_cancel x hx
    have hM := BallValue.approxEq_trans (BallValue.approxEq_symm φ.map_one)
      (BallValue.approxEq_trans (hInv ▸ φ.map_mul x x⁻¹)
        (BallValue.ringEval.equivalence.mul_congr hx0 (BallValue.approxEq_refl (φ.map x⁻¹))))
    have hZ0 : BallValue.ApproxEq (BallValue.mul BallValue.zero (φ.map x⁻¹)) BallValue.zero := by
      have h1 := BallValue.ringEval.arithmetic.left_distrib (φ.map x⁻¹) BallValue.zero BallValue.zero
      have h2 := BallValue.ringEval.equivalence.mul_congr (BallValue.approxEq_refl (φ.map x⁻¹))
        (BallValue.ringEval.arithmetic.zero_add BallValue.zero)
      let z := BallValue.mul (φ.map x⁻¹) BallValue.zero
      have h3 : BallValue.ApproxEq (BallValue.add z z) z := BallValue.approxEq_trans (BallValue.approxEq_symm h1) h2
      have h4 := BallValue.ringEval.equivalence.add_congr (BallValue.approxEq_refl (BallValue.neg z)) h3
      have h5 := BallValue.approxEq_trans (BallValue.ringEval.arithmetic.add_assoc (BallValue.neg z) z z) h4
      have h6 := BallValue.approxEq_trans (BallValue.ringEval.equivalence.add_congr
        (BallValue.ringEval.arithmetic.neg_add_cancel z)
        (BallValue.approxEq_refl z)) (BallValue.ringEval.arithmetic.zero_add z)
      exact BallValue.approxEq_trans (BallValue.ringEval.arithmetic.mul_comm _ _)
        (BallValue.approxEq_trans (BallValue.approxEq_trans (BallValue.approxEq_symm h6) h5)
          (BallValue.ringEval.arithmetic.neg_add_cancel z))
    exact BallValue.approxEq_trans hM hZ0
  have hAt := h1 (1 / 64) (by decide +kernel)
  have hNot : ¬ normSq ((1 : Canonical) - 0) ≤ 32 * (1 / 64 : Rational) := by decide +kernel
  exact hNot hAt

/-- Any `GaloisComplexEmbedding` commutes with `evalPolyAlg` for rational polynomials `f ∈ ℚ[X]`. -/
theorem GaloisComplexEmbedding.map_evalPolyAlg {N : Nat} {L : FinFieldExt Rational N}
    (φ : GaloisComplexEmbedding L) (f : DensePolynomial Rational) (x : AlgElem L.toFinAlgebra) :
    BallValue.ApproxEq (φ.map (evalPolyAlg f x))
      (evalPolyInRingEval BallValue.ringEval f (φ.map x)) := by
  have hGo : ∀ (cs : List Rational) (aL : AlgElem L.toFinAlgebra) (aB : BallValue),
      BallValue.ApproxEq (φ.map aL) aB →
      BallValue.ApproxEq (φ.map (cs.foldl (fun a c => a * x + AlgElem.scalar c) aL))
        (cs.foldl (fun a c => BallValue.add (BallValue.mul a (φ.map x)) (BallValue.ofGaussian ⟨c, 0⟩)) aB) := by
    intro cs
    induction cs with
    | nil => intro _ _ h; exact h
    | cons c rest ih =>
        intro aL aB hAcc
        apply ih
        exact BallValue.approxEq_trans (φ.map_add _ _)
          (BallValue.ringEval.equivalence.add_congr
            (BallValue.approxEq_trans (φ.map_mul aL x) (BallValue.ringEval.equivalence.mul_congr hAcc
              (BallValue.approxEq_refl _)))
            (φ.map_scalar c))
  exact hGo f.coeffs 0 BallValue.zero φ.map_zero

/-! ### Rational polynomial evaluation laws in `BallValue` -/

private theorem ballValue_ring_add_zero (x : BallValue) :
    BallValue.ApproxEq (BallValue.add x BallValue.zero) x :=
  BallValue.approxEq_trans (BallValue.ringEval.arithmetic.add_comm x _) (BallValue.ringEval.arithmetic.zero_add x)

private theorem ballValue_ring_mul_zero (x : BallValue) :
    BallValue.ApproxEq (BallValue.mul x BallValue.zero) BallValue.zero := by
  let z := BallValue.mul x BallValue.zero
  have h1 := BallValue.ringEval.arithmetic.left_distrib x BallValue.zero BallValue.zero
  have h2 := BallValue.ringEval.equivalence.mul_congr (BallValue.approxEq_refl x)
    (BallValue.ringEval.arithmetic.zero_add BallValue.zero)
  have h3 : BallValue.ApproxEq (BallValue.add z z) z := BallValue.approxEq_trans (BallValue.approxEq_symm h1) h2
  have h4 := BallValue.ringEval.equivalence.add_congr (BallValue.approxEq_refl (BallValue.neg z)) h3
  have h5 := BallValue.approxEq_trans (BallValue.ringEval.arithmetic.add_assoc (BallValue.neg z) z z) h4
  have h6 := BallValue.approxEq_trans (BallValue.ringEval.equivalence.add_congr
    (BallValue.ringEval.arithmetic.neg_add_cancel z)
    (BallValue.approxEq_refl z)) (BallValue.ringEval.arithmetic.zero_add z)
  exact BallValue.approxEq_trans (BallValue.approxEq_trans (BallValue.approxEq_symm h6) h5)
    (BallValue.ringEval.arithmetic.neg_add_cancel z)

private theorem ballValue_ring_zero_mul (x : BallValue) :
    BallValue.ApproxEq (BallValue.mul BallValue.zero x) BallValue.zero :=
  BallValue.approxEq_trans (BallValue.ringEval.arithmetic.mul_comm _ _) (ballValue_ring_mul_zero x)

private theorem ballValue_ring_mul_one (x : BallValue) :
    BallValue.ApproxEq (BallValue.mul x BallValue.one) x :=
  BallValue.approxEq_trans (BallValue.ringEval.arithmetic.mul_comm x _) (BallValue.ringEval.arithmetic.one_mul x)

private theorem ballValue_ring_mul_neg (x y : BallValue) :
    BallValue.ApproxEq (BallValue.mul x (BallValue.neg y)) (BallValue.neg (BallValue.mul x y)) := by
  have h1 := BallValue.approxEq_trans (BallValue.approxEq_symm (BallValue.ringEval.arithmetic.left_distrib x
    (BallValue.neg y) y))
    (BallValue.approxEq_trans
      (BallValue.ringEval.equivalence.mul_congr (BallValue.approxEq_refl x)
        (BallValue.ringEval.arithmetic.neg_add_cancel y))
      (ballValue_ring_mul_zero x))
  have h2 := BallValue.ringEval.equivalence.add_congr h1 (BallValue.approxEq_refl (BallValue.neg (BallValue.mul x y)))
  have h3 := BallValue.approxEq_trans (BallValue.approxEq_symm (BallValue.ringEval.arithmetic.add_assoc _ _ _))
    (BallValue.approxEq_trans h2 (BallValue.ringEval.arithmetic.zero_add _))
  have h4 := BallValue.approxEq_trans
    (BallValue.ringEval.equivalence.add_congr (BallValue.approxEq_refl (BallValue.mul x (BallValue.neg y)))
    (BallValue.approxEq_trans (BallValue.ringEval.arithmetic.add_comm (BallValue.mul x y) (BallValue.neg
      (BallValue.mul x y)))
      (BallValue.ringEval.arithmetic.neg_add_cancel (BallValue.mul x y))))
    (ballValue_ring_add_zero (BallValue.mul x (BallValue.neg y)))
  exact BallValue.approxEq_trans (BallValue.approxEq_symm h4) h3

private theorem evalRatBall_eval_congr {p q : DensePolynomial Rational}
    (hEv : ∀ x : Rational, p.eval x = q.eval x) (z : BallValue) :
    BallValue.ApproxEq (evalPolyInRingEval BallValue.ringEval p z)
      (evalPolyInRingEval BallValue.ringEval q z) := by
  have hNorm : (ratToGaussPoly p).normalize = (ratToGaussPoly q).normalize := by
    apply canonical_poly_normalize_eq_of_nat_eval
    intro k
    rw [natCast_canonical_eq k, ratToGaussPoly_eval_rat, ratToGaussPoly_eval_rat, hEv (k : Rational)]
  apply BallValue.approxEq_of_limit
  intro tol hTol
  have hT4 : 0 < tol / 4 := BallValue.div_pos_direct hTol (by decide +kernel)
  obtain ⟨δ1, hδ1, hC1⟩ := evalPolyInRingEval_approx_close p z hT4
  obtain ⟨δ2, hδ2, hC2⟩ := evalPolyInRingEval_approx_close q z hT4
  let d := min tol (min δ1 δ2)
  have hdPos : 0 < d := rat_lt_min_cc hTol (rat_lt_min_cc hδ1 hδ2)
  refine ⟨d, hdPos, rat_min_le_left_cc _ _, ?_⟩
  have hEqEval : (ratToGaussPoly p).eval (z.approx d hdPos) = (ratToGaussPoly q).eval (z.approx d hdPos) := by
    rw [← DensePolynomial.eval_normalize (ratToGaussPoly p), hNorm, DensePolynomial.eval_normalize]
  have hSplit : (evalPolyInRingEval BallValue.ringEval p z).approx d hdPos -
      (evalPolyInRingEval BallValue.ringEval q z).approx d hdPos =
      ((evalPolyInRingEval BallValue.ringEval p z).approx d hdPos - (ratToGaussPoly p).eval (z.approx d hdPos)) +
      (-((evalPolyInRingEval BallValue.ringEval q z).approx d hdPos - (ratToGaussPoly q).eval (z.approx d hdPos))) := by
    rw [hEqEval]; ring1
  calc normSq ((evalPolyInRingEval BallValue.ringEval p z).approx d hdPos -
        (evalPolyInRingEval BallValue.ringEval q z).approx d hdPos)
      = normSq _ := by rw [← hSplit]
    _ ≤ 2 * (normSq _ + normSq _) := normSq_add_le_two _ _
    _ = 2 * (normSq ((evalPolyInRingEval BallValue.ringEval p z).approx d hdPos -
            (ratToGaussPoly p).eval (z.approx d hdPos)) +
          normSq ((evalPolyInRingEval BallValue.ringEval q z).approx d hdPos -
            (ratToGaussPoly q).eval (z.approx d hdPos))) := by
        rw [normSq_neg]
    _ ≤ 2 * (tol / 4 + tol / 4) :=
        mul_le_mul_of_nonneg_left_direct
          (add_le_add_direct
            (hC1 d hdPos (le_trans (rat_min_le_right_cc _ _) (rat_min_le_left_cc _ _)))
            (hC2 d hdPos (le_trans (rat_min_le_right_cc _ _) (rat_min_le_right_cc _ _))))
          (by decide +kernel)
    _ = tol / 2 + tol / 2 := by rw [BallValue.quarter_add_quarter tol]; ring1
    _ = tol := BallValue.half_add_half tol

private theorem evalRatBall_add (p q : DensePolynomial Rational) (z : BallValue) :
    BallValue.ApproxEq (evalPolyInRingEval BallValue.ringEval (p + q) z)
      (BallValue.add (evalPolyInRingEval BallValue.ringEval p z) (evalPolyInRingEval BallValue.ringEval q z)) := by
  apply BallValue.approxEq_of_limit
  intro tol hTol
  have hT16 : 0 < tol / 16 := BallValue.div_pos_direct hTol (by decide +kernel)
  obtain ⟨δ1, hδ1, hC1⟩ := evalPolyInRingEval_approx_close (p + q) z hT16
  obtain ⟨δ2, hδ2, hC2⟩ := evalPolyInRingEval_approx_close p z hT16
  obtain ⟨δ3, hδ3, hC3⟩ := evalPolyInRingEval_approx_close q z hT16
  obtain ⟨δ4, hδ4, hCA⟩ := add_approx_close (evalPolyInRingEval BallValue.ringEval p z)
    (evalPolyInRingEval BallValue.ringEval q z) hT16
  let d := min tol (min δ1 (min δ2 (min δ3 δ4)))
  have hdPos : 0 < d := rat_lt_min_cc hTol (rat_lt_min_cc hδ1 (rat_lt_min_cc hδ2 (rat_lt_min_cc hδ3 hδ4)))
  refine ⟨d, hdPos, rat_min_le_left_cc _ _, ?_⟩
  have hR1 : d ≤ min δ1 (min δ2 (min δ3 δ4)) := rat_min_le_right_cc tol (min δ1 (min δ2 (min δ3 δ4)))
  have hR2 := le_trans hR1 (rat_min_le_right_cc _ _)
  have hR3 := le_trans hR2 (rat_min_le_right_cc _ _)
  have hEq : (ratToGaussPoly (p + q)).eval (z.approx d hdPos) =
      (ratToGaussPoly p).eval (z.approx d hdPos) + (ratToGaussPoly q).eval (z.approx d hdPos) := by
    rw [ratToGaussPoly_add, DensePolynomial.eval_add]
  have hSplit : (evalPolyInRingEval BallValue.ringEval (p + q) z).approx d hdPos -
      (BallValue.add (evalPolyInRingEval BallValue.ringEval p z)
        (evalPolyInRingEval BallValue.ringEval q z)).approx d hdPos =
      ((evalPolyInRingEval BallValue.ringEval (p + q) z).approx d hdPos -
        (ratToGaussPoly (p + q)).eval (z.approx d hdPos)) +
      (-((evalPolyInRingEval BallValue.ringEval p z).approx d hdPos - (ratToGaussPoly p).eval (z.approx d hdPos))) +
      (-((evalPolyInRingEval BallValue.ringEval q z).approx d hdPos - (ratToGaussPoly q).eval (z.approx d hdPos))) +
      (-((BallValue.add (evalPolyInRingEval BallValue.ringEval p z)
          (evalPolyInRingEval BallValue.ringEval q z)).approx d hdPos -
        ((evalPolyInRingEval BallValue.ringEval p z).approx d hdPos +
          (evalPolyInRingEval BallValue.ringEval q z).approx d hdPos))) := by
    rw [hEq]; ring1
  calc normSq ((evalPolyInRingEval BallValue.ringEval (p + q) z).approx d hdPos -
        (BallValue.add (evalPolyInRingEval BallValue.ringEval p z)
          (evalPolyInRingEval BallValue.ringEval q z)).approx d hdPos)
      = normSq _ := by rw [← hSplit]
    _ ≤ 4 * (normSq _ + normSq _ + normSq _ + normSq _) := BallValue.normSq_add4_le _ _ _ _
    _ = 4 * (normSq ((evalPolyInRingEval BallValue.ringEval (p + q) z).approx d hdPos -
            (ratToGaussPoly (p + q)).eval (z.approx d hdPos)) +
          normSq ((evalPolyInRingEval BallValue.ringEval p z).approx d hdPos -
            (ratToGaussPoly p).eval (z.approx d hdPos)) +
          normSq ((evalPolyInRingEval BallValue.ringEval q z).approx d hdPos -
            (ratToGaussPoly q).eval (z.approx d hdPos)) +
          normSq ((BallValue.add (evalPolyInRingEval BallValue.ringEval p z)
              (evalPolyInRingEval BallValue.ringEval q z)).approx d hdPos -
            ((evalPolyInRingEval BallValue.ringEval p z).approx d hdPos +
              (evalPolyInRingEval BallValue.ringEval q z).approx d hdPos))) := by
        rw [normSq_neg, normSq_neg, normSq_neg]
    _ ≤ 4 * (tol / 16 + tol / 16 + tol / 16 + tol / 16) :=
        mul_le_mul_of_nonneg_left_direct
          (add_le_add_direct (add_le_add_direct
            (add_le_add_direct (hC1 d hdPos (le_trans hR1 (rat_min_le_left_cc _ _)))
              (hC2 d hdPos (le_trans hR2 (rat_min_le_left_cc _ _))))
            (hC3 d hdPos (le_trans hR3 (rat_min_le_left_cc _ _))))
            (hCA d hdPos (le_trans hR3 (rat_min_le_right_cc _ _))))
          (by decide +kernel)
    _ = 16 * (tol / 16) := by ring1
    _ = tol := by rw [mul_comm, div_mul_cancel_of_ne tol 16 (by decide +kernel)]

private theorem evalRatBall_mul (p q : DensePolynomial Rational) (z : BallValue) :
    BallValue.ApproxEq (evalPolyInRingEval BallValue.ringEval (p * q) z)
      (BallValue.mul (evalPolyInRingEval BallValue.ringEval p z) (evalPolyInRingEval BallValue.ringEval q z)) := by
  apply BallValue.approxEq_of_limit
  intro tol hTol
  let P := evalPolyInRingEval BallValue.ringEval p z
  let Q := evalPolyInRingEval BallValue.ringEval q z
  have hT16 : 0 < tol / 16 := BallValue.div_pos_direct hTol (by decide +kernel)
  obtain ⟨δ1, hδ1, hC1⟩ := evalPolyInRingEval_approx_close (p * q) z hT16
  obtain ⟨δ2, hδ2, hCM⟩ := mul_approx_close P Q hT16
  obtain ⟨δ3, hδ3, hC2⟩ := evalPolyInRingEval_approx_close p z (BallValue.div_pos_direct hT16 Q.bound_pos)
  -- Bound `normSq ((ratToGaussPoly p).eval (z.approx d))` by `2 * (P.bound + 1)` when `d ≤ δ3` and `normSq diff ≤ 1`:
  let pLim := 2 * (P.bound + 1)
  have hpLimPos : 0 < pLim := mul_pos_direct (by decide +kernel) (lt_of_lt_of_le P.bound_pos (by
    calc P.bound = P.bound + 0 := by ring1
      _ ≤ P.bound + 1 := add_le_add_direct (le_refl _) (by decide +kernel)))
  obtain ⟨δ3', hδ3', hC2b⟩ := evalPolyInRingEval_approx_close p z (by decide +kernel : (0 : Rational) < 1)
  obtain ⟨δ4, hδ4, hC3⟩ := evalPolyInRingEval_approx_close q z (BallValue.div_pos_direct hT16 hpLimPos)
  let d := min 1 (min tol (min δ1 (min δ2 (min δ3 (min δ3' δ4)))))
  have hdPos : 0 < d := rat_lt_min_cc (by decide +kernel) (rat_lt_min_cc hTol
    (rat_lt_min_cc hδ1 (rat_lt_min_cc hδ2 (rat_lt_min_cc hδ3 (rat_lt_min_cc hδ3' hδ4)))))
  have hd1 : d ≤ 1 := rat_min_le_left_cc _ _
  have hR0 : d ≤ min tol (min δ1 (min δ2 (min δ3 (min δ3' δ4)))) :=
    rat_min_le_right_cc 1 (min tol (min δ1 (min δ2 (min δ3 (min δ3' δ4)))))
  have hdTol : d ≤ tol := le_trans hR0 (rat_min_le_left_cc _ _)
  have hR1 := le_trans hR0 (rat_min_le_right_cc _ _)
  have hR2 := le_trans hR1 (rat_min_le_right_cc _ _)
  have hR3 := le_trans hR2 (rat_min_le_right_cc _ _)
  have hR4 := le_trans hR3 (rat_min_le_right_cc _ _)
  refine ⟨d, hdPos, hdTol, ?_⟩
  let w := z.approx d hdPos
  have hEq : (ratToGaussPoly (p * q)).eval w = (ratToGaussPoly p).eval w * (ratToGaussPoly q).eval w := by
    rw [ratToGaussPoly_mul, DensePolynomial.eval_mul]
  have hPValBound : normSq ((ratToGaussPoly p).eval w) ≤ pLim := by
    have hSp : (ratToGaussPoly p).eval w = P.approx d hdPos + (-(P.approx d hdPos - (ratToGaussPoly p).eval w)) := by
      ring1
    calc normSq ((ratToGaussPoly p).eval w)
        = normSq _ := by rw [← hSp]
      _ ≤ 2 * (normSq (P.approx d hdPos) + normSq (-(P.approx d hdPos - (ratToGaussPoly p).eval w))) :=
          normSq_add_le_two _ _
      _ = 2 * (normSq (P.approx d hdPos) + normSq (P.approx d hdPos - (ratToGaussPoly p).eval w)) := by rw [normSq_neg]
      _ ≤ 2 * (P.bound + 1) :=
          mul_le_mul_of_nonneg_left_direct
            (add_le_add_direct (P.normSq_approx_le_bound hdPos hd1)
              (hC2b d hdPos (le_trans hR4 (rat_min_le_left_cc _ _))))
            (by decide +kernel)
  have hSplit : (evalPolyInRingEval BallValue.ringEval (p * q) z).approx d hdPos - (BallValue.mul P Q).approx d hdPos =
      ((evalPolyInRingEval BallValue.ringEval (p * q) z).approx d hdPos - (ratToGaussPoly (p * q)).eval w) +
      (-((BallValue.mul P Q).approx d hdPos - P.approx d hdPos * Q.approx d hdPos)) +
      (-((P.approx d hdPos - (ratToGaussPoly p).eval w) * Q.approx d hdPos)) +
      (-((ratToGaussPoly p).eval w * (Q.approx d hdPos - (ratToGaussPoly q).eval w))) := by
    rw [hEq]; ring1
  have hT3 : normSq ((P.approx d hdPos - (ratToGaussPoly p).eval w) * Q.approx d hdPos) ≤ tol / 16 := by
    rw [normSq_mul]
    calc normSq (P.approx d hdPos - (ratToGaussPoly p).eval w) * normSq (Q.approx d hdPos)
        ≤ ((tol / 16) / Q.bound) * Q.bound :=
            mul_le_mul_direct (hC2 d hdPos (le_trans hR3 (rat_min_le_left_cc _ _)))
              (Q.normSq_approx_le_bound hdPos hd1) (normSq_nonneg _) (BallValue.div_pos_direct hT16 Q.bound_pos).le
      _ = tol / 16 := div_mul_cancel_of_ne _ Q.bound Q.bound_pos.ne'
  have hT4 : normSq ((ratToGaussPoly p).eval w * (Q.approx d hdPos - (ratToGaussPoly q).eval w)) ≤ tol / 16 := by
    rw [normSq_mul]
    calc normSq ((ratToGaussPoly p).eval w) * normSq (Q.approx d hdPos - (ratToGaussPoly q).eval w)
        ≤ pLim * ((tol / 16) / pLim) :=
            mul_le_mul_direct hPValBound (hC3 d hdPos (le_trans hR4 (rat_min_le_right_cc _ _)))
              (normSq_nonneg _) hpLimPos.le
      _ = tol / 16 := by rw [mul_comm]; exact div_mul_cancel_of_ne _ pLim hpLimPos.ne'
  calc normSq ((evalPolyInRingEval BallValue.ringEval (p * q) z).approx d hdPos - (BallValue.mul P Q).approx d hdPos)
      = normSq _ := by rw [← hSplit]
    _ ≤ 4 * (normSq _ + normSq _ + normSq _ + normSq _) := BallValue.normSq_add4_le _ _ _ _
    _ = 4 * (normSq ((evalPolyInRingEval BallValue.ringEval (p * q) z).approx d hdPos -
            (ratToGaussPoly (p * q)).eval w) +
          normSq ((BallValue.mul P Q).approx d hdPos - P.approx d hdPos * Q.approx d hdPos) +
          normSq ((P.approx d hdPos - (ratToGaussPoly p).eval w) * Q.approx d hdPos) +
          normSq ((ratToGaussPoly p).eval w * (Q.approx d hdPos - (ratToGaussPoly q).eval w))) := by
        rw [normSq_neg, normSq_neg, normSq_neg]
    _ ≤ 4 * (tol / 16 + tol / 16 + tol / 16 + tol / 16) :=
        mul_le_mul_of_nonneg_left_direct
          (add_le_add_direct (add_le_add_direct
            (add_le_add_direct (hC1 d hdPos (le_trans hR1 (rat_min_le_left_cc _ _)))
              (hCM d hdPos (le_trans hR2 (rat_min_le_left_cc _ _)))) hT3) hT4)
          (by decide +kernel)
    _ = 16 * (tol / 16) := by ring1
    _ = tol := by rw [mul_comm, div_mul_cancel_of_ne tol 16 (by decide +kernel)]

private theorem evalRatBall_constant (c : Rational) (z : BallValue) :
    BallValue.ApproxEq (evalPolyInRingEval BallValue.ringEval (DensePolynomial.constant c) z)
      (BallValue.ofGaussian ⟨c, 0⟩) :=
  BallValue.approxEq_trans
    (BallValue.ringEval.equivalence.add_congr (ballValue_ring_zero_mul z) (BallValue.approxEq_refl _))
    (BallValue.ringEval.arithmetic.zero_add _)

/-- Constructive splitting of a vanishing product of pairwise-distinct linear factors
`∏ (w - φ(r_i)) ≈ 0` in `BallValue` using `RadicalEvalDomain.ballValue.coprime_mul_zero`. -/
private theorem select_distinct_root_ballValue {N : Nat} {L : FinFieldExt Rational N}
    (φ : GaloisComplexEmbedding L) (w : BallValue) :
    (rs : List (AlgElem L.toFinAlgebra)) → rs.Nodup →
    BallValue.IsZero (rs.foldl (fun acc r => BallValue.mul acc (BallValue.sub w (φ.map r))) BallValue.one) →
    ∃ r ∈ rs, BallValue.ApproxEq w (φ.map r)
  | [], _, h0 => by
      exfalso
      have hAt := h0 (1 / 64) (by decide +kernel)
      have hNot : ¬ normSq ((1 : Canonical) - 0) ≤ 32 * (1 / 64 : Rational) := by decide +kernel
      exact hNot hAt
  | a :: rest, hNodup, h0 => by
      have hNotMem : a ∉ rest := by
        cases hNodup with | cons hN _ => exact fun hm => hN a hm rfl
      have hRestNodup : rest.Nodup := by
        cases hNodup with | cons _ hT => exact hT
      let prodRest (xs : List (AlgElem L.toFinAlgebra)) : BallValue :=
        xs.foldl (fun acc r => BallValue.mul acc (BallValue.sub w (φ.map r))) BallValue.one
      have hFoldMul : ∀ (xs : List (AlgElem L.toFinAlgebra)) (init : BallValue),
          BallValue.ApproxEq (xs.foldl (fun acc r => BallValue.mul acc (BallValue.sub w (φ.map r))) init)
            (BallValue.mul init (prodRest xs)) := by
        intro xs
        induction xs with
        | nil => intro init; exact BallValue.approxEq_symm (ballValue_ring_mul_one init)
        | cons x xs ih =>
            intro init
            change BallValue.ApproxEq
              (xs.foldl (fun acc r => BallValue.mul acc (BallValue.sub w (φ.map r)))
                (BallValue.mul init (BallValue.sub w (φ.map x))))
              (BallValue.mul init (xs.foldl (fun acc r => BallValue.mul acc (BallValue.sub w (φ.map r)))
                (BallValue.mul BallValue.one (BallValue.sub w (φ.map x)))))
            have hL := ih (BallValue.mul init (BallValue.sub w (φ.map x)))
            have hR := ih (BallValue.mul BallValue.one (BallValue.sub w (φ.map x)))
            have hOneX := BallValue.ringEval.arithmetic.one_mul (BallValue.sub w (φ.map x))
            exact BallValue.approxEq_trans hL
              (BallValue.approxEq_trans (BallValue.ringEval.arithmetic.mul_assoc init (BallValue.sub w (φ.map x))
                (prodRest xs))
                (BallValue.ringEval.equivalence.mul_congr (BallValue.approxEq_refl init)
                  (BallValue.approxEq_symm (BallValue.approxEq_trans hR
                    (BallValue.ringEval.equivalence.mul_congr hOneX (BallValue.approxEq_refl (prodRest xs)))))))
      -- Show `(w - φ a) * prodRest rest ≈ 0`:
      have hMulZero : BallValue.IsZero (BallValue.mul (BallValue.sub w (φ.map a)) (prodRest rest)) := by
        have h1 : BallValue.ApproxEq
            ((a :: rest).foldl (fun acc r => BallValue.mul acc (BallValue.sub w (φ.map r))) BallValue.one)
            (BallValue.mul (BallValue.sub w (φ.map a)) (prodRest rest)) := by
          change BallValue.ApproxEq
            (rest.foldl (fun acc r => BallValue.mul acc (BallValue.sub w (φ.map r)))
              (BallValue.mul BallValue.one (BallValue.sub w (φ.map a))))
            (BallValue.mul (BallValue.sub w (φ.map a)) (prodRest rest))
          exact BallValue.approxEq_trans (hFoldMul rest (BallValue.mul BallValue.one (BallValue.sub w (φ.map a))))
            (BallValue.ringEval.equivalence.mul_congr (BallValue.ringEval.arithmetic.one_mul _)
              (BallValue.approxEq_refl _))
        exact BallValue.approxEq_trans (BallValue.approxEq_symm h1) h0
      -- Build Bezout witness `s * (w - φ a) + t * prodRest rest ≈ 1` by induction on `rest`!
      have hBez : ∀ (xs : List (AlgElem L.toFinAlgebra)), a ∉ xs →
          ∃ s t : BallValue, BallValue.ApproxEq
            (BallValue.add (BallValue.mul s (BallValue.sub w (φ.map a))) (BallValue.mul t (prodRest xs)))
            BallValue.one := by
        intro xs
        induction xs with
        | nil =>
            intro _
            refine ⟨BallValue.zero, BallValue.one, ?_⟩
            exact BallValue.approxEq_trans
              (BallValue.ringEval.equivalence.add_congr (ballValue_ring_zero_mul _)
                (BallValue.ringEval.arithmetic.one_mul _))
              (BallValue.ringEval.arithmetic.zero_add _)
        | cons b bs ihb =>
            intro haNot
            have hab : a ≠ b := fun h => haNot (h ▸ List.mem_cons_self)
            have haNotBs : a ∉ bs := fun hm => haNot (List.mem_cons_of_mem b hm)
            obtain ⟨s1, t1, hB1⟩ := ihb haNotBs
            -- Pairwise Bezout for `(w - φ a)` and `(w - φ b)`:
            -- Let `c = (a - b)⁻¹ ∈ L`: `φ(-c) * (w - φ a) + φ(c) * (w - φ b) ≈ φ(c) * (φ a - φ b) ≈ φ(1) ≈ 1`!
            have habSub : a - b ≠ 0 := fun h0 => hab (by
              calc a = (a - b) + b := by ring1
                _ = 0 + b := by rw [h0]
                _ = b := zero_add _)
            let c : AlgElem L.toFinAlgebra := (a - b)⁻¹
            have hPair : BallValue.ApproxEq
                (BallValue.add (BallValue.mul (BallValue.neg (φ.map c)) (BallValue.sub w (φ.map a)))
                  (BallValue.mul (φ.map c) (BallValue.sub w (φ.map b))))
                BallValue.one := by
              have hStep1 : BallValue.ApproxEq
                  (BallValue.add (BallValue.mul (BallValue.neg (φ.map c)) (BallValue.sub w (φ.map a)))
                    (BallValue.mul (φ.map c) (BallValue.sub w (φ.map b))))
                  (BallValue.mul (φ.map c) (BallValue.add (BallValue.neg (BallValue.sub w (φ.map a)))
                    (BallValue.sub w (φ.map b)))) := by
                have hNegM : BallValue.ApproxEq
                    (BallValue.mul (BallValue.neg (φ.map c)) (BallValue.sub w (φ.map a)))
                    (BallValue.mul (φ.map c) (BallValue.neg (BallValue.sub w (φ.map a)))) :=
                  BallValue.approxEq_trans (BallValue.ringEval.arithmetic.mul_comm _ _)
                    (BallValue.approxEq_trans (ballValue_ring_mul_neg _ _)
                      (BallValue.approxEq_trans (BallValue.ringEval.equivalence.neg_congr
                        (BallValue.ringEval.arithmetic.mul_comm _ _))
                        (BallValue.approxEq_symm (ballValue_ring_mul_neg _ _))))
                exact BallValue.approxEq_trans (BallValue.ringEval.equivalence.add_congr hNegM
                  (BallValue.approxEq_refl _))
                  (BallValue.approxEq_symm (BallValue.ringEval.arithmetic.left_distrib _ _ _))
              have hDiff : BallValue.ApproxEq
                  (BallValue.add (BallValue.neg (BallValue.sub w (φ.map a))) (BallValue.sub w (φ.map b)))
                  (φ.map (a - b)) := by
                have hSubDef : ∀ u v : BallValue,
                    BallValue.ApproxEq (BallValue.sub u v) (BallValue.add u (BallValue.neg v)) :=
                  fun u v => BallValue.ringEval.arithmetic.sub_eq_add_neg u v
                have hNegAdd : ∀ u v : BallValue, BallValue.ApproxEq (BallValue.neg (BallValue.add u v))
                    (BallValue.add (BallValue.neg u) (BallValue.neg v)) := fun u v => by
                  intro e he
                  have hEq : (BallValue.neg (BallValue.add u v)).approx e he =
                      (BallValue.add (BallValue.neg u) (BallValue.neg v)).approx e he := by
                    change -(u.approx _ _ + v.approx _ _) = -(u.approx _ _) + -(v.approx _ _); ring1
                  rw [hEq, sub_self, normSq_zero]
                  exact mul_nonneg_direct (by decide +kernel) he.le
                have hNegNeg : ∀ u : BallValue, BallValue.ApproxEq (BallValue.neg (BallValue.neg u)) u := fun u => by
                  intro e he
                  have hEq : (BallValue.neg (BallValue.neg u)).approx e he = u.approx e he := by
                    change -(-(u.approx e he)) = u.approx e he; ring1
                  rw [hEq, sub_self, normSq_zero]
                  exact mul_nonneg_direct (by decide +kernel) he.le
                have h1 := BallValue.ringEval.equivalence.add_congr
                  (BallValue.approxEq_trans (BallValue.ringEval.equivalence.neg_congr (hSubDef w (φ.map a)))
                    (BallValue.approxEq_trans (hNegAdd w (BallValue.neg (φ.map a)))
                      (BallValue.ringEval.equivalence.add_congr (BallValue.approxEq_refl _) (hNegNeg (φ.map a)))))
                  (hSubDef w (φ.map b))
                -- `((-w) + φ a) + (w + (-φ b)) ≈ φ a + (-φ b) ≈ φ(a - b)`!
                have hCancel : BallValue.ApproxEq
                    (BallValue.add (BallValue.add (BallValue.neg w) (φ.map a))
                      (BallValue.add w (BallValue.neg (φ.map b))))
                    (BallValue.add (φ.map a) (BallValue.neg (φ.map b))) :=
                  BallValue.approxEq_trans (BallValue.ringEval.arithmetic.add_assoc (BallValue.neg w) (φ.map a) _)
                    (BallValue.approxEq_trans
                      (BallValue.ringEval.equivalence.add_congr (BallValue.approxEq_refl _)
                        (BallValue.approxEq_trans (BallValue.approxEq_symm (BallValue.ringEval.arithmetic.add_assoc
                          (φ.map a) w _))
                          (BallValue.ringEval.equivalence.add_congr (BallValue.ringEval.arithmetic.add_comm (φ.map a) w)
                            (BallValue.approxEq_refl _))))
                      (BallValue.approxEq_trans
                        (BallValue.ringEval.equivalence.add_congr (BallValue.approxEq_refl _)
                          (BallValue.ringEval.arithmetic.add_assoc w (φ.map a) _))
                        (BallValue.approxEq_trans
                          (BallValue.approxEq_symm (BallValue.ringEval.arithmetic.add_assoc (BallValue.neg w) w _))
                          (BallValue.approxEq_trans
                            (BallValue.ringEval.equivalence.add_congr (BallValue.ringEval.arithmetic.neg_add_cancel w)
                              (BallValue.approxEq_refl _))
                            (BallValue.ringEval.arithmetic.zero_add _)))))
                exact BallValue.approxEq_trans h1
                  (BallValue.approxEq_trans hCancel
                    (BallValue.approxEq_trans (BallValue.approxEq_symm (hSubDef (φ.map a) (φ.map b)))
                      (BallValue.approxEq_symm (φ.map_sub a b))))
              have hProd1 : BallValue.ApproxEq (BallValue.mul (φ.map c) (φ.map (a - b))) BallValue.one := by
                have hC : c * (a - b) = 1 := (mul_comm c (a - b)).trans (ExplicitField.mul_inv_cancel (a - b) habSub)
                exact BallValue.approxEq_trans (BallValue.approxEq_symm (φ.map_mul c (a - b)))
                  (hC ▸ φ.map_one)
              exact BallValue.approxEq_trans hStep1
                (BallValue.approxEq_trans (BallValue.ringEval.equivalence.mul_congr
                  (BallValue.approxEq_refl _) hDiff) hProd1)
            -- Combine `s1 * U + t1 * P ≈ 1` and `s2 * U + t2 * B ≈ 1`:
            -- `(s1 + t1 * s2 * P) * U + (t1 * t2) * (B * P) ≈ 1`!
            let s2 := BallValue.neg (φ.map c)
            let t2 := φ.map c
            let U := BallValue.sub w (φ.map a)
            let B := BallValue.sub w (φ.map b)
            let P := prodRest bs
            have hProdCons : BallValue.ApproxEq (prodRest (b :: bs)) (BallValue.mul B P) := by
              change BallValue.ApproxEq
                (bs.foldl (fun acc r => BallValue.mul acc (BallValue.sub w (φ.map r)))
                  (BallValue.mul BallValue.one B))
                (BallValue.mul B P)
              exact BallValue.approxEq_trans (hFoldMul bs (BallValue.mul BallValue.one B))
                (BallValue.ringEval.equivalence.mul_congr (BallValue.ringEval.arithmetic.one_mul B)
                  (BallValue.approxEq_refl P))
            refine ⟨BallValue.add s1 (BallValue.mul (BallValue.mul t1 s2) P), BallValue.mul t1 t2, ?_⟩
            -- `(s1 + t1 * s2 * P) * U + (t1 * t2) * prodRest (b :: bs)`
            -- `≈ s1 * U + t1 * (s2 * U + t2 * B) * P ≈ s1 * U + t1 * P ≈ 1`!
            have hRD : ∀ x y z : BallValue, BallValue.ApproxEq (BallValue.mul (BallValue.add x y) z)
                (BallValue.add (BallValue.mul x z) (BallValue.mul y z)) := fun x y z =>
              BallValue.approxEq_trans (BallValue.ringEval.arithmetic.mul_comm _ _)
                (BallValue.approxEq_trans (BallValue.ringEval.arithmetic.left_distrib z x y)
                  (BallValue.ringEval.equivalence.add_congr (BallValue.ringEval.arithmetic.mul_comm z x)
                    (BallValue.ringEval.arithmetic.mul_comm z y)))
            have hTerm2 : BallValue.ApproxEq (BallValue.mul (BallValue.mul t1 t2) (prodRest (b :: bs)))
                (BallValue.mul (BallValue.mul t1 (BallValue.mul t2 B)) P) :=
              BallValue.approxEq_trans (BallValue.ringEval.equivalence.mul_congr (BallValue.approxEq_refl _) hProdCons)
                (BallValue.approxEq_trans (BallValue.ringEval.arithmetic.mul_assoc t1 t2 (BallValue.mul B P))
                  (BallValue.approxEq_trans
                    (BallValue.ringEval.equivalence.mul_congr (BallValue.approxEq_refl t1)
                      (BallValue.approxEq_symm (BallValue.ringEval.arithmetic.mul_assoc t2 B P)))
                    (BallValue.approxEq_symm (BallValue.ringEval.arithmetic.mul_assoc t1 (BallValue.mul t2 B) P))))
            have hTerm1b : BallValue.ApproxEq (BallValue.mul (BallValue.mul (BallValue.mul t1 s2) P) U)
                (BallValue.mul (BallValue.mul t1 (BallValue.mul s2 U)) P) :=
              BallValue.approxEq_trans (BallValue.ringEval.arithmetic.mul_assoc (BallValue.mul t1 s2) P U)
                (BallValue.approxEq_trans
                  (BallValue.ringEval.equivalence.mul_congr (BallValue.approxEq_refl _)
                    (BallValue.ringEval.arithmetic.mul_comm P U))
                  (BallValue.approxEq_trans
                    (BallValue.approxEq_symm (BallValue.ringEval.arithmetic.mul_assoc (BallValue.mul t1 s2) U P))
                    (BallValue.ringEval.equivalence.mul_congr (BallValue.ringEval.arithmetic.mul_assoc t1 s2 U)
                      (BallValue.approxEq_refl P))))
            have hMid : BallValue.ApproxEq
                (BallValue.add (BallValue.mul (BallValue.mul t1 (BallValue.mul s2 U)) P)
                  (BallValue.mul (BallValue.mul t1 (BallValue.mul t2 B)) P))
                (BallValue.mul t1 P) :=
              BallValue.approxEq_trans (BallValue.approxEq_symm (hRD _ _ P))
                (BallValue.ringEval.equivalence.mul_congr
                  (BallValue.approxEq_trans (BallValue.approxEq_symm
                    (BallValue.ringEval.arithmetic.left_distrib t1 _ _))
                    (BallValue.approxEq_trans (BallValue.ringEval.equivalence.mul_congr
                      (BallValue.approxEq_refl t1) hPair)
                      (ballValue_ring_mul_one t1)))
                  (BallValue.approxEq_refl P))
            exact BallValue.approxEq_trans (BallValue.ringEval.equivalence.add_congr (hRD s1 _ U) hTerm2)
              (BallValue.approxEq_trans (BallValue.ringEval.arithmetic.add_assoc (BallValue.mul s1 U) _ _)
                (BallValue.approxEq_trans
                  (BallValue.ringEval.equivalence.add_congr (BallValue.approxEq_refl _)
                    (BallValue.approxEq_trans (BallValue.ringEval.equivalence.add_congr hTerm1b
                      (BallValue.approxEq_refl _)) hMid))
                  hB1))
      obtain ⟨s, t, hBezSt⟩ := hBez rest hNotMem
      match ballValue_coprime_mul_zero hMulZero hBezSt with
      | PSum.inl hA0 =>
          refine ⟨a, List.mem_cons_self, ?_⟩
          -- From `IsZero (sub w (φ a))`, deduce `ApproxEq w (φ a)`!
          have h1 := BallValue.approxEq_trans
            (BallValue.approxEq_symm (BallValue.ringEval.arithmetic.sub_eq_add_neg w (φ.map a))) hA0
          have h2 := BallValue.ringEval.equivalence.add_congr h1 (BallValue.approxEq_refl (φ.map a))
          have h3 := BallValue.approxEq_trans (BallValue.approxEq_symm (BallValue.ringEval.arithmetic.add_assoc w _ _))
            (BallValue.approxEq_trans h2 (BallValue.ringEval.arithmetic.zero_add _))
          have h4 := BallValue.approxEq_trans (BallValue.ringEval.equivalence.add_congr (BallValue.approxEq_refl w)
            (BallValue.ringEval.arithmetic.neg_add_cancel (φ.map a))) (ballValue_ring_add_zero w)
          exact BallValue.approxEq_trans (BallValue.approxEq_symm h4) h3
      | PSum.inr hRest0 =>
          obtain ⟨r, hrMem, hrEq⟩ := select_distinct_root_ballValue φ w rest hRestNodup hRest0
          exact ⟨r, List.mem_cons_of_mem a hrMem, hrEq⟩

private def liftPolyToAlg {K : Type*} [ExplicitField K] {N : Nat} (L : FinFieldExt K N)
    (p : DensePolynomial K) : DensePolynomial (AlgElem L.toFinAlgebra) :=
  ⟨p.coeffs.map AlgElem.scalar⟩

private theorem eval_liftPolyToAlg {K : Type*} [ExplicitField K] {N : Nat} (L : FinFieldExt K N)
    (p : DensePolynomial K) (x : AlgElem L.toFinAlgebra) :
    (liftPolyToAlg L p).eval x = evalPolyAlg p x := by
  have hGo : ∀ (cs : List K) (acc : AlgElem L.toFinAlgebra),
      (cs.map AlgElem.scalar).foldl (fun a c => a * x + c) acc =
        cs.foldl (fun a c => a * x + AlgElem.scalar c) acc := by
    intro cs
    induction cs with
    | nil => intro _; rfl
    | cons c rest ih => intro acc; exact ih _
  exact hGo p.coeffs 0

private theorem list_map_mem_cc {α β : Type*} (f : α → β) {l : List α} {a : α} (h : a ∈ l) :
    f a ∈ l.map f := by
  induction l with
  | nil => nomatch h
  | cons y ys ih =>
      cases h with
      | head => exact List.mem_cons_self
      | tail _ ht => exact List.mem_cons_of_mem (f y) (ih ht)

private theorem list_map_mem_elim_cc {α β : Type*} (f : α → β) {l : List α} {b : β} (h : b ∈ l.map f) :
    ∃ a ∈ l, f a = b := by
  induction l with
  | nil => nomatch h
  | cons y ys ih =>
      cases h with
      | head => exact ⟨y, List.mem_cons_self, rfl⟩
      | tail _ ht =>
          obtain ⟨a, ha, hfa⟩ := ih ht
          exact ⟨a, List.mem_cons_of_mem y ha, hfa⟩

private theorem list_map_nodup_cc {α β : Type*} {f : α → β} (hf : ∀ x y, f x = f y → x = y)
    {l : List α} (hN : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons y ys ih =>
      cases hN with
      | cons hNot hT =>
          apply List.Pairwise.cons _ (ih hT)
          intro b hb hEq
          obtain ⟨a, ha, rfl⟩ := list_map_mem_elim_cc f hb
          exact hNot a ha (hf y a hEq)

private theorem list_map_length_cc {α β : Type*} (f : α → β) (l : List α) : (l.map f).length = l.length := by
  induction l with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

private def finListCC : (n : Nat) → List (Fin n)
  | 0 => []
  | k + 1 => ⟨0, Nat.zero_lt_succ k⟩ :: (finListCC k).map Fin.succ

private theorem finListCC_length : (n : Nat) → (finListCC n).length = n
  | 0 => rfl
  | k + 1 => congrArg Nat.succ ((list_map_length_cc Fin.succ (finListCC k)).trans (finListCC_length k))

private theorem finListCC_mem : {n : Nat} → (x : Fin n) → x ∈ finListCC n
  | 0, x => Fin.elim0 x
  | k + 1, x => by
      cases x using Fin.cases with
      | zero => exact List.mem_cons_self
      | succ j => exact List.mem_cons_of_mem _ (list_map_mem_cc Fin.succ (finListCC_mem j))

private theorem finListCC_nodup : (n : Nat) → (finListCC n).Nodup
  | 0 => List.Pairwise.nil
  | k + 1 => by
      apply List.Pairwise.cons _ (list_map_nodup_cc (fun _ _ h => Fin.succ_inj.mp h) (finListCC_nodup k))
      intro b hb hEq
      obtain ⟨j, _, rfl⟩ := list_map_mem_elim_cc Fin.succ hb
      have hV := congrArg Fin.val hEq
      cases hV

private theorem eval_polyProdFin_linear {K : Type*} [ExplicitField K] [DecidableEq K] :
    {n : Nat} → (rs : Fin n → K) → (x : K) →
    (polyProdFin (fun i : Fin n => (⟨[1, -rs i]⟩ : DensePolynomial K))).eval x =
      ringProdFin (fun i : Fin n => x - rs i)
  | 0, _, _ => by
      change (DensePolynomial.constant (1 : K)).eval _ = 1
      exact DensePolynomial.eval_constant 1 _
  | n + 1, rs, x => by
      change ((⟨[1, -rs 0]⟩ : DensePolynomial K) *
        polyProdFin (fun i : Fin n => (⟨[1, -rs i.succ]⟩ : DensePolynomial K))).eval x =
        (x - rs 0) * ringProdFin (fun i : Fin n => x - rs i.succ)
      rw [DensePolynomial.eval_mul, eval_polyProdFin_linear (fun i => rs i.succ) x]
      have hLin : (⟨[1, -rs 0]⟩ : DensePolynomial K).eval x = x - rs 0 := by
        change (0 * x + 1) * x + (-rs 0) = x - rs 0; ring1
      rw [hLin]

private def evalPolyLInBall {N : Nat} {L : FinFieldExt Rational N}
    (φ : GaloisComplexEmbedding L) (p : DensePolynomial (AlgElem L.toFinAlgebra)) (w : BallValue) : BallValue :=
  p.coeffs.foldl (fun acc c => BallValue.add (BallValue.mul acc w) (φ.map c)) BallValue.zero

private theorem evalPolyLInBall_foldl_congr {N : Nat} {L : FinFieldExt Rational N}
    (φ : GaloisComplexEmbedding L) (w : BallValue) (cs : List (AlgElem L.toFinAlgebra))
    {a1 a2 : BallValue} (h : BallValue.ApproxEq a1 a2) :
    BallValue.ApproxEq
      (cs.foldl (fun acc c => BallValue.add (BallValue.mul acc w) (φ.map c)) a1)
      (cs.foldl (fun acc c => BallValue.add (BallValue.mul acc w) (φ.map c)) a2) := by
  induction cs generalizing a1 a2 with
  | nil => exact h
  | cons _ _ ih =>
      exact ih (BallValue.ringEval.equivalence.add_congr (BallValue.ringEval.equivalence.mul_congr h
        (BallValue.approxEq_refl w))
        (BallValue.approxEq_refl _))

private theorem dropWhile_cons_cc {α : Type*} (p : α → Bool) (a : α) (as : List α) :
    (a :: as).dropWhile p = if p a then as.dropWhile p else a :: as := by
  cases h : p a with
  | true =>
      change (match p a with | true => as.dropWhile p | false => a :: as) = _
      rw [h]; rfl
  | false =>
      change (match p a with | true => as.dropWhile p | false => a :: as) = _
      rw [h]; rfl

private theorem evalPolyLInBall_normalize {N : Nat} {L : FinFieldExt Rational N}
    (φ : GaloisComplexEmbedding L) (p : DensePolynomial (AlgElem L.toFinAlgebra)) (w : BallValue) :
    BallValue.ApproxEq (evalPolyLInBall φ p.normalize w) (evalPolyLInBall φ p w) := by
  have hDrop : ∀ cs : List (AlgElem L.toFinAlgebra),
      BallValue.ApproxEq
        ((cs.dropWhile (fun x => decide (x = 0))).foldl
          (fun acc c => BallValue.add (BallValue.mul acc w) (φ.map c)) BallValue.zero)
        (cs.foldl (fun acc c => BallValue.add (BallValue.mul acc w) (φ.map c)) BallValue.zero) := by
    intro cs
    induction cs with
    | nil => exact BallValue.approxEq_refl _
    | cons a as ih =>
        rw [dropWhile_cons_cc]
        by_cases ha : a = 0
        · subst ha
          have hD : decide ((0 : AlgElem L.toFinAlgebra) = 0) = true := by
            cases h : decide ((0 : AlgElem L.toFinAlgebra) = 0) with
            | true => rfl | false => exact False.elim (of_decide_eq_false h rfl)
          rw [hD, ite_eq_left rfl, List.foldl_cons]
          have hZ : BallValue.ApproxEq BallValue.zero (BallValue.add (BallValue.mul BallValue.zero w) (φ.map 0)) :=
            BallValue.approxEq_symm (BallValue.approxEq_trans
              (BallValue.ringEval.equivalence.add_congr (ballValue_ring_zero_mul w) φ.map_zero)
                (BallValue.ringEval.arithmetic.zero_add _))
          exact BallValue.approxEq_trans ih (evalPolyLInBall_foldl_congr φ w as hZ)
        · have hD : decide (a = 0) = false := by
            cases h : decide (a = 0) with
            | false => rfl | true => exact False.elim (ha (of_decide_eq_true h))
          rw [hD, ite_eq_right Bool.false_ne_true]
          exact BallValue.approxEq_refl _
  exact hDrop p.coeffs

private theorem evalPolyLInBall_scale {N : Nat} {L : FinFieldExt Rational N}
    (φ : GaloisComplexEmbedding L) (c : AlgElem L.toFinAlgebra)
    (p : DensePolynomial (AlgElem L.toFinAlgebra)) (w : BallValue) :
    BallValue.ApproxEq (evalPolyLInBall φ (DensePolynomial.scale c p) w)
      (BallValue.mul (φ.map c) (evalPolyLInBall φ p w)) := by
  have hGo : ∀ (cs : List (AlgElem L.toFinAlgebra)) (a : BallValue),
      BallValue.ApproxEq
        ((cs.map (fun x => c * x)).foldl (fun acc x => BallValue.add (BallValue.mul acc w) (φ.map x))
          (BallValue.mul (φ.map c) a))
        (BallValue.mul (φ.map c) (cs.foldl (fun acc x => BallValue.add (BallValue.mul acc w) (φ.map x)) a)) := by
    intro cs
    induction cs with
    | nil => intro _; exact BallValue.approxEq_refl _
    | cons x rest ih =>
        intro a
        rw [List.map_cons]
        change BallValue.ApproxEq
          ((rest.map (fun y => c * y)).foldl _
            (BallValue.add (BallValue.mul (BallValue.mul (φ.map c) a) w) (φ.map (c * x))))
          (BallValue.mul (φ.map c) (rest.foldl _ (BallValue.add (BallValue.mul a w) (φ.map x))))
        have hStep : BallValue.ApproxEq
            (BallValue.add (BallValue.mul (BallValue.mul (φ.map c) a) w) (φ.map (c * x)))
            (BallValue.mul (φ.map c) (BallValue.add (BallValue.mul a w) (φ.map x))) :=
          BallValue.approxEq_trans
            (BallValue.ringEval.equivalence.add_congr (BallValue.ringEval.arithmetic.mul_assoc (φ.map c) a w)
              (φ.map_mul c x))
            (BallValue.approxEq_symm (BallValue.ringEval.arithmetic.left_distrib (φ.map c) (BallValue.mul a w)
              (φ.map x)))
        exact BallValue.approxEq_trans (evalPolyLInBall_foldl_congr φ w _ hStep) (ih _)
  have hRaw : BallValue.ApproxEq (evalPolyLInBall φ ⟨p.coeffs.map (fun x => c * x)⟩ w)
      (BallValue.mul (φ.map c) (evalPolyLInBall φ p w)) :=
    BallValue.approxEq_trans
      (evalPolyLInBall_foldl_congr φ w _ (BallValue.approxEq_symm (ballValue_ring_mul_zero (φ.map c))))
      (hGo p.coeffs BallValue.zero)
  exact BallValue.approxEq_trans (evalPolyLInBall_normalize φ ⟨p.coeffs.map (fun x => c * x)⟩ w) hRaw

private theorem evalPolyLInBall_shift1 {N : Nat} {L : FinFieldExt Rational N}
    (φ : GaloisComplexEmbedding L) (p : DensePolynomial (AlgElem L.toFinAlgebra)) (w : BallValue) :
    BallValue.ApproxEq (evalPolyLInBall φ (DensePolynomial.shift 1 p) w)
      (BallValue.mul (evalPolyLInBall φ p w) w) := by
  have hApp : ∀ (cs : List (AlgElem L.toFinAlgebra)) (acc : BallValue),
      (cs ++ [0]).foldl (fun a c => BallValue.add (BallValue.mul a w) (φ.map c)) acc =
        BallValue.add (BallValue.mul
          (cs.foldl (fun a c => BallValue.add (BallValue.mul a w) (φ.map c)) acc) w) (φ.map 0) := by
    intro cs; induction cs with | nil => intro _; rfl | cons _ _ ih => intro acc; exact ih _
  unfold DensePolynomial.shift
  by_cases hz : p.isZero = true
  · rw [ite_eq_left hz]
    have hP0 : BallValue.ApproxEq (evalPolyLInBall φ p w) BallValue.zero := by
      have hN := evalPolyLInBall_normalize φ p w
      rw [DensePolynomial.normalize_eq_zero_of_isZero hz] at hN
      exact BallValue.approxEq_symm hN
    exact BallValue.approxEq_symm
      (BallValue.approxEq_trans (BallValue.ringEval.equivalence.mul_congr hP0 (BallValue.approxEq_refl w))
        (ballValue_ring_zero_mul w))
  · rw [ite_eq_right hz]
    have h1 : BallValue.ApproxEq (evalPolyLInBall φ ⟨p.normalize.coeffs ++ List.replicate 1 0⟩ w)
        (BallValue.mul (evalPolyLInBall φ p.normalize w) w) := by
      unfold evalPolyLInBall
      dsimp only
      have hRep : List.replicate 1 (0 : AlgElem L.toFinAlgebra) = [0] := rfl
      rw [hRep, hApp]
      exact BallValue.approxEq_trans (BallValue.ringEval.equivalence.add_congr (BallValue.approxEq_refl _) φ.map_zero)
        (ballValue_ring_add_zero _)
    exact BallValue.approxEq_trans h1
      (BallValue.ringEval.equivalence.mul_congr (evalPolyLInBall_normalize φ p w) (BallValue.approxEq_refl w))

private theorem evalPolyLInBall_add {N : Nat} {L : FinFieldExt Rational N}
    (φ : GaloisComplexEmbedding L) (p q : DensePolynomial (AlgElem L.toFinAlgebra)) (w : BallValue) :
    BallValue.ApproxEq (evalPolyLInBall φ (p + q) w)
      (BallValue.add (evalPolyLInBall φ p w) (evalPolyLInBall φ q w)) := by
  have hPad : ∀ (k : Nat) (cs : List (AlgElem L.toFinAlgebra)),
      BallValue.ApproxEq
        ((List.replicate k (0 : AlgElem L.toFinAlgebra) ++ cs).foldl
          (fun acc x => BallValue.add (BallValue.mul acc w) (φ.map x)) BallValue.zero)
        (cs.foldl (fun acc x => BallValue.add (BallValue.mul acc w) (φ.map x)) BallValue.zero) := by
    intro k cs; induction k with
    | zero => exact BallValue.approxEq_refl _
    | succ k ihk =>
        rw [List.replicate_succ, List.cons_append, List.foldl_cons]
        have hZ : BallValue.ApproxEq (BallValue.add (BallValue.mul BallValue.zero w) (φ.map 0)) BallValue.zero :=
          BallValue.approxEq_trans (BallValue.ringEval.equivalence.add_congr (ballValue_ring_zero_mul w) φ.map_zero)
            (BallValue.ringEval.arithmetic.zero_add _)
        exact BallValue.approxEq_trans (evalPolyLInBall_foldl_congr φ w _ hZ) ihk
  have hZip : ∀ (l1 l2 : List (AlgElem L.toFinAlgebra)), l1.length = l2.length →
      ∀ (a1 a2 : BallValue),
        BallValue.ApproxEq
          ((List.zipWith (· + ·) l1 l2).foldl (fun acc x => BallValue.add (BallValue.mul acc w) (φ.map x))
            (BallValue.add a1 a2))
          (BallValue.add
            (l1.foldl (fun acc x => BallValue.add (BallValue.mul acc w) (φ.map x)) a1)
            (l2.foldl (fun acc x => BallValue.add (BallValue.mul acc w) (φ.map x)) a2)) := by
    intro l1; induction l1 with
    | nil => intro l2 hL _ _; cases l2 with | nil => exact BallValue.approxEq_refl _ | cons _ _ => cases hL
    | cons x xs ihx =>
        intro l2 hL a1 a2
        cases l2 with
        | nil => cases hL
        | cons y ys =>
            have hT : xs.length = ys.length := Nat.succ.inj hL
            change BallValue.ApproxEq
              ((List.zipWith (· + ·) xs ys).foldl _
                (BallValue.add (BallValue.mul (BallValue.add a1 a2) w) (φ.map (x + y)))) _
            have hRD : BallValue.ApproxEq (BallValue.mul (BallValue.add a1 a2) w)
                (BallValue.add (BallValue.mul a1 w) (BallValue.mul a2 w)) :=
              BallValue.approxEq_trans (BallValue.ringEval.arithmetic.mul_comm _ _)
                (BallValue.approxEq_trans (BallValue.ringEval.arithmetic.left_distrib w a1 a2)
                  (BallValue.ringEval.equivalence.add_congr (BallValue.ringEval.arithmetic.mul_comm w a1)
                    (BallValue.ringEval.arithmetic.mul_comm w a2)))
            have hSwap : ∀ A B C D0 : BallValue, BallValue.ApproxEq
                (BallValue.add (BallValue.add A B) (BallValue.add C D0))
                (BallValue.add (BallValue.add A C) (BallValue.add B D0)) := fun A B C D0 =>
              BallValue.approxEq_trans (BallValue.ringEval.arithmetic.add_assoc A B (BallValue.add C D0))
                (BallValue.approxEq_trans (BallValue.ringEval.equivalence.add_congr (BallValue.approxEq_refl A)
                  (BallValue.approxEq_trans (BallValue.approxEq_symm (BallValue.ringEval.arithmetic.add_assoc B C D0))
                    (BallValue.approxEq_trans
                      (BallValue.ringEval.equivalence.add_congr (BallValue.ringEval.arithmetic.add_comm B C)
                        (BallValue.approxEq_refl D0))
                      (BallValue.ringEval.arithmetic.add_assoc C B D0))))
                  (BallValue.approxEq_symm (BallValue.ringEval.arithmetic.add_assoc A C (BallValue.add B D0))))
            have hStep := BallValue.approxEq_trans (BallValue.ringEval.equivalence.add_congr hRD (φ.map_add x y))
              (hSwap _ _ _ _)
            exact BallValue.approxEq_trans (evalPolyLInBall_foldl_congr φ w _ hStep) (ihx ys hT _ _)
  change BallValue.ApproxEq (evalPolyLInBall φ (DensePolynomial.add p q) w) _
  have hN := evalPolyLInBall_normalize φ
    ⟨List.zipWith (· + ·)
      (DensePolynomial.padLeft (max p.coeffs.length q.coeffs.length - p.coeffs.length) p.coeffs)
      (DensePolynomial.padLeft (max p.coeffs.length q.coeffs.length - q.coeffs.length) q.coeffs)⟩ w
  have hLenEq : (List.replicate (max p.coeffs.length q.coeffs.length - p.coeffs.length)
        (0 : AlgElem L.toFinAlgebra) ++ p.coeffs).length =
      (List.replicate (max p.coeffs.length q.coeffs.length - q.coeffs.length)
        (0 : AlgElem L.toFinAlgebra) ++ q.coeffs).length := by
    rw [List.length_append, List.length_append, List.length_replicate, List.length_replicate, _root_.max_def]
    by_cases h : p.coeffs.length ≤ q.coeffs.length
    · rw [ite_eq_left h]; omega0
    · rw [ite_eq_right h]; omega0
  have hZ := hZip _ _ hLenEq BallValue.zero BallValue.zero
  have hStep1 := BallValue.approxEq_trans
    (evalPolyLInBall_foldl_congr φ w _ (BallValue.approxEq_symm
      (BallValue.ringEval.arithmetic.zero_add BallValue.zero))) hZ
  exact BallValue.approxEq_trans hN
    (BallValue.approxEq_trans hStep1 (BallValue.ringEval.equivalence.add_congr (hPad _ p.coeffs) (hPad _ q.coeffs)))

private theorem evalPolyLInBall_lift {N : Nat} {L : FinFieldExt Rational N}
    (φ : GaloisComplexEmbedding L) (q : DensePolynomial Rational) (w : BallValue) :
    BallValue.ApproxEq (evalPolyLInBall φ (liftPolyToAlg L q) w)
      (evalPolyInRingEval BallValue.ringEval q w) := by
  have hGo : ∀ (cs : List Rational) (a1 a2 : BallValue),
      BallValue.ApproxEq a1 a2 →
      BallValue.ApproxEq
        ((cs.map (AlgElem.scalar (A := L.toFinAlgebra))).foldl
          (fun acc c => BallValue.add (BallValue.mul acc w) (φ.map c)) a1)
        (cs.foldl (fun acc c => BallValue.add (BallValue.mul acc w) (BallValue.ofGaussian ⟨c, 0⟩)) a2) := by
    intro cs; induction cs with
    | nil => intro _ _ h; exact h
    | cons c _ ih =>
        intro a1 a2 hAcc
        apply ih
        exact BallValue.ringEval.equivalence.add_congr
          (BallValue.ringEval.equivalence.mul_congr hAcc (BallValue.approxEq_refl w)) (φ.map_scalar c)
  exact hGo q.coeffs BallValue.zero BallValue.zero (BallValue.approxEq_refl _)

private theorem evalPolyLInBall_polyProdList {N : Nat} {L : FinFieldExt Rational N}
    (φ : GaloisComplexEmbedding L) (xs : List (AlgElem L.toFinAlgebra)) (w : BallValue)
    (P : DensePolynomial (AlgElem L.toFinAlgebra)) (init : BallValue)
    (hInit : BallValue.ApproxEq (evalPolyLInBall φ P w) init) :
    BallValue.ApproxEq
      (evalPolyLInBall φ (xs.foldl (fun Q r => DensePolynomial.shift 1 Q + DensePolynomial.scale (-r) Q) P) w)
      (xs.foldl (fun acc r => BallValue.mul acc (BallValue.sub w (φ.map r))) init) := by
  induction xs generalizing P init with
  | nil => exact hInit
  | cons r _ ih =>
      apply ih
      have h1 := BallValue.approxEq_trans (evalPolyLInBall_add φ _ _ w)
        (BallValue.ringEval.equivalence.add_congr (evalPolyLInBall_shift1 φ P w) (evalPolyLInBall_scale φ (-r) P w))
      have h2 : BallValue.ApproxEq (BallValue.mul (φ.map (-r)) (evalPolyLInBall φ P w))
          (BallValue.mul (evalPolyLInBall φ P w) (BallValue.neg (φ.map r))) :=
        BallValue.approxEq_trans (BallValue.ringEval.equivalence.mul_congr (φ.map_neg r) (BallValue.approxEq_refl _))
          (BallValue.ringEval.arithmetic.mul_comm _ _)
      have h3 := BallValue.approxEq_trans h1
        (BallValue.approxEq_trans (BallValue.ringEval.equivalence.add_congr (BallValue.approxEq_refl _) h2)
          (BallValue.approxEq_symm
            (BallValue.ringEval.arithmetic.left_distrib (evalPolyLInBall φ P w) w (BallValue.neg (φ.map r)))))
      exact BallValue.approxEq_trans h3
        (BallValue.ringEval.equivalence.mul_congr hInit (BallValue.approxEq_symm
          (BallValue.ringEval.arithmetic.sub_eq_add_neg w (φ.map r))))

/-- Pull back a `GaloisComplexEmbedding L2` along any `ℚ`-algebra homomorphism `ψ : L1 → L2`. -/
@[expose] def GaloisComplexEmbedding.compHom {N1 N2 : Nat}
    {L1 : FinFieldExt Rational N1} {L2 : FinFieldExt Rational N2}
    (φ : GaloisComplexEmbedding L2) (ψ : AlgHom L1.toFinAlgebra L2.toFinAlgebra) :
    GaloisComplexEmbedding L1 where
  map x := φ.map (ψ.toFun x)
  map_zero := by rw [ψ.map_zero]; exact φ.map_zero
  map_one := by rw [ψ.map_one]; exact φ.map_one
  map_add x y := by rw [ψ.map_add]; exact φ.map_add _ _
  map_neg x := by
    have hNeg : ψ.toFun (-x) = -ψ.toFun x := by
      have hZ : ψ.toFun (-x) + ψ.toFun x = 0 := by
        rw [← ψ.map_add, neg_add_cancel, ψ.map_zero]
      calc ψ.toFun (-x) = (ψ.toFun (-x) + ψ.toFun x) - ψ.toFun x := by ring1
        _ = 0 - ψ.toFun x := by rw [hZ]
        _ = -ψ.toFun x := by ring1
    rw [hNeg]; exact φ.map_neg _
  map_sub x y := by rw [ψ.map_sub]; exact φ.map_sub _ _
  map_mul x y := by rw [ψ.map_mul]; exact φ.map_mul _ _
  map_scalar q := by rw [ψ.map_scalar]; exact φ.map_scalar q

/-- **Constructive Complex Embedding of Any Monogenic Number Field `ℚ[X]/(m)`**
(no Galois group or normality hypothesis required):
for every irreducible rational polynomial `m ∈ ℚ[X]` of positive degree, construct a complex
embedding `φ : GaloisComplexEmbedding (monogenicFieldExt ... m ...)` together with the image
`z : BallValue` of the canonical generator `monogenicGen` solving `m(z) ≈ 0`. -/
theorem monogenic_complex_embedding (m : DensePolynomial Rational)
    (hmNz : m.isZero = false) (hmDeg : 1 ≤ m.natDegree) (hmIrred : PolyIrreducible m) :
    let M := monogenicFieldExt charZero_rational m hmNz hmDeg hmIrred
    ∃ (φ : GaloisComplexEmbedding M) (z : BallValue),
      BallValue.IsZero (evalPolyInRingEval BallValue.ringEval m z) ∧
      BallValue.ApproxEq (φ.map (monogenicGen charZero_rational m hmNz hmDeg hmIrred)) z := by
  intro M
  let mMon := makeMonic m
  have hmMonNz : mMon.isZero = false := makeMonic_isZero_false hmNz
  have hmMonDeg : 1 ≤ mMon.natDegree := by rw [makeMonic_natDegree hmNz]; exact hmDeg
  have hmMonSq : (gcd mMon (derivative mMon)).natDegree = 0 :=
    gcd_makeMonic_derivative_deg_zero_of_irred charZero_rational hmNz hmDeg hmIrred
  obtain ⟨z, hzMon⟩ := fta_root_ballValue mMon hmMonNz hmMonDeg hmMonSq
  have hzRoot : BallValue.IsZero (evalPolyInRingEval BallValue.ringEval m z) := by
    have hLcNz : m.leadingCoeff ≠ 0 := DensePolynomial.leadingCoeff_ne_zero hmNz
    have hEqM : ∀ t : Rational, m.eval t = (DensePolynomial.constant m.leadingCoeff * mMon).eval t := fun t => by
      rw [DensePolynomial.eval_mul, DensePolynomial.eval_constant, eval_makeMonic, ← mul_assoc,
        ExplicitField.mul_inv_cancel _ hLcNz, one_mul]
    exact BallValue.approxEq_trans (evalRatBall_eval_congr hEqM z)
      (BallValue.approxEq_trans (evalRatBall_mul _ mMon z)
        (BallValue.approxEq_trans (BallValue.ringEval.equivalence.mul_congr (BallValue.approxEq_refl _) hzMon)
          (ballValue_ring_mul_zero _)))
  let mapF (x : AlgElem M.toFinAlgebra) : BallValue :=
    evalPolyInRingEval BallValue.ringEval (polyOfVec x.val) z
  have hMCount : m.degreeCount = m.natDegree + 1 :=
    (DensePolynomial.natDegree_add_one_eq_degreeCount hmNz).symm
  have hRem : ∀ q : DensePolynomial Rational,
      BallValue.ApproxEq (evalPolyInRingEval BallValue.ringEval
        (polyOfVec (vecOfPoly m.natDegree (DensePolynomial.divMod q m).remainder)) z)
        (evalPolyInRingEval BallValue.ringEval q z) := fun q => by
    have hRemDeg : (DensePolynomial.divMod q m).remainder.degreeCount ≤ m.natDegree := by
      have hLt := DensePolynomial.divMod_remainder_degreeCount_lt q m hmNz
      rw [hMCount] at hLt; exact Nat.le_of_lt_succ hLt
    have h1 := evalRatBall_eval_congr (eval_polyOfVec_vecOfPoly m.natDegree _ hRemDeg) z
    have hDivEq : ∀ t : Rational, ((DensePolynomial.divMod q m).remainder +
        m * (DensePolynomial.divMod q m).quotient).eval t = q.eval t := fun t => by
      rw [DensePolynomial.eval_add, DensePolynomial.eval_mul]
      exact DensePolynomial.divMod_eval_equation q m t
    have h2 : BallValue.ApproxEq
        (evalPolyInRingEval BallValue.ringEval ((DensePolynomial.divMod q m).remainder +
          m * (DensePolynomial.divMod q m).quotient) z)
        (evalPolyInRingEval BallValue.ringEval (DensePolynomial.divMod q m).remainder z) :=
      BallValue.approxEq_trans (evalRatBall_add (DensePolynomial.divMod q m).remainder
          (m * (DensePolynomial.divMod q m).quotient) z)
        (BallValue.approxEq_trans
          (BallValue.ringEval.equivalence.add_congr (BallValue.approxEq_refl _)
            (BallValue.approxEq_trans (evalRatBall_mul m (DensePolynomial.divMod q m).quotient z)
              (BallValue.approxEq_trans (BallValue.ringEval.equivalence.mul_congr hzRoot (BallValue.approxEq_refl _))
                (ballValue_ring_zero_mul _))))
          (ballValue_ring_add_zero _))
    exact BallValue.approxEq_trans h1
      (BallValue.approxEq_trans (BallValue.approxEq_symm h2) (evalRatBall_eval_congr hDivEq z))
  have hMapZero : BallValue.ApproxEq (mapF 0) BallValue.zero := by
    have h0 : ∀ t : Rational,
        (polyOfVec (0 : AlgElem M.toFinAlgebra).val).eval t = (DensePolynomial.constant (0 : Rational)).eval t :=
      fun t => by
        rw [DensePolynomial.eval_constant]; unfold polyOfVec; rw [eval_polyOfAscCoeffs]
        have hSum0 : ∀ n : Nat, sumFin (fun _ : Fin n => (0 : Rational)) = 0 := by
          intro n; induction n with | zero => rfl | succ n ihn => rw [sumFin_succ, ihn, zero_add]
        have hEach : ∀ i : Fin m.natDegree, (0 : AlgElem M.toFinAlgebra).val i * t ^ i.val = 0 := fun i => by
          rw [AlgElem.zero_val, vecZero_apply, zero_mul]
        rw [sumFin_congr hEach, hSum0]
    exact BallValue.approxEq_trans (evalRatBall_eval_congr h0 z) (evalRatBall_constant 0 z)
  have hMapOne : BallValue.ApproxEq (mapF 1) BallValue.one := by
    have h1 : ∀ t : Rational,
        (polyOfVec (1 : AlgElem M.toFinAlgebra).val).eval t = (DensePolynomial.constant (1 : Rational)).eval t :=
      fun t => by
        rw [DensePolynomial.eval_constant]
        change (polyOfVec M.one).eval t = 1
        rw [monogenicFieldExt_one]; unfold polyOfVec; rw [eval_polyOfAscCoeffs]
        have hEach : ∀ i : Fin m.natDegree, (unitVec ⟨0, hmDeg⟩) i * t ^ i.val =
            if i = ⟨0, hmDeg⟩ then (1 : Rational) else 0 := fun i => by
          rw [unitVec_apply]
          by_cases hi : i = ⟨0, hmDeg⟩
          · subst hi; rw [ite_eq_left rfl]; change (1 : Rational) * t ^ 0 = 1; rw [pow_zero, mul_one]
          · rw [ite_eq_right hi, zero_mul]
        rw [sumFin_congr hEach, sumFin_ite_eq ⟨0, hmDeg⟩]
    exact BallValue.approxEq_trans (evalRatBall_eval_congr h1 z) (evalRatBall_constant 1 z)
  have hMapAdd : ∀ x y, BallValue.ApproxEq (mapF (x + y)) (BallValue.add (mapF x) (mapF y)) := fun x y => by
    have hAdd : ∀ t : Rational, (polyOfVec (x + y).val).eval t =
        (polyOfVec x.val + polyOfVec y.val).eval t := fun t => by
      rw [DensePolynomial.eval_add]; unfold polyOfVec
      rw [eval_polyOfAscCoeffs, eval_polyOfAscCoeffs, eval_polyOfAscCoeffs, ← sumFin_add]
      apply sumFin_congr; intro i; rw [AlgElem.add_val, vecAdd_apply]; ring1
    exact BallValue.approxEq_trans (evalRatBall_eval_congr hAdd z) (evalRatBall_add _ _ z)
  have hMapNeg : ∀ x, BallValue.ApproxEq (mapF (-x)) (BallValue.neg (mapF x)) := fun x => by
    have hNeg : ∀ t : Rational, (polyOfVec (-x).val).eval t =
        (DensePolynomial.constant (-1 : Rational) * polyOfVec x.val).eval t := fun t => by
      rw [DensePolynomial.eval_mul, DensePolynomial.eval_constant]
      unfold polyOfVec; rw [eval_polyOfAscCoeffs, eval_polyOfAscCoeffs]
      have hSumMul : ∀ {k : Nat} (c : Rational) (f : Fin k → Rational), c * sumFin f = sumFin fun i => c * f i := by
        intro k c
        induction k with
        | zero => intro _; exact mul_zero c
        | succ k ihk => intro f; rw [sumFin_succ, sumFin_succ, mul_add, ihk]
      rw [hSumMul]; apply sumFin_congr; intro i; rw [AlgElem.neg_val, vecNeg_apply]; ring1
    have h1 := BallValue.approxEq_trans (evalRatBall_eval_congr hNeg z) (evalRatBall_mul _ _ z)
    have hN1 : BallValue.ApproxEq (evalPolyInRingEval BallValue.ringEval (DensePolynomial.constant (-1 : Rational)) z)
        (BallValue.neg BallValue.one) :=
      BallValue.approxEq_trans (evalRatBall_constant (-1) z) (BallValue.approxEq_refl _)
    exact BallValue.approxEq_trans h1
      (BallValue.approxEq_trans (BallValue.ringEval.equivalence.mul_congr hN1 (BallValue.approxEq_refl _))
        (BallValue.approxEq_trans (BallValue.ringEval.arithmetic.mul_comm _ _)
          (BallValue.approxEq_trans (ballValue_ring_mul_neg _ _)
            (BallValue.ringEval.equivalence.neg_congr (ballValue_ring_mul_one _)))))
  have hMapSub : ∀ x y, BallValue.ApproxEq (mapF (x - y)) (BallValue.sub (mapF x) (mapF y)) := fun x y => by
    have hSub : x - y = x + (-y) := by ring1
    rw [hSub]
    exact BallValue.approxEq_trans (hMapAdd x (-y))
      (BallValue.approxEq_trans (BallValue.ringEval.equivalence.add_congr (BallValue.approxEq_refl _) (hMapNeg y))
        (BallValue.approxEq_symm (BallValue.ringEval.arithmetic.sub_eq_add_neg _ _)))
  have hMapMul : ∀ x y, BallValue.ApproxEq (mapF (x * y)) (BallValue.mul (mapF x) (mapF y)) := fun x y => by
    dsimp only [mapF]
    rw [AlgElem.mul_val, monogenicFieldExt_mul]
    exact BallValue.approxEq_trans (hRem _) (evalRatBall_mul _ _ z)
  have hMapScalar : ∀ q : Rational,
      BallValue.ApproxEq (mapF (AlgElem.scalar q)) (BallValue.ofGaussian ⟨q, 0⟩) := fun q => by
    have hS : ∀ t : Rational, (polyOfVec (AlgElem.scalar (A := M.toFinAlgebra) q).val).eval t =
        (DensePolynomial.constant q).eval t := fun t => by
      rw [DensePolynomial.eval_constant]
      unfold polyOfVec; rw [eval_polyOfAscCoeffs]
      have hEach : ∀ i : Fin m.natDegree, (AlgElem.scalar (A := M.toFinAlgebra) q).val i * t ^ i.val =
          if i = ⟨0, hmDeg⟩ then q else 0 := fun i => by
        change (vecSmul q M.one) i * t ^ i.val = _
        rw [vecSmul_apply, monogenicFieldExt_one, unitVec_apply]
        by_cases hi : i = ⟨0, hmDeg⟩
        · subst hi; rw [ite_eq_left rfl, mul_one]; change q * t ^ 0 = q; rw [pow_zero, mul_one]
        · rw [ite_eq_right hi, mul_zero, zero_mul, ite_eq_right hi]
      rw [sumFin_congr hEach, sumFin_ite_eq ⟨0, hmDeg⟩]
    exact BallValue.approxEq_trans (evalRatBall_eval_congr hS z) (evalRatBall_constant q z)
  let φ : GaloisComplexEmbedding M :=
    { map := mapF
      map_zero := hMapZero
      map_one := hMapOne
      map_add := hMapAdd
      map_neg := hMapNeg
      map_sub := hMapSub
      map_mul := hMapMul
      map_scalar := hMapScalar }
  let αM := monogenicGen charZero_rational m hmNz hmDeg hmIrred
  have hMapGen : BallValue.ApproxEq (φ.map αM) z := by
    let pA := polyOfVec αM.val
    let pX : DensePolynomial Rational := monicBinomial 1 (0 : Rational)
    have hDiffRoot : evalPolyAlg (pA - pX) αM = 0 := by
      rw [evalPolyAlg_sub, monogenic_eq_evalPolyAlg charZero_rational m hmNz hmDeg hmIrred αM,
        evalPolyAlg_monicBinomial (Nat.le_refl 1), AlgElem.scalar_zero, pow_one]; ring1
    let rem := (DensePolynomial.divMod (pA - pX) m).remainder
    let quot := (DensePolynomial.divMod (pA - pX) m).quotient
    have hRemDeg : rem.degreeCount ≤ m.natDegree := by
      have hLt := DensePolynomial.divMod_remainder_degreeCount_lt (pA - pX) m hmNz
      rw [hMCount] at hLt; exact Nat.le_of_lt_succ hLt
    have hRem0 : ∀ t : Rational, rem.eval t = 0 := by
      have hRemEval : evalPolyAlg rem αM = 0 := by
        have hEq : ∀ t : Rational, (pA - pX).eval t = (rem + m * quot).eval t := fun t => by
          rw [DensePolynomial.eval_add, DensePolynomial.eval_mul]
          exact (DensePolynomial.divMod_eval_equation (pA - pX) m t).symm
        have hNorm := charZero_normalize_eq_of_eval_eq charZero_rational hEq
        have hEvEq : evalPolyAlg (pA - pX) αM = evalPolyAlg (rem + m * quot) αM := by
          rw [← evalPolyAlg_normalize (pA - pX), hNorm, evalPolyAlg_normalize]
        rw [hEvEq, evalPolyAlg_add, evalPolyAlg_mul,
          evalPolyAlg_monogenicGen charZero_rational m hmNz hmDeg hmIrred,
          zero_mul, add_zero] at hDiffRoot
        exact hDiffRoot
      have hVec0 : vecOfPoly m.natDegree rem = vecZero m.natDegree := by
        have hEq := monogenic_eq_evalPolyAlg charZero_rational m hmNz hmDeg hmIrred
          (⟨vecOfPoly m.natDegree rem⟩ : AlgElem M.toFinAlgebra)
        have hP : evalPolyAlg (polyOfVec (vecOfPoly m.natDegree rem)) αM = evalPolyAlg rem αM := by
          have hN := charZero_normalize_eq_of_eval_eq charZero_rational
            (eval_polyOfVec_vecOfPoly m.natDegree rem hRemDeg)
          rw [← evalPolyAlg_normalize (polyOfVec _), hN, evalPolyAlg_normalize]
        rw [hP, hRemEval] at hEq
        exact (congrArg AlgElem.val hEq).symm
      intro t
      rw [← eval_polyOfVec_vecOfPoly m.natDegree rem hRemDeg t, hVec0]
      unfold polyOfVec; rw [eval_polyOfAscCoeffs]
      have hSum0 : ∀ n : Nat, sumFin (fun _ : Fin n => (0 : Rational)) = 0 := by
        intro n; induction n with | zero => rfl | succ n ihn => rw [sumFin_succ, ihn, zero_add]
      have hEach : ∀ i : Fin m.natDegree, (vecZero m.natDegree) i * t ^ i.val = 0 := fun i => by
        rw [vecZero_apply, zero_mul]
      rw [sumFin_congr hEach, hSum0]
    have hPAEq : ∀ t : Rational, pA.eval t = (pX + m * quot).eval t := fun t => by
      have hD := DensePolynomial.divMod_eval_equation (pA - pX) m t
      rw [DensePolynomial.eval_sub, hRem0 t, zero_add] at hD
      rw [DensePolynomial.eval_add, DensePolynomial.eval_mul]
      calc pA.eval t = (pA.eval t - pX.eval t) + pX.eval t := by ring1
        _ = m.eval t * quot.eval t + pX.eval t := by rw [← hD]
        _ = pX.eval t + m.eval t * quot.eval t := by ring1
    have hEvalX : BallValue.ApproxEq (evalPolyInRingEval BallValue.ringEval pX z) z := by
      have hXEq : ∀ t : Rational, pX.eval t = (⟨[1, 0]⟩ : DensePolynomial Rational).eval t := fun t => by
        rw [eval_monicBinomial (Nat.le_refl 1), pow_one]; change t - 0 = (0 * t + 1) * t + 0; ring1
      have hEv10 : BallValue.ApproxEq
          (evalPolyInRingEval BallValue.ringEval (⟨[1, 0]⟩ : DensePolynomial Rational) z) z := by
        change BallValue.ApproxEq (BallValue.add
          (BallValue.mul (BallValue.add (BallValue.mul BallValue.zero z) BallValue.one) z) BallValue.zero) z
        exact BallValue.approxEq_trans (ballValue_ring_add_zero _)
          (BallValue.approxEq_trans
            (BallValue.ringEval.equivalence.mul_congr
              (BallValue.approxEq_trans
                (BallValue.ringEval.equivalence.add_congr (ballValue_ring_zero_mul z) (BallValue.approxEq_refl _))
                (BallValue.ringEval.arithmetic.zero_add _))
              (BallValue.approxEq_refl z))
            (BallValue.ringEval.arithmetic.one_mul z))
      exact BallValue.approxEq_trans (evalRatBall_eval_congr hXEq z) hEv10
    have hMq0 : BallValue.IsZero (evalPolyInRingEval BallValue.ringEval (m * quot) z) :=
      BallValue.approxEq_trans (evalRatBall_mul m quot z)
        (BallValue.approxEq_trans (BallValue.ringEval.equivalence.mul_congr hzRoot (BallValue.approxEq_refl _))
          (ballValue_ring_zero_mul _))
    exact BallValue.approxEq_trans (evalRatBall_eval_congr hPAEq z)
      (BallValue.approxEq_trans (evalRatBall_add pX (m * quot) z)
        (BallValue.approxEq_trans (BallValue.ringEval.equivalence.add_congr hEvalX hMq0) (ballValue_ring_add_zero z)))
  exact ⟨φ, z, hzRoot, hMapGen⟩

/-- **Constructive Complex Conjugation on Any Galois Extension of `ℚ`**:
Every finite Galois extension `(L, G)` over `ℚ` admits a constructive complex embedding
`φ : GaloisComplexEmbedding L` together with an explicit Galois automorphism `σ_conj : Fin G.order`
such that `φ(G.aut σ_conj x) ≈ ballConj (φ x)` for every `x ∈ L`. -/
theorem galois_complex_conjugation {N : Nat} (L : FinFieldExt Rational N)
    (G : AutoGroup L) (hGal : G.IsGalois) :
    ∃ (φ : GaloisComplexEmbedding L) (σ_conj : Fin G.order),
      ∀ x : AlgElem L.toFinAlgebra,
        BallValue.ApproxEq (φ.map ((G.aut σ_conj).toFun x)) (ballConj (φ.map x)) := by
  let pe := G.primitive_element charZero_rational hGal (AlgEmbedding.id L.toFinAlgebra)
  let m := pe.minPoly
  let M := monogenicFieldExt charZero_rational m pe.minPoly_ne_zero pe.minPoly_deg_pos pe.minPoly_irred
  let αM := monogenicGen charZero_rational m pe.minPoly_ne_zero pe.minPoly_deg_pos pe.minPoly_irred
  let α : AlgElem L.toFinAlgebra := pe.iso.toHom.toFun αM
  have hLChar : CharZeroField (AlgElem L.toFinAlgebra) := charZero_finFieldExt charZero_rational L
  have hOrdEq : G.order = N := AutoGroup.order_eq_of_isGalois charZero_rational G hGal
  have hmDegOrd : m.natDegree = G.order := pe.minPoly_deg_eq.trans hOrdEq.symm
  have hAlphaRoot : evalPolyAlg m α = 0 := by
    have hMRoot := evalPolyAlg_monogenicGen charZero_rational m pe.minPoly_ne_zero pe.minPoly_deg_pos pe.minPoly_irred
    dsimp only [α]
    rw [← evalPolyAlg_hom pe.iso.toHom m αM, hMRoot, pe.iso.toHom.map_zero]
  have hGenAll : ∀ x : AlgElem L.toFinAlgebra, x = evalPolyAlg (polyOfVec (pe.iso.invHom.toFun x).val) α := by
    intro x
    have h1 := monogenic_eq_evalPolyAlg charZero_rational m pe.minPoly_ne_zero pe.minPoly_deg_pos
      pe.minPoly_irred (pe.iso.invHom.toFun x)
    have h2 := congrArg pe.iso.toHom.toFun h1.symm
    rw [pe.iso.right_inv x, evalPolyAlg_hom pe.iso.toHom] at h2
    exact h2
  -- Step 1: The `G.order` conjugates `g ↦ G.aut g α` are all distinct roots of `m` in `L`!
  have hConjInj : ∀ g1 g2 : Fin G.order, (G.aut g1).toFun α = (G.aut g2).toFun α → g1 = g2 := by
    intro g1 g2 hEq
    apply G.faithful g1 g2
    intro x
    rw [hGenAll x, evalPolyAlg_hom (G.aut g1), evalPolyAlg_hom (G.aut g2), hEq]
  have hConjRoot : ∀ g : Fin G.order, evalPolyAlg m ((G.aut g).toFun α) = 0 := fun g => by
    rw [← evalPolyAlg_hom (G.aut g) m α, hAlphaRoot, (G.aut g).map_zero]
  -- Step 2: `m` splits over `L` as `m.leadingCoeff * ∏_{g : Fin G.order} (X - G.aut g α)`!
  let conjRoots : Fin G.order → AlgElem L.toFinAlgebra := fun g => (G.aut g).toFun α
  let prodPolyL : DensePolynomial (AlgElem L.toFinAlgebra) :=
    polyProdFin fun g : Fin G.order => (⟨[1, -conjRoots g]⟩ : DensePolynomial (AlgElem L.toFinAlgebra))
  have hProdSplit : ∀ x : AlgElem L.toFinAlgebra,
      (liftPolyToAlg L m).eval x =
        AlgElem.scalar m.leadingCoeff * ringProdFin (fun g : Fin G.order => x - conjRoots g) := by
    -- `liftPolyToAlg L m - scalar(lead m) * prodPolyL` has degree `< G.order` and vanishes at all `G.order` roots!
    let mL := liftPolyToAlg L m
    let diffL := mL - DensePolynomial.scale (AlgElem.scalar m.leadingCoeff) prodPolyL
    have hProdDeg : prodPolyL.isZero = false ∧ prodPolyL.natDegree = G.order ∧ prodPolyL.leadingCoeff = 1 := by
      have hGo : ∀ {k : Nat} (rs : Fin k → AlgElem L.toFinAlgebra),
          let P := polyProdFin fun i : Fin k => (⟨[1, -rs i]⟩ : DensePolynomial (AlgElem L.toFinAlgebra))
          P.isZero = false ∧ P.natDegree = k ∧ P.leadingCoeff = 1 := by
        intro k
        induction k with
        | zero =>
            intro _
            have h10 := one_ne_zero_of_charZero hLChar
            have hNorm : (DensePolynomial.constant (1 : AlgElem L.toFinAlgebra)).normalize = ⟨[1]⟩ := by
              unfold DensePolynomial.normalize DensePolynomial.constant; dsimp only
              change (⟨match decide ((1 : AlgElem L.toFinAlgebra) = 0) with | true => _ | false => _⟩ :
                DensePolynomial _) = ⟨[1]⟩
              have hD : decide ((1 : AlgElem L.toFinAlgebra) = 0) = false := by
                cases h : decide ((1 : AlgElem L.toFinAlgebra) = 0) with
                | false => rfl | true => exact False.elim (h10 (of_decide_eq_true h))
              rw [hD]
            exact ⟨by
                change (DensePolynomial.constant (1 : AlgElem L.toFinAlgebra)).isZero = false
                unfold DensePolynomial.isZero; rw [hNorm]; rfl,
              by
                change (DensePolynomial.constant (1 : AlgElem L.toFinAlgebra)).natDegree = 0
                unfold DensePolynomial.natDegree DensePolynomial.degreeCount; rw [hNorm]; rfl,
              by
                change (DensePolynomial.constant (1 : AlgElem L.toFinAlgebra)).leadingCoeff = 1
                unfold DensePolynomial.leadingCoeff; rw [hNorm]; rfl⟩
        | succ k ihk =>
            intro rs
            have hRec := ihk (fun i => rs i.succ)
            have h10 := one_ne_zero_of_charZero hLChar
            let lin : DensePolynomial (AlgElem L.toFinAlgebra) := ⟨[1, -rs 0]⟩
            have hLinNorm : lin.normalize = ⟨[1, -rs 0]⟩ := DensePolynomial.normalize_linear_of_leading_ne_zero h10
            have hLinNz : lin.isZero = false := by unfold DensePolynomial.isZero; rw [hLinNorm]; rfl
            have hLinDeg : lin.natDegree = 1 := by
              unfold DensePolynomial.natDegree DensePolynomial.degreeCount; rw [hLinNorm]; rfl
            have hLinLc : lin.leadingCoeff = 1 := by unfold DensePolynomial.leadingCoeff; rw [hLinNorm]; rfl
            have hMulNz : (lin * polyProdFin fun i : Fin k => ⟨[1, -rs i.succ]⟩).isZero = false :=
              DensePolynomial.isZero_mul_eq_false hLinNz hRec.1
            have hMulDeg : (lin * polyProdFin fun i : Fin k => ⟨[1, -rs i.succ]⟩).natDegree = k + 1 := by
              rw [charZero_natDegree_mul hLinNz hRec.1, hLinDeg, hRec.2.1, Nat.add_comm]
            have hMulLc : (lin * polyProdFin fun i : Fin k => ⟨[1, -rs i.succ]⟩).leadingCoeff = 1 := by
              rw [DensePolynomial.leadingCoeff_mul hLinNz hRec.1, hLinLc, hRec.2.2, mul_one]
            exact ⟨hMulNz, hMulDeg, hMulLc⟩
      exact hGo conjRoots
    have hMLProps : mL.isZero = false ∧ mL.natDegree = G.order ∧ mL.leadingCoeff = AlgElem.scalar m.leadingCoeff := by
      have hLiftNorm : (liftPolyToAlg L m).normalize = liftPolyToAlg L m.normalize := by
        have hDrop : ∀ cs : List Rational,
            (cs.map (AlgElem.scalar (A := L.toFinAlgebra))).dropWhile (fun x => decide (x = 0)) =
              (cs.dropWhile (fun q => decide (q = 0))).map (AlgElem.scalar (A := L.toFinAlgebra)) := by
          intro cs
          induction cs with
          | nil => rfl
          | cons a as ih =>
              by_cases ha : a = 0
              · subst ha
                have h1 : decide ((0 : Rational) = 0) = true := by
                  cases h : decide ((0 : Rational) = 0) with
                  | true => rfl | false => exact False.elim (of_decide_eq_false h rfl)
                have h2 : decide (AlgElem.scalar (A := L.toFinAlgebra) (0 : Rational) = 0) = true := by
                  rw [AlgElem.scalar_zero]
                  cases h : decide ((0 : AlgElem L.toFinAlgebra) = 0) with
                  | true => rfl | false => exact False.elim (of_decide_eq_false h rfl)
                change (match decide (AlgElem.scalar (A := L.toFinAlgebra) (0 : Rational) = 0) with
                  | true => (as.map (AlgElem.scalar (A := L.toFinAlgebra))).dropWhile (fun x => decide (x = 0))
                  | false => AlgElem.scalar (0 : Rational) :: as.map (AlgElem.scalar (A := L.toFinAlgebra))) =
                  (match decide ((0 : Rational) = 0) with
                  | true => as.dropWhile (fun q => decide (q = 0))
                  | false => (0 : Rational) :: as).map (AlgElem.scalar (A := L.toFinAlgebra))
                rw [h1, h2]; exact ih
              · have haL : AlgElem.scalar (A := L.toFinAlgebra) a ≠ 0 := fun h0 => by
                  have h1 := congrArg (fun x => AlgElem.scalar (A := L.toFinAlgebra) a⁻¹ * x) h0
                  rw [← AlgElem.scalar_mul, (mul_comm a⁻¹ a).trans (ExplicitField.mul_inv_cancel a ha),
                    AlgElem.scalar_one, mul_zero] at h1
                  exact one_ne_zero_of_charZero hLChar h1
                have h1 : decide (a = 0) = false := by
                  cases h : decide (a = 0) with | false => rfl | true => exact False.elim (ha (of_decide_eq_true h))
                have h2 : decide (AlgElem.scalar (A := L.toFinAlgebra) a = 0) = false := by
                  cases h : decide (AlgElem.scalar (A := L.toFinAlgebra) a = 0) with
                  | false => rfl | true => exact False.elim (haL (of_decide_eq_true h))
                change (match decide (AlgElem.scalar (A := L.toFinAlgebra) a = 0) with
                  | true => (as.map (AlgElem.scalar (A := L.toFinAlgebra))).dropWhile (fun x => decide (x = 0))
                  | false => AlgElem.scalar a :: as.map (AlgElem.scalar (A := L.toFinAlgebra))) =
                  (match decide (a = 0) with
                  | true => as.dropWhile (fun q => decide (q = 0))
                  | false => a :: as).map (AlgElem.scalar (A := L.toFinAlgebra))
                rw [h1, h2]; rfl
        exact DensePolynomial.ext (hDrop m.coeffs)
      have hLenMap : ∀ cs : List Rational, (cs.map (AlgElem.scalar (A := L.toFinAlgebra))).length = cs.length := by
        intro cs; induction cs with | nil => rfl | cons _ _ ih => exact congrArg Nat.succ ih
      have hmNz := pe.minPoly_ne_zero
      refine ⟨?_, ?_, ?_⟩
      · unfold DensePolynomial.isZero; rw [hLiftNorm]
        change (m.normalize.coeffs.map (AlgElem.scalar (A := L.toFinAlgebra))).isEmpty = false
        cases hCs : m.normalize.coeffs with
        | nil => unfold DensePolynomial.isZero at hmNz; rw [hCs] at hmNz; exact Bool.noConfusion hmNz
        | cons _ _ => rfl
      · unfold DensePolynomial.natDegree DensePolynomial.degreeCount; rw [hLiftNorm]
        change (m.normalize.coeffs.map (AlgElem.scalar (A := L.toFinAlgebra))).length - 1 = G.order
        rw [hLenMap]; exact hmDegOrd
      · unfold DensePolynomial.leadingCoeff; rw [hLiftNorm]
        change (m.normalize.coeffs.map (AlgElem.scalar (A := L.toFinAlgebra))).headD 0 =
          AlgElem.scalar (m.normalize.coeffs.headD 0)
        cases hCs : m.normalize.coeffs with
        | nil => unfold DensePolynomial.isZero at hmNz; rw [hCs] at hmNz; exact Bool.noConfusion hmNz
        | cons _ _ => rfl
    -- `mL` and `scale (scalar lead m) prodPolyL` have the SAME degree `G.order` and SAME leading coefficient,
    -- so `diffL` has `degreeCount ≤ G.order` (or is zero), yet vanishes at all `G.order` distinct `conjRoots`!
    have hDiffZero : diffL.isZero = true := by
      cases hz : diffL.isZero with
      | true => rfl
      | false =>
          exfalso
          have hDiffDegLt : diffL.degreeCount ≤ G.order := by
            -- Both `mL.normalize` and `(scale c prodPolyL).normalize` have length `G.order + 1` and equal head!
            let cL := AlgElem.scalar (A := L.toFinAlgebra) m.leadingCoeff
            have hcLNz : cL ≠ 0 := fun h0 => by
              have hLcNz := DensePolynomial.leadingCoeff_ne_zero pe.minPoly_ne_zero
              have h1 := congrArg (fun x => AlgElem.scalar (A := L.toFinAlgebra) m.leadingCoeff⁻¹ * x) h0
              rw [← AlgElem.scalar_mul, (mul_comm _ _).trans (ExplicitField.mul_inv_cancel _ hLcNz),
                AlgElem.scalar_one, mul_zero] at h1
              exact one_ne_zero_of_charZero hLChar h1
            let scaled := DensePolynomial.scale cL prodPolyL
            have hScaledNz : scaled.isZero = false := by
              cases hs : scaled.isZero with
              | false => rfl
              | true =>
                  exfalso
                  have h1 : prodPolyL.isZero = true := by
                    by_cases hp : prodPolyL.isZero = true
                    · exact hp
                    · exfalso
                      have hEv0 : ∀ t : AlgElem L.toFinAlgebra, prodPolyL.eval t = 0 := fun t => by
                        have hS0 : scaled.eval t = 0 := DensePolynomial.eval_eq_zero_of_isZero hs t
                        rw [DensePolynomial.eval_scale] at hS0
                        calc prodPolyL.eval t = (cL⁻¹ * cL) * prodPolyL.eval t := by
                              rw [mul_comm cL⁻¹ cL, ExplicitField.mul_inv_cancel cL hcLNz, one_mul]
                          _ = cL⁻¹ * (cL * prodPolyL.eval t) := by ring1
                          _ = 0 := by rw [hS0, mul_zero]
                      have hN := charZero_normalize_eq_of_eval_eq hLChar (q := 0) fun t =>
                        (hEv0 t).trans (DensePolynomial.eval_zero t).symm
                      unfold DensePolynomial.isZero at hProdDeg
                      rw [hN] at hProdDeg; exact Bool.noConfusion hProdDeg.1
                  rw [h1] at hProdDeg; exact Bool.noConfusion hProdDeg.1
            have hScaledLen : scaled.normalize.coeffs.length = G.order + 1 := by
              have hNormEq : scaled.normalize = (DensePolynomial.constant cL * prodPolyL).normalize := by
                apply charZero_normalize_eq_of_eval_eq hLChar
                intro t; rw [DensePolynomial.eval_scale, DensePolynomial.eval_mul, DensePolynomial.eval_constant]
              have hCNz : (DensePolynomial.constant cL).isZero = false := by
                have hNormC : (DensePolynomial.constant cL).normalize = ⟨[cL]⟩ := by
                  unfold DensePolynomial.normalize DensePolynomial.constant; dsimp only
                  change (⟨match decide (cL = 0) with | true => _ | false => _⟩ : DensePolynomial _) = ⟨[cL]⟩
                  have hD : decide (cL = 0) = false := by
                    cases h : decide (cL = 0) with
                    | false => rfl | true => exact False.elim (hcLNz (of_decide_eq_true h))
                  rw [hD]
                unfold DensePolynomial.isZero; rw [hNormC]; rfl
              have hCDeg : (DensePolynomial.constant cL).natDegree = 0 := by
                have hNormC : (DensePolynomial.constant cL).normalize = ⟨[cL]⟩ := by
                  unfold DensePolynomial.normalize DensePolynomial.constant; dsimp only
                  change (⟨match decide (cL = 0) with | true => _ | false => _⟩ : DensePolynomial _) = ⟨[cL]⟩
                  have hD : decide (cL = 0) = false := by
                    cases h : decide (cL = 0) with
                    | false => rfl | true => exact False.elim (hcLNz (of_decide_eq_true h))
                  rw [hD]
                unfold DensePolynomial.natDegree DensePolynomial.degreeCount; rw [hNormC]; rfl
              have hDeg : scaled.natDegree = G.order := by
                rw [← DensePolynomial.natDegree_normalize scaled, hNormEq, DensePolynomial.natDegree_normalize,
                  charZero_natDegree_mul hCNz hProdDeg.1, hCDeg, hProdDeg.2.1, Nat.zero_add]
              have h1 := DensePolynomial.natDegree_add_one_eq_degreeCount hScaledNz
              unfold DensePolynomial.degreeCount at h1; omega0
            have hMLLen : mL.normalize.coeffs.length = G.order + 1 := by
              have h1 := DensePolynomial.natDegree_add_one_eq_degreeCount hMLProps.1
              unfold DensePolynomial.degreeCount at h1; omega0
            have hScaledLc : scaled.leadingCoeff = cL := by
              have hNormEq : scaled.normalize = (DensePolynomial.constant cL * prodPolyL).normalize := by
                apply charZero_normalize_eq_of_eval_eq hLChar
                intro t; rw [DensePolynomial.eval_scale, DensePolynomial.eval_mul, DensePolynomial.eval_constant]
              have hCNz : (DensePolynomial.constant cL).isZero = false := by
                have hNormC : (DensePolynomial.constant cL).normalize = ⟨[cL]⟩ := by
                  unfold DensePolynomial.normalize DensePolynomial.constant; dsimp only
                  change (⟨match decide (cL = 0) with | true => _ | false => _⟩ : DensePolynomial _) = ⟨[cL]⟩
                  have hD : decide (cL = 0) = false := by
                    cases h : decide (cL = 0) with
                    | false => rfl | true => exact False.elim (hcLNz (of_decide_eq_true h))
                  rw [hD]
                unfold DensePolynomial.isZero; rw [hNormC]; rfl
              have hCLc : (DensePolynomial.constant cL).leadingCoeff = cL := by
                have hNormC : (DensePolynomial.constant cL).normalize = ⟨[cL]⟩ := by
                  unfold DensePolynomial.normalize DensePolynomial.constant; dsimp only
                  change (⟨match decide (cL = 0) with | true => _ | false => _⟩ : DensePolynomial _) = ⟨[cL]⟩
                  have hD : decide (cL = 0) = false := by
                    cases h : decide (cL = 0) with
                    | false => rfl | true => exact False.elim (hcLNz (of_decide_eq_true h))
                  rw [hD]
                unfold DensePolynomial.leadingCoeff; rw [hNormC]; rfl
              have hLcEq : scaled.leadingCoeff = (DensePolynomial.constant cL * prodPolyL).leadingCoeff := by
                unfold DensePolynomial.leadingCoeff; rw [hNormEq]
              rw [hLcEq, DensePolynomial.leadingCoeff_mul hCNz hProdDeg.1, hCLc, hProdDeg.2.2, mul_one]
            -- Express `mL.normalize` as `cL :: tail1` and `scaled.normalize` as `cL :: tail2` of length `G.order`:
            cases hCs1 : mL.normalize.coeffs with
            | nil => rw [hCs1] at hMLLen; cases hMLLen
            | cons a1 t1 =>
                cases hCs2 : scaled.normalize.coeffs with
                | nil => rw [hCs2] at hScaledLen; cases hScaledLen
                | cons a2 t2 =>
                    have ha1 : a1 = cL := by
                      have h1 := hMLProps.2.2; unfold DensePolynomial.leadingCoeff at h1; rw [hCs1] at h1; exact h1
                    have ha2 : a2 = cL := by
                      have h2 := hScaledLc; unfold DensePolynomial.leadingCoeff at h2; rw [hCs2] at h2; exact h2
                    have ht1Len : t1.length = G.order := by rw [hCs1, List.length_cons] at hMLLen; omega0
                    have ht2Len : t2.length = G.order := by rw [hCs2, List.length_cons] at hScaledLen; omega0
                    let diffRaw : DensePolynomial (AlgElem L.toFinAlgebra) := ⟨List.zipWith (· - ·) t1 t2⟩
                    have hDiffEq : ∀ t : AlgElem L.toFinAlgebra, diffL.eval t = diffRaw.eval t := fun t => by
                      have hFoldSub : ∀ (xs ys : List (AlgElem L.toFinAlgebra)) (acc1 acc2 : AlgElem L.toFinAlgebra),
                          xs.length = ys.length →
                          (List.zipWith (· - ·) xs ys).foldl (fun a c => a * t + c) (acc1 - acc2) =
                            xs.foldl (fun a c => a * t + c) acc1 - ys.foldl (fun a c => a * t + c) acc2 := by
                        intro xs
                        induction xs with
                        | nil => intro ys acc1 acc2 hL; cases ys with | nil => rfl | cons _ _ => cases hL
                        | cons x xs' ih =>
                            intro ys acc1 acc2 hL
                            cases ys with
                            | nil => cases hL
                            | cons y ys' =>
                                have hStep : (acc1 - acc2) * t + (x - y) = (acc1 * t + x) - (acc2 * t + y) := by ring1
                                change (List.zipWith (· - ·) xs' ys').foldl _ ((acc1 - acc2) * t + (x - y)) = _
                                rw [hStep]; exact ih ys' _ _ (Nat.succ.inj hL)
                      change (mL - scaled).eval t = diffRaw.eval t
                      rw [DensePolynomial.eval_sub, ← DensePolynomial.eval_normalize mL,
                        ← DensePolynomial.eval_normalize scaled]
                      change mL.normalize.coeffs.foldl (fun a c => a * t + c) 0 -
                        scaled.normalize.coeffs.foldl (fun a c => a * t + c) 0 =
                        (List.zipWith (· - ·) t1 t2).foldl (fun a c => a * t + c) 0
                      rw [hCs1, hCs2, ha1, ha2]
                      have h0 : (0 * t + cL) - (0 * t + cL) = 0 := by ring1
                      change t1.foldl (fun a c => a * t + c) (0 * t + cL) -
                        t2.foldl (fun a c => a * t + c) (0 * t + cL) = _
                      rw [← hFoldSub t1 t2 (0 * t + cL) (0 * t + cL) (ht1Len.trans ht2Len.symm), h0]
                    have hNormD := charZero_normalize_eq_of_eval_eq hLChar hDiffEq
                    unfold DensePolynomial.degreeCount
                    rw [hNormD]
                    have hDropLe : ∀ (ls : List (AlgElem L.toFinAlgebra)) (p : AlgElem L.toFinAlgebra → Bool),
                        (ls.dropWhile p).length ≤ ls.length := by
                      intro ls p
                      induction ls with
                      | nil => exact Nat.le_refl 0
                      | cons x xs ih =>
                          change (match p x with | true => xs.dropWhile p | false => x :: xs).length ≤ xs.length + 1
                          cases p x with
                          | true => exact Nat.le_trans ih (Nat.le_succ _)
                          | false => exact Nat.le_refl _
                    have hZipLen : ∀ (xs ys : List (AlgElem L.toFinAlgebra)),
                        xs.length = ys.length → (List.zipWith (· - ·) xs ys).length = xs.length := by
                      intro xs
                      induction xs with
                      | nil => intro ys h; cases ys with | nil => rfl | cons _ _ => cases h
                      | cons _ xs' ih =>
                          intro ys h
                          cases ys with
                          | nil => cases h
                          | cons _ ys' => exact congrArg Nat.succ (ih ys' (Nat.succ.inj h))
                    calc diffRaw.normalize.coeffs.length ≤ diffRaw.coeffs.length := hDropLe _ _
                      _ = t1.length := hZipLen t1 t2 (ht1Len.trans ht2Len.symm)
                      _ = G.order := ht1Len
          -- Yet `diffL` vanishes at all `G.order` distinct `conjRoots`!
          let pts := (finListCC G.order).map conjRoots
          have hPtsLen : pts.length = G.order :=
            (list_map_length_cc conjRoots (finListCC G.order)).trans (finListCC_length G.order)
          have hPtsNodup : pts.Nodup := list_map_nodup_cc hConjInj (finListCC_nodup G.order)
          have hPtsZeros : ∀ r ∈ pts, diffL.eval r = 0 := by
            intro r hr
            obtain ⟨g, _, rfl⟩ := list_map_mem_elim_cc conjRoots hr
            change (mL - DensePolynomial.scale (AlgElem.scalar m.leadingCoeff) prodPolyL).eval (conjRoots g) = 0
            rw [DensePolynomial.eval_sub, eval_liftPolyToAlg, hConjRoot g, DensePolynomial.eval_scale,
              eval_polyProdFin_linear]
            have hRingZero : ∀ {k : Nat} (f : Fin k → AlgElem L.toFinAlgebra) (i : Fin k),
                f i = 0 → ringProdFin f = 0 := by
              intro k
              induction k with
              | zero => intro _ i; exact Fin.elim0 i
              | succ k ihk =>
                  intro f i hi
                  change f 0 * ringProdFin (fun j => f j.succ) = 0
                  cases i using Fin.cases with
                  | zero => rw [hi, zero_mul]
                  | succ j => rw [ihk (fun r => f r.succ) j hi, mul_zero]
            rw [hRingZero (fun i => conjRoots g - conjRoots i) g (sub_self _), mul_zero, sub_self]
          have hLt := nodup_zeros_length_lt_degreeCount diffL hz pts hPtsNodup hPtsZeros
          rw [hPtsLen] at hLt
          omega0
    intro x
    have hDiff0 : diffL.eval x = 0 := DensePolynomial.eval_eq_zero_of_isZero hDiffZero x
    change (liftPolyToAlg L m - DensePolynomial.scale (AlgElem.scalar m.leadingCoeff) prodPolyL).eval x = 0 at hDiff0
    rw [DensePolynomial.eval_sub, DensePolynomial.eval_scale, eval_polyProdFin_linear] at hDiff0
    calc (liftPolyToAlg L m).eval x
        = ((liftPolyToAlg L m).eval x - AlgElem.scalar m.leadingCoeff * ringProdFin (fun g => x - conjRoots g)) +
            AlgElem.scalar m.leadingCoeff * ringProdFin (fun g => x - conjRoots g) := by ring1
      _ = 0 + AlgElem.scalar m.leadingCoeff * ringProdFin (fun g => x - conjRoots g) := by rw [hDiff0]
      _ = AlgElem.scalar m.leadingCoeff * ringProdFin (fun g => x - conjRoots g) := zero_add _
  -- Steps 3–5: Construct a complex embedding `φ : GaloisComplexEmbedding L` via `monogenic_complex_embedding`!
  obtain ⟨φM, z, hzRoot, hMapGenM⟩ := monogenic_complex_embedding m
    pe.minPoly_ne_zero pe.minPoly_deg_pos pe.minPoly_irred
  let φ : GaloisComplexEmbedding L := φM.compHom pe.iso.invHom
  have hMapAlpha : BallValue.ApproxEq (φ.map α) z := by
    change BallValue.ApproxEq (φM.map (pe.iso.invHom.toFun (pe.iso.toHom.toFun αM))) z
    rw [pe.iso.left_inv αM]
    exact hMapGenM
  -- Step 6: Evaluate `m(ballConj z) ≈ 0` as a product over `conjRoots`, and select `σ_conj : Fin G.order`!
  have hConjZRoot : BallValue.IsZero (evalPolyInRingEval BallValue.ringEval m (ballConj z)) :=
    BallValue.approxEq_trans (BallValue.approxEq_symm (ballConj_evalPolyInRingEval m z))
      (BallValue.approxEq_trans (ballConj_congr hzRoot) (ballConj_ofRat 0))
  -- Build the list `rs := (finListCC G.order).map conjRoots` and show `∏_{r ∈ rs} (ballConj z - φ.map r) ≈ 0`:
  let rs : List (AlgElem L.toFinAlgebra) := (finListCC G.order).map conjRoots
  have hRsNodup : rs.Nodup := list_map_nodup_cc hConjInj (finListCC_nodup G.order)
  -- Define `polyProdListL rs` by folding `P ↦ shift 1 P + scale (-r) P`:
  let polyProdListL (xs : List (AlgElem L.toFinAlgebra)) : DensePolynomial (AlgElem L.toFinAlgebra) :=
    xs.foldl (fun P r => DensePolynomial.shift 1 P + DensePolynomial.scale (-r) P) (DensePolynomial.constant 1)
  have hPolyProdListEval : ∀ (xs : List (AlgElem L.toFinAlgebra)) (x : AlgElem L.toFinAlgebra)
      (P : DensePolynomial (AlgElem L.toFinAlgebra)),
      (xs.foldl (fun Q r => DensePolynomial.shift 1 Q + DensePolynomial.scale (-r) Q) P).eval x =
        xs.foldl (fun acc r => acc * (x - r)) (P.eval x) := by
    intro xs x; induction xs with
    | nil => intro _; rfl
    | cons r rest ih =>
        intro P
        change (rest.foldl _ (DensePolynomial.shift 1 P + DensePolynomial.scale (-r) P)).eval x =
          rest.foldl (fun acc s => acc * (x - s)) (P.eval x * (x - r))
        rw [ih]
        have hStep : (DensePolynomial.shift 1 P + DensePolynomial.scale (-r) P).eval x = P.eval x * (x - r) := by
          rw [DensePolynomial.eval_add, DensePolynomial.eval_shift, DensePolynomial.eval_scale, pow_one]; ring1
        rw [hStep]
  -- Show `(polyProdListL rs).eval x = ringProdFin (fun g => x - conjRoots g)` for all `x ∈ L`!
  have hListEqFinProd : ∀ x : AlgElem L.toFinAlgebra,
      (polyProdListL rs).eval x = ringProdFin (fun g : Fin G.order => x - conjRoots g) := by
    intro x
    dsimp only [polyProdListL, rs]
    rw [hPolyProdListEval, DensePolynomial.eval_constant]
    have hGo : ∀ {k : Nat} (f : Fin k → AlgElem L.toFinAlgebra) (acc : AlgElem L.toFinAlgebra),
        ((finListCC k).map f).foldl (fun a r => a * (x - r)) acc = acc * ringProdFin (fun i => x - f i) := by
      intro k; induction k with
      | zero => intro _ acc; change acc = acc * 1; ring1
      | succ k ihk =>
          intro f acc
          change (((finListCC k).map Fin.succ).map f).foldl (fun a r => a * (x - r)) (acc * (x - f 0)) =
            acc * ((x - f 0) * ringProdFin (fun j => x - f j.succ))
          have hMapComp : ∀ (l : List (Fin k)), (l.map Fin.succ).map f = l.map (fun j => f j.succ) := by
            intro l; induction l with | nil => rfl | cons _ _ ih => exact congrArg (_ :: ·) ih
          rw [hMapComp, ihk (fun j => f j.succ) (acc * (x - f 0))]; ring1
    rw [hGo conjRoots 1, one_mul]
  -- Therefore `(liftPolyToAlg L m).normalize = (scale (scalar lead m) (polyProdListL rs)).normalize`!
  have hNormProd : (liftPolyToAlg L m).normalize =
      (DensePolynomial.scale (AlgElem.scalar m.leadingCoeff) (polyProdListL rs)).normalize := by
    apply charZero_normalize_eq_of_eval_eq hLChar
    intro x
    rw [hProdSplit x, DensePolynomial.eval_scale, hListEqFinProd x]
  -- Evaluate both at `ballConj z` in `BallValue`!
  have hProdBallZero : BallValue.IsZero
      (rs.foldl (fun acc r => BallValue.mul acc (BallValue.sub (ballConj z) (φ.map r))) BallValue.one) := by
    have hConst1 : BallValue.ApproxEq
        (evalPolyLInBall φ (DensePolynomial.constant (1 : AlgElem L.toFinAlgebra)) (ballConj z))
        BallValue.one :=
      BallValue.approxEq_trans
        (BallValue.ringEval.equivalence.add_congr (ballValue_ring_zero_mul (ballConj z)) φ.map_one)
        (BallValue.ringEval.arithmetic.zero_add _)
    have h1 := BallValue.approxEq_trans
      (BallValue.approxEq_symm (evalPolyLInBall_normalize φ (liftPolyToAlg L m) (ballConj z)))
      (hNormProd ▸ evalPolyLInBall_normalize φ
        (DensePolynomial.scale (AlgElem.scalar m.leadingCoeff) (polyProdListL rs)) (ballConj z))
    have h2 := BallValue.approxEq_trans (BallValue.approxEq_symm (evalPolyLInBall_lift φ m (ballConj z)))
      (BallValue.approxEq_trans h1
        (BallValue.approxEq_trans
          (evalPolyLInBall_scale φ (AlgElem.scalar m.leadingCoeff) (polyProdListL rs) (ballConj z))
          (BallValue.ringEval.equivalence.mul_congr (φ.map_scalar m.leadingCoeff)
            (evalPolyLInBall_polyProdList φ rs (ballConj z) (DensePolynomial.constant 1) BallValue.one hConst1))))
    have hLeadMul0 : BallValue.IsZero (BallValue.mul (BallValue.ofGaussian ⟨m.leadingCoeff, 0⟩)
        (rs.foldl (fun acc r => BallValue.mul acc (BallValue.sub (ballConj z) (φ.map r))) BallValue.one)) :=
      BallValue.approxEq_trans (BallValue.approxEq_symm h2) hConjZRoot
    have hLeadNz : ¬ BallValue.IsZero (BallValue.ofGaussian ⟨m.leadingCoeff, 0⟩) := by
      have hLcNz := DensePolynomial.leadingCoeff_ne_zero pe.minPoly_ne_zero
      intro h0
      have hInv := ExplicitField.mul_inv_cancel m.leadingCoeff hLcNz
      have hOne : BallValue.ApproxEq BallValue.one BallValue.zero := by
        have hM := BallValue.ringEval.equivalence.mul_congr h0
          (BallValue.approxEq_refl (BallValue.ofGaussian ⟨m.leadingCoeff⁻¹, 0⟩))
        have hEqG : (⟨m.leadingCoeff, 0⟩ : Canonical) * ⟨m.leadingCoeff⁻¹, 0⟩ = 1 := by
          apply Canonical.ext
          · change m.leadingCoeff * m.leadingCoeff⁻¹ - 0 * 0 = 1; rw [hInv]; ring1
          · change m.leadingCoeff * 0 + 0 * m.leadingCoeff⁻¹ = 0; ring1
        have hG := BallValue.ringEval.embedding.ofGaussian_mul ⟨m.leadingCoeff, 0⟩ ⟨m.leadingCoeff⁻¹, 0⟩
        rw [hEqG] at hG
        exact BallValue.approxEq_trans hG (BallValue.approxEq_trans hM (ballValue_ring_zero_mul _))
      have hAt := hOne (1 / 64) (by decide +kernel)
      have hNot : ¬ normSq ((1 : Canonical) - 0) ≤ 32 * (1 / 64 : Rational) := by decide +kernel
      exact hNot hAt
    exact BallValue.zero_of_mul_zero_of_ne_zero hLeadNz hLeadMul0
  obtain ⟨r, hrMem, hConjEqR⟩ := select_distinct_root_ballValue φ (ballConj z) rs hRsNodup hProdBallZero
  obtain ⟨σ_conj, _, rfl⟩ := list_map_mem_elim_cc conjRoots hrMem
  refine ⟨φ, σ_conj, fun x => ?_⟩
  -- For any `x ∈ L`, write `x = evalPolyAlg p α`:
  let p : DensePolynomial Rational := polyOfVec (pe.iso.invHom.toFun x).val
  have hxEq : x = evalPolyAlg p α := hGenAll x
  have hAutX : (G.aut σ_conj).toFun x = evalPolyAlg p ((G.aut σ_conj).toFun α) := by
    rw [hxEq, evalPolyAlg_hom (G.aut σ_conj)]
  have hEvalCongr : ∀ (q : DensePolynomial Rational) {w1 w2 : BallValue},
      BallValue.ApproxEq w1 w2 →
      BallValue.ApproxEq (evalPolyInRingEval BallValue.ringEval q w1)
        (evalPolyInRingEval BallValue.ringEval q w2) := fun q w1 w2 hw => by
    have hGo : ∀ (cs : List Rational) (a1 a2 : BallValue), BallValue.ApproxEq a1 a2 →
        BallValue.ApproxEq
          (cs.foldl (fun a c => BallValue.add (BallValue.mul a w1) (BallValue.ofGaussian ⟨c, 0⟩)) a1)
          (cs.foldl (fun a c => BallValue.add (BallValue.mul a w2) (BallValue.ofGaussian ⟨c, 0⟩)) a2) := by
      intro cs; induction cs with
      | nil => intro _ _ h; exact h
      | cons c rest ih =>
          intro a1 a2 hA
          exact ih _ _ (BallValue.ringEval.equivalence.add_congr (BallValue.ringEval.equivalence.mul_congr hA hw)
            (BallValue.approxEq_refl _))
    exact hGo q.coeffs BallValue.zero BallValue.zero (BallValue.approxEq_refl _)
  rw [hAutX]
  have h1 := φ.map_evalPolyAlg p ((G.aut σ_conj).toFun α)
  have h2 := hEvalCongr p (BallValue.approxEq_symm hConjEqR)
  have h3 := BallValue.approxEq_symm (ballConj_evalPolyInRingEval p z)
  have h4 := ballConj_congr (BallValue.approxEq_symm (hEvalCongr p hMapAlpha))
  have h5 := ballConj_congr (BallValue.approxEq_symm (φ.map_evalPolyAlg p α))
  rw [← hxEq] at h5
  exact BallValue.approxEq_trans h1
    (BallValue.approxEq_trans h2 (BallValue.approxEq_trans h3 (BallValue.approxEq_trans h4 h5)))

/-- **Constructive Complex Branch Existence for Any Pure Radical Tower**:
Every purely rational `PureRadicalTower Rational h rank A` admits an explicit valid radical
assignment `u : Fin h → BallValue` for `PureRadicalTower.toRadicalTower T`. -/
theorem PureRadicalTower.exists_ballValue_branch {h rank : Nat} {A : FinAlgebra Rational rank}
    (T : PureRadicalTower Rational h rank A) :
    ∃ u : Fin h → BallValue,
      (PureRadicalTower.toRadicalTower T).ValidIn BallValue.ringEval.toEvalStructure Fin.elim0 u := by
  let fh := pureRadicalTower_to_fieldRadicalTower charZero_rational rationalFactorizer T
  let gc := fieldRadicalTower_solvable_galois_closure charZero_rational rationalFactorizer fh.tower
  obtain ⟨φ, _, _⟩ := galois_complex_conjugation gc.field gc.autGroup gc.isGalois
  let ψ : AlgElem A → BallValue := fun x => φ.map (gc.emb.toAlgHom.toFun (fh.hom.toFun x))
  have hZero : BallValue.ApproxEq (ψ 0) BallValue.zero := by
    dsimp only [ψ]; rw [fh.hom.map_zero, gc.emb.toAlgHom.map_zero]; exact φ.map_zero
  have hOne : BallValue.ApproxEq (ψ 1) BallValue.one := by
    dsimp only [ψ]; rw [fh.hom.map_one, gc.emb.toAlgHom.map_one]; exact φ.map_one
  have hAdd : ∀ x y, BallValue.ApproxEq (ψ (x + y)) (BallValue.add (ψ x) (ψ y)) := fun x y => by
    dsimp only [ψ]; rw [fh.hom.map_add, gc.emb.toAlgHom.map_add]; exact φ.map_add _ _
  have hMul : ∀ x y, BallValue.ApproxEq (ψ (x * y)) (BallValue.mul (ψ x) (ψ y)) := fun x y => by
    dsimp only [ψ]; rw [fh.hom.map_mul, gc.emb.toAlgHom.map_mul]; exact φ.map_mul _ _
  have hScalar : ∀ q : Rational, BallValue.ApproxEq (ψ (AlgElem.scalar q)) (BallValue.ofGaussian ⟨q, 0⟩) := fun q => by
    dsimp only [ψ]; rw [fh.hom.map_scalar, gc.emb.toAlgHom.map_scalar]; exact φ.map_scalar q
  obtain ⟨u, hValid, _⟩ :=
    PureRadicalTower.exists_branch_of_hom BallValue.ringEval T ψ hZero hOne hAdd hMul hScalar
  exact ⟨u, hValid⟩

/-- **Complete Constructive Galois Biconditional in `ℂ` (`BallValue`)**:
For any nonzero positive-degree irreducible polynomial `f ∈ ℚ[X]` and any explicit splitting field
`S : SplittingFieldData f`, there exists a constant finite radical formula `F : RadicalFormula 0 h`
validly evaluating in constructive `BallValue` (`ℂ`) to a root of `f` **if and only if** the Galois
group `S.autGroup` is solvable. -/
theorem irred_constant_radicalFormula_ballValue_iff
    {f : DensePolynomial Rational}
    (hfNz : f.isZero = false) (hfDeg : 1 ≤ f.natDegree) (hIrred : PolyIrreducible f)
    (S : SplittingFieldData f) :
    (∃ (h : Nat) (F : RadicalFormula 0 h) (u : Fin h → BallValue) (y : BallValue),
      F.tower.ValidIn BallValue.ringEval.toEvalStructure Fin.elim0 u ∧
      F.output.EvalIn BallValue.ringEval.toEvalStructure (combineEnv Fin.elim0 u) y ∧
      BallValue.IsZero (evalPolyInRingEval BallValue.ringEval f y)) ↔
    (∃ d : Nat, Action.Trivial (derivedAt S.autGroup.regularAction d)) := by
  constructor
  · rintro ⟨_, F, u, y, hValid, hOut, hRoot⟩
    exact solvable_of_constant_radicalFormula_ballValue F u hValid y hOut hfNz hIrred S hRoot
  · rintro ⟨d, hSolv⟩
    let res := solvable_galois_radical_tower charZero_rational S.field S.autGroup S.isGalois hSolv
    let T := res.2.2.2.1
    let ι := res.2.2.2.2
    let r0 : AlgElem S.field.toFinAlgebra := S.roots ⟨0, hfDeg⟩
    have hr0 : evalPolyAlg f r0 = 0 := by
      rw [S.splits r0]
      have hProd0 : ∀ {k : Nat} (g : Fin k → AlgElem S.field.toFinAlgebra) (i : Fin k),
          g i = 0 → ringProdFin g = 0 := by
        intro k; induction k with
        | zero => intro _ i; exact Fin.elim0 i
        | succ k ihk =>
            intro g i hi
            change g 0 * ringProdFin (fun j => g j.succ) = 0
            cases i using Fin.cases with
            | zero => rw [hi, zero_mul]
            | succ j => rw [ihk (fun j => g j.succ) j hi, mul_zero]
      rw [hProd0 (fun i => r0 - S.roots i) ⟨0, hfDeg⟩ (sub_self r0), mul_zero]
    have hImgRoot : evalPolyAlg f (ι.toFun r0) = 0 := by
      rw [← evalPolyAlg_hom ι.toAlgHom f r0, hr0, ι.toAlgHom.map_zero]
    obtain ⟨u, hValid⟩ := PureRadicalTower.exists_ballValue_branch T
    let F := PureRadicalTower.toRadicalFormula T (ι.toFun r0)
    obtain ⟨⟨y, hOut⟩, hSound⟩ :=
      PureRadicalTower.toRadicalFormula_universal_branch_soundness T f (ι.toFun r0) hImgRoot
        BallValue.ringEval u hValid
    exact ⟨res.1, F, u, y, hValid, hOut, hSound y hOut⟩

end Purelib.Algebra.Galois

