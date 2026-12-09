module

public import Purelib.Calculus.Analytic.ComplexVal
public import Purelib.Calculus.Analytic.Element
public import Purelib.Calculus.Analytic.RatElement
public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Fraction.Order.Basic
public import Purelib.NumberTheory.Dirichlet.ComplexExp
public import Purelib.NumberTheory.Dirichlet.RatSeries
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Algebra.FiniteSum.Prefix
import Purelib.Algebra.Group.Negation
import Purelib.Algebra.NatCast
import Purelib.Calculus.Analytic.Majorant
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-! The odd rational series for twice the real inverse hyperbolic tangent and its exponential identity. -/

namespace Purelib.NumberTheory.Dirichlet

open Purelib.Algebra
open Purelib.Algebra.FiniteSum
open Purelib.Calculus.Analytic
open Purelib.Calculus.Analytic.ComplexVal
open Purelib.Calculus.Analytic.Majorant
open Purelib.Data.Gaussian.Basic (Canonical ext)
open Purelib.Data.Gaussian.Norm.Basic
  (normSq normSq_eq_canonical normSq_nonneg normSq_zero normSq_one normSq_neg normSq_mul)
open Purelib.Data.Nat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct natCast_le_direct)
open Purelib.Data.Rat.Fraction.Field (div_mul_cancel_of_ne mul_right_cancel_of_ne two_halves)
open Purelib.Data.Rat.Fraction.Order

open Purelib.Algebra.Group in
attribute [local instance high] Negation.subNegZeroMonoid

attribute [local instance high] SubNegMonoid.toNeg

private theorem natCast_rat_nonneg (n : Nat) : (0 : Rational) ≤ ((n : Nat) : Rational) := by
  have h := natCast_le_direct (Nat.zero_le n)
  rwa [Nat.cast_zero] at h

private theorem normSq_real (q : Rational) : normSq (⟨q, 0⟩ : Canonical) = q ^ 2 :=
  Purelib.Data.Gaussian.RationalEmbedding.normSq_realPoint q

private theorem real_mul_real (a b : Rational) :
    (⟨a, 0⟩ : Canonical) * (⟨b, 0⟩ : Canonical) = ⟨a * b, 0⟩ :=
  (Purelib.Data.Gaussian.RationalEmbedding.coordinate_mul a b).symm

private theorem real_add_real (a b : Rational) :
    (⟨a, 0⟩ : Canonical) + (⟨b, 0⟩ : Canonical) = ⟨a + b, 0⟩ := by
  apply ext
  · change a + b = a + b; rfl
  · change (0 : Rational) + 0 = 0; ring1

private theorem real_sub_real (a b : Rational) :
    (⟨a, 0⟩ : Canonical) - (⟨b, 0⟩ : Canonical) = ⟨a - b, 0⟩ := by
  apply ext
  · change a - b = a - b; rfl
  · change (0 : Rational) - 0 = 0; ring1

private theorem real_pow (q : Rational) : ∀ k : Nat, (⟨q, 0⟩ : Canonical) ^ k = ⟨q ^ k, 0⟩
  | 0 => rfl
  | k + 1 => by rw [pow_succ, pow_succ, real_pow q k, real_mul_real]

private theorem half_one_add_comm (x : Rational) : (x + 1) / 2 = (1 + x) / 2 := by
  congr 1; ring1

private theorem neg_le_zero_of_nonneg {a : Rational} (ha : 0 ≤ a) : -a ≤ 0 := by
  have h := Arithmetic.neg_le_neg_direct ha
  have h0 : -(0 : Rational) = 0 := by ring1
  rwa [h0] at h

/-! ### Series evaluation of `twoAtanhSeries` and `exp(2 atanh(x)) ≈ (1 + x) / (1 - x)` -/

/-- Exact evaluation of `2 * atanh(x)` on `ComplexVal` for rational `0 ≤ x < 1`, lifted
directly from Tier 1 `twoAtanhRat`. -/
public def twoAtanhSeries (x : Rational) (hx0 : 0 ≤ x) (hx1 : x < 1) : ComplexVal :=
  have hR0 : 0 < (1 + x) / 2 :=
    Field.div_pos_direct (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide +kernel) hx0) (by decide +kernel)
  have hR1 : (1 + x) / 2 < 1 := by
    have h := mid_lt_right hx1
    rwa [half_one_add_comm] at h
  have hLt : x < (twoAtanhRat ((1 + x) / 2) hR0 hR1).toAnalytic.radius := by
    rw [RatAnalyticElement.toAnalytic_radius, twoAtanhRat_radius]
    have h := mid_gt_left hx1
    rwa [half_one_add_comm] at h
  have hC : NormLe (ComplexVal.sub (ofGaussian ⟨x, 0⟩)
      (ofGaussian (twoAtanhRat ((1 + x) / 2) hR0 hR1).toAnalytic.center)) x := by
    rw [RatAnalyticElement.toAnalytic_center, twoAtanhRat_center]
    exact normLe_sub_zero_of_normLe ((normLe_ofGaussian_iff ⟨x, 0⟩ hx0).mpr (by rw [normSq_real]))
  AnalyticElement.eval (twoAtanhRat ((1 + x) / 2) hR0 hR1).toAnalytic (ofGaussian ⟨x, 0⟩) x hx0 hLt hC

/-- Evaluating `twoAtanhRat R` at `⟨x, 0⟩` for any `x < R < 1` agrees with `twoAtanhSeries x`. -/
public theorem twoAtanhSeries_eqv_eval (x R : Rational) (hx0 : 0 ≤ x) (hxLt : x < R) (hR1 : R < 1) :
    Eqv (twoAtanhSeries x hx0 (hxLt.trans hR1))
      (AnalyticElement.eval (twoAtanhRat R (hx0.trans_lt hxLt) hR1).toAnalytic (ofGaussian ⟨x, 0⟩) x hx0
        (by rw [RatAnalyticElement.toAnalytic_radius, twoAtanhRat_radius]; exact hxLt)
        (by
          rw [RatAnalyticElement.toAnalytic_center, twoAtanhRat_center]
          exact normLe_sub_zero_of_normLe ((normLe_ofGaussian_iff ⟨x, 0⟩ hx0).mpr (by rw [normSq_real])))) := by
  have hx1 : x < 1 := hxLt.trans hR1
  have hR0 : 0 < (1 + x) / 2 :=
    Field.div_pos_direct (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide +kernel) hx0) (by decide +kernel)
  have hR1' : (1 + x) / 2 < 1 := by
    have h := mid_lt_right hx1
    rwa [half_one_add_comm] at h
  have hCoeff : AnalyticElement.CoeffEqv
      (twoAtanhRat ((1 + x) / 2) hR0 hR1').toAnalytic
      (twoAtanhRat R (hx0.trans_lt hxLt) hR1).toAnalytic :=
    ⟨by rw [RatAnalyticElement.toAnalytic_center, RatAnalyticElement.toAnalytic_center,
         twoAtanhRat_center, twoAtanhRat_center],
     fun k => by
       rw [RatAnalyticElement.toAnalytic_coeff, RatAnalyticElement.toAnalytic_coeff,
         twoAtanhRat_coeff, twoAtanhRat_coeff]
       exact eqv_refl _⟩
  exact AnalyticElement.eval_congr_coeff hCoeff (ofGaussian ⟨x, 0⟩) hx0
    (by
      rw [RatAnalyticElement.toAnalytic_radius, twoAtanhRat_radius]
      have h := mid_gt_left hx1
      rwa [half_one_add_comm] at h)
    (by
      rw [RatAnalyticElement.toAnalytic_center, twoAtanhRat_center]
      exact normLe_sub_zero_of_normLe ((normLe_ofGaussian_iff ⟨x, 0⟩ hx0).mpr (by rw [normSq_real])))
    hx0 (by rw [RatAnalyticElement.toAnalytic_radius, twoAtanhRat_radius]; exact hxLt)
    (by
      rw [RatAnalyticElement.toAnalytic_center, twoAtanhRat_center]
      exact normLe_sub_zero_of_normLe ((normLe_ofGaussian_iff ⟨x, 0⟩ hx0).mpr (by rw [normSq_real])))

/-- `twoAtanhSeries x` depends only on the value `x` (proof irrelevance in `Eqv`). -/
private theorem twoAtanhSeries_eq_of_eq {x y : Rational} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hy0 : 0 ≤ y) (hy1 : y < 1) (h : x = y) :
    Eqv (twoAtanhSeries x hx0 hx1) (twoAtanhSeries y hy0 hy1) := by
  subst h; exact eqv_refl _

/-- `twoAtanhSeries 0 ≈ 0`. -/
public theorem twoAtanhSeries_zero :
    Eqv (twoAtanhSeries 0 (Basic.le_refl 0) (by decide +kernel)) ComplexVal.zero := by
  have h1 := twoAtanhSeries_eqv_eval 0 (1 / 2 : Rational) (Basic.le_refl 0) (by decide +kernel) (by decide +kernel)
  apply eqv_trans h1
  let E := (twoAtanhRat (1 / 2 : Rational) (by decide +kernel) (by decide +kernel)).toAnalytic
  have hPt := AnalyticElement.eval_congr_point E
    (Basic.le_refl 0)
    (by dsimp only [E]; rw [RatAnalyticElement.toAnalytic_radius, twoAtanhRat_radius]; decide +kernel)
    (by
      dsimp only [E]
      rw [RatAnalyticElement.toAnalytic_center, twoAtanhRat_center]
      exact normLe_sub_zero_of_normLe normLe_zero)
    (Basic.le_refl 0)
    (by dsimp only [E]; rw [RatAnalyticElement.toAnalytic_radius, twoAtanhRat_radius]; decide +kernel)
    (normLe_of_eqv (eqv_symm (sub_self_eqv_zero _)) normLe_zero)
    (by dsimp only [E]; rw [RatAnalyticElement.toAnalytic_center, twoAtanhRat_center]; exact eqv_refl _)
  apply eqv_trans hPt
  apply eqv_trans (AnalyticElement.eval_center E)
  dsimp only [E]
  rw [RatAnalyticElement.toAnalytic_coeff, twoAtanhRat_coeff]
  exact eqv_refl _

private theorem pow_step_first_le {t h x : Rational} (ht : 0 ≤ t) (hh : 0 ≤ h) (htx : t + h ≤ x) :
    ∀ k : Nat, 0 ≤ (t + h) ^ k - t ^ k ∧ (t + h) ^ k - t ^ k ≤ ((k : Nat) : Rational) * h * x ^ (k - 1)
  | 0 => by
      rw [pow_zero, pow_zero]
      have h0 : (1 : Rational) - 1 = 0 := by ring1
      have hR : ((0 : Nat) : Rational) * h * x ^ (0 - 1) = 0 := by
        rw [Nat.cast_zero, MulZeroClass.zero_mul, MulZeroClass.zero_mul]
      rw [h0, hR]; exact ⟨Basic.le_refl 0, Basic.le_refl 0⟩
  | k + 1 => by
      have ih := pow_step_first_le ht hh htx k
      have hx0 : 0 ≤ x := Basic.le_trans _ _ _ (_root_.add_nonneg ht hh) htx
      have htLeX : t ≤ x := Basic.le_trans _ _ _ (by
        have hD : (t + h) - t = h := by ring1
        exact Arithmetic.le_of_sub_nonneg_direct (hD.symm ▸ hh)) htx
      have hSplit : (t + h) ^ (k + 1) - t ^ (k + 1) =
          t * ((t + h) ^ k - t ^ k) + h * (t + h) ^ k := by
        rw [pow_succ, pow_succ]
        generalize (t + h) ^ k = a; generalize t ^ k = b; ring1
      rw [hSplit]
      refine ⟨_root_.add_nonneg (Arithmetic.mul_nonneg_direct ht ih.1)
        (Arithmetic.mul_nonneg_direct hh (Arithmetic.pow_nonneg_direct (_root_.add_nonneg ht hh) k)), ?_⟩
      have h1 : t * ((t + h) ^ k - t ^ k) ≤ ((k : Nat) : Rational) * h * x ^ k := by
        cases k with
        | zero =>
            rw [pow_zero, pow_zero]
            have h0 : t * (1 - 1) = 0 := by ring1
            have hR : ((0 : Nat) : Rational) * h * x ^ 0 = 0 := by change 0 * h * _ = 0; ring1
            rw [h0, hR]
        | succ s =>
            have hSub : s + 1 - 1 = s := by omega0
            rw [hSub] at ih
            have hA := Arithmetic.mul_le_mul_direct htLeX ih.2 ih.1 hx0
            have hEq : x * (((s + 1 : Nat) : Rational) * h * x ^ s) =
                ((s + 1 : Nat) : Rational) * h * x ^ (s + 1) := by
              rw [pow_succ x s]; generalize x ^ s = a; generalize ((s + 1 : Nat) : Rational) = c; ring1
            rwa [hEq] at hA
      have h2 : h * (t + h) ^ k ≤ h * x ^ k :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct
          (Arithmetic.pow_le_pow_direct (_root_.add_nonneg ht hh) htx k) hh
      have hSum := Arithmetic.add_le_add_direct h1 h2
      have hSub : k + 1 - 1 = k := by omega0
      rw [hSub, NatCast.add]
      have hEq : ((k : Nat) : Rational) * h * x ^ k + h * x ^ k =
          (((k : Nat) : Rational) + 1) * h * x ^ k := by
        generalize x ^ k = a; generalize ((k : Nat) : Rational) = c; ring1
      rwa [hEq] at hSum

private theorem pow_step_second_le {t h x : Rational} (ht : 0 ≤ t) (hh : 0 ≤ h) (htx : t + h ≤ x) :
    ∀ k : Nat, 0 ≤ (t + h) ^ k - t ^ k - ((k : Nat) : Rational) * h * t ^ (k - 1) ∧
      (t + h) ^ k - t ^ k - ((k : Nat) : Rational) * h * t ^ (k - 1) ≤
        ((k : Nat) : Rational) * ((k - 1 : Nat) : Rational) * h ^ 2 * x ^ (k - 2)
  | 0 => by
      rw [pow_zero, pow_zero]
      have hL : (1 : Rational) - 1 - ((0 : Nat) : Rational) * h * 1 = 0 := by
        change 1 - 1 - 0 * h * 1 = 0; ring1
      have hR : ((0 : Nat) : Rational) * ((0 - 1 : Nat) : Rational) * h ^ 2 * x ^ (0 - 2) = 0 := by
        rw [Nat.cast_zero, MulZeroClass.zero_mul, MulZeroClass.zero_mul, MulZeroClass.zero_mul]
      rw [hL, hR]; exact ⟨Basic.le_refl 0, Basic.le_refl 0⟩
  | 1 => by
      rw [pow_one, pow_one]
      have hL : (t + h) - t - ((1 : Nat) : Rational) * h * t ^ (1 - 1) = 0 := by
        rw [pow_zero, Nat.cast_one, _root_.one_mul, _root_.mul_one]; ring1
      have hR : ((1 : Nat) : Rational) * ((1 - 1 : Nat) : Rational) * h ^ 2 * x ^ (1 - 2) = 0 := by
        change ((1 : Nat) : Rational) * ((0 : Nat) : Rational) * h ^ 2 * x ^ (1 - 2) = 0
        rw [Nat.cast_zero, MulZeroClass.mul_zero, MulZeroClass.zero_mul, MulZeroClass.zero_mul]
      rw [hL, hR]; exact ⟨Basic.le_refl 0, Basic.le_refl 0⟩
  | k + 2 => by
      have ih := pow_step_second_le ht hh htx (k + 1)
      have hFirst := pow_step_first_le ht hh htx (k + 1)
      have hx0 : 0 ≤ x := Basic.le_trans _ _ _ (_root_.add_nonneg ht hh) htx
      have htLeX : t ≤ x := Basic.le_trans _ _ _ (by
        have hD : (t + h) - t = h := by ring1
        exact Arithmetic.le_of_sub_nonneg_direct (hD.symm ▸ hh)) htx
      have hS0 : k + 2 - 1 = k + 1 := by omega0
      have hS1 : k + 1 - 1 = k := by omega0
      have hS2 : k + 2 - 2 = k := by omega0
      rw [hS1] at ih hFirst
      rw [hS0, hS2]
      have hSplit : (t + h) ^ (k + 2) - t ^ (k + 2) - ((k + 2 : Nat) : Rational) * h * t ^ (k + 1) =
          t * ((t + h) ^ (k + 1) - t ^ (k + 1) - ((k + 1 : Nat) : Rational) * h * t ^ k) +
          h * ((t + h) ^ (k + 1) - t ^ (k + 1)) := by
        have hC2 : ((k + 2 : Nat) : Rational) = ((k + 1 : Nat) : Rational) + 1 := by
          change (((k + 1) + 1 : Nat) : Rational) = _; rw [NatCast.add]; rfl
        rw [pow_succ (t + h) (k + 1), pow_succ t (k + 1), pow_succ t k, hC2]
        generalize (t + h) ^ (k + 1) = a; generalize t ^ (k + 1) = b
        generalize t ^ k = c; generalize ((k + 1 : Nat) : Rational) = d; ring1
      rw [hSplit]
      refine ⟨_root_.add_nonneg (Arithmetic.mul_nonneg_direct ht ih.1)
        (Arithmetic.mul_nonneg_direct hh hFirst.1), ?_⟩
      have h1 : t * ((t + h) ^ (k + 1) - t ^ (k + 1) - ((k + 1 : Nat) : Rational) * h * t ^ k) ≤
          ((k + 1 : Nat) : Rational) * ((k : Nat) : Rational) * h ^ 2 * x ^ k := by
        cases k with
        | zero =>
            have hA := ih.2
            have hR0 : ((1 : Nat) : Rational) * ((0 : Nat) : Rational) * h ^ 2 * x ^ (1 - 2) = 0 := by
              rw [Nat.cast_zero, MulZeroClass.mul_zero, MulZeroClass.zero_mul, MulZeroClass.zero_mul]
            rw [hR0] at hA
            have hZero : (t + h) ^ 1 - t ^ 1 - ((1 : Nat) : Rational) * h * t ^ 0 = 0 :=
              Basic.le_antisymm _ _ hA ih.1
            rw [hZero, MulZeroClass.mul_zero]
            have hR : ((1 : Nat) : Rational) * ((0 : Nat) : Rational) * h ^ 2 * x ^ 0 = 0 := by
              rw [Nat.cast_zero, MulZeroClass.mul_zero, MulZeroClass.zero_mul, MulZeroClass.zero_mul]
            rw [hR]
        | succ s =>
            have hSub : s + 1 + 1 - 2 = s := by omega0
            rw [hSub] at ih
            have hA := Arithmetic.mul_le_mul_direct htLeX ih.2 ih.1 hx0
            have hEq : x * (((s + 2 : Nat) : Rational) * ((s + 1 : Nat) : Rational) * h ^ 2 * x ^ s) =
                ((s + 2 : Nat) : Rational) * ((s + 1 : Nat) : Rational) * h ^ 2 * x ^ (s + 1) := by
              rw [pow_succ x s]; generalize x ^ s = a
              generalize ((s + 2 : Nat) : Rational) = c; generalize ((s + 1 : Nat) : Rational) = d; ring1
            rwa [hEq] at hA
      have h2 : h * ((t + h) ^ (k + 1) - t ^ (k + 1)) ≤
          ((k + 1 : Nat) : Rational) * h ^ 2 * x ^ k := by
        have hM := Arithmetic.mul_le_mul_of_nonneg_left_direct hFirst.2 hh
        have hEq : h * (((k + 1 : Nat) : Rational) * h * x ^ k) =
            ((k + 1 : Nat) : Rational) * h ^ 2 * x ^ k := by
          generalize x ^ k = a; generalize ((k + 1 : Nat) : Rational) = c; ring1
        rwa [hEq] at hM
      have hSum := Arithmetic.add_le_add_direct h1 h2
      have hEq1 : ((k + 1 : Nat) : Rational) * ((k : Nat) : Rational) * h ^ 2 * x ^ k +
          ((k + 1 : Nat) : Rational) * h ^ 2 * x ^ k =
          ((k + 1 : Nat) : Rational) * ((k + 1 : Nat) : Rational) * h ^ 2 * x ^ k := by
        rw [NatCast.add]; generalize x ^ k = a
        generalize ((k + 1 : Nat) : Rational) = c; generalize ((k : Nat) : Rational) = d; ring1
      rw [hEq1] at hSum
      refine Basic.le_trans _ _ _ hSum ?_
      have hLeK : ((k + 1 : Nat) : Rational) ≤ ((k + 2 : Nat) : Rational) := natCast_le_direct (by omega0)
      have hNonneg : 0 ≤ ((k + 1 : Nat) : Rational) * h ^ 2 * x ^ k :=
        Arithmetic.mul_nonneg_direct
          (Arithmetic.mul_nonneg_direct (natCast_rat_nonneg (k + 1)) (Arithmetic.sq_nonneg_direct h))
          (Arithmetic.pow_nonneg_direct hx0 k)
      have hM := Arithmetic.mul_le_mul_of_nonneg_right_direct hLeK hNonneg
      have hL : ((k + 1 : Nat) : Rational) * (((k + 1 : Nat) : Rational) * h ^ 2 * x ^ k) =
          ((k + 1 : Nat) : Rational) * ((k + 1 : Nat) : Rational) * h ^ 2 * x ^ k := by
        generalize x ^ k = a; generalize ((k + 1 : Nat) : Rational) = c; ring1
      have hR : ((k + 2 : Nat) : Rational) * (((k + 1 : Nat) : Rational) * h ^ 2 * x ^ k) =
          ((k + 2 : Nat) : Rational) * ((k + 1 : Nat) : Rational) * h ^ 2 * x ^ k := by
        generalize x ^ k = a; generalize ((k + 2 : Nat) : Rational) = c
        generalize ((k + 1 : Nat) : Rational) = d; ring1
      rwa [hL, hR] at hM

private theorem arith_geom_sum_le {x : Rational} (hx0 : 0 ≤ x) (hx1 : x < 1) (n : Nat) :
    Prefix.coordinateSum (fun r => ((r + 1 : Nat) : Rational) * x ^ r) n ≤ 1 / (1 - x) ^ 2 := by
  have h1xPos : 0 < 1 - x := Arithmetic.sub_pos_direct hx1
  have hId : (1 - x) * Prefix.coordinateSum (fun r => ((r + 1 : Nat) : Rational) * x ^ r) n =
      Prefix.coordinateSum (fun r => x ^ r) n - ((n : Nat) : Rational) * x ^ n := by
    induction n with
    | zero =>
        rw [Prefix.coordinateSum_zero, Prefix.coordinateSum_zero, MulZeroClass.mul_zero]
        change (0 : Rational) = 0 - 0 * _; ring1
    | succ s ih =>
        rw [Prefix.coordinateSum_succ, Prefix.coordinateSum_succ, _root_.mul_add, ih,
          NatCast.add, pow_succ]
        generalize x ^ s = a; generalize ((s : Nat) : Rational) = c; ring1
  have hSubLe : Prefix.coordinateSum (fun r => x ^ r) n - ((n : Nat) : Rational) * x ^ n ≤
      Prefix.coordinateSum (fun r => x ^ r) n := by
    have hNN : 0 ≤ ((n : Nat) : Rational) * x ^ n :=
      Arithmetic.mul_nonneg_direct (natCast_rat_nonneg n) (Arithmetic.pow_nonneg_direct hx0 n)
    have hA := Arithmetic.sub_le_sub_left_direct hNN (Prefix.coordinateSum (fun r => x ^ r) n)
    have hZ : Prefix.coordinateSum (fun r => x ^ r) n - 0 = Prefix.coordinateSum (fun r => x ^ r) n := by ring1
    rwa [hZ] at hA
  have hGeo := geom_tail_sum_le hx0 hx1 0 n
  have hGeoC : Prefix.coordinateSum (fun r => x ^ r) n ≤ 1 / (1 - x) := by
    have hC : Prefix.coordinateSum (fun r => x ^ r) n =
        Prefix.coordinateSum (fun r => x ^ (0 + r)) n := by
      apply Prefix.coordinateSum_congr; intro j; rw [Nat.zero_add]
    rw [hC]
    rwa [pow_zero] at hGeo
  have hMulLe : (1 - x) * Prefix.coordinateSum (fun r => ((r + 1 : Nat) : Rational) * x ^ r) n ≤
      1 / (1 - x) := Basic.le_trans _ _ _ (hId ▸ hSubLe) hGeoC
  apply (Field.le_div_iff_pos (Arithmetic.pow_pos_direct h1xPos 2)).mpr
  have hM := Arithmetic.mul_le_mul_of_nonneg_right_direct hMulLe h1xPos.le
  rw [div_mul_cancel_of_ne 1 (1 - x) h1xPos.ne'] at hM
  have hEq : (1 - x) * Prefix.coordinateSum (fun r => ((r + 1 : Nat) : Rational) * x ^ r) n * (1 - x) =
      Prefix.coordinateSum (fun r => ((r + 1 : Nat) : Rational) * x ^ r) n * (1 - x) ^ 2 := by
    rw [pow_two]; ring1
  rwa [hEq] at hM

private theorem twoAtanh_rat_step_bound {t h x : Rational} (ht : 0 ≤ t) (hh : 0 ≤ h)
    (htx : t + h ≤ x) (hx1 : x < 1) (M : Nat) :
    0 ≤ Prefix.coordinateSum (fun j => 2 / ((2 * j + 1 : Nat) : Rational) * (t + h) ^ (2 * j + 1)) M -
        Prefix.coordinateSum (fun j => 2 / ((2 * j + 1 : Nat) : Rational) * t ^ (2 * j + 1)) M -
        Prefix.coordinateSum (fun j => 2 * h * (t ^ 2) ^ j) M ∧
      Prefix.coordinateSum (fun j => 2 / ((2 * j + 1 : Nat) : Rational) * (t + h) ^ (2 * j + 1)) M -
        Prefix.coordinateSum (fun j => 2 / ((2 * j + 1 : Nat) : Rational) * t ^ (2 * j + 1)) M -
        Prefix.coordinateSum (fun j => 2 * h * (t ^ 2) ^ j) M ≤ 2 * h ^ 2 / (1 - x) ^ 2 := by
  have hx0 : 0 ≤ x := Basic.le_trans _ _ _ (_root_.add_nonneg ht hh) htx
  have hPow2 : ∀ r : Nat, (t ^ 2) ^ r = t ^ (2 * r) := by
    intro r; induction r with
    | zero => rfl
    | succ s ihR =>
        have hE : 2 * (s + 1) = 2 * s + 2 := by omega0
        rw [pow_succ, ihR, hE, pow_add_rat]
  have hExpand :
      Prefix.coordinateSum (fun j => 2 / ((2 * j + 1 : Nat) : Rational) * (t + h) ^ (2 * j + 1)) M -
      Prefix.coordinateSum (fun j => 2 / ((2 * j + 1 : Nat) : Rational) * t ^ (2 * j + 1)) M -
      Prefix.coordinateSum (fun j => 2 * h * (t ^ 2) ^ j) M =
      Prefix.coordinateSum (fun j => 2 / ((2 * j + 1 : Nat) : Rational) *
        ((t + h) ^ (2 * j + 1) - t ^ (2 * j + 1) - ((2 * j + 1 : Nat) : Rational) * h * t ^ (2 * j))) M := by
    induction M with
    | zero => change (0 : Rational) - 0 - 0 = 0; ring1
    | succ s ih =>
        rw [Prefix.coordinateSum_succ, Prefix.coordinateSum_succ, Prefix.coordinateSum_succ,
          Prefix.coordinateSum_succ]
        have h2s1Pos : (0 : Rational) < ((2 * s + 1 : Nat) : Rational) := natCast_pos_direct (by omega0)
        have hCancel : 2 / ((2 * s + 1 : Nat) : Rational) * (((2 * s + 1 : Nat) : Rational) * h * t ^ (2 * s)) =
            2 * h * (t ^ 2) ^ s := by
          rw [hPow2 s]
          generalize t ^ (2 * s) = p
          generalize ((2 * s + 1 : Nat) : Rational) = c at h2s1Pos ⊢
          calc
            2 / c * (c * h * p) = (2 / c * c) * (h * p) := by ring1
            _ = 2 * (h * p) := by rw [div_mul_cancel_of_ne 2 c h2s1Pos.ne']
            _ = 2 * h * p := by ring1
        generalize (t + h) ^ (2 * s + 1) = a1
        generalize t ^ (2 * s + 1) = a2
        generalize (t ^ 2) ^ s = a3 at hCancel ⊢
        generalize t ^ (2 * s) = a4 at hCancel ⊢
        generalize ((2 * s + 1 : Nat) : Rational) = c at hCancel ⊢
        calc
          _ = (Prefix.coordinateSum (fun j => 2 / ((2 * j + 1 : Nat) : Rational) * (t + h) ^ (2 * j + 1)) s -
                Prefix.coordinateSum (fun j => 2 / ((2 * j + 1 : Nat) : Rational) * t ^ (2 * j + 1)) s -
                Prefix.coordinateSum (fun j => 2 * h * (t ^ 2) ^ j) s) +
              (2 / c * a1 - 2 / c * a2 - 2 * h * a3) := by ring1
          _ = _ := by rw [ih, ← hCancel]; ring1
  rw [hExpand]
  clear hExpand hPow2
  constructor
  · induction M with
    | zero => exact Basic.le_refl 0
    | succ s ih =>
        rw [Prefix.coordinateSum_succ]
        have hS := (pow_step_second_le ht hh htx (2 * s + 1)).1
        have hSub : 2 * s + 1 - 1 = 2 * s := by omega0
        rw [hSub] at hS
        exact _root_.add_nonneg ih (Arithmetic.mul_nonneg_direct
          (Field.div_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 2) (natCast_pos_direct (by omega0)).le) hS)
  · have hTermLe : ∀ j : Nat, 2 / ((2 * j + 1 : Nat) : Rational) *
        ((t + h) ^ (2 * j + 1) - t ^ (2 * j + 1) - ((2 * j + 1 : Nat) : Rational) * h * t ^ (2 * j)) ≤
        2 * h ^ 2 * (((2 * j : Nat) : Rational) * x ^ (2 * j - 1)) := by
      intro j
      have hS := (pow_step_second_le ht hh htx (2 * j + 1)).2
      have hSub1 : 2 * j + 1 - 1 = 2 * j := by omega0
      have hSub2 : 2 * j + 1 - 2 = 2 * j - 1 := by omega0
      rw [hSub1, hSub2] at hS
      have hPos : (0 : Rational) < ((2 * j + 1 : Nat) : Rational) := natCast_pos_direct (by omega0)
      have hM := Arithmetic.mul_le_mul_of_nonneg_left_direct hS
        (Field.div_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 2) hPos.le)
      have hCancel : 2 / ((2 * j + 1 : Nat) : Rational) *
          (((2 * j + 1 : Nat) : Rational) * ((2 * j : Nat) : Rational) * h ^ 2 * x ^ (2 * j - 1)) =
          2 * h ^ 2 * (((2 * j : Nat) : Rational) * x ^ (2 * j - 1)) := by
        generalize x ^ (2 * j - 1) = p
        generalize ((2 * j + 1 : Nat) : Rational) = c at hPos ⊢
        generalize ((2 * j : Nat) : Rational) = d
        calc
          _ = (2 / c * c) * (d * h ^ 2 * p) := by ring1
          _ = 2 * (d * h ^ 2 * p) := by rw [div_mul_cancel_of_ne 2 c hPos.ne']
          _ = _ := by ring1
      rwa [hCancel] at hM
    have hCoordSumLe : Prefix.coordinateSum (fun j => 2 / ((2 * j + 1 : Nat) : Rational) *
          ((t + h) ^ (2 * j + 1) - t ^ (2 * j + 1) - ((2 * j + 1 : Nat) : Rational) * h * t ^ (2 * j))) M ≤
        2 * h ^ 2 * Prefix.coordinateSum (fun m => ((m + 1 : Nat) : Rational) * x ^ m) (2 * M) := by
      have go : ∀ m : Nat, Prefix.coordinateSum (fun j => 2 / ((2 * j + 1 : Nat) : Rational) *
            ((t + h) ^ (2 * j + 1) - t ^ (2 * j + 1) - ((2 * j + 1 : Nat) : Rational) * h * t ^ (2 * j))) (m + 1) ≤
          2 * h ^ 2 * Prefix.coordinateSum (fun r => ((r + 1 : Nat) : Rational) * x ^ r) (2 * m) := by
        intro m; induction m with
        | zero =>
            rw [Nat.mul_zero, Prefix.coordinateSum_succ, Prefix.coordinateSum_zero, Prefix.coordinateSum_zero,
              _root_.zero_add, MulZeroClass.mul_zero, Nat.zero_add, pow_one, pow_one, pow_zero]
            have h0 : (t + h) - t - ((1 : Nat) : Rational) * h * 1 = 0 := by
              change (t + h) - t - 1 * h * 1 = 0; ring1
            rw [h0, MulZeroClass.mul_zero, MulZeroClass.mul_zero]
        | succ s ih =>
            have hStep : 2 * (s + 1) = (2 * s + 1) + 1 := by omega0
            rw [hStep, Prefix.coordinateSum_succ,
              Prefix.coordinateSum_succ (fun r => ((r + 1 : Nat) : Rational) * x ^ r) (2 * s + 1),
              Prefix.coordinateSum_succ (fun r => ((r + 1 : Nat) : Rational) * x ^ r) (2 * s),
              _root_.mul_add (2 * h ^ 2)]
            have hT : 2 / ((2 * (s + 1) + 1 : Nat) : Rational) *
                ((t + h) ^ (2 * (s + 1) + 1) - t ^ (2 * (s + 1) + 1) -
                  ((2 * (s + 1) + 1 : Nat) : Rational) * h * t ^ (2 * (s + 1))) ≤
                2 * h ^ 2 * (((2 * s + 1 + 1 : Nat) : Rational) * x ^ (2 * s + 1)) := by
              have h0 := hTermLe (s + 1)
              have hSub : 2 * (s + 1) - 1 = 2 * s + 1 := by omega0
              have hEq2 : 2 * (s + 1) = 2 * s + 1 + 1 := by omega0
              rw [hSub] at h0
              exact Basic.le_trans _ _ _ h0 (by rw [hEq2])
            have hNN : 0 ≤ 2 * h ^ 2 * (((2 * s + 1 : Nat) : Rational) * x ^ (2 * s)) :=
              Arithmetic.mul_nonneg_direct
                (Arithmetic.mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 2) (Arithmetic.sq_nonneg_direct h))
                (Arithmetic.mul_nonneg_direct (natCast_rat_nonneg _) (Arithmetic.pow_nonneg_direct hx0 _))
            have h1 := Arithmetic.add_le_add_direct ih hNN
            rw [_root_.add_zero] at h1
            have h1' : Prefix.coordinateSum (fun j => 2 / ((2 * j + 1 : Nat) : Rational) *
                ((t + h) ^ (2 * j + 1) - t ^ (2 * j + 1) - ((2 * j + 1 : Nat) : Rational) * h * t ^ (2 * j))) (s + 1) ≤
                2 * h ^ 2 * (Prefix.coordinateSum (fun r => ((r + 1 : Nat) : Rational) * x ^ r) (2 * s) +
                  ((2 * s + 1 : Nat) : Rational) * x ^ (2 * s)) := by
              rwa [← _root_.mul_add (2 * h ^ 2)] at h1
            exact Arithmetic.add_le_add_direct h1' hT
      cases M with
      | zero =>
          rw [Nat.mul_zero, Prefix.coordinateSum_zero, Prefix.coordinateSum_zero, MulZeroClass.mul_zero]
      | succ m =>
          have h1 := go m
          have hStep : 2 * (m + 1) = (2 * m + 1) + 1 := by omega0
          rw [hStep, Prefix.coordinateSum_succ (fun r => ((r + 1 : Nat) : Rational) * x ^ r) (2 * m + 1),
            Prefix.coordinateSum_succ (fun r => ((r + 1 : Nat) : Rational) * x ^ r) (2 * m),
            _root_.mul_add (2 * h ^ 2), _root_.mul_add (2 * h ^ 2)]
          have hNN1 : 0 ≤ 2 * h ^ 2 * (((2 * m + 1 : Nat) : Rational) * x ^ (2 * m)) :=
            Arithmetic.mul_nonneg_direct
              (Arithmetic.mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 2) (Arithmetic.sq_nonneg_direct h))
              (Arithmetic.mul_nonneg_direct (natCast_rat_nonneg _) (Arithmetic.pow_nonneg_direct hx0 _))
          have hNN2 : 0 ≤ 2 * h ^ 2 * (((2 * m + 1 + 1 : Nat) : Rational) * x ^ (2 * m + 1)) :=
            Arithmetic.mul_nonneg_direct
              (Arithmetic.mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 2) (Arithmetic.sq_nonneg_direct h))
              (Arithmetic.mul_nonneg_direct (natCast_rat_nonneg _) (Arithmetic.pow_nonneg_direct hx0 _))
          have hA := Arithmetic.add_le_add_direct h1 (_root_.add_nonneg hNN1 hNN2)
          rw [_root_.add_zero] at hA
          have hR : 2 * h ^ 2 * Prefix.coordinateSum (fun r => ((r + 1 : Nat) : Rational) * x ^ r) (2 * m) +
              (2 * h ^ 2 * (((2 * m + 1 : Nat) : Rational) * x ^ (2 * m)) +
                2 * h ^ 2 * (((2 * m + 1 + 1 : Nat) : Rational) * x ^ (2 * m + 1))) =
              2 * h ^ 2 * Prefix.coordinateSum (fun r => ((r + 1 : Nat) : Rational) * x ^ r) (2 * m) +
                2 * h ^ 2 * (((2 * m + 1 : Nat) : Rational) * x ^ (2 * m)) +
                2 * h ^ 2 * (((2 * m + 1 + 1 : Nat) : Rational) * x ^ (2 * m + 1)) :=
            (_root_.add_assoc _ _ _).symm
          rwa [hR] at hA
    have hMul := Arithmetic.mul_le_mul_of_nonneg_left_direct (arith_geom_sum_le hx0 hx1 (2 * M))
      (Arithmetic.mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 2) (Arithmetic.sq_nonneg_direct h))
    have hEq : 2 * h ^ 2 * (1 / (1 - x) ^ 2) = 2 * h ^ 2 / (1 - x) ^ 2 := by
      change 2 * h ^ 2 * (1 * _) = (2 * h ^ 2) * _; ring1
    rw [hEq] at hMul
    exact Basic.le_trans _ _ _ hCoordSumLe hMul

private theorem sub_sub_swap_eqv (a b c d : ComplexVal) :
    Eqv (ComplexVal.sub (ComplexVal.sub a b) (ComplexVal.sub c d))
      (ComplexVal.sub (ComplexVal.sub a c) (ComplexVal.sub b d)) := by
  apply eqv_trans (sub_eqv_add_neg _ _)
  apply eqv_trans (add_congr (sub_eqv_add_neg a b) (neg_sub c d))
  apply eqv_trans (add_congr (eqv_refl _) (eqv_trans (sub_eqv_add_neg d c) (add_comm d (ComplexVal.neg c))))
  apply eqv_trans (add_assoc a (ComplexVal.neg b) (ComplexVal.add (ComplexVal.neg c) d))
  have hMid : Eqv
      (ComplexVal.add (ComplexVal.neg b) (ComplexVal.add (ComplexVal.neg c) d))
      (ComplexVal.add (ComplexVal.neg c) (ComplexVal.add (ComplexVal.neg b) d)) :=
    eqv_trans (eqv_symm (add_assoc _ _ _))
      (eqv_trans (add_congr (add_comm _ _) (eqv_refl _)) (add_assoc _ _ _))
  apply eqv_trans (add_congr (eqv_refl a) hMid)
  apply eqv_trans (eqv_symm (add_assoc a (ComplexVal.neg c) (ComplexVal.add (ComplexVal.neg b) d)))
  have hNegBD : Eqv (ComplexVal.add (ComplexVal.neg b) d) (ComplexVal.neg (ComplexVal.sub b d)) :=
    eqv_trans (add_comm _ _)
      (eqv_trans (eqv_symm (sub_eqv_add_neg d b)) (eqv_symm (neg_sub b d)))
  exact eqv_trans (add_congr (eqv_symm (sub_eqv_add_neg a c)) hNegBD) (eqv_symm (sub_eqv_add_neg _ _))

/-- The odd series has a quadratic remainder after one rational step inside the unit disk. -/
public theorem twoAtanhSeries_step_bound {t h x : Rational} (ht : 0 ≤ t) (hh : 0 ≤ h)
    (htx : t + h ≤ x) (hx1 : x < 1) :
    NormLe
      (ComplexVal.sub
        (ComplexVal.sub (twoAtanhSeries (t + h) (_root_.add_nonneg ht hh) (htx.trans_lt hx1))
          (twoAtanhSeries t ht ((Basic.le_trans _ _ _ (by
            have hD : (t + h) - t = h := by ring1
            exact Arithmetic.le_of_sub_nonneg_direct (hD.symm ▸ hh)) htx).trans_lt hx1)))
        (ofGaussian ⟨2 * h / (1 - t ^ 2), 0⟩))
      (2 * h ^ 2 / (1 - x) ^ 2) := by
  have hx0 : 0 ≤ x := Basic.le_trans _ _ _ (_root_.add_nonneg ht hh) htx
  have h1xPos : 0 < 1 - x := Arithmetic.sub_pos_direct hx1
  have htLeX : t ≤ x := Basic.le_trans _ _ _ (by
    have hD : (t + h) - t = h := by ring1
    exact Arithmetic.le_of_sub_nonneg_direct (hD.symm ▸ hh)) htx
  have ht1 : t < 1 := htLeX.trans_lt hx1
  have hR0 : 0 < (1 + x) / 2 :=
    Field.div_pos_direct (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide +kernel) hx0) (by decide +kernel)
  have hR1 : (1 + x) / 2 < 1 := by
    have hM := mid_lt_right hx1
    rwa [half_one_add_comm] at hM
  have hxLtR : x < (1 + x) / 2 := by
    have hM := mid_gt_left hx1
    rwa [half_one_add_comm] at hM
  have hthLtR : t + h < (1 + x) / 2 := htx.trans_lt hxLtR
  have htLtR : t < (1 + x) / 2 := htLeX.trans_lt hxLtR
  let E := (twoAtanhRat ((1 + x) / 2) hR0 hR1).toAnalytic
  have hBndNonneg : 0 ≤ 2 * h ^ 2 / (1 - x) ^ 2 :=
    Field.div_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide +kernel) (Arithmetic.sq_nonneg_direct h))
      (Arithmetic.pow_pos_direct h1xPos 2).le
  apply normLe_of_eqv (sub_congr (sub_congr
    (eqv_symm (twoAtanhSeries_eqv_eval (t + h) ((1 + x) / 2) (_root_.add_nonneg ht hh) hthLtR hR1))
    (eqv_symm (twoAtanhSeries_eqv_eval t ((1 + x) / 2) ht htLtR hR1))) (eqv_refl _))
  apply normLe_of_forall_add hBndNonneg
  intro eps hEps
  have hThird : 0 < eps / 3 := Field.div_pos_direct hEps (by decide +kernel)
  have ht2Nonneg : 0 ≤ t ^ 2 := Arithmetic.sq_nonneg_direct t
  have ht2Lt1 : t ^ 2 < 1 := by
    have hLe : t ^ 2 ≤ t := by
      have hM := Arithmetic.mul_le_mul_of_nonneg_left_direct ht1.le ht
      rw [_root_.mul_one] at hM; rwa [pow_two]
    exact hLe.trans_lt ht1
  have h1t2Pos : 0 < 1 - t ^ 2 := Arithmetic.sub_pos_direct ht2Lt1
  let M1 := E.evalCutoff (t + h) (eps / 3)
  let M2 := E.evalCutoff t (eps / 3)
  let M3 := geomCutoff (t ^ 2) (2 * h / (1 - t ^ 2)) (eps / 3)
  obtain ⟨M, hMEq⟩ : ∃ M : Nat, M = M1 + M2 + M3 := ⟨_, rfl⟩
  have hLtTh : t + h < E.radius := by
    dsimp only [E]; rw [RatAnalyticElement.toAnalytic_radius, twoAtanhRat_radius]; exact hthLtR
  have hLtT : t < E.radius := by
    dsimp only [E]; rw [RatAnalyticElement.toAnalytic_radius, twoAtanhRat_radius]; exact htLtR
  have hCTh : NormLe (ComplexVal.sub (ofGaussian ⟨t + h, 0⟩) (ofGaussian E.center)) (t + h) := by
    dsimp only [E]; rw [RatAnalyticElement.toAnalytic_center, twoAtanhRat_center]
    exact normLe_sub_zero_of_normLe ((normLe_ofGaussian_iff _ (_root_.add_nonneg ht hh)).mpr (by rw [normSq_real]))
  have hCT : NormLe (ComplexVal.sub (ofGaussian ⟨t, 0⟩) (ofGaussian E.center)) t := by
    dsimp only [E]; rw [RatAnalyticElement.toAnalytic_center, twoAtanhRat_center]
    exact normLe_sub_zero_of_normLe ((normLe_ofGaussian_iff _ ht).mpr (by rw [normSq_real]))
  have hTail1 := AnalyticElement.eval_tail_le_eps E (ofGaussian ⟨t + h, 0⟩) (t + h)
    (_root_.add_nonneg ht hh) hLtTh hCTh (eps / 3) hThird (2 * M) (by omega0)
  have hTail2 := AnalyticElement.eval_tail_le_eps E (ofGaussian ⟨t, 0⟩) t ht hLtT hCT
    (eps / 3) hThird (2 * M) (by omega0)
  have hPSRat : ∀ (u : Rational) (m : Nat),
      Eqv (AnalyticElement.partialSum E (ofGaussian ⟨u, 0⟩) (2 * m))
        (ofGaussian ⟨Prefix.coordinateSum (fun j => 2 / ((2 * j + 1 : Nat) : Rational) * u ^ (2 * j + 1)) m, 0⟩) := by
    intro u m; induction m with
    | zero => exact eqv_refl _
    | succ s ih =>
        have hStep : 2 * (s + 1) = (2 * s + 1) + 1 := by omega0
        rw [hStep]
        change Eqv (ComplexVal.add (ComplexVal.add (AnalyticElement.partialSum E (ofGaussian ⟨u, 0⟩) (2 * s)) _) _) _
        rw [Prefix.coordinateSum_succ, ← real_add_real]
        have hEvenZero : Eqv (ComplexVal.mul (E.coeff (2 * s))
            (ComplexVal.pow (ComplexVal.sub (ofGaussian ⟨u, 0⟩) (ofGaussian E.center)) (2 * s)))
            ComplexVal.zero := by
          dsimp only [E]; rw [RatAnalyticElement.toAnalytic_coeff, twoAtanhRat_coeff]
          have hEv : (2 * s) % 2 ≠ 1 := by omega0
          rw [ite_eq_right (fun h => absurd h hEv)]; exact zero_mul _
        apply eqv_trans (add_congr (eqv_trans (add_congr ih hEvenZero) (add_zero _)) (eqv_refl _))
        apply eqv_trans _ (eqv_symm (ofGaussian_add _ _))
        apply add_congr (eqv_refl _)
        dsimp only [E]
        rw [RatAnalyticElement.toAnalytic_coeff, twoAtanhRat_coeff]
        have hOd : (2 * s + 1) % 2 = 1 := by omega0
        rw [ite_eq_left hOd, RatAnalyticElement.toAnalytic_center, twoAtanhRat_center]
        apply eqv_trans (mul_congr (eqv_refl _)
          (eqv_trans (pow_congr (sub_zero_eqv _) _) (eqv_symm (ofGaussian_pow ⟨u, 0⟩ _))))
        rw [real_pow]
        exact eqv_trans (eqv_symm (ofGaussian_mul _ _)) (by rw [real_mul_real]; exact eqv_refl _)
  let Sth := Prefix.coordinateSum (fun j => 2 / ((2 * j + 1 : Nat) : Rational) * (t + h) ^ (2 * j + 1)) M
  let St := Prefix.coordinateSum (fun j => 2 / ((2 * j + 1 : Nat) : Rational) * t ^ (2 * j + 1)) M
  let G := Prefix.coordinateSum (fun j => 2 * h * (t ^ 2) ^ j) M
  have hDiffBound : 0 ≤ Sth - St - G ∧ Sth - St - G ≤ 2 * h ^ 2 / (1 - x) ^ 2 :=
    twoAtanh_rat_step_bound ht hh htx hx1 M
  have hGeomErr : 0 ≤ 2 * h / (1 - t ^ 2) - G ∧ 2 * h / (1 - t ^ 2) - G ≤ eps / 3 := by
    have hGeomId : (1 - t ^ 2) * G = 2 * h * (1 - (t ^ 2) ^ M) := by
      unfold G
      have go : ∀ m : Nat, (1 - t ^ 2) * Prefix.coordinateSum (fun j => 2 * h * (t ^ 2) ^ j) m =
          2 * h * (1 - (t ^ 2) ^ m) := by
        intro m; induction m with
        | zero => rw [Prefix.coordinateSum_zero, pow_zero, MulZeroClass.mul_zero]; ring1
        | succ s ih => rw [Prefix.coordinateSum_succ, _root_.mul_add, ih, pow_succ]; ring1
      exact go M
    have hExact : 2 * h / (1 - t ^ 2) - G = (2 * h / (1 - t ^ 2)) * (t ^ 2) ^ M := by
      apply mul_right_cancel_of_ne h1t2Pos.ne'
      rw [_root_.sub_mul, div_mul_cancel_of_ne (2 * h) (1 - t ^ 2) h1t2Pos.ne']
      calc
        2 * h - G * (1 - t ^ 2) = 2 * h - (1 - t ^ 2) * G := by ring1
        _ = 2 * h - 2 * h * (1 - (t ^ 2) ^ M) := by rw [hGeomId]
        _ = 2 * h * (t ^ 2) ^ M := by ring1
        _ = (2 * h / (1 - t ^ 2) * (1 - t ^ 2)) * (t ^ 2) ^ M := by
            rw [div_mul_cancel_of_ne (2 * h) (1 - t ^ 2) h1t2Pos.ne']
        _ = 2 * h / (1 - t ^ 2) * (t ^ 2) ^ M * (1 - t ^ 2) := by ring1
    rw [hExact]
    refine ⟨Arithmetic.mul_nonneg_direct
      (Field.div_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide +kernel) hh) h1t2Pos.le)
      (Arithmetic.pow_nonneg_direct ht2Nonneg M), ?_⟩
    have hCut := geomCutoff_spec (C := 2 * h / (1 - t ^ 2)) ht2Nonneg ht2Lt1 hThird
    have hPowAnti : (t ^ 2) ^ M ≤ (t ^ 2) ^ M3 :=
      pow_antitone_of_le_one ht2Nonneg ht2Lt1.le (by omega0)
    exact Basic.le_trans _ _ _
      (Arithmetic.mul_le_mul_of_nonneg_left_direct hPowAnti
        (Field.div_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide +kernel) hh) h1t2Pos.le)) hCut
  have hRatComb : NormLe (ofGaussian ⟨Sth - St - 2 * h / (1 - t ^ 2), 0⟩)
      (2 * h ^ 2 / (1 - x) ^ 2 + eps / 3) := by
    have hAbs : -(2 * h ^ 2 / (1 - x) ^ 2 + eps / 3) ≤ Sth - St - 2 * h / (1 - t ^ 2) ∧
        Sth - St - 2 * h / (1 - t ^ 2) ≤ 2 * h ^ 2 / (1 - x) ^ 2 + eps / 3 := by
      have hSplit : Sth - St - 2 * h / (1 - t ^ 2) = (Sth - St - G) - (2 * h / (1 - t ^ 2) - G) := by ring1
      rw [hSplit]
      constructor
      · have h1 : -(eps / 3) ≤ -(2 * h / (1 - t ^ 2) - G) := Arithmetic.neg_le_neg_direct hGeomErr.2
        have h2 : -(2 * h ^ 2 / (1 - x) ^ 2) ≤ Sth - St - G :=
          Basic.le_trans _ _ _ (neg_le_zero_of_nonneg hBndNonneg) hDiffBound.1
        have hAdd := Arithmetic.add_le_add_direct h2 h1
        have hL : -(2 * h ^ 2 / (1 - x) ^ 2) + -(eps / 3) = -(2 * h ^ 2 / (1 - x) ^ 2 + eps / 3) := by ring1
        have hR : (Sth - St - G) + -(2 * h / (1 - t ^ 2) - G) = (Sth - St - G) - (2 * h / (1 - t ^ 2) - G) := by
          ring1
        rwa [hL, hR] at hAdd
      · have h1 : (Sth - St - G) - (2 * h / (1 - t ^ 2) - G) ≤ Sth - St - G := by
          have hA := Arithmetic.sub_le_sub_left_direct hGeomErr.1 (Sth - St - G)
          have hZ : (Sth - St - G) - 0 = Sth - St - G := by ring1
          rwa [hZ] at hA
        have h2 : Sth - St - G ≤ 2 * h ^ 2 / (1 - x) ^ 2 + eps / 3 := by
          have hA := Arithmetic.add_le_add_direct hDiffBound.2 hThird.le
          rwa [_root_.add_zero] at hA
        exact Basic.le_trans _ _ _ h1 h2
    refine (normLe_ofGaussian_iff _ (_root_.add_nonneg hBndNonneg hThird.le)).mpr ?_
    rw [normSq_real]
    have hProd : 0 ≤ ((2 * h ^ 2 / (1 - x) ^ 2 + eps / 3) - (Sth - St - 2 * h / (1 - t ^ 2))) *
        ((2 * h ^ 2 / (1 - x) ^ 2 + eps / 3) + (Sth - St - 2 * h / (1 - t ^ 2))) :=
      Arithmetic.mul_nonneg_direct (Arithmetic.sub_nonneg_direct hAbs.2) (by
        have hA := Arithmetic.add_le_add_right_direct hAbs.1 (2 * h ^ 2 / (1 - x) ^ 2 + eps / 3)
        have hL : -(2 * h ^ 2 / (1 - x) ^ 2 + eps / 3) + (2 * h ^ 2 / (1 - x) ^ 2 + eps / 3) = 0 := by ring1
        have hR : (Sth - St - 2 * h / (1 - t ^ 2)) + (2 * h ^ 2 / (1 - x) ^ 2 + eps / 3) =
            (2 * h ^ 2 / (1 - x) ^ 2 + eps / 3) + (Sth - St - 2 * h / (1 - t ^ 2)) := by ring1
        rwa [hL, hR] at hA)
    have hSqDiff : (2 * h ^ 2 / (1 - x) ^ 2 + eps / 3) ^ 2 - (Sth - St - 2 * h / (1 - t ^ 2)) ^ 2 =
        ((2 * h ^ 2 / (1 - x) ^ 2 + eps / 3) - (Sth - St - 2 * h / (1 - t ^ 2))) *
        ((2 * h ^ 2 / (1 - x) ^ 2 + eps / 3) + (Sth - St - 2 * h / (1 - t ^ 2))) := by ring1
    exact Arithmetic.le_of_sub_nonneg_direct (hSqDiff.symm ▸ hProd)
  have hDiffEval :
      Eqv
        (ComplexVal.add
          (ComplexVal.sub
            (ComplexVal.sub (AnalyticElement.eval E (ofGaussian ⟨t + h, 0⟩)
              (t + h) (_root_.add_nonneg ht hh) hLtTh hCTh)
              (AnalyticElement.partialSum E (ofGaussian ⟨t + h, 0⟩) (2 * M)))
            (ComplexVal.sub (AnalyticElement.eval E (ofGaussian ⟨t, 0⟩) t ht hLtT hCT)
              (AnalyticElement.partialSum E (ofGaussian ⟨t, 0⟩) (2 * M))))
          (ofGaussian ⟨Sth - St - 2 * h / (1 - t ^ 2), 0⟩))
        (ComplexVal.sub
          (ComplexVal.sub (AnalyticElement.eval E (ofGaussian ⟨t + h, 0⟩)
              (t + h) (_root_.add_nonneg ht hh) hLtTh hCTh)
            (AnalyticElement.eval E (ofGaussian ⟨t, 0⟩) t ht hLtT hCT))
          (ofGaussian ⟨2 * h / (1 - t ^ 2), 0⟩)) := by
    have hPS : Eqv (ofGaussian ⟨Sth - St - 2 * h / (1 - t ^ 2), 0⟩)
        (ComplexVal.sub
          (ComplexVal.sub (AnalyticElement.partialSum E (ofGaussian ⟨t + h, 0⟩) (2 * M))
            (AnalyticElement.partialSum E (ofGaussian ⟨t, 0⟩) (2 * M)))
          (ofGaussian ⟨2 * h / (1 - t ^ 2), 0⟩)) := by
      rw [← real_sub_real, ← real_sub_real]
      exact eqv_trans (ofGaussian_sub _ _)
        (sub_congr (eqv_trans (ofGaussian_sub _ _)
          (sub_congr (eqv_symm (hPSRat (t + h) M)) (eqv_symm (hPSRat t M)))) (eqv_refl _))
    apply eqv_trans (add_congr (eqv_refl _) hPS)
    exact eqv_trans (add_congr (sub_sub_swap_eqv _ _ _ _) (eqv_refl _)) (add_sub_sub _ _ _)
  have hTri := normLe_of_eqv hDiffEval (normLe_add (normLe_sub hTail1 hTail2) hRatComb)
  have hSumEps : eps / 3 + eps / 3 + (2 * h ^ 2 / (1 - x) ^ 2 + eps / 3) =
      2 * h ^ 2 / (1 - x) ^ 2 + eps := by
    have h3 : eps / 3 + eps / 3 + eps / 3 = eps := by
      have h3Ne : (3 : Rational) ≠ 0 := by decide +kernel
      apply mul_right_cancel_of_ne h3Ne
      calc (eps / 3 + eps / 3 + eps / 3) * 3 = eps / 3 * 3 + eps / 3 * 3 + eps / 3 * 3 := by ring1
        _ = eps + eps + eps := by rw [div_mul_cancel_of_ne eps 3 h3Ne]
        _ = eps * 3 := by ring1
    calc
      eps / 3 + eps / 3 + (2 * h ^ 2 / (1 - x) ^ 2 + eps / 3) =
          2 * h ^ 2 / (1 - x) ^ 2 + (eps / 3 + eps / 3 + eps / 3) := by ring1
      _ = 2 * h ^ 2 / (1 - x) ^ 2 + eps := by rw [h3]
  rwa [hSumEps] at hTri

private theorem twoAtanhSeries_normLe_bound {x t : Rational} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (ht0 : 0 ≤ t) (htx : t ≤ x) :
    NormLe (twoAtanhSeries t ht0 (htx.trans_lt hx1)) (2 * (1 + x) / (1 - x)) := by
  have h1xPos : 0 < 1 - x := Arithmetic.sub_pos_direct hx1
  have h1xAddPos : 0 < 1 + x := Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide +kernel) hx0
  have hR0 : 0 < (1 + x) / 2 := Field.div_pos_direct h1xAddPos (by decide +kernel)
  have hR1 : (1 + x) / 2 < 1 := by
    have hM := mid_lt_right hx1
    rwa [half_one_add_comm] at hM
  have hxLtR : x < (1 + x) / 2 := by
    have hM := mid_gt_left hx1
    rwa [half_one_add_comm] at hM
  have htLtR : t < (1 + x) / 2 := htx.trans_lt hxLtR
  apply normLe_of_eqv (eqv_symm (twoAtanhSeries_eqv_eval t ((1 + x) / 2) ht0 htLtR hR1))
  have hN := AnalyticElement.eval_normLe (twoAtanhRat ((1 + x) / 2) hR0 hR1).toAnalytic
    (ofGaussian ⟨t, 0⟩) t ht0
    (by rw [RatAnalyticElement.toAnalytic_radius, twoAtanhRat_radius]; exact htLtR)
    (by
      rw [RatAnalyticElement.toAnalytic_center, twoAtanhRat_center]
      exact normLe_sub_zero_of_normLe ((normLe_ofGaussian_iff ⟨t, 0⟩ ht0).mpr (by rw [normSq_real])))
  refine normLe_mono hN ?_
  rw [RatAnalyticElement.toAnalytic_radius, twoAtanhRat_radius,
    RatAnalyticElement.toAnalytic_majorant, twoAtanhRat_majorant]
  have hDen1 : 1 - x / ((1 + x) / 2) = (1 - x) / (1 + x) := by
    apply mul_right_cancel_of_ne h1xAddPos.ne'
    rw [div_mul_cancel_of_ne (1 - x) (1 + x) h1xAddPos.ne', _root_.sub_mul, _root_.one_mul]
    have h2Ne : (2 : Rational) ≠ 0 := by decide +kernel
    have hX : x / ((1 + x) / 2) * (1 + x) = 2 * x := by
      apply mul_right_cancel_of_ne h2Ne
      calc
        x / ((1 + x) / 2) * (1 + x) * 2 = x / ((1 + x) / 2) * ((1 + x) / 2 * 2) * 2 := by
          rw [div_mul_cancel_of_ne (1 + x) 2 h2Ne]
        _ = (x / ((1 + x) / 2) * ((1 + x) / 2)) * 4 := by ring1
        _ = x * 4 := by rw [div_mul_cancel_of_ne x _ hR0.ne']
        _ = 2 * x * 2 := by ring1
    rw [hX]; ring1
  have hDenLe : (1 - x) / (1 + x) ≤ 1 - t / ((1 + x) / 2) := by
    rw [← hDen1]
    exact Arithmetic.sub_le_sub_left_direct (Field.divide_mono htx hR0) 1
  have hStep := Field.div_le_div_of_nonneg_left_direct (by decide +kernel : (0 : Rational) ≤ 2)
    (Field.div_pos_direct h1xPos h1xAddPos) hDenLe
  have hEq : 2 / ((1 - x) / (1 + x)) = 2 * (1 + x) / (1 - x) := by
    have hFracPos : 0 < (1 - x) / (1 + x) := Field.div_pos_direct h1xPos h1xAddPos
    apply mul_right_cancel_of_ne hFracPos.ne'
    rw [div_mul_cancel_of_ne 2 _ hFracPos.ne']
    apply mul_right_cancel_of_ne h1xAddPos.ne'
    symm
    calc
      2 * (1 + x) / (1 - x) * ((1 - x) / (1 + x)) * (1 + x) =
          (2 * (1 + x) / (1 - x) * (1 - x)) * ((1 + x) / (1 + x)) := by
            change (2 * (1 + x) * _) * ((1 - x) * _) * (1 + x) =
              (2 * (1 + x) * _ * (1 - x)) * ((1 + x) * _); ring1
      _ = 2 * (1 + x) * ((1 + x) / (1 + x)) := by rw [div_mul_cancel_of_ne _ _ h1xPos.ne']
      _ = 2 * ((1 + x) / (1 + x) * (1 + x)) := by ring1
      _ = 2 * (1 + x) := by rw [div_mul_cancel_of_ne (1 + x) (1 + x) h1xAddPos.ne']
  rwa [hEq] at hStep

private theorem expVal_normLe_expLipConst {z : ComplexVal} {B : Rational}
    (hB : 0 ≤ B) (hz : NormLe z B) :
    NormLe (expVal z) (expLipConst B) := by
  have hRPos : 0 < 2 * B + 1 :=
    Arithmetic.add_pos_of_nonneg_of_pos_direct (Arithmetic.mul_nonneg_direct (by decide +kernel) hB)
      (by decide +kernel)
  have hBLtR : B < 2 * B + 1 := by
    have hD : (2 * B + 1) - B = B + 1 := by ring1
    exact Arithmetic.lt_of_sub_pos_direct (hD.symm ▸
      Arithmetic.add_pos_of_nonneg_of_pos_direct hB (by decide +kernel))
  apply normLe_of_eqv (eqv_symm (expVal_eqv_eval z (2 * B + 1) B hRPos hB hBLtR hz))
  have hEvalN := AnalyticElement.eval_normLe (expRat (2 * B + 1) hRPos).toAnalytic z B hB
    (by rw [RatAnalyticElement.toAnalytic_radius, expRat_radius]; exact hBLtR)
    (by rw [RatAnalyticElement.toAnalytic_center, expRat_center]; exact normLe_sub_zero_of_normLe hz)
  refine normLe_mono hEvalN ?_
  rw [RatAnalyticElement.toAnalytic_radius, expRat_radius,
    RatAnalyticElement.toAnalytic_majorant, expRat_majorant]
  obtain ⟨M, hMEq⟩ : ∃ M : Rational, M = ((ratCeilNat (2 * B + 1) : Nat) : Rational) ^ (ratCeilNat (2 * B + 1)) :=
    ⟨_, rfl⟩
  rw [← hMEq]
  have hDenGe : (1 / 2 : Rational) ≤ 1 - B / (2 * B + 1) := by
    have hBR : B / (2 * B + 1) ≤ 1 / 2 := by
      apply (Field.div_le_iff_pos hRPos).mpr
      apply Arithmetic.le_of_mul_le_mul_right_direct _ (by decide +kernel : (0 : Rational) < 2)
      have hR2 : (1 / 2 : Rational) * (2 * B + 1) * 2 = 2 * B + 1 := by
        calc _ = ((1 / 2 : Rational) * 2) * (2 * B + 1) := by ring1
          _ = 1 * (2 * B + 1) := by rw [div_mul_cancel_of_ne 1 2 (by decide +kernel)]
          _ = 2 * B + 1 := _root_.one_mul _
      rw [hR2]
      have hD : (2 * B + 1) - B * 2 = 1 := by ring1
      exact Arithmetic.le_of_sub_nonneg_direct (hD.symm ▸ (by decide +kernel : (0 : Rational) ≤ 1))
    have hS := Arithmetic.sub_le_sub_left_direct hBR 1
    have hH : (1 : Rational) - 1 / 2 = 1 / 2 := by decide +kernel
    rwa [hH] at hS
  have hMNN : 0 ≤ M := by
    rw [hMEq]; exact Arithmetic.pow_nonneg_direct (natCast_rat_nonneg _) _
  have hStep := Field.div_le_div_of_nonneg_left_direct hMNN (by decide +kernel : (0 : Rational) < 1 / 2) hDenGe
  have hTwoM : M / (1 / 2 : Rational) = 2 * M := by
    apply mul_right_cancel_of_ne (by decide +kernel : (1 / 2 : Rational) ≠ 0)
    rw [div_mul_cancel_of_ne M _ (by decide +kernel)]
    calc
      M = M * 1 := (_root_.mul_one M).symm
      _ = M * ((1 / 2 : Rational) * 2) := by rw [div_mul_cancel_of_ne 1 2 (by decide +kernel)]
      _ = 2 * M * (1 / 2 : Rational) := by ring1
  have hLipEq : 2 * M = expLipConst B := by rw [hMEq, expLipConst_eq]
  rw [hTwoM, hLipEq] at hStep
  exact hStep

private theorem expVal_twoAtanhSeries_one_step {x t h : Rational} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (ht0 : 0 ≤ t) (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (hhCu : (2 / (1 - x ^ 2) + 2 / (1 - x) ^ 2) * h ≤ 1 / 2) (htx : t + h ≤ x) :
    NormLe
      (ComplexVal.sub
        (ComplexVal.mul (ofGaussian ⟨(1 - (t + h)) / (1 + (t + h)), 0⟩)
          (expVal (twoAtanhSeries (t + h) (_root_.add_nonneg ht0 hh0) (htx.trans_lt hx1))))
        (ComplexVal.mul (ofGaussian ⟨(1 - t) / (1 + t), 0⟩)
          (expVal (twoAtanhSeries t ht0 ((Basic.le_trans _ _ _ (by
            have hD : (t + h) - t = h := by ring1
            exact Arithmetic.le_of_sub_nonneg_direct (hD.symm ▸ hh0)) htx).trans_lt hx1)))))
      ((expLipConst (2 * (1 + x) / (1 - x)) *
        (2 / (1 - x ^ 2) + 2 / (1 - x) ^ 2 + 2 * (2 / (1 - x ^ 2) + 2 / (1 - x) ^ 2) ^ 2)) * h ^ 2) := by
  have h1xPos : 0 < 1 - x := Arithmetic.sub_pos_direct hx1
  have h1xAddPos : 0 < 1 + x := Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide +kernel) hx0
  have h1x2Pos : 0 < 1 - x ^ 2 := by
    have hEq : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring1
    rw [hEq]; exact Arithmetic.mul_pos_direct h1xPos h1xAddPos
  let BAtanh : Rational := 2 * (1 + x) / (1 - x)
  have hBAtanhNN : 0 ≤ BAtanh :=
    Field.div_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide +kernel) h1xAddPos.le) h1xPos.le
  let EMax : Rational := expLipConst BAtanh
  let Cu : Rational := 2 / (1 - x ^ 2) + 2 / (1 - x) ^ 2
  have hCuPos : 0 < Cu :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct (Field.div_pos_direct (by decide +kernel) h1x2Pos)
      (Field.div_nonneg_direct (by decide +kernel) (Arithmetic.pow_pos_direct h1xPos 2).le)
  have htLeX : t ≤ x := Basic.le_trans _ _ _ (by
    have hD : (t + h) - t = h := by ring1
    exact Arithmetic.le_of_sub_nonneg_direct (hD.symm ▸ hh0)) htx
  have ht1 : t < 1 := htLeX.trans_lt hx1
  have hth1 : t + h < 1 := htx.trans_lt hx1
  have h1t2Pos : 0 < 1 - t ^ 2 := by
    have hE : 1 - t ^ 2 = (1 - t) * (1 + t) := by ring1
    rw [hE]
    exact Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct ht1)
      (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide +kernel) ht0)
  have h1t2Ge : 1 - x ^ 2 ≤ 1 - t ^ 2 :=
    Arithmetic.sub_le_sub_left_direct (Arithmetic.pow_le_pow_direct ht0 htLeX 2) 1
  let u := ComplexVal.sub (twoAtanhSeries (t + h) (_root_.add_nonneg ht0 hh0) hth1)
    (twoAtanhSeries t ht0 ht1)
  have hStepU := twoAtanhSeries_step_bound ht0 hh0 htx hx1
  have hUNorm : NormLe u (Cu * h) := by
    have h1 : NormLe (ofGaussian ⟨2 * h / (1 - t ^ 2), 0⟩) (2 * h / (1 - x ^ 2)) := by
      refine (normLe_ofGaussian_iff _
        (Field.div_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide +kernel) hh0) h1x2Pos.le)).mpr ?_
      rw [normSq_real]
      exact Arithmetic.pow_le_pow_direct
        (Field.div_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide +kernel) hh0) h1t2Pos.le)
        (Field.div_le_div_of_nonneg_left_direct (Arithmetic.mul_nonneg_direct (by decide +kernel) hh0)
          h1x2Pos h1t2Ge) 2
    have hSum := normLe_of_eqv (add_sub_cancel_eqv _ u) (normLe_add h1 hStepU)
    refine normLe_mono hSum ?_
    have hh2Le : h ^ 2 ≤ h := by
      have hM := Arithmetic.mul_le_mul_of_nonneg_left_direct hh1 hh0
      rw [_root_.mul_one] at hM; rwa [pow_two]
    have h2 : 2 * h ^ 2 / (1 - x) ^ 2 ≤ 2 * h / (1 - x) ^ 2 :=
      Field.divide_mono (Arithmetic.mul_le_mul_of_nonneg_left_direct hh2Le (by decide +kernel))
        (Arithmetic.pow_pos_direct h1xPos 2)
    have hAdd := Arithmetic.add_le_add_direct (Basic.le_refl (2 * h / (1 - x ^ 2))) h2
    have hEqCu : 2 * h / (1 - x ^ 2) + 2 * h / (1 - x) ^ 2 = Cu * h := by
      unfold Cu
      change 2 * h * _ + 2 * h * _ = (2 * _ + 2 * _) * h; ring1
    rwa [hEqCu] at hAdd
  have hCuHNN : 0 ≤ Cu * h := Arithmetic.mul_nonneg_direct hCuPos.le hh0
  have hExpU : NormLe (ComplexVal.sub (expVal u) (ComplexVal.add ComplexVal.one u)) (2 * (Cu * h) ^ 2) :=
    normLe_mono (expVal_taylor_quad hCuHNN (Basic.le_trans _ _ _ hhCu (by decide +kernel)) hUNorm)
      (by
        have hSq := Arithmetic.sq_nonneg_direct (Cu * h)
        have hD : 2 * (Cu * h) ^ 2 - (Cu * h) ^ 2 = (Cu * h) ^ 2 := by ring1
        exact Arithmetic.le_of_sub_nonneg_direct (hD.symm ▸ hSq))
  have hExpULin : NormLe (ComplexVal.sub (expVal u) (ofGaussian ⟨1 + 2 * h / (1 - t ^ 2), 0⟩))
      ((2 / (1 - x) ^ 2 + 2 * Cu ^ 2) * h ^ 2) := by
    have hRight : Eqv (ComplexVal.sub (ComplexVal.add ComplexVal.one u)
          (ofGaussian ⟨1 + 2 * h / (1 - t ^ 2), 0⟩))
        (ComplexVal.sub u (ofGaussian ⟨2 * h / (1 - t ^ 2), 0⟩)) := by
      have h1 : (⟨1 + 2 * h / (1 - t ^ 2), 0⟩ : Canonical) = 1 + ⟨2 * h / (1 - t ^ 2), 0⟩ := by
        rw [← real_add_real]; rfl
      rw [h1]
      apply eqv_trans (sub_congr (eqv_refl _) (ofGaussian_add _ _))
      apply eqv_trans (sub_eqv_add_neg _ _)
      apply eqv_trans (add_congr (eqv_refl _) (neg_add _ _))
      apply eqv_trans (add_assoc _ _ _)
      apply eqv_trans (add_congr (eqv_refl _) (eqv_trans (eqv_symm (add_assoc _ _ _))
        (eqv_trans (add_congr (add_comm _ _) (eqv_refl _)) (add_assoc _ _ _))))
      apply eqv_trans (eqv_symm (add_assoc _ _ _))
      apply eqv_trans (add_congr (add_neg_eqv_zero _) (eqv_refl _))
      exact eqv_trans (zero_add _) (eqv_symm (sub_eqv_add_neg _ _))
    have hSum := normLe_sub_trans hExpU (normLe_of_eqv (eqv_symm hRight) hStepU)
    have hEqB : 2 * (Cu * h) ^ 2 + 2 * h ^ 2 / (1 - x) ^ 2 = (2 / (1 - x) ^ 2 + 2 * Cu ^ 2) * h ^ 2 := by
      generalize Cu = c
      generalize (1 - x) ^ 2 = d
      have hSq : (c * h) ^ 2 = c ^ 2 * h ^ 2 := by rw [pow_two, pow_two, pow_two]; ring1
      rw [hSq]
      change 2 * (c ^ 2 * h ^ 2) + (2 * h ^ 2) * d⁻¹ = (2 * d⁻¹ + 2 * c ^ 2) * h ^ 2; ring1
    rwa [hEqB] at hSum
  have hRatFacNorm : NormLe (ofGaussian ⟨(1 - (t + h)) / (1 + (t + h)), 0⟩) 1 := by
    have hDen : 0 < 1 + (t + h) :=
      Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide +kernel) (_root_.add_nonneg ht0 hh0)
    have hNN : 0 ≤ (1 - (t + h)) / (1 + (t + h)) :=
      Field.div_nonneg_direct (Arithmetic.sub_pos_direct hth1).le hDen.le
    have hLe1 : (1 - (t + h)) / (1 + (t + h)) ≤ 1 := by
      apply (Field.div_le_iff_pos hDen).mpr
      rw [_root_.one_mul]
      have hD : (1 + (t + h)) - (1 - (t + h)) = 2 * (t + h) := by ring1
      exact Arithmetic.le_of_sub_nonneg_direct (hD.symm ▸
        Arithmetic.mul_nonneg_direct (by decide +kernel) (_root_.add_nonneg ht0 hh0))
    refine (normLe_ofGaussian_iff _ (by decide +kernel)).mpr ?_
    rw [normSq_real]
    exact Arithmetic.pow_le_pow_direct hNN hLe1 2
  have hAlgId :
      (1 - (t + h)) / (1 + (t + h)) * (1 + 2 * h / (1 - t ^ 2)) - (1 - t) / (1 + t) =
        -(2 * h ^ 2 / ((1 + (t + h)) * (1 - t ^ 2))) := by
    have h1t : 0 < 1 + t := Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide +kernel) ht0
    have h1th : 0 < 1 + (t + h) :=
      Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide +kernel) (_root_.add_nonneg ht0 hh0)
    have hBigPos : 0 < (1 + (t + h)) * (1 - t ^ 2) * (1 + t) :=
      Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct h1th h1t2Pos) h1t
    apply mul_right_cancel_of_ne hBigPos.ne'
    have hProdPos : 0 < (1 + (t + h)) * (1 - t ^ 2) := Arithmetic.mul_pos_direct h1th h1t2Pos
    have hLHS1 :
        (1 - (t + h)) / (1 + (t + h)) * (1 + 2 * h / (1 - t ^ 2)) *
          ((1 + (t + h)) * (1 - t ^ 2) * (1 + t)) =
        (1 - t - h) * (1 - t ^ 2 + 2 * h) * (1 + t) := by
      have hInner : (1 + 2 * h / (1 - t ^ 2)) * (1 - t ^ 2) = 1 - t ^ 2 + 2 * h := by
        rw [_root_.add_mul, _root_.one_mul, div_mul_cancel_of_ne (2 * h) (1 - t ^ 2) h1t2Pos.ne']
      calc
        _ = ((1 - (t + h)) / (1 + (t + h)) * (1 + (t + h))) *
            ((1 + 2 * h / (1 - t ^ 2)) * (1 - t ^ 2)) * (1 + t) := by ring1
        _ = (1 - (t + h)) * (1 - t ^ 2 + 2 * h) * (1 + t) := by
            rw [div_mul_cancel_of_ne _ _ h1th.ne', hInner]
        _ = (1 - t - h) * (1 - t ^ 2 + 2 * h) * (1 + t) := by ring1
    have hLHS2 :
        (1 - t) / (1 + t) * ((1 + (t + h)) * (1 - t ^ 2) * (1 + t)) =
        (1 - t) * (1 - t ^ 2) * (1 + t + h) := by
      calc
        _ = ((1 - t) / (1 + t) * (1 + t)) * ((1 + (t + h)) * (1 - t ^ 2)) := by ring1
        _ = (1 - t) * ((1 + (t + h)) * (1 - t ^ 2)) := by rw [div_mul_cancel_of_ne _ _ h1t.ne']
        _ = (1 - t) * (1 - t ^ 2) * (1 + t + h) := by ring1
    have hRHS :
        -(2 * h ^ 2 / ((1 + (t + h)) * (1 - t ^ 2))) *
          ((1 + (t + h)) * (1 - t ^ 2) * (1 + t)) =
        -2 * h ^ 2 * (1 + t) := by
      calc
        _ = -(2 * h ^ 2 / ((1 + (t + h)) * (1 - t ^ 2)) * ((1 + (t + h)) * (1 - t ^ 2))) * (1 + t) := by ring1
        _ = -(2 * h ^ 2) * (1 + t) := by rw [div_mul_cancel_of_ne _ _ hProdPos.ne']
        _ = -2 * h ^ 2 * (1 + t) := by ring1
    rw [_root_.sub_mul, hLHS1, hLHS2, hRHS]
    ring1
  have hAlgNorm :
      NormLe (ofGaussian ⟨(1 - (t + h)) / (1 + (t + h)) * (1 + 2 * h / (1 - t ^ 2)) -
        (1 - t) / (1 + t), 0⟩) (2 * h ^ 2 / (1 - x ^ 2)) := by
    rw [hAlgId]
    refine (normLe_ofGaussian_iff _
      (Field.div_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide +kernel) (Arithmetic.sq_nonneg_direct h))
        h1x2Pos.le)).mpr ?_
    rw [normSq_real]
    have hNegSq : (-(2 * h ^ 2 / ((1 + (t + h)) * (1 - t ^ 2)))) ^ 2 =
        (2 * h ^ 2 / ((1 + (t + h)) * (1 - t ^ 2))) ^ 2 := by ring1
    rw [hNegSq]
    have hDenGe : 1 - x ^ 2 ≤ (1 + (t + h)) * (1 - t ^ 2) := by
      have h1Ge : 1 ≤ 1 + (t + h) := by
        have hD : (1 + (t + h)) - 1 = t + h := by ring1
        exact Arithmetic.le_of_sub_nonneg_direct (hD.symm ▸ _root_.add_nonneg ht0 hh0)
      have hM := Arithmetic.mul_le_mul_direct h1Ge h1t2Ge h1x2Pos.le
        (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide +kernel) (_root_.add_nonneg ht0 hh0)).le
      rwa [_root_.one_mul] at hM
    exact Arithmetic.pow_le_pow_direct
      (Field.div_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide +kernel) (Arithmetic.sq_nonneg_direct h))
        (Arithmetic.mul_pos_direct (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide +kernel)
          (_root_.add_nonneg ht0 hh0)) h1t2Pos).le)
      (Field.div_le_div_of_nonneg_left_direct
        (Arithmetic.mul_nonneg_direct (by decide +kernel) (Arithmetic.sq_nonneg_direct h))
        h1x2Pos hDenGe) 2
  have hFactorDiff :
      NormLe (ComplexVal.sub
          (ComplexVal.mul (ofGaussian ⟨(1 - (t + h)) / (1 + (t + h)), 0⟩) (expVal u))
          (ofGaussian ⟨(1 - t) / (1 + t), 0⟩))
        ((2 / (1 - x ^ 2) + 2 / (1 - x) ^ 2 + 2 * Cu ^ 2) * h ^ 2) := by
    have h1 := normLe_mul hRatFacNorm hExpULin
    rw [_root_.one_mul] at h1
    have hEq1 : Eqv
        (ComplexVal.mul (ofGaussian ⟨(1 - (t + h)) / (1 + (t + h)), 0⟩)
          (ComplexVal.sub (expVal u) (ofGaussian ⟨1 + 2 * h / (1 - t ^ 2), 0⟩)))
        (ComplexVal.sub
          (ComplexVal.mul (ofGaussian ⟨(1 - (t + h)) / (1 + (t + h)), 0⟩) (expVal u))
          (ofGaussian ⟨(1 - (t + h)) / (1 + (t + h)) * (1 + 2 * h / (1 - t ^ 2)), 0⟩)) := by
      apply eqv_trans (ComplexVal.left_distrib_sub _ _ _)
      apply sub_congr (eqv_refl _)
      rw [← real_mul_real]
      exact eqv_symm (ofGaussian_mul _ _)
    have hEq2 : Eqv
        (ofGaussian ⟨(1 - (t + h)) / (1 + (t + h)) * (1 + 2 * h / (1 - t ^ 2)) - (1 - t) / (1 + t), 0⟩)
        (ComplexVal.sub
          (ofGaussian ⟨(1 - (t + h)) / (1 + (t + h)) * (1 + 2 * h / (1 - t ^ 2)), 0⟩)
          (ofGaussian ⟨(1 - t) / (1 + t), 0⟩)) := by
      rw [← real_sub_real]; exact ofGaussian_sub _ _
    have hTri := normLe_sub_trans (normLe_of_eqv hEq1 h1) (normLe_of_eqv hEq2 hAlgNorm)
    have hEqB : (2 / (1 - x) ^ 2 + 2 * Cu ^ 2) * h ^ 2 + 2 * h ^ 2 / (1 - x ^ 2) =
        (2 / (1 - x ^ 2) + 2 / (1 - x) ^ 2 + 2 * Cu ^ 2) * h ^ 2 := by
      generalize Cu = c
      generalize (1 - x) ^ 2 = d1
      generalize (1 - x ^ 2) = d2
      change (2 * d1⁻¹ + 2 * c ^ 2) * h ^ 2 + (2 * h ^ 2) * d2⁻¹ =
        (2 * d2⁻¹ + 2 * d1⁻¹ + 2 * c ^ 2) * h ^ 2; ring1
    rwa [hEqB] at hTri
  have hExpNorm : NormLe (expVal (twoAtanhSeries t ht0 ht1)) EMax :=
    expVal_normLe_expLipConst hBAtanhNN (twoAtanhSeries_normLe_bound hx0 hx1 ht0 htLeX)
  have hMulE := normLe_mul hExpNorm hFactorDiff
  have hFinalEq : Eqv
      (ComplexVal.mul (expVal (twoAtanhSeries t ht0 ht1))
        (ComplexVal.sub
          (ComplexVal.mul (ofGaussian ⟨(1 - (t + h)) / (1 + (t + h)), 0⟩) (expVal u))
          (ofGaussian ⟨(1 - t) / (1 + t), 0⟩)))
      (ComplexVal.sub
        (ComplexVal.mul (ofGaussian ⟨(1 - (t + h)) / (1 + (t + h)), 0⟩)
          (expVal (twoAtanhSeries (t + h) (_root_.add_nonneg ht0 hh0) hth1)))
        (ComplexVal.mul (ofGaussian ⟨(1 - t) / (1 + t), 0⟩)
          (expVal (twoAtanhSeries t ht0 ht1)))) := by
    apply eqv_trans (ComplexVal.left_distrib_sub _ _ _)
    apply sub_congr
    · have hAddExp : Eqv (ComplexVal.mul (expVal (twoAtanhSeries t ht0 ht1)) (expVal u))
          (expVal (twoAtanhSeries (t + h) (_root_.add_nonneg ht0 hh0) hth1)) :=
        eqv_trans (eqv_symm (expVal_add _ _)) (expVal_congr (add_sub_cancel_eqv _ _))
      exact eqv_trans (eqv_symm (mul_assoc _ _ _))
        (eqv_trans (mul_congr (mul_comm _ _) (eqv_refl _))
          (eqv_trans (mul_assoc _ _ _) (mul_congr (eqv_refl _) hAddExp)))
    · exact mul_comm _ _
  have hBndEq : EMax * ((2 / (1 - x ^ 2) + 2 / (1 - x) ^ 2 + 2 * Cu ^ 2) * h ^ 2) =
      (EMax * (2 / (1 - x ^ 2) + 2 / (1 - x) ^ 2 + 2 * Cu ^ 2)) * h ^ 2 := by ring1
  rw [hBndEq] at hMulE
  exact normLe_of_eqv hFinalEq hMulE

/-- **Exact exponential-logarithm inverse identity**: for every rational `0 ≤ x < 1`,
`exp(2 * atanh(x)) ≈ (1 + x) / (1 - x)` by finite `M`-step telescoping. -/
public theorem expVal_twoAtanhSeries {x : Rational} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Eqv (expVal (twoAtanhSeries x hx0 hx1)) (ofGaussian ⟨(1 + x) / (1 - x), 0⟩) := by
  have h1xPos : 0 < 1 - x := Arithmetic.sub_pos_direct hx1
  have h1xAddPos : 0 < 1 + x := Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide +kernel) hx0
  have h1x2Pos : 0 < 1 - x ^ 2 := by
    have hEq : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring1
    rw [hEq]; exact Arithmetic.mul_pos_direct h1xPos h1xAddPos
  have hF : Eqv
      (ComplexVal.mul (ofGaussian ⟨(1 - x) / (1 + x), 0⟩) (expVal (twoAtanhSeries x hx0 hx1)))
      ComplexVal.one := by
    obtain ⟨Cu, hCuEq⟩ : ∃ Cu : Rational, Cu = 2 / (1 - x ^ 2) + 2 / (1 - x) ^ 2 := ⟨_, rfl⟩
    obtain ⟨Cstep, hCstepEq⟩ : ∃ Cstep : Rational,
        Cstep = expLipConst (2 * (1 + x) / (1 - x)) *
          (2 / (1 - x ^ 2) + 2 / (1 - x) ^ 2 + 2 * (2 / (1 - x ^ 2) + 2 / (1 - x) ^ 2) ^ 2) := ⟨_, rfl⟩
    apply eqv_of_forall_normLe_sub
    intro eps hEps
    obtain ⟨M, hMEq⟩ : ∃ M : Nat,
        M = Nat.max 1 (Nat.max (ratCeilNat (2 * Cu * x + 1)) (ratCeilNat (Cstep * x ^ 2 / eps + 1))) := ⟨_, rfl⟩
    have hM1 : 1 ≤ M := by rw [hMEq]; exact Order.le_max_left _ _
    have hMPos : (0 : Rational) < ((M : Nat) : Rational) := natCast_pos_direct hM1
    let h : Rational := x / ((M : Nat) : Rational)
    have hh0 : 0 ≤ h := Field.div_nonneg_direct hx0 hMPos.le
    have hh1 : h ≤ 1 := by
      apply (Field.div_le_iff_pos hMPos).mpr
      rw [_root_.one_mul]
      have h1M : (1 : Rational) ≤ ((M : Nat) : Rational) := natCast_le_direct hM1
      exact Basic.le_trans _ _ _ hx1.le h1M
    have hhCu : Cu * h ≤ 1 / 2 := by
      have hMGe : 2 * Cu * x ≤ ((M : Nat) : Rational) := by
        have h1 : 2 * Cu * x + 1 ≤ ((ratCeilNat (2 * Cu * x + 1) : Nat) : Rational) := le_ratCeilNat _
        have h2 : ((ratCeilNat (2 * Cu * x + 1) : Nat) : Rational) ≤ ((M : Nat) : Rational) := by
          rw [hMEq]
          exact natCast_le_direct (Nat.le_trans
            (Order.le_max_left _ _) (Order.le_max_right _ _))
        have h3 : 2 * Cu * x ≤ 2 * Cu * x + 1 := by
          have hD : (2 * Cu * x + 1) - 2 * Cu * x = 1 := by ring1
          exact Arithmetic.le_of_sub_nonneg_direct (hD.symm ▸ (by decide +kernel : (0 : Rational) ≤ 1))
        exact Basic.le_trans _ _ _ (Basic.le_trans _ _ _ h3 h1) h2
      apply Arithmetic.le_of_mul_le_mul_right_direct _
        (Arithmetic.mul_pos_direct (by decide +kernel : (0 : Rational) < 2) hMPos)
      have hL : Cu * (x / ((M : Nat) : Rational)) * (2 * ((M : Nat) : Rational)) = 2 * Cu * x := by
        calc _ = 2 * Cu * (x / ((M : Nat) : Rational) * ((M : Nat) : Rational)) := by ring1
          _ = 2 * Cu * x := by rw [div_mul_cancel_of_ne x _ hMPos.ne']
      have hR : (1 / 2 : Rational) * (2 * ((M : Nat) : Rational)) = ((M : Nat) : Rational) := by
        calc _ = ((1 / 2 : Rational) * 2) * ((M : Nat) : Rational) := by ring1
          _ = 1 * ((M : Nat) : Rational) := by rw [div_mul_cancel_of_ne 1 2 (by decide +kernel)]
          _ = ((M : Nat) : Rational) := _root_.one_mul _
      change Cu * (x / ((M : Nat) : Rational)) * (2 * ((M : Nat) : Rational)) ≤
        (1 / 2 : Rational) * (2 * ((M : Nat) : Rational))
      rwa [hL, hR]
    have hhCuRaw : (2 / (1 - x ^ 2) + 2 / (1 - x) ^ 2) * h ≤ 1 / 2 := hCuEq ▸ hhCu
    have hKLeX : ∀ k : Nat, k ≤ M → ((k : Nat) : Rational) * h ≤ x := by
      intro k hk
      have hLe : ((k : Nat) : Rational) * h ≤ ((M : Nat) : Rational) * h :=
        Arithmetic.mul_le_mul_of_nonneg_right_direct (natCast_le_direct hk) hh0
      have hMh : ((M : Nat) : Rational) * h = x := by
        change ((M : Nat) : Rational) * (x / ((M : Nat) : Rational)) = x
        rw [_root_.mul_comm]; exact div_mul_cancel_of_ne x _ hMPos.ne'
      rwa [hMh] at hLe
    have hTel : ∀ k : Nat, (hk : k ≤ M) →
        NormLe
          (ComplexVal.sub
            (ComplexVal.mul (ofGaussian ⟨(1 - ((k : Nat) : Rational) * h) / (1 + ((k : Nat) : Rational) * h), 0⟩)
              (expVal (twoAtanhSeries (((k : Nat) : Rational) * h)
                (Arithmetic.mul_nonneg_direct (natCast_rat_nonneg k) hh0)
                ((hKLeX k hk).trans_lt hx1))))
            ComplexVal.one)
          (((k : Nat) : Rational) * (Cstep * h ^ 2)) := by
      intro k
      induction k with
      | zero =>
          intro hk0
          have h0 : ((0 : Nat) : Rational) * h = 0 := by change 0 * h = 0; ring1
          have hR0 : ((0 : Nat) : Rational) * (Cstep * h ^ 2) = 0 := by change 0 * _ = 0; ring1
          rw [hR0]
          have hF0 : Eqv
              (ComplexVal.mul (ofGaussian ⟨(1 - ((0 : Nat) : Rational) * h) / (1 + ((0 : Nat) : Rational) * h), 0⟩)
                (expVal (twoAtanhSeries (((0 : Nat) : Rational) * h)
                  (Arithmetic.mul_nonneg_direct (natCast_rat_nonneg 0) hh0) ((hKLeX 0 hk0).trans_lt hx1))))
              ComplexVal.one := by
            have hFrac :
                (⟨(1 - ((0 : Nat) : Rational) * h) / (1 + ((0 : Nat) : Rational) * h), 0⟩ : Canonical) = 1 := by
              rw [h0]; decide +kernel
            have hAt0 := twoAtanhSeries_eq_of_eq (Arithmetic.mul_nonneg_direct (natCast_rat_nonneg 0) hh0)
              ((hKLeX 0 hk0).trans_lt hx1) (Basic.le_refl 0) (by decide +kernel) h0
            rw [hFrac]
            exact eqv_trans (one_mul _) (eqv_trans (expVal_congr (eqv_trans hAt0 twoAtanhSeries_zero)) expVal_zero)
          exact normLe_of_eqv (eqv_symm (eqv_trans (sub_congr hF0 (eqv_refl _)) (sub_self_eqv_zero _))) normLe_zero
      | succ s ih =>
          intro hs
          have hStepLeX : ((s : Nat) : Rational) * h + h ≤ x := by
            have hE : ((s : Nat) : Rational) * h + h = ((s + 1 : Nat) : Rational) * h := by
              rw [NatCast.add]; ring1
            rw [hE]
            exact hKLeX (s + 1) hs
          have hOne := expVal_twoAtanhSeries_one_step hx0 hx1
            (Arithmetic.mul_nonneg_direct (natCast_rat_nonneg s) hh0) hh0 hh1 hhCuRaw hStepLeX
          rw [← hCstepEq] at hOne
          have hEqArg : ((s : Nat) : Rational) * h + h = ((s + 1 : Nat) : Rational) * h := by
            rw [NatCast.add]; ring1
          have hPrev := ih (Nat.le_of_succ_le hs)
          have hTri := normLe_sub_trans hOne hPrev
          have hR : Cstep * h ^ 2 + ((s : Nat) : Rational) * (Cstep * h ^ 2) =
              ((s + 1 : Nat) : Rational) * (Cstep * h ^ 2) := by rw [NatCast.add]; ring1
          rw [hR] at hTri
          have hCastStep : Eqv
              (ComplexVal.mul (ofGaussian ⟨(1 - (((s : Nat) : Rational) * h + h)) /
                  (1 + (((s : Nat) : Rational) * h + h)), 0⟩)
                (expVal (twoAtanhSeries (((s : Nat) : Rational) * h + h)
                  (_root_.add_nonneg (Arithmetic.mul_nonneg_direct (natCast_rat_nonneg s) hh0) hh0)
                  (hStepLeX.trans_lt hx1))))
              (ComplexVal.mul (ofGaussian ⟨(1 - ((s + 1 : Nat) : Rational) * h) /
                  (1 + ((s + 1 : Nat) : Rational) * h), 0⟩)
                (expVal (twoAtanhSeries (((s + 1 : Nat) : Rational) * h)
                  (Arithmetic.mul_nonneg_direct (natCast_rat_nonneg (s + 1)) hh0)
                  ((hKLeX (s + 1) hs).trans_lt hx1)))) :=
            mul_congr (by rw [hEqArg]; exact eqv_refl _)
              (expVal_congr (twoAtanhSeries_eq_of_eq _ _ _ _ hEqArg))
          exact normLe_of_eqv (sub_congr hCastStep (eqv_refl _)) hTri
    have hAtM := hTel M (Nat.le_refl M)
    have hMh : ((M : Nat) : Rational) * h = x := by
      change ((M : Nat) : Rational) * (x / ((M : Nat) : Rational)) = x
      rw [_root_.mul_comm]; exact div_mul_cancel_of_ne x _ hMPos.ne'
    have hCastM : Eqv
        (ComplexVal.mul (ofGaussian ⟨(1 - ((M : Nat) : Rational) * h) / (1 + ((M : Nat) : Rational) * h), 0⟩)
          (expVal (twoAtanhSeries (((M : Nat) : Rational) * h)
            (Arithmetic.mul_nonneg_direct (natCast_rat_nonneg M) hh0)
            ((hKLeX M (Nat.le_refl M)).trans_lt hx1))))
        (ComplexVal.mul (ofGaussian ⟨(1 - x) / (1 + x), 0⟩) (expVal (twoAtanhSeries x hx0 hx1))) :=
      mul_congr (by rw [hMh]; exact eqv_refl _)
        (expVal_congr (twoAtanhSeries_eq_of_eq _ _ hx0 hx1 hMh))
    refine normLe_mono (normLe_of_eqv (sub_congr hCastM (eqv_refl _)) hAtM) ?_
    have hBndSimp : ((M : Nat) : Rational) * (Cstep * h ^ 2) = Cstep * x ^ 2 / ((M : Nat) : Rational) := by
      unfold h
      rw [div_pow_rat x ((M : Nat) : Rational) hMPos.ne' 2]
      have hM2Pos : 0 < ((M : Nat) : Rational) ^ 2 := Arithmetic.pow_pos_direct hMPos 2
      apply mul_right_cancel_of_ne hMPos.ne'
      rw [div_mul_cancel_of_ne (Cstep * x ^ 2) _ hMPos.ne']
      calc
        ((M : Nat) : Rational) * (Cstep * (x ^ 2 / ((M : Nat) : Rational) ^ 2)) * ((M : Nat) : Rational) =
            Cstep * (x ^ 2 / ((M : Nat) : Rational) ^ 2 * ((M : Nat) : Rational) ^ 2) := by
              rw [pow_two]; ring1
        _ = Cstep * x ^ 2 := by rw [div_mul_cancel_of_ne (x ^ 2) _ hM2Pos.ne']
    rw [hBndSimp]
    apply (Field.div_le_iff_pos hMPos).mpr
    have hMGe : Cstep * x ^ 2 / eps ≤ ((M : Nat) : Rational) := by
      have h1 : Cstep * x ^ 2 / eps + 1 ≤ ((ratCeilNat (Cstep * x ^ 2 / eps + 1) : Nat) : Rational) := le_ratCeilNat _
      have h2 : ((ratCeilNat (Cstep * x ^ 2 / eps + 1) : Nat) : Rational) ≤ ((M : Nat) : Rational) := by
        rw [hMEq]
        exact natCast_le_direct (Nat.le_trans (Order.le_max_right _ _) (Order.le_max_right _ _))
      have h3 : Cstep * x ^ 2 / eps ≤ Cstep * x ^ 2 / eps + 1 := by
        have hD : (Cstep * x ^ 2 / eps + 1) - Cstep * x ^ 2 / eps = 1 := by ring1
        exact Arithmetic.le_of_sub_nonneg_direct (hD.symm ▸ (by decide +kernel : (0 : Rational) ≤ 1))
      exact Basic.le_trans _ _ _ (Basic.le_trans _ _ _ h3 h1) h2
    have hM' := Arithmetic.mul_le_mul_of_nonneg_left_direct hMGe hEps.le
    have hL : eps * (Cstep * x ^ 2 / eps) = Cstep * x ^ 2 := by
      rw [_root_.mul_comm]; exact div_mul_cancel_of_ne _ eps hEps.ne'
    rwa [hL] at hM'
  have hInvProd : (⟨(1 + x) / (1 - x), 0⟩ : Canonical) * ⟨(1 - x) / (1 + x), 0⟩ = 1 := by
    rw [real_mul_real]
    have hRat : (1 + x) / (1 - x) * ((1 - x) / (1 + x)) = 1 := by
      apply mul_right_cancel_of_ne h1xAddPos.ne'
      rw [_root_.one_mul]
      calc
        (1 + x) / (1 - x) * ((1 - x) / (1 + x)) * (1 + x) =
            (1 + x) / (1 - x) * ((1 - x) / (1 + x) * (1 + x)) := by ring1
        _ = (1 + x) / (1 - x) * (1 - x) := by rw [div_mul_cancel_of_ne _ _ h1xAddPos.ne']
        _ = 1 + x := div_mul_cancel_of_ne _ _ h1xPos.ne'
    rw [hRat]; rfl
  have hMul := mul_congr (eqv_refl (ofGaussian ⟨(1 + x) / (1 - x), 0⟩)) hF
  apply eqv_trans _ (eqv_trans hMul (mul_one _))
  apply eqv_trans (eqv_symm (one_mul _))
  change Eqv (ComplexVal.mul (ofGaussian 1) _) _
  rw [← hInvProd]
  exact eqv_trans (mul_congr (ofGaussian_mul _ _) (eqv_refl _)) (mul_assoc _ _ _)

/-- Nonnegative rational partial sums approximate the real odd series at every positive tolerance. -/
public theorem twoAtanhSeries_approx_nonneg_real {x : Rational} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (eps : Rational) (hEps : 0 < eps) :
    ∃ r : Rational, 0 ≤ r ∧ NormLe (ComplexVal.sub (twoAtanhSeries x hx0 hx1) (ofGaussian ⟨r, 0⟩)) eps := by
  unfold twoAtanhSeries
  have hR0 : 0 < (1 + x) / 2 :=
    Field.div_pos_direct (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide +kernel) hx0) (by decide +kernel)
  have hR1 : (1 + x) / 2 < 1 := by
    have hM := mid_lt_right hx1
    rwa [half_one_add_comm] at hM
  let E := (twoAtanhRat ((1 + x) / 2) hR0 hR1).toAnalytic
  have hLt : x < E.radius := by
    dsimp only [E]; rw [RatAnalyticElement.toAnalytic_radius, twoAtanhRat_radius]
    have hM := mid_gt_left hx1
    rwa [half_one_add_comm] at hM
  have hC : NormLe (ComplexVal.sub (ofGaussian ⟨x, 0⟩) (ofGaussian E.center)) x := by
    dsimp only [E]; rw [RatAnalyticElement.toAnalytic_center, twoAtanhRat_center]
    exact normLe_sub_zero_of_normLe ((normLe_ofGaussian_iff ⟨x, 0⟩ hx0).mpr (by rw [normSq_real]))
  let N := E.evalCutoff x eps
  have hTail := AnalyticElement.eval_tail_le_eps E (ofGaussian ⟨x, 0⟩) x hx0 hLt hC eps hEps N (Nat.le_refl N)
  have hPart : ∀ m : Nat, ∃ r : Rational, 0 ≤ r ∧
      Eqv (AnalyticElement.partialSum E (ofGaussian ⟨x, 0⟩) m) (ofGaussian ⟨r, 0⟩) := by
    intro m; induction m with
    | zero => exact ⟨0, Basic.le_refl 0, eqv_refl _⟩
    | succ s ih =>
        rcases ih with ⟨r, hr0, hr⟩
        by_cases hOdd : s % 2 = 1
        · refine ⟨r + 2 / ((s : Nat) : Rational) * x ^ s, ?_, ?_⟩
          · exact _root_.add_nonneg hr0 (Arithmetic.mul_nonneg_direct
              (Field.div_nonneg_direct (by decide +kernel) (natCast_pos_direct (by omega0)).le)
              (Arithmetic.pow_nonneg_direct hx0 s))
          · change Eqv (ComplexVal.add (AnalyticElement.partialSum E (ofGaussian ⟨x, 0⟩) s) _) _
            rw [← real_add_real]
            apply eqv_trans (add_congr hr (eqv_refl _))
            apply eqv_trans _ (eqv_symm (ofGaussian_add _ _))
            apply add_congr (eqv_refl _)
            dsimp only [E]
            rw [RatAnalyticElement.toAnalytic_coeff, twoAtanhRat_coeff, ite_eq_left hOdd,
              RatAnalyticElement.toAnalytic_center, twoAtanhRat_center]
            apply eqv_trans (mul_congr (eqv_refl _)
              (eqv_trans (pow_congr (sub_zero_eqv _) s) (eqv_symm (ofGaussian_pow ⟨x, 0⟩ s))))
            rw [real_pow]
            exact eqv_trans (eqv_symm (ofGaussian_mul _ _)) (by rw [real_mul_real]; exact eqv_refl _)
        · refine ⟨r, hr0, ?_⟩
          change Eqv (ComplexVal.add (AnalyticElement.partialSum E (ofGaussian ⟨x, 0⟩) s) _) _
          dsimp only [E]
          rw [RatAnalyticElement.toAnalytic_coeff, twoAtanhRat_coeff, ite_eq_right (fun h => absurd h hOdd)]
          exact eqv_trans (add_congr hr (zero_mul _)) (add_zero _)
  rcases hPart N with ⟨r, hr0, hr⟩
  exact ⟨r, hr0, normLe_of_eqv (sub_congr (eqv_refl _) hr) hTail⟩

/-- `twoAtanhSeries x` is real (`IsRealVal (twoAtanhSeries x hx0 hx1)`). -/
public theorem twoAtanhSeries_isReal (x : Rational) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    IsRealVal (twoAtanhSeries x hx0 hx1) := by
  apply eqv_of_forall_normLe_sub
  intro eps hEps
  obtain ⟨r, _, hNear⟩ := twoAtanhSeries_approx_nonneg_real hx0 hx1 (eps / 2)
    (Field.div_pos_direct hEps (by decide +kernel))
  have hReal : Eqv (conj (ofGaussian ⟨r, 0⟩)) (ofGaussian ⟨r, 0⟩) := by
    have hCR : (⟨r, -(0 : Rational)⟩ : Canonical) = ⟨r, 0⟩ := ext rfl (by change -(0 : Rational) = 0; ring1)
    exact eqv_trans (conj_ofGaussian _) (by rw [hCR]; exact eqv_refl _)
  have h1 := normLe_of_eqv (eqv_trans (conj_sub _ _) (sub_congr (eqv_refl _) hReal)) (normLe_conj hNear)
  have hTri := normLe_sub_trans h1 (normLe_sub_symm hNear)
  rwa [two_halves eps] at hTri

end Purelib.NumberTheory.Dirichlet
