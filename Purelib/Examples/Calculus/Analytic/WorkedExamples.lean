module

public import Purelib.Calculus.Analytic
public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Algebra.Group.Negation
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.SharpTriangle
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# Worked constructive analytic and meromorphic continuation examples

Transcendental-free, kernel-checked demonstrations of `Purelib.Calculus.Analytic`:
1. Direct analytic continuation of `1 / (1 - z)` past `|z| = 1` along `0 → i → -1`, proving
   exact terminal value `1 / 2` and permanence of `(1 - z) f(z) = 1`.
2. Purely algebraic 8-disk Pythagorean-circle loop continuation of `√z` around `0`, proving
   permanence of `f(z)² = z`, exact nontrivial monodromy `√z ↦ -√z`, certified non-contractibility
   via `not_homotopic_of_monodromy_obstruction`, and double-loop return to `+√z`.
3. Meromorphic continuation of `1 / (z - 1)` across its pole with exact `residue = 1`, zero
   residue of its derivative, punctured recentering to `-1 / (1 - z)`, and Gamma-style
   functional-equation shift `f(s) = f(s + 1) / s` generating exact simple poles at
   `s = 0, -1, -2` with residues `1, -1, 1 / 2`.
-/

namespace Purelib.Examples.Calculus.Analytic.WorkedExamples

open Purelib.Calculus.Analytic
open Purelib.Calculus.Analytic.ComplexVal
open Purelib.Calculus.Analytic.Majorant
open Purelib.Calculus.Analytic.AnalyticElement
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_zero normSq_neg)
open Purelib.Data.Gaussian.Norm.SharpTriangle
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Field (div_mul_cancel_of_ne mul_right_cancel_of_ne)
open Purelib.Data.Rat.Fraction.Order

open Purelib.Algebra.Group in
attribute [local instance high] Negation.subNegZeroMonoid

attribute [local instance high] SubNegMonoid.toNeg

-- ============================================================================
-- Private constructive helpers
-- ============================================================================

/-- Exact Gaussian-rational `n`-term partial sum of `sqrtAt c root R` at `w ∈ ℚ(i)`. -/
private def sqrtPartialSumG (c root w : Canonical) : Nat → Canonical
  | 0 => 0
  | n + 1 =>
      sqrtPartialSumG c root w n +
        (root * ⟨sqrtBinomCoeff n, 0⟩ * (c⁻¹) ^ n) * (w - c) ^ n

private theorem partialSum_sqrtAt_eqv (c root : Canonical) (R : Rational)
    (hR : 0 < R) (hRc : R ^ 2 ≤ normSq c) (w : Canonical) :
    ∀ n : Nat, Eqv (partialSum (sqrtAt c root R hR hRc) (ofGaussian w) n)
      (ofGaussian (sqrtPartialSumG c root w n))
  | 0 => eqv_refl zero
  | n + 1 => by
      have ih := partialSum_sqrtAt_eqv c root R hR hRc w n
      have hSub : Eqv (ComplexVal.sub (ofGaussian w) (ofGaussian (sqrtAt c root R hR hRc).center))
          (ofGaussian (w - c)) := by
        rw [sqrtAt_center]
        exact eqv_symm (ofGaussian_sub w c)
      have hPow : Eqv (ComplexVal.pow
            (ComplexVal.sub (ofGaussian w) (ofGaussian (sqrtAt c root R hR hRc).center)) n)
          (ofGaussian ((w - c) ^ n)) :=
        eqv_trans (pow_congr hSub n) (eqv_symm (ofGaussian_pow (w - c) n))
      have hTerm : Eqv (ComplexVal.mul ((sqrtAt c root R hR hRc).coeff n)
            (ComplexVal.pow
              (ComplexVal.sub (ofGaussian w) (ofGaussian (sqrtAt c root R hR hRc).center)) n))
          (ofGaussian ((root * ⟨sqrtBinomCoeff n, 0⟩ * (c⁻¹) ^ n) * (w - c) ^ n)) := by
        rw [sqrtAt_coeff]
        exact eqv_trans (mul_congr (eqv_refl _) hPow) (eqv_symm (ofGaussian_mul _ _))
      exact eqv_trans (add_congr ih hTerm) (eqv_symm (ofGaussian_add _ _))

/-- Uniform approximation bound for `sqrtAt c root R` on `D(w, 1/200)`:
when `|w - c| ≤ R / 2`, `1 ≤ R`, and `1 + normSq root ≤ 3`, every `z ∈ D(w, 1/200)` satisfies
`|eval (sqrtAt c root R) z - sqrtPartialSumG c root w 4| ≤ 7 / 16`. -/
private theorem sqrtAt_approx_on_subdisk (c root w : Canonical)
    (R : Rational) (hR : 0 < R) (hRc : R ^ 2 ≤ normSq c)
    (hRGe : 1 ≤ R) (hMLe : 1 + normSq root ≤ 3)
    (hD : normSq (w - c) ≤ (R / 2) ^ 2)
    (z : Canonical) (hz : normSq (z - w) ≤ (1 / 200 : Rational) ^ 2)
    (ρ : Rational) (hρ0 : 0 ≤ ρ) (hρLt : ρ < (sqrtAt c root R hR hRc).radius)
    (hb : normSq (z - (sqrtAt c root R hR hRc).center) ≤ ρ ^ 2) :
    NormLe (ComplexVal.sub
      (AnalyticElement.evalG (sqrtAt c root R hR hRc) z ρ hρ0 hρLt hb)
      (ofGaussian (sqrtPartialSumG c root w 4))) (7 / 16) := by
  let E := sqrtAt c root R hR hRc
  have h2Pos : (0 : Rational) < 2 := by decide +kernel
  have hrPos : (0 : Rational) < 1 / 200 := by decide +kernel
  have hHalfPos : 0 < R / 2 := Field.div_pos_direct hR h2Pos
  have hHalfLtR : R / 2 < R := by
    apply (Field.div_lt_iff_pos h2Pos).mpr
    have h := Arithmetic.add_lt_add_left_direct hR R
    rw [_root_.add_zero] at h
    have hEq : R + R = R * 2 := by ring1
    rw [hEq] at h
    exact h
  have hHalfLtE : R / 2 < E.radius := castLt hHalfLtR (sqrtAt_radius c root R hR hRc).symm
  have hDE : normSq (w - E.center) ≤ (R / 2) ^ 2 := by rw [sqrtAt_center]; exact hD
  let Rec := recenter E w (R / 2) hHalfPos.le hHalfLtE hDE
  have hHalfEq : R - R / 2 = R / 2 := by
    apply mul_right_cancel_of_ne h2Pos.ne'
    calc (R - R / 2) * 2 = R * 2 - R / 2 * 2 := by ring1
      _ = R * 2 - R := by rw [div_mul_cancel_of_ne R 2 h2Pos.ne']
      _ = R := by ring1
      _ = R / 2 * 2 := (div_mul_cancel_of_ne R 2 h2Pos.ne').symm
  have hHalfGe : (1 / 2 : Rational) ≤ R / 2 := by
    apply (Field.le_div_iff_pos h2Pos).mpr
    have hL : (1 / 2 : Rational) * 2 = 1 := by decide +kernel
    rw [hL]
    exact hRGe
  have hRecRad : Rec.radius = R / 2 := by
    rw [recenter_radius, sqrtAt_radius, hHalfEq]
  have hrLtRec : (1 / 200 : Rational) < Rec.radius := by
    rw [hRecRad]
    exact (by decide +kernel : (1 / 200 : Rational) < 1 / 2).trans_le hHalfGe
  have hzwC : NormLe (ComplexVal.sub (ofGaussian z) (ofGaussian Rec.center)) (1 / 200) := by
    rw [recenter_center]
    exact normLe_of_eqv (ofGaussian_sub z w) ((normLe_ofGaussian_iff (z - w) hrPos.le).mpr hz)
  have hwbE : NormLe (ComplexVal.sub (ofGaussian w) (ofGaussian E.center)) (R / 2) :=
    normLe_of_eqv (ofGaussian_sub w E.center) ((normLe_ofGaussian_iff _ hHalfPos.le).mpr hDE)
  have hzbE : NormLe (ComplexVal.sub (ofGaussian z) (ofGaussian E.center)) ρ :=
    normLe_of_eqv (ofGaussian_sub z E.center) ((normLe_ofGaussian_iff _ hρ0).mpr hb)
  -- Step A: `|E(z) - E(w)| ≤ 1/16` via `Rec`
  have hEzRec : Eqv (AnalyticElement.eval Rec (ofGaussian z) (1 / 200) hrPos.le hrLtRec hzwC)
      (AnalyticElement.evalG E z ρ hρ0 hρLt hb) := by
    rw [evalG_eq_eval]
    exact eval_recenter E w (R / 2) hHalfPos.le hHalfLtE hDE
      (ofGaussian z) (1 / 200) hrPos.le hrLtRec hzwC ρ hρ0 hρLt hzbE
  have hEwRec : Eqv (Rec.coeff 0) (AnalyticElement.eval E (ofGaussian w) (R / 2) hHalfPos.le hHalfLtE hwbE) := by
    have hCenter := eval_center Rec
    have hRecW := eval_recenter E w (R / 2) hHalfPos.le hHalfLtE hDE (ofGaussian Rec.center)
      0 (Basic.le_refl 0) Rec.radius_pos
      (normLe_of_eqv (ofGaussian_sub Rec.center Rec.center)
        ((normLe_ofGaussian_iff _ (Basic.le_refl 0)).mpr (by
          have h0 : Rec.center - Rec.center = 0 := by ring1
          rw [h0, normSq_zero]; decide +kernel)))
      (R / 2) hHalfPos.le hHalfLtE (by rw [recenter_center]; exact hwbE)
    have hRecW' := eval_congr_point E (z1 := ofGaussian Rec.center) (z2 := ofGaussian w)
      (ρ1 := R / 2) (ρ2 := R / 2)
      hHalfPos.le hHalfLtE (by rw [recenter_center]; exact hwbE)
      hHalfPos.le hHalfLtE hwbE
      (by rw [recenter_center]; exact eqv_refl _)
    exact eqv_trans (eqv_symm hCenter) (eqv_trans hRecW hRecW')
  have hTailRec := eval_tail_bound Rec (ofGaussian z) (1 / 200) hrPos.le hrLtRec hzwC 1
  have hPart1 : Eqv (partialSum Rec (ofGaussian z) 1) (Rec.coeff 0) := by
    change Eqv (ComplexVal.add zero (ComplexVal.mul (Rec.coeff 0) one)) (Rec.coeff 0)
    exact eqv_trans (zero_add _) (mul_one _)
  have hVarSmall : Rec.majorant * ((1 / 200 : Rational) / Rec.radius) ^ 1 /
      (1 - (1 / 200 : Rational) / Rec.radius) ≤ 1 / 16 := by
    have hRecMaj : Rec.majorant = E.majorant * R / (R / 2) := by
      rw [recenter_majorant, sqrtAt_radius, hHalfEq]
    have hMajEq : E.majorant * R / (R / 2) = E.majorant * 2 := by
      apply mul_right_cancel_of_ne hHalfPos.ne'
      rw [div_mul_cancel_of_ne (E.majorant * R) (R / 2) hHalfPos.ne']
      calc E.majorant * R = E.majorant * (R / 2 * 2) := by rw [div_mul_cancel_of_ne R 2 h2Pos.ne']
        _ = E.majorant * 2 * (R / 2) := by ring1
    have hMajLe6 : Rec.majorant ≤ 6 := by
      rw [hRecMaj, hMajEq, sqrtAt_majorant]
      have h := Arithmetic.mul_le_mul_of_nonneg_right_direct hMLe h2Pos.le
      have h6 : (3 : Rational) * 2 = 6 := by decide +kernel
      rw [h6] at h
      exact h
    have hqLe : (1 / 200 : Rational) / Rec.radius ≤ 1 / 100 := by
      rw [hRecRad]
      apply (Field.div_le_iff_pos hHalfPos).mpr
      have h1 := Arithmetic.mul_le_mul_of_nonneg_left_direct hHalfGe
        (by decide +kernel : (0 : Rational) ≤ 1 / 100)
      have hEq : (1 / 100 : Rational) * (1 / 2) = 1 / 200 := by decide +kernel
      rw [hEq] at h1
      exact h1
    have h1qGe : (99 / 100 : Rational) ≤ 1 - (1 / 200 : Rational) / Rec.radius := by
      have h := Arithmetic.add_le_add_direct (Basic.le_refl (1 : Rational)) (Arithmetic.neg_le_neg_direct hqLe)
      have hL : (1 : Rational) + -(1 / 100) = 99 / 100 := by decide +kernel
      have hR' : (1 : Rational) + -((1 / 200 : Rational) / Rec.radius) =
          1 - (1 / 200 : Rational) / Rec.radius := by ring1
      rw [hL, hR'] at h
      exact h
    have h1qPos : 0 < 1 - (1 / 200 : Rational) / Rec.radius :=
      (by decide +kernel : (0 : Rational) < 99 / 100).trans_le h1qGe
    rw [pow_one]
    apply (Field.div_le_iff_pos h1qPos).mpr
    have hq0 : 0 ≤ (1 / 200 : Rational) / Rec.radius :=
      Field.div_nonneg_direct hrPos.le Rec.radius_pos.le
    have hNumLe : Rec.majorant * ((1 / 200 : Rational) / Rec.radius) ≤ 6 * (1 / 100) :=
      Arithmetic.mul_le_mul_direct hMajLe6 hqLe hq0 (by decide +kernel)
    have hRhsGe : (1 / 16 : Rational) * (99 / 100) ≤ (1 / 16) * (1 - (1 / 200 : Rational) / Rec.radius) :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct h1qGe (by decide +kernel)
    exact Basic.le_trans _ _ _
      (Basic.le_trans _ _ _ hNumLe (by decide +kernel : (6 : Rational) * (1 / 100) ≤ (1 / 16) * (99 / 100)))
      hRhsGe
  have hDiffZW : NormLe (ComplexVal.sub
      (AnalyticElement.evalG E z ρ hρ0 hρLt hb)
      (AnalyticElement.eval E (ofGaussian w) (R / 2) hHalfPos.le hHalfLtE hwbE)) (1 / 16) :=
    normLe_of_eqv (sub_congr hEzRec (eqv_trans hPart1 hEwRec)) (normLe_mono hTailRec hVarSmall)
  -- Step B: `|E(w) - partialSum E w 4| ≤ 3/8`
  have hTailW := eval_tail_bound E (ofGaussian w) (R / 2) hHalfPos.le hHalfLtE hwbE 4
  have hQHalf : (R / 2) / E.radius = 1 / 2 := by
    rw [sqrtAt_radius]
    apply mul_right_cancel_of_ne hR.ne'
    rw [div_mul_cancel_of_ne (R / 2) R hR.ne']
    apply mul_right_cancel_of_ne h2Pos.ne'
    calc R / 2 * 2 = R := div_mul_cancel_of_ne R 2 h2Pos.ne'
      _ = 1 * R := by ring1
      _ = (1 / 2 * 2) * R := by rw [div_mul_cancel_of_ne 1 2 h2Pos.ne']
      _ = 1 / 2 * R * 2 := by ring1
  have hTailWLe : E.majorant * ((R / 2) / E.radius) ^ 4 / (1 - (R / 2) / E.radius) ≤ 3 / 8 := by
    rw [hQHalf, sqrtAt_majorant]
    have hC : ((1 / 2 : Rational) ^ 4) / (1 - 1 / 2) = 1 / 8 := by decide +kernel
    have h12Ne : (1 - (1 / 2 : Rational)) ≠ 0 := by decide +kernel
    have hEq : (1 + normSq root) * (1 / 2 : Rational) ^ 4 / (1 - 1 / 2) =
        (1 + normSq root) * (((1 / 2 : Rational) ^ 4) / (1 - 1 / 2)) := by
      apply mul_right_cancel_of_ne h12Ne
      rw [div_mul_cancel_of_ne _ _ h12Ne]
      calc (1 + normSq root) * (1 / 2) ^ 4 =
            (1 + normSq root) * ((1 / 2) ^ 4 / (1 - 1 / 2) * (1 - 1 / 2)) := by
            rw [div_mul_cancel_of_ne _ _ h12Ne]
        _ = (1 + normSq root) * ((1 / 2) ^ 4 / (1 - 1 / 2)) * (1 - 1 / 2) := by ring1
    rw [hEq, hC]
    have h := Arithmetic.mul_le_mul_of_nonneg_right_direct hMLe (by decide +kernel : (0 : Rational) ≤ 1 / 8)
    have h38 : (3 : Rational) * (1 / 8) = 3 / 8 := by decide +kernel
    rw [h38] at h
    exact h
  have hDiffWS : NormLe (ComplexVal.sub
      (AnalyticElement.eval E (ofGaussian w) (R / 2) hHalfPos.le hHalfLtE hwbE)
      (ofGaussian (sqrtPartialSumG c root w 4))) (3 / 8) :=
    normLe_of_eqv (sub_congr (eqv_refl _) (partialSum_sqrtAt_eqv c root R hR hRc w 4))
      (normLe_mono hTailW hTailWLe)
  have hTri := normLe_sub_trans hDiffZW hDiffWS
  have hSum : (1 / 16 : Rational) + 3 / 8 = 7 / 16 := by decide +kernel
  rw [hSum] at hTri
  exact hTri

/-- Generic overlap constructor for two `sqrtAt` branches: given `w ∈ ℚ(i)` at distance `≤ R_i / 2`
from each center, `1 ≤ R_i`, `1 + normSq root_i ≤ 3`, and a kernel-checkable lower bound
`normSq (S1 + S2) ≥ (5/4)²` on the sum of 4-term partial sums at `w`, produces a certified
`DiskOverlap` on `D(w, 1/200)`. -/
private def sqrtAtOverlap (c1 root1 : Canonical) (hRoot1 : root1 * root1 = c1)
    (R1 : Rational) (hR1 : 0 < R1) (hRc1 : R1 ^ 2 ≤ normSq c1)
    (hR1Ge : 1 ≤ R1) (hM1Le : 1 + normSq root1 ≤ 3)
    (c2 root2 : Canonical) (hRoot2 : root2 * root2 = c2)
    (R2 : Rational) (hR2 : 0 < R2) (hRc2 : R2 ^ 2 ≤ normSq c2)
    (hR2Ge : 1 ≤ R2) (hM2Le : 1 + normSq root2 ≤ 3)
    (w : Canonical)
    (hD1 : normSq (w - c1) ≤ (R1 / 2) ^ 2)
    (hD2 : normSq (w - c2) ≤ (R2 / 2) ^ 2)
    (hSumGe : (5 / 4 : Rational) ^ 2 ≤
      normSq (sqrtPartialSumG c1 root1 w 4 + sqrtPartialSumG c2 root2 w 4)) :
    DiskOverlap (sqrtAt c1 root1 R1 hR1 hRc1) (sqrtAt c2 root2 R2 hR2 hRc2) := by
  let E1 := sqrtAt c1 root1 R1 hR1 hRc1
  let E2 := sqrtAt c2 root2 R2 hR2 hRc2
  have h2Pos : (0 : Rational) < 2 := by decide +kernel
  have hrPos : (0 : Rational) < 1 / 200 := by decide +kernel
  have hHalf1Pos : 0 < R1 / 2 := Field.div_pos_direct hR1 h2Pos
  have hHalf2Pos : 0 < R2 / 2 := Field.div_pos_direct hR2 h2Pos
  have hHalf1Ge : (1 / 2 : Rational) ≤ R1 / 2 := by
    apply (Field.le_div_iff_pos h2Pos).mpr
    have hL : (1 / 2 : Rational) * 2 = 1 := by decide +kernel
    rw [hL]; exact hR1Ge
  have hHalf2Ge : (1 / 2 : Rational) ≤ R2 / 2 := by
    apply (Field.le_div_iff_pos h2Pos).mpr
    have hL : (1 / 2 : Rational) * 2 = 1 := by decide +kernel
    rw [hL]; exact hR2Ge
  have hSub1 : SubdiskIn E1 w (R1 / 2) (1 / 200) := by
    refine ⟨hHalf1Pos.le, hrPos, by rw [sqrtAt_center]; exact hD1, ?_⟩
    rw [sqrtAt_radius]
    have hLt : (1 / 200 : Rational) < R1 / 2 := (by decide +kernel : (1 / 200 : Rational) < 1 / 2).trans_le hHalf1Ge
    have hAdd := Arithmetic.add_lt_add_left_direct hLt (R1 / 2)
    have hEq : R1 / 2 + R1 / 2 = R1 := by
      apply mul_right_cancel_of_ne h2Pos.ne'
      calc (R1 / 2 + R1 / 2) * 2 = 2 * (R1 / 2 * 2) := by ring1
        _ = 2 * R1 := by rw [div_mul_cancel_of_ne R1 2 h2Pos.ne']
        _ = R1 * 2 := by ring1
    rw [hEq] at hAdd
    exact hAdd
  have hSub2 : SubdiskIn E2 w (R2 / 2) (1 / 200) := by
    refine ⟨hHalf2Pos.le, hrPos, by rw [sqrtAt_center]; exact hD2, ?_⟩
    rw [sqrtAt_radius]
    have hLt : (1 / 200 : Rational) < R2 / 2 := (by decide +kernel : (1 / 200 : Rational) < 1 / 2).trans_le hHalf2Ge
    have hAdd := Arithmetic.add_lt_add_left_direct hLt (R2 / 2)
    have hEq : R2 / 2 + R2 / 2 = R2 := by
      apply mul_right_cancel_of_ne h2Pos.ne'
      calc (R2 / 2 + R2 / 2) * 2 = 2 * (R2 / 2 * 2) := by ring1
        _ = 2 * R2 := by rw [div_mul_cancel_of_ne R2 2 h2Pos.ne']
        _ = R2 * 2 := by ring1
    rw [hEq] at hAdd
    exact hAdd
  refine ⟨w, R1 / 2, R2 / 2, 1 / 200, hSub1, hSub2, ?_⟩
  intro z hz ρ1 h10 h1Lt hb1 ρ2 h20 h2Lt hb2
  have hB1 := sqrtAt_approx_on_subdisk c1 root1 w R1 hR1 hRc1 hR1Ge hM1Le hD1 z hz ρ1 h10 h1Lt hb1
  have hB2 := sqrtAt_approx_on_subdisk c2 root2 w R2 hR2 hRc2 hR2Ge hM2Le hD2 z hz ρ2 h20 h2Lt hb2
  let v1 := AnalyticElement.evalG E1 z ρ1 h10 h1Lt hb1
  let v2 := AnalyticElement.evalG E2 z ρ2 h20 h2Lt hb2
  let S := sqrtPartialSumG c1 root1 w 4 + sqrtPartialSumG c2 root2 w 4
  have hAddSub : Eqv (ComplexVal.add
      (ComplexVal.sub v1 (ofGaussian (sqrtPartialSumG c1 root1 w 4)))
      (ComplexVal.sub v2 (ofGaussian (sqrtPartialSumG c2 root2 w 4))))
      (ComplexVal.sub (ComplexVal.add v1 v2) (ofGaussian S)) :=
    eqv_trans (add_congr (sub_eqv_add_neg _ _) (sub_eqv_add_neg _ _))
      (eqv_trans (add_assoc v1 _ _)
        (eqv_trans (add_congr (eqv_refl v1)
          (eqv_trans (eqv_symm (add_assoc _ v2 _))
            (eqv_trans (add_congr (add_comm _ v2) (eqv_refl _))
              (add_assoc v2 _ _))))
          (eqv_trans (eqv_symm (add_assoc v1 v2 _))
            (eqv_trans (add_congr (eqv_refl _) (eqv_symm (neg_add _ _)))
              (eqv_trans (add_congr (eqv_refl _) (neg_congr (eqv_symm (ofGaussian_add _ _))))
                (eqv_symm (sub_eqv_add_neg _ _)))))))
  have hDiffSum : NormLe (ComplexVal.sub (ComplexVal.add v1 v2) (ofGaussian S)) (7 / 8) := by
    have h := normLe_of_eqv hAddSub (normLe_add hB1 hB2)
    have h78 : (7 / 16 : Rational) + 7 / 16 = 7 / 8 := by decide +kernel
    rw [h78] at h
    exact h
  have hSGe : NormGe (ofGaussian S) (5 / 4) :=
    (normGe_ofGaussian_iff S (by decide +kernel)).mpr hSumGe
  have hNegDiff : NormLe (ComplexVal.sub (ofGaussian S) (ComplexVal.add v1 v2)) (7 / 8) :=
    normLe_sub_symm hDiffSum
  have hSumPos : NormGe (ComplexVal.add v1 v2) (3 / 8) := by
    have hSubEq : Eqv (ComplexVal.sub (ofGaussian S) (ComplexVal.sub (ofGaussian S) (ComplexVal.add v1 v2)))
        (ComplexVal.add v1 v2) :=
      eqv_trans (sub_eqv_add_neg _ _)
        (eqv_trans (add_congr (eqv_refl _) (neg_sub _ _))
          (eqv_trans (add_congr (eqv_refl _) (sub_eqv_add_neg _ _))
            (eqv_trans (add_comm (ofGaussian S) _)
              (eqv_trans (add_assoc (ComplexVal.add v1 v2) _ (ofGaussian S))
                (eqv_trans (add_congr (eqv_refl _) (eqv_trans (add_comm _ _) (add_neg_eqv_zero _)))
                  (add_zero _))))))
    have hRev := normGe_sub_of_ge_le (by decide +kernel : (7 / 8 : Rational) ≤ 5 / 4) hSGe hNegDiff
    have h38 : (5 / 4 : Rational) - 7 / 8 = 3 / 8 := by decide +kernel
    rw [h38] at hRev
    exact normGe_of_eqv hSubEq hRev
  have hv1Sq : Eqv (ComplexVal.mul v1 v1) (ofGaussian z) := by
    change Eqv (ComplexVal.mul (AnalyticElement.evalG E1 z ρ1 h10 h1Lt hb1)
      (AnalyticElement.evalG E1 z ρ1 h10 h1Lt hb1)) (ofGaussian z)
    rw [evalG_eq_eval]
    exact eval_sqrtAt_sq c1 root1 hRoot1 R1 hR1 hRc1 (ofGaussian z) ρ1 h10
      (castLt h1Lt (sqrtAt_radius c1 root1 R1 hR1 hRc1))
      (normLe_of_eqv (ofGaussian_sub z c1)
        ((normLe_ofGaussian_iff _ h10).mpr (by rw [sqrtAt_center] at hb1; exact hb1)))
  have hv2Sq : Eqv (ComplexVal.mul v2 v2) (ofGaussian z) := by
    change Eqv (ComplexVal.mul (AnalyticElement.evalG E2 z ρ2 h20 h2Lt hb2)
      (AnalyticElement.evalG E2 z ρ2 h20 h2Lt hb2)) (ofGaussian z)
    rw [evalG_eq_eval]
    exact eval_sqrtAt_sq c2 root2 hRoot2 R2 hR2 hRc2 (ofGaussian z) ρ2 h20
      (castLt h2Lt (sqrtAt_radius c2 root2 R2 hR2 hRc2))
      (normLe_of_eqv (ofGaussian_sub z c2)
        ((normLe_ofGaussian_iff _ h20).mpr (by rw [sqrtAt_center] at hb2; exact hb2)))
  have hDiffSq : Eqv (ComplexVal.mul (ComplexVal.sub v1 v2) (ComplexVal.add v1 v2)) zero := by
    have hCancel : Eqv (ComplexVal.sub (ComplexVal.add (ComplexVal.mul v1 v1) (ComplexVal.mul v1 v2))
          (ComplexVal.add (ComplexVal.mul v1 v2) (ComplexVal.mul v2 v2)))
        (ComplexVal.sub (ComplexVal.mul v1 v1) (ComplexVal.mul v2 v2)) :=
      eqv_trans (sub_eqv_add_neg _ _)
        (eqv_trans (add_congr (eqv_refl _) (neg_add _ _))
          (eqv_trans (add_assoc (ComplexVal.mul v1 v1) (ComplexVal.mul v1 v2) _)
            (eqv_trans (add_congr (eqv_refl _)
              (eqv_trans (eqv_symm (add_assoc (ComplexVal.mul v1 v2) (ComplexVal.neg (ComplexVal.mul v1 v2)) _))
                (eqv_trans (add_congr (add_neg_eqv_zero _) (eqv_refl _)) (zero_add _))))
              (eqv_symm (sub_eqv_add_neg _ _)))))
    have hExp := eqv_trans (right_distrib_sub v1 v2 (ComplexVal.add v1 v2))
      (eqv_trans (sub_congr (left_distrib v1 v1 v2)
        (eqv_trans (left_distrib v2 v1 v2) (add_congr (eqv_symm (mul_comm v1 v2)) (eqv_refl _)))) hCancel)
    exact eqv_trans hExp (eqv_trans (sub_congr hv1Sq hv2Sq) (sub_self_eqv_zero _))
  let invS := ComplexVal.inv (ComplexVal.add v1 v2) (3 / 8) (by decide +kernel) hSumPos
  have hDiffZero : Eqv (ComplexVal.sub v1 v2) zero :=
    eqv_trans (eqv_symm (mul_one _))
      (eqv_trans (mul_congr (eqv_refl _) (eqv_symm (mul_inv_eqv_one (by decide +kernel) hSumPos)))
        (eqv_trans (eqv_symm (mul_assoc _ _ _))
          (eqv_trans (mul_congr hDiffSq (eqv_refl invS)) (zero_mul invS))))
  exact (eqv_iff_normLe_sub_zero v1 v2).mpr (normLe_of_eqv (eqv_symm hDiffZero) normLe_zero)

public section

-- ============================================================================
-- Example 1: Direct continuation of `1 / (1 - z)` past `|z| = 1` (`0 → i → -1`)
-- ============================================================================

/-- Geometric series `1 / (1 - z)` on `D(0, 1)`. -/
def geomAtZero : AnalyticElement :=
  geometric 0 1 (by decide +kernel)

/-- Center of `geomAtZero`. -/
@[simp] theorem geomAtZero_center : geomAtZero.center = 0 := geometric_center 0 1 _

/-- Radius of `geomAtZero`. -/
@[simp] theorem geomAtZero_radius : geomAtZero.radius = 1 := geometric_radius 0 1 _

/-- Continued branch `1 / (1 - z) = -(z - 1)^{-1}` centered at `i` with radius `13 / 10`. -/
def geomAtI : AnalyticElement :=
  AnalyticElement.neg (invLinearAt 1 ⟨0, 1⟩ (13 / 10) (by decide +kernel) (by decide +kernel))

/-- Center of `geomAtI`. -/
@[simp] theorem geomAtI_center : geomAtI.center = ⟨0, 1⟩ :=
  (neg_center _).trans (invLinearAt_center _ _ _ _ _)

/-- Radius of `geomAtI`. -/
@[simp] theorem geomAtI_radius : geomAtI.radius = 13 / 10 :=
  (neg_radius _).trans (invLinearAt_radius _ _ _ _ _)

/-- Continued branch `1 / (1 - z) = -(z - 1)^{-1}` centered at `-1` with radius `2`. -/
def geomAtNegOne : AnalyticElement :=
  AnalyticElement.neg (invLinearAt 1 (-1) 2 (by decide +kernel) (by decide +kernel))

/-- Center of `geomAtNegOne`. -/
@[simp] theorem geomAtNegOne_center : geomAtNegOne.center = -1 :=
  (neg_center _).trans (invLinearAt_center _ _ _ _ _)

/-- Radius of `geomAtNegOne`. -/
@[simp] theorem geomAtNegOne_radius : geomAtNegOne.radius = 2 :=
  (neg_radius _).trans (invLinearAt_radius _ _ _ _ _)

private def oneMinusZElem (E : AnalyticElement) : AnalyticElement :=
  AnalyticElement.sub (const E.center E.radius E.radius_pos one 1 normLe_one)
    (coordElem E.center E.radius E.radius_pos)
    ((const_center _ _ _ _ _ _).trans (coordElem_center _ _ _).symm)

private theorem oneMinusZElem_center (E : AnalyticElement) : (oneMinusZElem E).center = E.center := by
  unfold oneMinusZElem; rw [sub_center, const_center]

private theorem oneMinusZElem_radius (E : AnalyticElement) : (oneMinusZElem E).radius = E.radius := by
  unfold oneMinusZElem; rw [sub_radius, const_radius, coordElem_radius]
  exact Basic.min_eq_left (Basic.le_refl E.radius)

private def oneMinusZResidual (E : AnalyticElement) (R' : Rational) (hR'0 : 0 < R') (hR'Lt : R' < E.radius) :
    AnalyticElement :=
  AnalyticElement.sub
    (AnalyticElement.mul (oneMinusZElem E) E (oneMinusZElem_center E) R' hR'0
      (castLt hR'Lt (oneMinusZElem_radius E).symm) hR'Lt)
    (const E.center R' hR'0 one 1 normLe_one)
    ((mul_center _ _ _ _ _ _ _).trans ((oneMinusZElem_center E).trans (const_center _ _ _ _ _ _).symm))

private theorem oneMinusZResidual_center (E : AnalyticElement) (R' : Rational) (hR'0 : 0 < R') (hR'Lt : R' < E.radius) :
    (oneMinusZResidual E R' hR'0 hR'Lt).center = E.center := by
  unfold oneMinusZResidual; rw [sub_center, mul_center, oneMinusZElem_center]

private theorem oneMinusZResidual_radius (E : AnalyticElement) (R' : Rational) (hR'0 : 0 < R') (hR'Lt : R' < E.radius) :
    (oneMinusZResidual E R' hR'0 hR'Lt).radius = R' := by
  unfold oneMinusZResidual; rw [sub_radius, mul_radius, const_radius]
  exact Basic.min_eq_left (Basic.le_refl R')

private theorem eval_oneMinusZResidual (E : AnalyticElement) (R' : Rational) (hR'0 : 0 < R') (hR'Lt : R' < E.radius)
    (z : Canonical) (ρ : Rational) (hρ0 : 0 ≤ ρ)
    (hρLt : ρ < (oneMinusZResidual E R' hR'0 hR'Lt).radius)
    (hb : normSq (z - (oneMinusZResidual E R' hR'0 hR'Lt).center) ≤ ρ ^ 2) :
    Eqv (AnalyticElement.evalG (oneMinusZResidual E R' hR'0 hR'Lt) z ρ hρ0 hρLt hb)
        (ComplexVal.sub
          (ComplexVal.mul (ComplexVal.sub one (ofGaussian z))
            (AnalyticElement.evalG E z ρ hρ0
              ((castLt hρLt (oneMinusZResidual_radius E R' hR'0 hR'Lt)).trans hR'Lt)
              (by rw [oneMinusZResidual_center] at hb; exact hb)))
          one) := by
  have hρR' : ρ < R' := castLt hρLt (oneMinusZResidual_radius E R' hR'0 hR'Lt)
  have hbE : normSq (z - E.center) ≤ ρ ^ 2 := by rw [oneMinusZResidual_center] at hb; exact hb
  have hbC : NormLe (ComplexVal.sub (ofGaussian z) (ofGaussian E.center)) ρ :=
    normLe_of_eqv (ofGaussian_sub z E.center) ((normLe_ofGaussian_iff _ hρ0).mpr hbE)
  rw [evalG_eq_eval, evalG_eq_eval]
  have hSub := eval_sub
    (AnalyticElement.mul (oneMinusZElem E) E (oneMinusZElem_center E) R' hR'0
      (castLt hR'Lt (oneMinusZElem_radius E).symm) hR'Lt)
    (const E.center R' hR'0 one 1 normLe_one)
    ((mul_center _ _ _ _ _ _ _).trans ((oneMinusZElem_center E).trans (const_center _ _ _ _ _ _).symm))
    (ofGaussian z) ρ hρ0 (castLt hρR' (oneMinusZResidual_radius E R' hR'0 hR'Lt).symm)
    (castCenter hbC (oneMinusZResidual_center E R' hR'0 hR'Lt).symm)
  have hMul := eval_mul (oneMinusZElem E) E (oneMinusZElem_center E) R' hR'0
    (castLt hR'Lt (oneMinusZElem_radius E).symm) hR'Lt
    (ofGaussian z) ρ hρ0 hρR' (castCenter hbC (oneMinusZElem_center E).symm)
  have hOMZ := eval_sub (const E.center E.radius E.radius_pos one 1 normLe_one)
    (coordElem E.center E.radius E.radius_pos)
    ((const_center _ _ _ _ _ _).trans (coordElem_center _ _ _).symm)
    (ofGaussian z) ρ hρ0 (castLt (hρR'.trans hR'Lt) (oneMinusZElem_radius E).symm)
    (castCenter hbC (oneMinusZElem_center E).symm)
  have hC1 := eval_const E.center E.radius E.radius_pos one 1 normLe_one
    (ofGaussian z) ρ hρ0 (hρR'.trans hR'Lt) hbC
  have hId := eval_coordElem E.center E.radius E.radius_pos
    (ofGaussian z) ρ hρ0 (hρR'.trans hR'Lt) hbC
  have hC2 := eval_const E.center R' hR'0 one 1 normLe_one (ofGaussian z) ρ hρ0 hρR' hbC
  have hOMZ' := eqv_trans hOMZ (sub_congr hC1 hId)
  have hConRes := eval_congr_point (oneMinusZResidual E R' hR'0 hR'Lt) hρ0 hρLt
    (normLe_of_eqv (ofGaussian_sub z _) ((normLe_ofGaussian_iff _ hρ0).mpr hb))
    hρ0 (castLt hρR' (oneMinusZResidual_radius E R' hR'0 hR'Lt).symm)
    (castCenter hbC (oneMinusZResidual_center E R' hR'0 hR'Lt).symm) (eqv_refl _)
  have hConOMZ := eval_congr_point (oneMinusZElem E)
    hρ0 (hρR'.trans (castLt hR'Lt (oneMinusZElem_radius E).symm))
    (castCenter hbC (oneMinusZElem_center E).symm)
    hρ0 (castLt (hρR'.trans hR'Lt) (oneMinusZElem_radius E).symm)
    (castCenter hbC (oneMinusZElem_center E).symm) (eqv_refl _)
  have hConE := eval_congr_point E hρ0 (hρR'.trans hR'Lt) hbC hρ0 (hρR'.trans hR'Lt) hbC (eqv_refl _)
  exact eqv_trans hConRes (eqv_trans hSub
    (sub_congr (eqv_trans hMul (mul_congr (eqv_trans hConOMZ hOMZ') hConE)) hC2))

/-- Analytic relation `(1 - z) * f(z) - 1 = 0` for permanence of `1 / (1 - z)`. -/
def oneMinusZRelation : AnalyticRelation where
  residual := oneMinusZResidual
  residual_center := oneMinusZResidual_center
  residual_radius := oneMinusZResidual_radius
  residual_agree o R1 h10 h1Lt _ R2 h20 h2Lt _ := by
    intro z hz ρ1 hρ10 hρ1Lt hb1 ρ2 hρ20 hρ2Lt hb2
    have h1 := eval_oneMinusZResidual _ R1 h10 h1Lt z ρ1 hρ10 hρ1Lt hb1
    have h2 := eval_oneMinusZResidual _ R2 h20 h2Lt z ρ2 hρ20 hρ2Lt hb2
    have hAg := o.agree z hz ρ1 hρ10
      ((castLt hρ1Lt (oneMinusZResidual_radius _ R1 h10 h1Lt)).trans h1Lt)
      (by rw [oneMinusZResidual_center] at hb1; exact hb1)
      ρ2 hρ20
      ((castLt hρ2Lt (oneMinusZResidual_radius _ R2 h20 h2Lt)).trans h2Lt)
      (by rw [oneMinusZResidual_center] at hb2; exact hb2)
    exact eqv_trans h1 (eqv_trans (sub_congr (mul_congr (eqv_refl _) hAg) (eqv_refl one)) (eqv_symm h2))

private theorem agree_of_oneMinusZ_eq_one {E1 E2 : AnalyticElement} (w : Canonical) (r : Rational)
    (hr : 0 < r) (hr1 : r < 1) (hW1 : (1 : Rational) ^ 2 ≤ normSq (1 - w))
    (hEq1 : ∀ (z : Canonical) (ρ : Rational) (hρ0 : 0 ≤ ρ) (hρLt : ρ < E1.radius)
      (hb : normSq (z - E1.center) ≤ ρ ^ 2),
      Eqv (ComplexVal.mul (ComplexVal.sub one (ofGaussian z)) (AnalyticElement.evalG E1 z ρ hρ0 hρLt hb)) one)
    (hEq2 : ∀ (z : Canonical) (ρ : Rational) (hρ0 : 0 ≤ ρ) (hρLt : ρ < E2.radius)
      (hb : normSq (z - E2.center) ≤ ρ ^ 2),
      Eqv (ComplexVal.mul (ComplexVal.sub one (ofGaussian z)) (AnalyticElement.evalG E2 z ρ hρ0 hρLt hb)) one) :
    AgreeOnSubdisk E1 E2 w r := by
  intro z hz ρ1 h10 h1Lt hb1 ρ2 h20 h2Lt hb2
  have hdPos : 0 < 1 - r := Arithmetic.sub_pos_direct hr1
  have hGe : (1 - r) ^ 2 ≤ normSq (1 - z) := by
    have hEq : (1 : Canonical) - z = (1 - w) - (z - w) := by ring1
    rw [hEq]
    exact normSq_sub_ge_sq hr.le hr1.le hW1 hz
  have hGeC : NormGe (ComplexVal.sub one (ofGaussian z)) (1 - r) :=
    normGe_of_eqv (ofGaussian_sub 1 z) ((normGe_ofGaussian_iff (1 - z) hdPos.le).mpr hGe)
  let invOMZ := ComplexVal.inv (ComplexVal.sub one (ofGaussian z)) (1 - r) hdPos hGeC
  have hCancel : ∀ u : ComplexVal,
      Eqv (ComplexVal.mul invOMZ (ComplexVal.mul (ComplexVal.sub one (ofGaussian z)) u)) u :=
    fun u => eqv_trans (eqv_symm (mul_assoc _ _ _))
      (eqv_trans (mul_congr (inv_mul_eqv_one hdPos hGeC) (eqv_refl u)) (one_mul u))
  exact eqv_trans (eqv_symm (hCancel _))
    (eqv_trans (mul_congr (eqv_refl invOMZ)
      (eqv_trans (hEq1 z ρ1 h10 h1Lt hb1) (eqv_symm (hEq2 z ρ2 h20 h2Lt hb2))))
      (hCancel _))

private theorem geomAtZero_mul_oneMinusZ (z : Canonical) (ρ : Rational)
    (hρ0 : 0 ≤ ρ) (hρLt : ρ < geomAtZero.radius) (hb : normSq (z - geomAtZero.center) ≤ ρ ^ 2) :
    Eqv (ComplexVal.mul (ComplexVal.sub one (ofGaussian z))
          (AnalyticElement.evalG geomAtZero z ρ hρ0 hρLt hb)) one := by
  have hρ1 : ρ < 1 := castLt hρLt geomAtZero_radius
  have hb0 : normSq (z - 0) ≤ ρ ^ 2 := by rw [geomAtZero_center] at hb; exact hb
  have hbC : NormLe (ComplexVal.sub (ofGaussian z) (ofGaussian 0)) ρ :=
    normLe_of_eqv (ofGaussian_sub z 0) ((normLe_ofGaussian_iff (z - 0) hρ0).mpr hb0)
  rw [evalG_eq_eval]
  have h := eval_geometric_mul 0 1 (by decide +kernel) (ofGaussian z) ρ hρ0 hρ1 hbC
  have hOMZ : Eqv (ComplexVal.sub one (ComplexVal.mul (ofRat (1 / 1))
        (ComplexVal.sub (ofGaussian z) (ofGaussian 0))))
      (ComplexVal.sub one (ofGaussian z)) := by
    have h11 : (1 / 1 : Rational) = 1 := by decide +kernel
    have hSub0 : Eqv (ComplexVal.sub (ofGaussian z) (ofGaussian 0)) (ofGaussian z) := by
      have hG : z - 0 = z := by ring1
      exact eqv_trans (eqv_symm (ofGaussian_sub z 0)) (by rw [hG]; exact eqv_refl _)
    exact sub_congr (eqv_refl one) (eqv_trans (mul_congr (by rw [h11]; exact eqv_refl one) hSub0) (one_mul _))
  exact eqv_trans (mul_congr (eqv_symm hOMZ) (eqv_refl _)) h

private theorem negInvLinear1_mul_oneMinusZ (c' : Canonical) (d : Rational) (hd : 0 < d)
    (hGe : d ^ 2 ≤ normSq (c' - 1))
    (z : Canonical) (ρ : Rational) (hρ0 : 0 ≤ ρ)
    (hρLt : ρ < (AnalyticElement.neg (invLinearAt 1 c' d hd hGe)).radius)
    (hb : normSq (z - (AnalyticElement.neg (invLinearAt 1 c' d hd hGe)).center) ≤ ρ ^ 2) :
    Eqv (ComplexVal.mul (ComplexVal.sub one (ofGaussian z))
          (AnalyticElement.evalG (AnalyticElement.neg (invLinearAt 1 c' d hd hGe)) z ρ hρ0 hρLt hb)) one := by
  have hρd : ρ < d := castLt (castLt hρLt (neg_radius _)) (invLinearAt_radius 1 c' d hd hGe)
  have hbc : normSq (z - c') ≤ ρ ^ 2 := by rw [neg_center, invLinearAt_center] at hb; exact hb
  have hbC : NormLe (ComplexVal.sub (ofGaussian z) (ofGaussian c')) ρ :=
    normLe_of_eqv (ofGaussian_sub z c') ((normLe_ofGaussian_iff (z - c') hρ0).mpr hbc)
  rw [evalG_eq_eval]
  have hNeg := eval_neg (invLinearAt 1 c' d hd hGe) (ofGaussian z) ρ hρ0
    (castLt hρLt (neg_radius _)) (castCenter hbC (invLinearAt_center 1 c' d hd hGe).symm)
  have hInv := eval_invLinearAt 1 c' d hd hGe (ofGaussian z) ρ hρ0 hρd hbC
  have hNegOMZ : Eqv (ComplexVal.sub one (ofGaussian z))
      (ComplexVal.neg (ComplexVal.sub (ofGaussian z) (ofGaussian 1))) :=
    eqv_symm (neg_sub (ofGaussian z) one)
  exact eqv_trans (mul_congr hNegOMZ hNeg)
    (eqv_trans (neg_mul _ _) (eqv_trans (neg_congr (mul_neg _ _)) (eqv_trans (neg_neg_eqv _) hInv)))

/-- Certified overlap `geomAtZero ↔ geomAtI` on `D(i/2, 1/5)`. -/
def geomOverlap01 : DiskOverlap geomAtZero geomAtI where
  point := ⟨0, 1 / 2⟩
  dist1 := 1 / 2
  dist2 := 1 / 2
  radius := 1 / 5
  sub1 := ⟨by decide +kernel, by decide +kernel,
    by rw [geomAtZero_center]; decide +kernel,
    by rw [geomAtZero_radius]; decide +kernel⟩
  sub2 := ⟨by decide +kernel, by decide +kernel,
    by rw [geomAtI_center]; decide +kernel,
    by rw [geomAtI_radius]; decide +kernel⟩
  agree := agree_of_oneMinusZ_eq_one ⟨0, 1 / 2⟩ (1 / 5) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) geomAtZero_mul_oneMinusZ (negInvLinear1_mul_oneMinusZ _ _ _ _)

/-- Certified overlap `geomAtI ↔ geomAtNegOne` on `D(-1/2 + i/2, 1/5)`. -/
def geomOverlap12 : DiskOverlap geomAtI geomAtNegOne where
  point := ⟨-(1 / 2), 1 / 2⟩
  dist1 := 3 / 4
  dist2 := 3 / 4
  radius := 1 / 5
  sub1 := ⟨by decide +kernel, by decide +kernel,
    by rw [geomAtI_center]; decide +kernel,
    by rw [geomAtI_radius]; decide +kernel⟩
  sub2 := ⟨by decide +kernel, by decide +kernel,
    by rw [geomAtNegOne_center]; decide +kernel,
    by rw [geomAtNegOne_radius]; decide +kernel⟩
  agree := agree_of_oneMinusZ_eq_one ⟨-(1 / 2), 1 / 2⟩ (1 / 5) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (negInvLinear1_mul_oneMinusZ _ _ _ _) (negInvLinear1_mul_oneMinusZ _ _ _ _)

/-- Two-step continuation chain of `1 / (1 - z)` past `|z| = 1`: `0 → i → -1`. -/
def geomContinuationChain : ContinuationChain geomAtZero geomAtNegOne :=
  .step geomOverlap01 (.step geomOverlap12 (.single geomAtNegOne))

/-- Evaluating the continued branch of `1 / (1 - z)` at `z = -1` (outside the original disk `|z| < 1`)
yields exact value `1 / 2`. -/
theorem geomContinuation_eval_negOne :
    Eqv (AnalyticElement.evalG geomAtNegOne (-1) 0 (by decide +kernel)
          (by rw [geomAtNegOne_radius]; decide +kernel)
          (by rw [geomAtNegOne_center]; decide +kernel))
        (ofRat (1 / 2)) := by
  rw [evalG_eq_eval]
  have hC := eval_center geomAtNegOne
  have hCoeff0 : Eqv (geomAtNegOne.coeff 0) (ofRat (1 / 2)) := by
    unfold geomAtNegOne
    rw [neg_coeff, invLinearAt_coeff]
    have hVal : -(((-(1 : Canonical)) ^ 0) * (((-1 : Canonical) - 1)⁻¹) ^ 1) = ⟨1 / 2, 0⟩ := by decide +kernel
    exact eqv_trans (eqv_symm (ofGaussian_neg _)) (by rw [hVal]; exact eqv_refl _)
  exact eqv_trans
    (eval_congr_point geomAtNegOne _ _ _ _ _ _ (by rw [geomAtNegOne_center]; exact eqv_refl _))
    (eqv_trans hC hCoeff0)

/-- Permanence of `(1 - z) f(z) = 1` along `geomContinuationChain`: the terminal element
`geomAtNegOne` satisfies the exact analytic relation on every shrunk radius `R' < 2`, deduced
from vanishing on a single 1D real interval `(0, 1/4]` inside `D(0, 1/2)`. -/
theorem geomContinuation_permanence (R' : Rational) (hR'0 : 0 < R') (hR'Lt : R' < geomAtNegOne.radius) :
    (oneMinusZRelation.residual geomAtNegOne R' hR'0 hR'Lt).AllZero := by
  have hHalfLt : (1 / 2 : Rational) < geomAtZero.radius := by rw [geomAtZero_radius]; decide +kernel
  have hSub : SubdiskIn (oneMinusZRelation.residual geomAtZero (1 / 2) (by decide +kernel) hHalfLt) 0 0 (1 / 4) :=
    ⟨by decide +kernel, by decide +kernel,
      by rw [oneMinusZRelation.residual_center, geomAtZero_center]; decide +kernel,
      by rw [oneMinusZRelation.residual_radius]; decide +kernel⟩
  apply permanence_of_relation_of_vanishesOnRealSegment oneMinusZRelation geomContinuationChain
    (1 / 2) (by decide +kernel) hHalfLt 0 0 (1 / 4) hSub
  intro t _ _ ρ hρ0 hρLt hb
  have hEv := eval_oneMinusZResidual geomAtZero (1 / 2) (by decide +kernel) hHalfLt
    (0 + (⟨t, 0⟩ : Canonical)) ρ hρ0 hρLt hb
  have hGeo := geomAtZero_mul_oneMinusZ (0 + (⟨t, 0⟩ : Canonical)) ρ hρ0
    ((castLt hρLt (oneMinusZRelation.residual_radius geomAtZero (1 / 2) (by decide +kernel) hHalfLt)).trans hHalfLt)
    (by rw [oneMinusZRelation.residual_center] at hb; exact hb)
  exact eqv_trans hEv (eqv_trans (sub_congr hGeo (eqv_refl one)) (sub_self_eqv_zero one))

-- ============================================================================
-- Example 2: Purely algebraic 8-disk closed-loop continuation of `√z`
-- ============================================================================

/-- Disk 0 of the `√z` monodromy loop: `+√z` centered at `1` (`root = 1`, `R = 1`). -/
def sqrtE0 : AnalyticElement := sqrtAt 1 1 1 (by decide +kernel) (by decide +kernel)

/-- Disk 1: centered at `3/4 + i = (1 + i/2)²` (`R = 5/4`). -/
def sqrtE1 : AnalyticElement := sqrtAt ⟨3 / 4, 1⟩ ⟨1, 1 / 2⟩ (5 / 4) (by decide +kernel) (by decide +kernel)

/-- Disk 2: centered at `2i = (1 + i)²` (`R = 2`). -/
def sqrtE2 : AnalyticElement := sqrtAt ⟨0, 2⟩ ⟨1, 1⟩ 2 (by decide +kernel) (by decide +kernel)

/-- Disk 3: centered at `-3/4 + i = (1/2 + i)²` (`R = 5/4`). -/
def sqrtE3 : AnalyticElement := sqrtAt ⟨-(3 / 4), 1⟩ ⟨1 / 2, 1⟩ (5 / 4) (by decide +kernel) (by decide +kernel)

/-- Disk 4: centered at `-1 = i²` (`R = 1`). -/
def sqrtE4 : AnalyticElement := sqrtAt (-1) ⟨0, 1⟩ 1 (by decide +kernel) (by decide +kernel)

/-- Disk 5: centered at `-3/4 - i = (-1/2 + i)²` (`R = 5/4`). -/
def sqrtE5 : AnalyticElement := sqrtAt ⟨-(3 / 4), -1⟩ ⟨-(1 / 2), 1⟩ (5 / 4) (by decide +kernel) (by decide +kernel)

/-- Disk 6: centered at `-2i = (-1 + i)²` (`R = 2`). -/
def sqrtE6 : AnalyticElement := sqrtAt ⟨0, -2⟩ ⟨-1, 1⟩ 2 (by decide +kernel) (by decide +kernel)

/-- Disk 7: centered at `3/4 - i = (-1 + i/2)²` (`R = 5/4`). -/
def sqrtE7 : AnalyticElement := sqrtAt ⟨3 / 4, -1⟩ ⟨-1, 1 / 2⟩ (5 / 4) (by decide +kernel) (by decide +kernel)

/-- Disk 8 (terminal element at `z = 1`): `-√z` centered at `1` (`root = -1`, `R = 1`). -/
def sqrtE8 : AnalyticElement := sqrtAt 1 (-1) 1 (by decide +kernel) (by decide +kernel)

/-- Radius of `sqrtE8`. -/
@[simp] theorem sqrtE8_radius : sqrtE8.radius = 1 := sqrtAt_radius _ _ _ _ _

/-- Overlap 0→1 at `w = 1 + i/2`. -/
def sqrtO01 : DiskOverlap sqrtE0 sqrtE1 :=
  sqrtAtOverlap 1 1 (by decide +kernel) 1 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    ⟨3 / 4, 1⟩ ⟨1, 1 / 2⟩ (by decide +kernel) (5 / 4) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨1, 1 / 2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Overlap 1→2 at `w = 1/2 + 3i/2`. -/
def sqrtO12 : DiskOverlap sqrtE1 sqrtE2 :=
  sqrtAtOverlap ⟨3 / 4, 1⟩ ⟨1, 1 / 2⟩ (by decide +kernel) (5 / 4) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    ⟨0, 2⟩ ⟨1, 1⟩ (by decide +kernel) 2 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨1 / 2, 3 / 2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Overlap 2→3 at `w = -1/2 + 3i/2`. -/
def sqrtO23 : DiskOverlap sqrtE2 sqrtE3 :=
  sqrtAtOverlap ⟨0, 2⟩ ⟨1, 1⟩ (by decide +kernel) 2 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    ⟨-(3 / 4), 1⟩ ⟨1 / 2, 1⟩ (by decide +kernel) (5 / 4) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    ⟨-(1 / 2), 3 / 2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Overlap 3→4 at `w = -1 + i/2`. -/
def sqrtO34 : DiskOverlap sqrtE3 sqrtE4 :=
  sqrtAtOverlap ⟨-(3 / 4), 1⟩ ⟨1 / 2, 1⟩ (by decide +kernel) (5 / 4) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (-1) ⟨0, 1⟩ (by decide +kernel) 1 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨-1, 1 / 2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Overlap 4→5 at `w = -1 - i/2`. -/
def sqrtO45 : DiskOverlap sqrtE4 sqrtE5 :=
  sqrtAtOverlap (-1) ⟨0, 1⟩ (by decide +kernel) 1 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    ⟨-(3 / 4), -1⟩ ⟨-(1 / 2), 1⟩ (by decide +kernel) (5 / 4) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    ⟨-1, -(1 / 2)⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Overlap 5→6 at `w = -1/2 - 3i/2`. -/
def sqrtO56 : DiskOverlap sqrtE5 sqrtE6 :=
  sqrtAtOverlap ⟨-(3 / 4), -1⟩ ⟨-(1 / 2), 1⟩ (by decide +kernel) (5 / 4) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    ⟨0, -2⟩ ⟨-1, 1⟩ (by decide +kernel) 2 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    ⟨-(1 / 2), -(3 / 2)⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Overlap 6→7 at `w = 1/2 - 3i/2`. -/
def sqrtO67 : DiskOverlap sqrtE6 sqrtE7 :=
  sqrtAtOverlap ⟨0, -2⟩ ⟨-1, 1⟩ (by decide +kernel) 2 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    ⟨3 / 4, -1⟩ ⟨-1, 1 / 2⟩ (by decide +kernel) (5 / 4) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    ⟨1 / 2, -(3 / 2)⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Overlap 7→8 at `w = 1 - i/2`. -/
def sqrtO78 : DiskOverlap sqrtE7 sqrtE8 :=
  sqrtAtOverlap ⟨3 / 4, -1⟩ ⟨-1, 1 / 2⟩ (by decide +kernel) (5 / 4) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    1 (-1) (by decide +kernel) 1 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨1, -(1 / 2)⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Complete 8-disk purely algebraic closed continuation loop for `√z` around `0` starting at
`+√z` (`sqrtE0`) and returning at `z = 1` to `-√z` (`sqrtE8`). -/
def sqrtMonodromyLoop : ContinuationChain sqrtE0 sqrtE8 :=
  .step sqrtO01 (.step sqrtO12 (.step sqrtO23 (.step sqrtO34
    (.step sqrtO45 (.step sqrtO56 (.step sqrtO67 (.step sqrtO78 (.single sqrtE8))))))))

/-- Exact monodromy negation: `sqrtE8` is coefficientwise equivalent to `AnalyticElement.neg sqrtE0`. -/
theorem sqrtE8_coeffEqv_neg_sqrtE0 : CoeffEqv sqrtE8 (AnalyticElement.neg sqrtE0) := by
  refine ⟨by rw [sqrtE8, sqrtAt_center, neg_center, sqrtE0, sqrtAt_center], ?_⟩
  intro k
  unfold sqrtE8 sqrtE0
  rw [neg_coeff, sqrtAt_coeff, sqrtAt_coeff]
  have hG : (-1 : Canonical) * ⟨sqrtBinomCoeff k, 0⟩ * ((1 : Canonical)⁻¹) ^ k =
      -((1 : Canonical) * ⟨sqrtBinomCoeff k, 0⟩ * ((1 : Canonical)⁻¹) ^ k) := by
    generalize ((1 : Canonical)⁻¹) ^ k = p
    ring1
  rw [hG]
  exact ofGaussian_neg _

/-- Exact nontrivial monodromy at `z = 1`: `sqrtE8(1) ≈ -1`, whereas `sqrtE0(1) ≈ 1`, so
`¬ Eqv (sqrtE8.coeff 0) (sqrtE0.coeff 0)`. -/
theorem sqrtMonodromy_coeff0_ne : ¬ Eqv (sqrtE8.coeff 0) (sqrtE0.coeff 0) := by
  intro h0
  have hL : Eqv (sqrtE8.coeff 0) (ofGaussian (-1)) := by
    unfold sqrtE8; rw [sqrtAt_coeff]
    have hG : (-1 : Canonical) * ⟨sqrtBinomCoeff 0, 0⟩ * ((1 : Canonical)⁻¹) ^ 0 = -1 := by decide +kernel
    rw [hG]; exact eqv_refl _
  have hR : Eqv (sqrtE0.coeff 0) one := by
    unfold sqrtE0; rw [sqrtAt_coeff]
    have hG : (1 : Canonical) * ⟨sqrtBinomCoeff 0, 0⟩ * ((1 : Canonical)⁻¹) ^ 0 = 1 := by decide +kernel
    rw [hG]; exact eqv_refl _
  have hNeg1Eq1 : Eqv (ofGaussian (-1)) one := eqv_trans (eqv_symm hL) (eqv_trans h0 hR)
  have hZero : NormLe (ComplexVal.sub (ofGaussian (-1)) one) 0 :=
    (eqv_iff_normLe_sub_zero _ _).mp hNeg1Eq1
  have hNorm := (normLe_ofGaussian_iff ((-1 : Canonical) - 1) (Basic.le_refl 0)).mp
    (normLe_of_eqv (eqv_symm (ofGaussian_sub (-1) 1)) hZero)
  exact (by decide +kernel : ¬ normSq ((-1 : Canonical) - 1) ≤ (0 : Rational) ^ 2) hNorm

/-- Exact nontrivial monodromy: `¬ CoeffEqv sqrtE8 sqrtE0`. -/
theorem sqrtMonodromy_nontrivial : ¬ CoeffEqv sqrtE8 sqrtE0 :=
  fun hEq => sqrtMonodromy_coeff0_ne (hEq.2 0)

/-- Certified topological obstruction: `sqrtMonodromyLoop` is NOT discretely homotopic to the
trivial loop `.single sqrtE0` in the punctured plane `ℂ \ {0}`. -/
theorem sqrtMonodromy_not_contractible :
    IsEmpty (ChainHomotopy sqrtMonodromyLoop (.single sqrtE0)) :=
  not_homotopic_of_monodromy_obstruction sqrtMonodromyLoop sqrtMonodromy_nontrivial

private theorem sqrtAt_squareEq_allZero (c root : Canonical) (hRoot : root * root = c)
    (R : Rational) (hR : 0 < R) (hRc : R ^ 2 ≤ normSq c)
    (R' : Rational) (hR'0 : 0 < R') (hR'Lt : R' < (sqrtAt c root R hR hRc).radius) :
    (squareEqCoordRelation.residual (sqrtAt c root R hR hRc) R' hR'0 hR'Lt).AllZero := by
  have hSq := sqrtAt_sq_coeffEqv c root hRoot R hR hRc R' hR'0
    (castLt hR'Lt (sqrtAt_radius c root R hR hRc))
  intro k
  rw [squareEqCoordRelation_residual, sub_coeff]
  have hCoordEq : (coordElem (sqrtAt c root R hR hRc).center R' hR'0).coeff k =
      (coordElem c R' hR'0).coeff k :=
    congrArg (fun x => (coordElem x R' hR'0).coeff k) (sqrtAt_center c root R hR hRc)
  rw [hCoordEq]
  exact eqv_trans (add_congr (hSq.2 k) (eqv_refl _)) (add_neg_eqv_zero _)

/-- Permanence of `f(z)² = z` along `sqrtMonodromyLoop`: the terminal branch `sqrtE8` satisfies
`E² - z = 0` on every shrunk radius `R' < 1`, propagated from a single initial radius `1 / 2`. -/
theorem sqrtMonodromy_permanence (R' : Rational) (hR'0 : 0 < R') (hR'Lt : R' < sqrtE8.radius) :
    (squareEqCoordRelation.residual sqrtE8 R' hR'0 hR'Lt).AllZero :=
  permanence_of_relation squareEqCoordRelation sqrtMonodromyLoop
    (1 / 2) (by decide +kernel) (by unfold sqrtE0; rw [sqrtAt_radius]; decide +kernel)
    (sqrtAt_squareEq_allZero 1 1 (by decide +kernel) 1 _ _ (1 / 2) (by decide +kernel)
      (by rw [sqrtAt_radius]; decide +kernel))
    R' hR'0 hR'Lt

/-- Double-loop continuation chain of `√z` around `0` (16 disks): traversing the loop twice
returns identically to `+√z` (`sqrtE0`). -/
def sqrtDoubleLoop : ContinuationChain sqrtE0 sqrtE0 :=
  let o89 : DiskOverlap sqrtE8 (AnalyticElement.neg sqrtE1) :=
    DiskOverlap.congrLeft sqrtE8_coeffEqv_neg_sqrtE0
      (by rw [sqrtE8, sqrtAt_radius, neg_radius, sqrtE0, sqrtAt_radius])
      (DiskOverlap.neg sqrtO01)
  let hNeg8Eq0 : CoeffEqv (AnalyticElement.neg sqrtE8) sqrtE0 := by
    refine ⟨by rw [neg_center, sqrtE8, sqrtAt_center, sqrtE0, sqrtAt_center], ?_⟩
    intro k
    rw [neg_coeff]
    have h := neg_congr (sqrtE8_coeffEqv_neg_sqrtE0.2 k)
    rw [neg_coeff] at h
    exact eqv_trans h (neg_neg_eqv _)
  let o15_16 : DiskOverlap (AnalyticElement.neg sqrtE7) sqrtE0 :=
    DiskOverlap.congrRight hNeg8Eq0
      (by rw [sqrtE0, sqrtAt_radius, neg_radius, sqrtE8, sqrtAt_radius])
      (DiskOverlap.neg sqrtO78)
  let secondLoop : ContinuationChain sqrtE8 sqrtE0 :=
    .step o89 (.step (DiskOverlap.neg sqrtO12) (.step (DiskOverlap.neg sqrtO23)
      (.step (DiskOverlap.neg sqrtO34) (.step (DiskOverlap.neg sqrtO45)
        (.step (DiskOverlap.neg sqrtO56) (.step (DiskOverlap.neg sqrtO67)
          (.step o15_16 (.single sqrtE0))))))))
  sqrtMonodromyLoop.append secondLoop

/-- Length of `sqrtDoubleLoop` is `16` continuation steps. -/
@[simp] theorem sqrtDoubleLoop_length : sqrtDoubleLoop.length = 16 := by
  unfold sqrtDoubleLoop sqrtMonodromyLoop
  rw [ContinuationChain.length_append]
  repeat rw [ContinuationChain.length_step]
  rw [ContinuationChain.length_single, ContinuationChain.length_single]

-- ============================================================================
-- Example 3: Meromorphic `1 / (z - 1)` and Gamma-style shift `f(s) = f(s+1)/s`
-- ============================================================================

/-- Meromorphic element `1 / (z - 1)` on the punctured disk `0 < |z - 1| < 2`. -/
def meroInvZMinus1 : MeromorphicElement :=
  MeromorphicElement.simplePole 1 2 (by decide +kernel) one 1 normLe_one

/-- Center of `meroInvZMinus1`. -/
@[simp] theorem meroInvZMinus1_center : meroInvZMinus1.center = 1 :=
  MeromorphicElement.simplePole_center 1 2 _ one 1 normLe_one

/-- Radius of `meroInvZMinus1`. -/
@[simp] theorem meroInvZMinus1_radius : meroInvZMinus1.radius = 2 :=
  MeromorphicElement.simplePole_radius 1 2 _ one 1 normLe_one

/-- Exact residue of `1 / (z - 1)` at `z = 1` is `1`. -/
theorem meroInvZMinus1_residue : Eqv meroInvZMinus1.residue one :=
  MeromorphicElement.residue_simplePole 1 2 (by decide +kernel) one 1 normLe_one

/-- The derivative `-1 / (z - 1)²` has exact residue `0`. -/
theorem meroInvZMinus1_deriv_residue :
    Eqv (meroInvZMinus1.deriv 1 (by decide +kernel)
      (by rw [meroInvZMinus1_radius]; decide +kernel)).residue zero :=
  MeromorphicElement.residue_deriv_eqv_zero meroInvZMinus1 1 (by decide +kernel)
    (by rw [meroInvZMinus1_radius]; decide +kernel)

/-- Recentering `1 / (z - 1)` away from its pole at `c' = 0` produces a genuine `AnalyticElement`
on `D(0, 1/2)`. -/
def meroInvZMinus1AtZero : AnalyticElement :=
  meroInvZMinus1.recenterAway 0 1 1 (by decide +kernel)
    (by rw [meroInvZMinus1_center]; decide +kernel)
    (by decide +kernel)
    (by rw [meroInvZMinus1_radius]; decide +kernel)
    (by rw [meroInvZMinus1_center]; decide +kernel)
    (1 / 2) (by decide +kernel) (by decide +kernel)
    (by rw [meroInvZMinus1_radius]; decide +kernel)

/-- Center of `meroInvZMinus1AtZero`. -/
@[simp] theorem meroInvZMinus1AtZero_center : meroInvZMinus1AtZero.center = 0 :=
  MeromorphicElement.recenterAway_center _ _ _ _ _ _ _ _ _ _ _ _ _

/-- Radius of `meroInvZMinus1AtZero`. -/
@[simp] theorem meroInvZMinus1AtZero_radius : meroInvZMinus1AtZero.radius = 1 / 2 :=
  MeromorphicElement.recenterAway_radius _ _ _ _ _ _ _ _ _ _ _ _ _

/-- Recentering `1 / (z - 1)` at `c' = 0` reproduces `-geometric 0 1` (`-1 / (1 - z)`). -/
theorem meroInvZMinus1AtZero_coeffEqv :
    CoeffEqv meroInvZMinus1AtZero (AnalyticElement.neg geomAtZero) := by
  have hSub1 : SubdiskIn meroInvZMinus1AtZero 0 0 (1 / 4) := by
    refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
    · rw [meroInvZMinus1AtZero_center]; decide +kernel
    · rw [meroInvZMinus1AtZero_radius]; decide +kernel
  have hSub2 : SubdiskIn (AnalyticElement.neg geomAtZero) 0 0 (1 / 4) := by
    refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
    · rw [neg_center, geomAtZero_center]; decide +kernel
    · rw [neg_radius, geomAtZero_radius]; decide +kernel
  apply coeffEqv_of_agreeOnSubdisk
    (by rw [meroInvZMinus1AtZero_center, neg_center, geomAtZero_center]) 0 0 0 (1 / 4) hSub1 hSub2
  intro z hz ρ1 h10 h1Lt hb1 ρ2 h20 h2Lt hb2
  have hGe : (3 / 4 : Rational) ^ 2 ≤ normSq (z - 1) := by
    have hEq : z - (1 : Canonical) = (-1 : Canonical) - (-z) := by ring1
    have hNegZ : normSq (-z) ≤ (1 / 4 : Rational) ^ 2 := by
      rw [normSq_neg]
      have h0 : z - 0 = z := by ring1
      rw [h0] at hz
      exact hz
    rw [hEq]
    have hRev := normSq_sub_ge_sq (r1 := 1) (r2 := 1 / 4)
      (by decide +kernel) (by decide +kernel)
      (by decide +kernel : (1 : Rational) ^ 2 ≤ normSq (-1 : Canonical)) hNegZ
    have h34 : (1 : Rational) - 1 / 4 = 3 / 4 := by decide +kernel
    rw [h34] at hRev
    exact hRev
  have hGeC : NormGe (ComplexVal.sub (ofGaussian z) (ofGaussian 1)) (3 / 4) :=
    normGe_of_eqv (ofGaussian_sub z 1) ((normGe_ofGaussian_iff (z - 1) (by decide +kernel)).mpr hGe)
  have hρZLe : normSq (z - 1) ≤ (5 / 4 : Rational) ^ 2 := by
    have hEq : z - (1 : Canonical) = (z - 0) + (-(1 : Canonical)) := by ring1
    rw [hEq]
    have hTri := normSq_add_le_sq (by decide +kernel) (by decide +kernel) hz
      (by decide +kernel : normSq (-(1 : Canonical)) ≤ (1 : Rational) ^ 2)
    have h54 : (1 / 4 : Rational) + 1 = 5 / 4 := by decide +kernel
    rw [h54] at hTri
    exact hTri
  have hρZCe : NormLe (ComplexVal.sub (ofGaussian z) (ofGaussian 1)) (5 / 4) :=
    normLe_of_eqv (ofGaussian_sub z 1) ((normLe_ofGaussian_iff (z - 1) (by decide +kernel)).mpr hρZLe)
  have hLHS : Eqv (ComplexVal.mul (ComplexVal.sub (ofGaussian z) (ofGaussian 1))
      (AnalyticElement.evalG meroInvZMinus1AtZero z ρ1 h10 h1Lt hb1)) one := by
    rw [evalG_eq_eval]
    have hRec := MeromorphicElement.eval_recenterAway meroInvZMinus1 0 1 1
      (by decide +kernel) (by rw [meroInvZMinus1_center]; decide +kernel)
      (by decide +kernel) (by rw [meroInvZMinus1_radius]; decide +kernel)
      (by rw [meroInvZMinus1_center]; decide +kernel)
      (1 / 2) (by decide +kernel) (by decide +kernel)
      (by rw [meroInvZMinus1_radius]; decide +kernel)
      (ofGaussian z) ρ1 h10 (castLt h1Lt meroInvZMinus1AtZero_radius)
      (normLe_of_eqv (ofGaussian_sub z 0)
        ((normLe_ofGaussian_iff _ h10).mpr (by rw [meroInvZMinus1AtZero_center] at hb1; exact hb1)))
      (3 / 4) (by decide +kernel) (castCenterGe hGeC meroInvZMinus1_center.symm)
      (5 / 4) (by decide +kernel) (by rw [meroInvZMinus1_radius]; decide +kernel)
      (castCenter hρZCe meroInvZMinus1_center.symm)
    have hSP := MeromorphicElement.eval_simplePole 1 2 (by decide +kernel) one 1 normLe_one
      (ofGaussian z) (3 / 4) (by decide +kernel) hGeC (5 / 4) (by decide +kernel) (by decide +kernel) hρZCe
    exact eqv_trans (mul_congr (eqv_refl _) hRec) hSP
  have hRHS : Eqv (ComplexVal.mul (ComplexVal.sub (ofGaussian z) (ofGaussian 1))
      (AnalyticElement.evalG (AnalyticElement.neg geomAtZero) z ρ2 h20 h2Lt hb2)) one := by
    rw [evalG_eq_eval]
    have hNeg := eval_neg geomAtZero (ofGaussian z) ρ2 h20 (castLt h2Lt (neg_radius _))
      (normLe_of_eqv (ofGaussian_sub z geomAtZero.center)
        ((normLe_ofGaussian_iff _ h20).mpr (by rw [neg_center] at hb2; exact hb2)))
    have hGeo := geomAtZero_mul_oneMinusZ z ρ2 h20 (castLt h2Lt (neg_radius _))
      (by rw [neg_center] at hb2; exact hb2)
    rw [evalG_eq_eval] at hGeo
    have hNegZ1 : Eqv (ComplexVal.sub (ofGaussian z) (ofGaussian 1))
        (ComplexVal.neg (ComplexVal.sub one (ofGaussian z))) :=
      eqv_symm (neg_sub one (ofGaussian z))
    exact eqv_trans (mul_congr hNegZ1 hNeg)
      (eqv_trans (neg_mul _ _) (eqv_trans (neg_congr (mul_neg _ _)) (eqv_trans (neg_neg_eqv _) hGeo)))
  let invZ1 := ComplexVal.inv (ComplexVal.sub (ofGaussian z) (ofGaussian 1)) (3 / 4) (by decide +kernel) hGeC
  have hCancel : ∀ u : ComplexVal,
      Eqv (ComplexVal.mul invZ1 (ComplexVal.mul (ComplexVal.sub (ofGaussian z) (ofGaussian 1)) u)) u :=
    fun u => eqv_trans (eqv_symm (mul_assoc _ _ _))
      (eqv_trans (mul_congr (inv_mul_eqv_one (by decide +kernel) hGeC) (eqv_refl u)) (one_mul u))
  exact eqv_trans (eqv_symm (hCancel _))
    (eqv_trans (mul_congr (eqv_refl invZ1) (eqv_trans hLHS (eqv_symm hRHS))) (hCancel _))

/-- Starting analytic element at `s = 1` for the Gamma-style shift equation `f(s) = f(s + 1) / s`:
constant `1` on `D(1, 1)`. -/
def gammaShiftAt1 : MeromorphicElement :=
  MeromorphicElement.ofAnalytic (const 1 1 (by decide +kernel) one 1 normLe_one)

/-- Center of `gammaShiftAt1`. -/
@[simp] theorem gammaShiftAt1_center : gammaShiftAt1.center = 1 :=
  (MeromorphicElement.ofAnalytic_center _).trans (const_center _ _ _ _ _ _)

/-- Radius of `gammaShiftAt1`. -/
@[simp] theorem gammaShiftAt1_radius : gammaShiftAt1.radius = 1 :=
  (MeromorphicElement.ofAnalytic_radius _).trans (const_radius _ _ _ _ _ _)

/-- Pole order of `gammaShiftAt1`. -/
@[simp] theorem gammaShiftAt1_poleOrder : gammaShiftAt1.poleOrder = 0 :=
  MeromorphicElement.ofAnalytic_poleOrder _

/-- Factor `1 / s` at `s = 0` (`simplePole 0 1 one`). -/
def invSAt0 : MeromorphicElement :=
  MeromorphicElement.simplePole 0 1 (by decide +kernel) one 1 normLe_one

/-- Factor `1 / s` at `s = -1` (analytic, radius `1`). -/
def invSAtNeg1 : MeromorphicElement :=
  MeromorphicElement.ofAnalytic (invLinearAt 0 (-1) 1 (by decide +kernel) (by decide +kernel))

/-- Factor `1 / s` at `s = -2` (analytic, radius `2`). -/
def invSAtNeg2 : MeromorphicElement :=
  MeromorphicElement.ofAnalytic (invLinearAt 0 (-2) 2 (by decide +kernel) (by decide +kernel))

/-- First functional-equation shift `f(s) = f(s + 1) / s` at `s = 0` (simple pole, radius `3/4`). -/
def gammaShiftAt0 : MeromorphicElement :=
  shiftByFunctionalEq 1 invSAt0 gammaShiftAt1
    (by rw [gammaShiftAt1_center, invSAt0, MeromorphicElement.simplePole_center]; decide +kernel)
    (3 / 4) (by decide +kernel)
    (by rw [invSAt0, MeromorphicElement.simplePole_radius]; decide +kernel)
    (by rw [gammaShiftAt1_radius]; decide +kernel)

/-- Second functional-equation shift `f(s) = f(s + 1) / s` at `s = -1` (simple pole, radius `1/2`). -/
def gammaShiftAtNeg1 : MeromorphicElement :=
  shiftByFunctionalEq 1 invSAtNeg1 gammaShiftAt0
    (by
      rw [gammaShiftAt0, shiftByFunctionalEq_center, invSAt0, MeromorphicElement.simplePole_center,
        invSAtNeg1, MeromorphicElement.ofAnalytic_center, invLinearAt_center]
      decide +kernel)
    (1 / 2) (by decide +kernel)
    (by rw [invSAtNeg1, MeromorphicElement.ofAnalytic_radius, invLinearAt_radius]; decide +kernel)
    (by rw [gammaShiftAt0, shiftByFunctionalEq_radius]; decide +kernel)

/-- Third functional-equation shift `f(s) = f(s + 1) / s` at `s = -2` (simple pole, radius `1/4`). -/
def gammaShiftAtNeg2 : MeromorphicElement :=
  shiftByFunctionalEq 1 invSAtNeg2 gammaShiftAtNeg1
    (by
      rw [gammaShiftAtNeg1, shiftByFunctionalEq_center, invSAtNeg1,
        MeromorphicElement.ofAnalytic_center, invLinearAt_center,
        invSAtNeg2, MeromorphicElement.ofAnalytic_center, invLinearAt_center]
      decide +kernel)
    (1 / 4) (by decide +kernel)
    (by rw [invSAtNeg2, MeromorphicElement.ofAnalytic_radius, invLinearAt_radius]; decide +kernel)
    (by rw [gammaShiftAtNeg1, shiftByFunctionalEq_radius]; decide +kernel)

/-- Automatic pole creation at `s = 0`: `gammaShiftAt0` has `poleOrder = 1` and exact residue `1`. -/
theorem gammaShiftAt0_pole_and_residue :
    gammaShiftAt0.poleOrder = 1 ∧ Eqv gammaShiftAt0.residue one := by
  have hP0 : invSAt0.poleOrder = 1 := MeromorphicElement.simplePole_poleOrder _ _ _ _ _ _
  refine ⟨by rw [gammaShiftAt0, shiftByFunctionalEq_poleOrder, hP0, gammaShiftAt1_poleOrder], ?_⟩
  have h := residue_shiftByFunctionalEq_simple_analytic 1 invSAt0 gammaShiftAt1
    (by rw [gammaShiftAt1_center, invSAt0, MeromorphicElement.simplePole_center]; decide +kernel)
    (3 / 4) (by decide +kernel)
    (by rw [invSAt0, MeromorphicElement.simplePole_radius]; decide +kernel)
    (by rw [gammaShiftAt1_radius]; decide +kernel)
    hP0 gammaShiftAt1_poleOrder
  exact eqv_trans h (eqv_trans (mul_congr
    (MeromorphicElement.residue_simplePole 0 1 (by decide +kernel) one 1 normLe_one)
    (by rw [gammaShiftAt1, MeromorphicElement.ofAnalytic_regular, const_coeff_zero]; exact eqv_refl one))
    (mul_one one))

/-- Automatic pole creation at `s = -1`: `gammaShiftAtNeg1` has `poleOrder = 1` and exact residue `-1`. -/
theorem gammaShiftAtNeg1_pole_and_residue :
    gammaShiftAtNeg1.poleOrder = 1 ∧ Eqv gammaShiftAtNeg1.residue (ofGaussian (-1)) := by
  have hP1 : invSAtNeg1.poleOrder = 0 := MeromorphicElement.ofAnalytic_poleOrder _
  refine ⟨by rw [gammaShiftAtNeg1, shiftByFunctionalEq_poleOrder, hP1, gammaShiftAt0_pole_and_residue.1], ?_⟩
  have h := residue_shiftByFunctionalEq_analytic_simple 1 invSAtNeg1 gammaShiftAt0
    (by
      rw [gammaShiftAt0, shiftByFunctionalEq_center, invSAt0, MeromorphicElement.simplePole_center,
        invSAtNeg1, MeromorphicElement.ofAnalytic_center, invLinearAt_center]
      decide +kernel)
    (1 / 2) (by decide +kernel)
    (by rw [invSAtNeg1, MeromorphicElement.ofAnalytic_radius, invLinearAt_radius]; decide +kernel)
    (by rw [gammaShiftAt0, shiftByFunctionalEq_radius]; decide +kernel)
    hP1 gammaShiftAt0_pole_and_residue.1
  have hG0 : Eqv (invSAtNeg1.regular.coeff 0) (ofGaussian (-1)) := by
    rw [invSAtNeg1, MeromorphicElement.ofAnalytic_regular, invLinearAt_coeff]
    have hVal : ((-(1 : Canonical)) ^ 0) * (((-1 : Canonical) - 0)⁻¹) ^ 1 = -1 := by decide +kernel
    rw [hVal]; exact eqv_refl _
  exact eqv_trans h (eqv_trans (mul_congr hG0 gammaShiftAt0_pole_and_residue.2) (mul_one _))

/-- Automatic pole creation at `s = -2`: `gammaShiftAtNeg2` has `poleOrder = 1` and exact residue `1 / 2`. -/
theorem gammaShiftAtNeg2_pole_and_residue :
    gammaShiftAtNeg2.poleOrder = 1 ∧ Eqv gammaShiftAtNeg2.residue (ofRat (1 / 2)) := by
  have hP2 : invSAtNeg2.poleOrder = 0 := MeromorphicElement.ofAnalytic_poleOrder _
  refine ⟨by rw [gammaShiftAtNeg2, shiftByFunctionalEq_poleOrder, hP2, gammaShiftAtNeg1_pole_and_residue.1], ?_⟩
  have h := residue_shiftByFunctionalEq_analytic_simple 1 invSAtNeg2 gammaShiftAtNeg1
    (by
      rw [gammaShiftAtNeg1, shiftByFunctionalEq_center, invSAtNeg1,
        MeromorphicElement.ofAnalytic_center, invLinearAt_center,
        invSAtNeg2, MeromorphicElement.ofAnalytic_center, invLinearAt_center]
      decide +kernel)
    (1 / 4) (by decide +kernel)
    (by rw [invSAtNeg2, MeromorphicElement.ofAnalytic_radius, invLinearAt_radius]; decide +kernel)
    (by rw [gammaShiftAtNeg1, shiftByFunctionalEq_radius]; decide +kernel)
    hP2 gammaShiftAtNeg1_pole_and_residue.1
  have hG0 : Eqv (invSAtNeg2.regular.coeff 0) (ofGaussian ⟨-(1 / 2), 0⟩) := by
    rw [invSAtNeg2, MeromorphicElement.ofAnalytic_regular, invLinearAt_coeff]
    have hVal : ((-(1 : Canonical)) ^ 0) * (((-2 : Canonical) - 0)⁻¹) ^ 1 = ⟨-(1 / 2), 0⟩ := by decide +kernel
    rw [hVal]; exact eqv_refl _
  have hProd : Eqv (ComplexVal.mul (ofGaussian ⟨-(1 / 2), 0⟩) (ofGaussian (-1))) (ofRat (1 / 2)) := by
    have hVal : (⟨-(1 / 2), 0⟩ : Canonical) * (-1) = ⟨1 / 2, 0⟩ := by decide +kernel
    exact eqv_trans (eqv_symm (ofGaussian_mul _ _)) (by rw [hVal]; exact eqv_refl _)
  exact eqv_trans h (eqv_trans (mul_congr hG0 gammaShiftAtNeg1_pole_and_residue.2) hProd)

-- ============================================================================
-- Tier 1 Exact Rational Gamma-Shift Chain (literal `=` residues in ℚ(i))
-- ============================================================================

/-- Tier 1 exact Gaussian-rational starting element `1` at `s = 1` on `D(1, 1)`. -/
def gammaShiftRatAt1 : RatMeromorphicElement :=
  RatMeromorphicElement.ofAnalytic
    (RatAnalyticElement.const 1 1 (by decide +kernel) 1 1 (by decide +kernel) (by decide +kernel))

/-- Tier 1 exact factor `1 / s` at `s = 0` (`poleOrder = 1`, exact residue `1`). -/
def invSRatAt0 : RatMeromorphicElement :=
  RatMeromorphicElement.simplePole 0 1 (by decide +kernel) 1 1 (by decide +kernel) (by decide +kernel)

/-- Tier 1 exact analytic factor `1 / s` at `s = -1` (radius `1`). -/
def invSRatAtNeg1 : RatMeromorphicElement :=
  RatMeromorphicElement.ofAnalytic (RatAnalyticElement.invLinearAt 0 (-1) 1 (by decide +kernel) (by decide +kernel))

/-- Tier 1 exact analytic factor `1 / s` at `s = -2` (radius `2`). -/
def invSRatAtNeg2 : RatMeromorphicElement :=
  RatMeromorphicElement.ofAnalytic (RatAnalyticElement.invLinearAt 0 (-2) 2 (by decide +kernel) (by decide +kernel))

/-- Tier 1 exact functional-equation shift at `s = 0` (radius `3 / 4`, zero `ComplexVal`). -/
def gammaShiftRatAt0 : RatMeromorphicElement :=
  RatMeromorphicElement.shiftByFunctionalEq 1 invSRatAt0 gammaShiftRatAt1
    (by
      rw [invSRatAt0, RatMeromorphicElement.simplePole_center, gammaShiftRatAt1,
        RatMeromorphicElement.ofAnalytic_center, RatAnalyticElement.const_center]
      decide +kernel)
    (3 / 4) (by decide +kernel)
    (by rw [invSRatAt0, RatMeromorphicElement.simplePole_radius]; decide +kernel)
    (by
      rw [gammaShiftRatAt1, RatMeromorphicElement.ofAnalytic_radius, RatAnalyticElement.const_radius]
      decide +kernel)

/-- Tier 1 exact functional-equation shift at `s = -1` (radius `1 / 2`, zero `ComplexVal`). -/
def gammaShiftRatAtNeg1 : RatMeromorphicElement :=
  RatMeromorphicElement.shiftByFunctionalEq 1 invSRatAtNeg1 gammaShiftRatAt0
    (by
      rw [invSRatAtNeg1, RatMeromorphicElement.ofAnalytic_center, RatAnalyticElement.invLinearAt_center,
        gammaShiftRatAt0, RatMeromorphicElement.shiftByFunctionalEq_center, invSRatAt0,
        RatMeromorphicElement.simplePole_center]
      decide +kernel)
    (1 / 2) (by decide +kernel)
    (by
      rw [invSRatAtNeg1, RatMeromorphicElement.ofAnalytic_radius, RatAnalyticElement.invLinearAt_radius]
      decide +kernel)
    (by rw [gammaShiftRatAt0, RatMeromorphicElement.shiftByFunctionalEq_radius]; decide +kernel)

/-- Tier 1 exact functional-equation shift at `s = -2` (radius `1 / 4`, zero `ComplexVal`). -/
def gammaShiftRatAtNeg2 : RatMeromorphicElement :=
  RatMeromorphicElement.shiftByFunctionalEq 1 invSRatAtNeg2 gammaShiftRatAtNeg1
    (by
      rw [invSRatAtNeg2, RatMeromorphicElement.ofAnalytic_center, RatAnalyticElement.invLinearAt_center,
        gammaShiftRatAtNeg1, RatMeromorphicElement.shiftByFunctionalEq_center, invSRatAtNeg1,
        RatMeromorphicElement.ofAnalytic_center, RatAnalyticElement.invLinearAt_center]
      decide +kernel)
    (1 / 4) (by decide +kernel)
    (by
      rw [invSRatAtNeg2, RatMeromorphicElement.ofAnalytic_radius, RatAnalyticElement.invLinearAt_radius]
      decide +kernel)
    (by rw [gammaShiftRatAtNeg1, RatMeromorphicElement.shiftByFunctionalEq_radius]; decide +kernel)

/-- Exact literal `=` pole order and residue at `s = 0`: `poleOrder = 1` and `residue = 1` in `ℚ(i)`. -/
theorem gammaShiftRatAt0_pole_and_residue :
    gammaShiftRatAt0.poleOrder = 1 ∧ gammaShiftRatAt0.residue = 1 := by
  have hP0 : invSRatAt0.poleOrder = 1 := RatMeromorphicElement.simplePole_poleOrder _ _ _ _ _ _ _
  have hP1 : gammaShiftRatAt1.poleOrder = 0 := RatMeromorphicElement.ofAnalytic_poleOrder _
  refine ⟨by rw [gammaShiftRatAt0, RatMeromorphicElement.shiftByFunctionalEq_poleOrder, hP0, hP1], ?_⟩
  rw [gammaShiftRatAt0, RatMeromorphicElement.residue_shiftByFunctionalEq_simple _ _ _ _ _ _ _ _ hP0 hP1]
  rw [invSRatAt0, RatMeromorphicElement.simplePole_regular, RatAnalyticElement.const_coeff_zero,
    gammaShiftRatAt1, RatMeromorphicElement.ofAnalytic_regular, RatAnalyticElement.const_coeff_zero]
  decide +kernel

/-- Exact literal `=` pole order and residue at `s = -1`: `poleOrder = 1` and `residue = -1` in `ℚ(i)`. -/
theorem gammaShiftRatAtNeg1_pole_and_residue :
    gammaShiftRatAtNeg1.poleOrder = 1 ∧ gammaShiftRatAtNeg1.residue = -1 := by
  have hP1 : invSRatAtNeg1.poleOrder = 0 := RatMeromorphicElement.ofAnalytic_poleOrder _
  have hP0 := gammaShiftRatAt0_pole_and_residue.1
  refine ⟨by rw [gammaShiftRatAtNeg1, RatMeromorphicElement.shiftByFunctionalEq_poleOrder, hP1, hP0], ?_⟩
  rw [gammaShiftRatAtNeg1, RatMeromorphicElement.residue_shiftByFunctionalEq (n := 0) _ _ _ _ _ _ _ _
    (by rw [hP1, hP0])]
  rw [Purelib.Algebra.FiniteSum.Prefix.sum_succ, Purelib.Algebra.FiniteSum.Prefix.sum_zero, Nat.sub_zero]
  have hF0 : gammaShiftRatAt0.regular.coeff 0 = 1 := by
    have hRes := gammaShiftRatAt0_pole_and_residue.2
    unfold RatMeromorphicElement.residue at hRes
    rw [hP0] at hRes
    exact hRes
  rw [hF0, invSRatAtNeg1, RatMeromorphicElement.ofAnalytic_regular, RatAnalyticElement.invLinearAt_coeff]
  decide +kernel

/-- Exact literal `=` pole order and residue at `s = -2`: `poleOrder = 1` and `residue = 1 / 2` in `ℚ(i)`. -/
theorem gammaShiftRatAtNeg2_pole_and_residue :
    gammaShiftRatAtNeg2.poleOrder = 1 ∧ gammaShiftRatAtNeg2.residue = ⟨1 / 2, 0⟩ := by
  have hP2 : invSRatAtNeg2.poleOrder = 0 := RatMeromorphicElement.ofAnalytic_poleOrder _
  have hP1 := gammaShiftRatAtNeg1_pole_and_residue.1
  refine ⟨by rw [gammaShiftRatAtNeg2, RatMeromorphicElement.shiftByFunctionalEq_poleOrder, hP2, hP1], ?_⟩
  rw [gammaShiftRatAtNeg2, RatMeromorphicElement.residue_shiftByFunctionalEq (n := 0) _ _ _ _ _ _ _ _
    (by rw [hP2, hP1])]
  rw [Purelib.Algebra.FiniteSum.Prefix.sum_succ, Purelib.Algebra.FiniteSum.Prefix.sum_zero, Nat.sub_zero]
  have hF0 : gammaShiftRatAtNeg1.regular.coeff 0 = -1 := by
    have hRes := gammaShiftRatAtNeg1_pole_and_residue.2
    unfold RatMeromorphicElement.residue at hRes
    rw [hP1] at hRes
    exact hRes
  rw [hF0, invSRatAtNeg2, RatMeromorphicElement.ofAnalytic_regular, RatAnalyticElement.invLinearAt_coeff]
  decide +kernel

end

end Purelib.Examples.Calculus.Analytic.WorkedExamples
