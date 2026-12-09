module

import Purelib.Calculus.Analytic.ComplexVal
import Purelib.Calculus.Analytic.ComplexVal.CCL
import Purelib.Calculus.Analytic.Element
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.SharpTriangle
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Basic

/-!
# Regressions for sharp squared-norm bounds, `ComplexVal`, and `AnalyticElement`

Tests `SharpTriangle` inequalities, `ComplexVal` arithmetic, certified inversion and `ofCauchySeq`
limits, and `AnalyticElement` evaluation, algebraic closure, differentiation/antidifferentiation,
power-series inversion, geometric series, and algebraic `sqrtAt`.
-/

namespace TestPurelib.Calculus.Analytic.ComplexValAndElement

open Purelib.Calculus.Analytic
open Purelib.Calculus.Analytic.ComplexVal
open Purelib.Calculus.Analytic.AnalyticElement
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.Norm.SharpTriangle
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

/-- Sharp triangle inequality on concrete Gaussian rationals `(3 + 4i) + (5 + 12i) = 8 + 16i`:
`|u| = 5`, `|v| = 13`, and `normSq (u + v) = 320 ≤ 18² = 324`. -/
theorem regression_sharp_triangle_concrete :
    normSq ((⟨3, 4⟩ : Canonical) + ⟨5, 12⟩) ≤ (5 + 13 : Rational) ^ 2 :=
  normSq_add_le_sq (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- Reverse sharp triangle inequality on concrete Gaussian rationals:
`|(5 + 12i) - (3 + 4i)| ≥ 13 - 5 = 8`. -/
theorem regression_sharp_reverse_triangle :
    (13 - 5 : Rational) ^ 2 ≤ normSq ((⟨5, 12⟩ : Canonical) - ⟨3, 4⟩) :=
  normSq_sub_ge_sq (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- Power bound `normSq ((1 + i)^4) ≤ (2^4)^2`. -/
theorem regression_normSq_pow :
    normSq ((⟨1, 1⟩ : Canonical) ^ 4) ≤ ((2 : Rational) ^ 4) ^ 2 :=
  normSq_pow_le_sq (by decide +kernel : normSq (⟨1, 1⟩ : Canonical) ≤ (2 : Rational) ^ 2) 4

/-- `ComplexVal.inv` on `3 + 4i` with `δ = 5` satisfies `(3 + 4i) * (3 + 4i)⁻¹ ≈ 1`. -/
theorem regression_complexVal_inv :
    let x := ofGaussian (⟨3, 4⟩ : Canonical)
    let hGe : NormGe x 5 := (normGe_ofGaussian_iff ⟨3, 4⟩ (by decide +kernel)).mpr (by decide +kernel)
    Eqv (ComplexVal.mul x (ComplexVal.inv x 5 (by decide +kernel) hGe)) one := by
  intro x hGe
  exact mul_inv_eqv_one (by decide +kernel) hGe

/-- The value 3 + 4i retains both sharp modulus-five bounds for every finite prefix length. -/
theorem cursor_modulus_five (bits : Nat) :
    let x := ofGaussian (⟨3, 4⟩ : Canonical)
    NormLe (ofChannel x.toChannel bits) 5 ∧ NormGe (ofChannel x.toChannel bits) 5 :=
  ⟨(normLe_ofChannel_toChannel_iff _ _ _).mpr ((normLe_ofGaussian_iff _ (by decide)).mpr (by decide)),
    (normGe_ofChannel_toChannel_iff _ _ _).mpr ((normGe_ofGaussian_iff _ (by decide)).mpr (by decide))⟩

/-- `ofCauchySeq` of a constant sequence equals that constant. -/
theorem regression_ofCauchySeq_const :
    let c := ofGaussian (⟨2, -1⟩ : Canonical)
    Eqv (ofCauchySeq (fun _ => c) (fun _ _ => 0)
      (fun _ hEps _ _ _ _ =>
        normLe_mono (normLe_of_eqv (eqv_symm (sub_self_eqv_zero c)) normLe_zero) hEps.le)) c := by
  intro c
  apply ofCauchySeq_eqv_of_tail
  intro _ hEps
  exact ⟨0, fun _ _ => normLe_mono (normLe_of_eqv (eqv_symm (sub_self_eqv_zero c)) normLe_zero) hEps.le⟩

/-- Algebraic closure evaluation: `(1 + z)²` evaluated at `z = 1 + i` equals `3 + 4i`. -/
theorem regression_poly_square_eval :
    let lin := AnalyticElement.add (const 0 3 (by decide +kernel) one 1 normLe_one)
      (coordElem 0 3 (by decide +kernel))
      ((const_center _ _ _ _ _ _).trans (coordElem_center _ _ _).symm)
    let sq := AnalyticElement.mul lin lin rfl (5 / 2) (by decide +kernel)
      (by rw [add_radius, const_radius, coordElem_radius, Basic.min_eq_left (Basic.le_refl 3)]; decide +kernel)
      (by rw [add_radius, const_radius, coordElem_radius, Basic.min_eq_left (Basic.le_refl 3)]; decide +kernel)
    Eqv (AnalyticElement.evalG sq ⟨1, 1⟩ 2 (by decide +kernel)
          (by rw [mul_radius]; decide +kernel)
          (by rw [mul_center, add_center, const_center]; decide +kernel))
        (ofGaussian ⟨3, 4⟩) := by
  intro lin sq
  rw [evalG_eq_eval]
  have hb0 : NormLe (ComplexVal.sub (ofGaussian (⟨1, 1⟩ : Canonical)) (ofGaussian 0)) 2 :=
    normLe_of_eqv (ofGaussian_sub ⟨1, 1⟩ 0) ((normLe_ofGaussian_iff _ (by decide +kernel)).mpr (by decide +kernel))
  have hLinC : lin.center = 0 := by rw [add_center, const_center]
  have hLinR : lin.radius = 3 := by
    rw [add_radius, const_radius, coordElem_radius]
    exact Basic.min_eq_left (Basic.le_refl 3)
  have hMul := eval_mul lin lin rfl (5 / 2) (by decide +kernel)
    (by rw [hLinR]; decide +kernel) (by rw [hLinR]; decide +kernel)
    (ofGaussian ⟨1, 1⟩) 2 (by decide +kernel) (by decide +kernel) (by rw [hLinC]; exact hb0)
  have hAdd := eval_add (const 0 3 (by decide +kernel) one 1 normLe_one) (coordElem 0 3 (by decide +kernel))
    ((const_center _ _ _ _ _ _).trans (coordElem_center _ _ _).symm)
    (ofGaussian ⟨1, 1⟩) 2 (by decide +kernel) (by rw [hLinR]; decide +kernel)
    (by rw [hLinC]; exact hb0)
  have hC1 := eval_const 0 3 (by decide +kernel) one 1 normLe_one (ofGaussian ⟨1, 1⟩) 2
    (by decide +kernel) (by decide +kernel) hb0
  have hId := eval_coordElem 0 3 (by decide +kernel) (ofGaussian ⟨1, 1⟩) 2
    (by decide +kernel) (by decide +kernel) hb0
  have hLinVal : Eqv (AnalyticElement.eval lin (ofGaussian ⟨1, 1⟩) 2 (by decide +kernel)
      (by rw [hLinR]; decide +kernel) (by rw [hLinC]; exact hb0)) (ofGaussian ⟨2, 1⟩) :=
    eqv_trans hAdd (eqv_trans (add_congr hC1 hId)
      (eqv_trans (eqv_symm (ofGaussian_add 1 ⟨1, 1⟩))
        (by rw [show (1 : Canonical) + ⟨1, 1⟩ = ⟨2, 1⟩ by decide +kernel]; exact eqv_refl _)))
  have hSqVal : Eqv (ComplexVal.mul (ofGaussian ⟨2, 1⟩) (ofGaussian ⟨2, 1⟩)) (ofGaussian ⟨3, 4⟩) :=
    eqv_trans (eqv_symm (ofGaussian_mul ⟨2, 1⟩ ⟨2, 1⟩))
      (by rw [show (⟨2, 1⟩ : Canonical) * ⟨2, 1⟩ = ⟨3, 4⟩ by decide +kernel]; exact eqv_refl _)
  exact eqv_trans (eval_congr_point sq _ _ _ _ _ _ (eqv_refl _))
    (eqv_trans hMul (eqv_trans (mul_congr hLinVal hLinVal) hSqVal))

/-- Fundamental theorem of calculus for power series: `deriv (antideriv E 0) ≈ restrict E`. -/
theorem regression_deriv_antideriv :
    let E := geometric 0 1 (by decide +kernel)
    CoeffEqv (deriv (antideriv E zero 0 normLe_zero) (1 / 2) (by decide +kernel)
      (by rw [antideriv_radius, geometric_radius]; decide +kernel))
      (restrict E (1 / 2) (by decide +kernel) (by rw [geometric_radius]; decide +kernel)) := by
  intro E
  exact deriv_antideriv E zero 0 normLe_zero (1 / 2) (by decide +kernel)
    (by rw [geometric_radius]; decide +kernel)

/-- Order consistency of sharp modulus bounds: `NormGe x 5` and `NormLe x 6` imply `5 ≤ 6`. -/
theorem regression_le_of_normGe_normLe : (5 : Rational) ≤ 6 :=
  le_of_normGe_normLe
    (x := ofGaussian ⟨3, 4⟩)
    ((normGe_ofGaussian_iff ⟨3, 4⟩ (by decide +kernel)).mpr (by decide +kernel))
    ((normLe_ofGaussian_iff ⟨3, 4⟩ (by decide +kernel)).mpr (by decide +kernel))

/-- Power-series inversion: `E * inv E ≈ 1` for `E = geometric 0 1` (without redundant `R' < E.radius`). -/
theorem regression_element_inv :
    let E := geometric 0 1 (by decide +kernel)
    let hGe : NormGe (E.coeff 0) 1 := by
      rw [geometric_coeff]
      exact (normGe_ofGaussian_iff ⟨1 / (1 : Rational) ^ 0, 0⟩ (by decide +kernel)).mpr (by decide +kernel)
    let Einv := AnalyticElement.inv E 1 (by decide +kernel) hGe
    let hR'2 : (1 / 4 : Rational) < Einv.radius := by
      rw [inv_radius, geometric_radius, geometric_majorant]; decide +kernel
    CoeffEqv (AnalyticElement.mul E Einv (inv_center E 1 (by decide +kernel) hGe).symm
      (1 / 4) (by decide +kernel) (hR'2.trans_le (inv_radius_le E 1 (by decide +kernel) hGe)) hR'2)
      (const E.center (1 / 4) (by decide +kernel) one 1 normLe_one) := by
  intro E hGe Einv hR'2
  exact mul_inv_coeffEqv_one E 1 (by decide +kernel) hGe (1 / 4) (by decide +kernel) hR'2

/-- Algebraic `sqrtAt` squares to `coordElem` at `c = 2i = (1 + i)²`. -/
theorem regression_sqrtAt_sq :
    CoeffEqv (AnalyticElement.mul
      (sqrtAt ⟨0, 2⟩ ⟨1, 1⟩ 2 (by decide +kernel) (by decide +kernel))
      (sqrtAt ⟨0, 2⟩ ⟨1, 1⟩ 2 (by decide +kernel) (by decide +kernel))
      rfl 1 (by decide +kernel)
      (by rw [sqrtAt_radius]; decide +kernel)
      (by rw [sqrtAt_radius]; decide +kernel))
      (coordElem ⟨0, 2⟩ 1 (by decide +kernel)) :=
  sqrtAt_sq_coeffEqv ⟨0, 2⟩ ⟨1, 1⟩ (by decide +kernel) 2 (by decide +kernel) (by decide +kernel)
    1 (by decide +kernel) (by decide +kernel)

/-- Tier 1 → Tier 2 bridge: fast direct evaluation `evalRatG` agrees with `evalG E.toAnalytic`,
and a purely rational partial-sum lower bound lifts directly to `NormGe (evalG E.toAnalytic z) 1`. -/
theorem regression_rat_to_analytic_bridge :
    let E := RatAnalyticElement.geometric 0 2 (by decide +kernel)
    Eqv
      (E.evalRatG ⟨1 / 2, 0⟩ (1 / 2) (by decide +kernel)
        (by rw [RatAnalyticElement.geometric_radius]; decide +kernel)
        (by rw [RatAnalyticElement.geometric_center]; decide +kernel))
      (AnalyticElement.evalG E.toAnalytic ⟨1 / 2, 0⟩ (1 / 2) (by decide +kernel)
        (by rw [RatAnalyticElement.toAnalytic_radius, RatAnalyticElement.geometric_radius]; decide +kernel)
        (by rw [RatAnalyticElement.toAnalytic_center, RatAnalyticElement.geometric_center]; decide +kernel)) ∧
      NormGe
        (AnalyticElement.evalG E.toAnalytic ⟨1 / 2, 0⟩ (1 / 2) (by decide +kernel)
          (by rw [RatAnalyticElement.toAnalytic_radius, RatAnalyticElement.geometric_radius]; decide +kernel)
          (by rw [RatAnalyticElement.toAnalytic_center, RatAnalyticElement.geometric_center]; decide +kernel)) 1 := by
  intro E
  refine ⟨RatAnalyticElement.evalRatG_eqv_evalG E ⟨1 / 2, 0⟩ (1 / 2) (by decide +kernel)
    (by rw [RatAnalyticElement.geometric_radius]; decide +kernel)
    (by rw [RatAnalyticElement.geometric_center]; decide +kernel), ?_⟩
  have hPS2 : E.partialSumG ⟨1 / 2, 0⟩ 2 = ⟨5 / 4, 0⟩ := by
    unfold RatAnalyticElement.partialSumG
    rw [Purelib.Algebra.FiniteSum.Prefix.sum_succ, Purelib.Algebra.FiniteSum.Prefix.sum_succ,
      Purelib.Algebra.FiniteSum.Prefix.sum_zero, RatAnalyticElement.geometric_coeff,
      RatAnalyticElement.geometric_coeff, RatAnalyticElement.geometric_center]
    decide +kernel
  have hT2 : E.tailBound (1 / 2) 2 = 1 / 12 := by
    unfold RatAnalyticElement.tailBound
    rw [RatAnalyticElement.geometric_majorant, RatAnalyticElement.geometric_radius]
    decide +kernel
  exact RatAnalyticElement.normGe_evalG_of_partialSumG E ⟨1 / 2, 0⟩ (ρ := 1 / 2) (δ := 1) (s := 5 / 4)
    (by decide +kernel)
    (by rw [RatAnalyticElement.toAnalytic_radius, RatAnalyticElement.geometric_radius]; decide +kernel)
    (by rw [RatAnalyticElement.toAnalytic_center, RatAnalyticElement.geometric_center]; decide +kernel)
    (by decide +kernel) 2
    (by rw [hT2]; decide +kernel)
    (by rw [hPS2]; decide +kernel)

end TestPurelib.Calculus.Analytic.ComplexValAndElement
