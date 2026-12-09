module

import Purelib.Calculus.Analytic.ComplexVal
import Purelib.Calculus.Analytic.Element
import Purelib.Calculus.Analytic.Identity
import Purelib.Calculus.Analytic.Meromorphic
import Purelib.Calculus.Analytic.Recenter
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Basic

/-!
# Regressions for constructive recentering, Identity Theorem, and `MeromorphicElement`

Tests Taylor recentering (`recenter_same_center`, `recenter_recenter`), the constructive Identity
Theorem (`allZero_of_vanishesOnRealSegment`), and meromorphic elements (`simplePole`, `shiftPole`,
`trimPole`, `deriv`, `inv`).
-/

namespace TestPurelib.Calculus.Analytic.IdentityAndMeromorphic

open Purelib.Calculus.Analytic
open Purelib.Calculus.Analytic.ComplexVal
open Purelib.Calculus.Analytic.AnalyticElement
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

/-- Recentering an element at its own center with ANY padded distance bound `δ = 1 / 2` preserves
all Taylor coefficients. -/
theorem regression_recenter_same_center :
    let E := geometric 0 2 (by decide +kernel)
    CoeffEqv (recenter E E.center (1 / 2) (by decide +kernel)
      (by rw [geometric_radius]; decide +kernel)
      (by rw [geometric_center]; decide +kernel)) E := by
  intro E
  exact recenter_same_center E (1 / 2) (by decide +kernel)
    (by rw [geometric_radius]; decide +kernel) _

/-- Double recentering `0 → 1/2 → 1` of `geometric 0 2` agrees coefficientwise with direct
recentering `0 → 1` (without passing redundant sum bounds). -/
theorem regression_recenter_transitivity :
    let E := geometric 0 2 (by decide +kernel)
    let R1 := recenter E ⟨1 / 2, 0⟩ (1 / 2) (by decide +kernel)
      (by rw [geometric_radius]; decide +kernel)
      (by rw [geometric_center]; decide +kernel)
    let R12 := recenter R1 1 (1 / 2) (by decide +kernel)
      (by rw [recenter_radius, geometric_radius]; decide +kernel)
      (by rw [recenter_center]; decide +kernel)
    let R2 := recenter E 1 ((1 / 2 : Rational) + 1 / 2) (by decide +kernel)
      (by rw [geometric_radius]; decide +kernel)
      (by rw [geometric_center]; decide +kernel)
    CoeffEqv R12 R2 := by
  intro E R1 R12 R2
  exact recenter_recenter E
    ⟨1 / 2, 0⟩ (1 / 2) (by decide +kernel)
    (by rw [geometric_radius]; decide +kernel)
    (by rw [geometric_center]; decide +kernel)
    1 (1 / 2) (by decide +kernel)
    (by rw [recenter_radius, geometric_radius]; decide +kernel)
    (by rw [recenter_center]; decide +kernel)

/-- Round-trip recentering `0 → 1/2 → 0` recovers the original Taylor expansion identically. -/
theorem regression_recenter_roundtrip :
    let E := geometric 0 2 (by decide +kernel)
    let R1 := recenter E ⟨1 / 2, 0⟩ (1 / 2) (by decide +kernel)
      (by rw [geometric_radius]; decide +kernel)
      (by rw [geometric_center]; decide +kernel)
    CoeffEqv (recenter R1 E.center (1 / 2) (by decide +kernel)
      (by rw [recenter_radius, geometric_radius]; decide +kernel)
      (by rw [recenter_center, geometric_center]; decide +kernel)) E := by
  intro E R1
  exact recenter_roundtrip E ⟨1 / 2, 0⟩ (1 / 2) (by decide +kernel)
    (by rw [geometric_radius]; decide +kernel)
    (by rw [geometric_center]; decide +kernel)
    (1 / 2) (by decide +kernel)
    (by rw [recenter_radius, geometric_radius]; decide +kernel)
    (by rw [recenter_center, geometric_center]; decide +kernel)

/-- Constructive 1D Real-Segment Identity Theorem: `sub E E` vanishes on the 1D real interval
`(1/2, 3/4]`, so every Taylor coefficient is equivalent to zero. -/
theorem regression_identity_1d_real_segment :
    let E := geometric 0 2 (by decide +kernel)
    let Z := AnalyticElement.sub E E rfl
    Z.AllZero := by
  intro E Z
  have hSub : SubdiskIn Z ⟨1 / 2, 0⟩ (1 / 2) (1 / 4) :=
    ⟨by decide +kernel, by decide +kernel,
      by rw [sub_center, geometric_center]; decide +kernel,
      by rw [sub_radius, geometric_radius, Basic.min_eq_left (Basic.le_refl 2)]; decide +kernel⟩
  apply allZero_of_vanishesOnRealSegment Z ⟨1 / 2, 0⟩ (1 / 2) (1 / 4) hSub
  intro t _ _ ρ hρ0 hρLt hb
  rw [evalG_eq_eval]
  have hEv := eval_sub E E rfl (ofGaussian ((⟨1 / 2, 0⟩ : Canonical) + (⟨t, 0⟩ : Canonical))) ρ hρ0 hρLt
    (normLe_of_eqv (ofGaussian_sub _ Z.center) ((normLe_ofGaussian_iff _ hρ0).mpr hb))
  exact eqv_trans hEv (sub_self_eqv_zero _)

/-- `shiftPole` followed by `trimPole` preserves all Laurent coefficients (`LaurentEqv`). -/
theorem regression_meromorphic_shift_and_trim :
    let M := MeromorphicElement.simplePole 0 2 (by decide +kernel) (ofRat 3) 3
      ((normLe_ofGaussian_iff ⟨3, 0⟩ (by decide +kernel)).mpr (by decide +kernel))
    let M1 := M.shiftPole 1
    have hPos : 0 < M1.poleOrder := by
      rw [MeromorphicElement.shiftPole_poleOrder]; exact Nat.succ_pos _
    have hZero : Eqv (M1.regular.coeff 0) zero := by
      rw [MeromorphicElement.shiftPole_regular, mulPowShift_coeff]; exact eqv_refl zero
    MeromorphicElement.LaurentEqv (M1.trimPole hPos hZero) M := by
  intro M M1 hPos hZero
  exact MeromorphicElement.laurentEqv_trans
    (MeromorphicElement.laurentEqv_trimPole M1 hPos hZero)
    (MeromorphicElement.laurentEqv_shiftPole M 1)

/-- Derivative of any meromorphic element has exact residue `0`. -/
theorem regression_meromorphic_deriv_residue_zero :
    let M := MeromorphicElement.simplePole ⟨1, -1⟩ 3 (by decide +kernel) (ofGaussian ⟨2, 5⟩) 6
      ((normLe_ofGaussian_iff ⟨2, 5⟩ (by decide +kernel)).mpr (by decide +kernel))
    Eqv (M.deriv 1 (by decide +kernel)
      (by rw [MeromorphicElement.simplePole_radius]; decide +kernel)).residue zero := by
  intro M
  exact MeromorphicElement.residue_deriv_eqv_zero M 1 (by decide +kernel)
    (by rw [MeromorphicElement.simplePole_radius]; decide +kernel)

/-- Meromorphic inversion of `simplePole 0 2 one` (`1/z`) produces an element whose product with
`simplePole 0 2 one` evaluates to `1` on the punctured disk. -/
theorem regression_meromorphic_inv :
    let M := MeromorphicElement.simplePole 0 2 (by decide +kernel) one 1 normLe_one
    have hGe : NormGe (M.regular.coeff 0) 1 := by
      rw [MeromorphicElement.simplePole_regular, const_coeff_zero]; exact normGe_one
    let Minv := M.inv 0 (fun _ h => (Nat.not_lt_zero _ h).elim) 1 (by decide +kernel) hGe
    Eqv (ComplexVal.mul
          (M.evalG ⟨1 / 2, 0⟩ (1 / 2) (by decide +kernel)
            (by rw [MeromorphicElement.simplePole_center]; decide +kernel)
            (1 / 2) (by decide +kernel)
            (by rw [MeromorphicElement.simplePole_radius]; decide +kernel)
            (by rw [MeromorphicElement.simplePole_center]; decide +kernel))
          (Minv.evalG ⟨1 / 2, 0⟩ (1 / 2) (by decide +kernel)
            (by rw [MeromorphicElement.inv_center, MeromorphicElement.simplePole_center]; decide +kernel)
            (1 / 2) (by decide +kernel)
            (by rw [MeromorphicElement.inv_radius, MeromorphicElement.simplePole_radius,
              MeromorphicElement.simplePole_regular, const_majorant]; decide +kernel)
            (by rw [MeromorphicElement.inv_center, MeromorphicElement.simplePole_center]; decide +kernel)))
        one := by
  intro M hGe Minv
  rw [MeromorphicElement.evalG_eq_eval, MeromorphicElement.evalG_eq_eval]
  exact MeromorphicElement.eval_mul_inv M 0 (fun _ h => (Nat.not_lt_zero _ h).elim)
    1 (by decide +kernel) hGe (ofGaussian ⟨1 / 2, 0⟩)
    (1 / 2) (by decide +kernel)
    (normGe_of_eqv (ofGaussian_sub ⟨1 / 2, 0⟩ M.center)
      ((normGe_ofGaussian_iff _ (by decide +kernel)).mpr
        (by rw [MeromorphicElement.simplePole_center]; decide +kernel)))
    (1 / 2) (by decide +kernel)
    (by rw [MeromorphicElement.inv_radius, MeromorphicElement.simplePole_radius,
      MeromorphicElement.simplePole_regular, const_majorant]; decide +kernel)
    (normLe_of_eqv (ofGaussian_sub ⟨1 / 2, 0⟩ M.center)
      ((normLe_ofGaussian_iff _ (by decide +kernel)).mpr
        (by rw [MeromorphicElement.simplePole_center]; decide +kernel)))

end TestPurelib.Calculus.Analytic.IdentityAndMeromorphic
