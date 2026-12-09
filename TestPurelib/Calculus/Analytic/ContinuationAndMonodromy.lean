module

import Purelib.Examples.Calculus.Analytic.WorkedExamples
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Basic

/-!
# Regressions for continuation chains, permanence, functional-equation shifts, and monodromy

Tests `ContinuationChain` operations, uniqueness along matching routes, permanence of algebraic
relations, contractible-loop discrete homotopy (`ChainHomotopy` + `monodromy_contractible_loop`),
nontrivial monodromy obstruction on `WorkedExamples.sqrtMonodromyLoop`, and Gamma-style
functional-equation residue propagation.
-/

namespace TestPurelib.Calculus.Analytic.ContinuationAndMonodromy

open Purelib.Calculus.Analytic
open Purelib.Calculus.Analytic.ComplexVal
open Purelib.Calculus.Analytic.AnalyticElement
open Purelib.Examples.Calculus.Analytic.WorkedExamples

/-- Uniqueness of analytic continuation along a matching route using `MatchingRoute.refl`. -/
theorem regression_continuation_unique_self :
    CoeffEqv geomAtNegOne geomAtNegOne :=
  continuation_unique (MatchingRoute.refl geomContinuationChain) (coeffEqv_refl geomAtZero)

/-- Reversing a 2-step continuation chain returns a chain of identical length (`2`). -/
theorem regression_chain_reverse_length :
    let C : ContinuationChain geomAtZero geomAtNegOne :=
      .step geomOverlap01 (.step geomOverlap12 (.single geomAtNegOne))
    C.reverse.length = 2 := by
  intro C
  rw [ContinuationChain.length_reverse, ContinuationChain.length_step,
    ContinuationChain.length_step, ContinuationChain.length_single]

/-- Concrete contractible 2-step recentering loop `E0 → recenter E0 (1/2) → E0` with an explicit
`ChainHomotopy` witness to `.single E0`, verifying `monodromy_contractible_loop`. -/
theorem regression_contractible_recenter_loop :
    let E0 := geometric 0 2 (by decide +kernel)
    CoeffEqv E0 E0 := by
  intro E0
  let E1 := recenter E0 ⟨1 / 2, 0⟩ (1 / 2) (by decide +kernel)
    (by rw [geometric_radius]; decide +kernel)
    (by rw [geometric_center]; decide +kernel)
  let o01 : DiskOverlap E0 E1 :=
    DiskOverlap.ofRecenter E0 ⟨1 / 2, 0⟩ (1 / 2) (by decide +kernel)
      (by rw [geometric_radius]; decide +kernel)
      (by rw [geometric_center]; decide +kernel)
  let loop : ContinuationChain E0 E0 := .step o01 (.step o01.symm (.single E0))
  let t : TripleOverlap E0 E1 E0 :=
    ⟨⟨1 / 2, 0⟩, 1 / 2, 0, 1 / 2, 1 / 2,
      ⟨by decide +kernel, by decide +kernel,
        by rw [geometric_center]; decide +kernel,
        by rw [geometric_radius]; decide +kernel⟩,
      ⟨by decide +kernel, by decide +kernel,
        by rw [recenter_center]; decide +kernel,
        by rw [recenter_radius, geometric_radius]; decide +kernel⟩,
      ⟨by decide +kernel, by decide +kernel,
        by rw [geometric_center]; decide +kernel,
        by rw [geometric_radius]; decide +kernel⟩⟩
  let oSelf : DiskOverlap E0 E0 := DiskOverlap.ofCoeffEqv (coeffEqv_refl E0)
  let hCollapse : ChainHomotopy loop (.step oSelf (.single E0)) :=
    .collapse ⟨rfl, t, ⟨1 / 2, t.sub1⟩, ⟨1 / 2, t.sub3⟩⟩ .single
  let hSelf : ChainHomotopy (.step oSelf (.single E0)) (.single E0) :=
    .collapseSelf rfl .single
  let hHom : ChainHomotopy loop (.single E0) :=
    ChainHomotopy.transSameStart hCollapse hSelf
  exact monodromy_contractible_loop loop hHom

/-- Direct continuation of `1 / (1 - z)` past `|z| = 1` evaluates to `1 / 2` at `z = -1` and
preserves `(1 - z) f(z) = 1`. -/
theorem regression_geom_continuation_and_permanence :
    Eqv (AnalyticElement.evalG geomAtNegOne (-1) 0 (by decide +kernel)
          (by rw [geomAtNegOne_radius]; decide +kernel)
          (by rw [geomAtNegOne_center]; decide +kernel)) (ofRat (1 / 2)) ∧
      (oneMinusZRelation.residual geomAtNegOne 1 (by decide +kernel)
        (by rw [geomAtNegOne_radius]; decide +kernel)).AllZero :=
  ⟨geomContinuation_eval_negOne,
    geomContinuation_permanence 1 (by decide +kernel) (by rw [geomAtNegOne_radius]; decide +kernel)⟩

/-- Purely algebraic 8-disk `√z` monodromy loop: exact negation `sqrtE8 ≈ -sqrtE0`, certified
non-contractibility `IsEmpty (ChainHomotopy sqrtMonodromyLoop (.single sqrtE0))`, permanence of
`f(z)² = z`, and 16-disk double-loop return to `sqrtE0`. -/
theorem regression_sqrt_monodromy_obstruction_and_double_loop :
    CoeffEqv sqrtE8 (AnalyticElement.neg sqrtE0) ∧
      IsEmpty (ChainHomotopy sqrtMonodromyLoop (.single sqrtE0)) ∧
      (squareEqCoordRelation.residual sqrtE8 (1 / 2) (by decide +kernel)
        (by rw [sqrtE8_radius]; decide +kernel)).AllZero ∧
      sqrtDoubleLoop.length = 16 :=
  ⟨sqrtE8_coeffEqv_neg_sqrtE0, sqrtMonodromy_not_contractible,
    sqrtMonodromy_permanence (1 / 2) (by decide +kernel) (by rw [sqrtE8_radius]; decide +kernel),
    sqrtDoubleLoop_length⟩

/-- Gamma-style functional-equation shift `f(s) = f(s + 1) / s` creates exact simple poles at
`s = 0, -1, -2` with exact residues `1, -1, 1 / 2` (both in Tier 1 literal `=` in `ℚ(i)` and
in Tier 2 `ComplexVal.Eqv`). -/
theorem regression_gamma_shift_residues :
    (gammaShiftRatAt0.poleOrder = 1 ∧ gammaShiftRatAt0.residue = 1) ∧
      (gammaShiftRatAtNeg1.poleOrder = 1 ∧ gammaShiftRatAtNeg1.residue = -1) ∧
      (gammaShiftRatAtNeg2.poleOrder = 1 ∧ gammaShiftRatAtNeg2.residue = ⟨1 / 2, 0⟩) ∧
      (gammaShiftAt0.poleOrder = 1 ∧ Eqv gammaShiftAt0.residue one) ∧
      (gammaShiftAtNeg1.poleOrder = 1 ∧ Eqv gammaShiftAtNeg1.residue (ofGaussian (-1))) ∧
      (gammaShiftAtNeg2.poleOrder = 1 ∧ Eqv gammaShiftAtNeg2.residue (ofRat (1 / 2))) :=
  ⟨gammaShiftRatAt0_pole_and_residue, gammaShiftRatAtNeg1_pole_and_residue,
    gammaShiftRatAtNeg2_pole_and_residue, gammaShiftAt0_pole_and_residue,
    gammaShiftAtNeg1_pole_and_residue, gammaShiftAtNeg2_pole_and_residue⟩

/-- Arbitrary-order functional-equation residue formula on a double pole (`1/s * (1/(s+1))`
shifted by `1` to `(1/s)²`, `poleOrder = 2`, exact residue `0`). -/
theorem regression_double_pole_shift_residue :
    let G := MeromorphicElement.simplePole 0 2 (by decide +kernel) one 1 normLe_one
    let F := MeromorphicElement.simplePole 1 2 (by decide +kernel) one 1 normLe_one
    let S := shiftByFunctionalEq 1 G F
      (by rw [MeromorphicElement.simplePole_center, MeromorphicElement.simplePole_center]; decide +kernel)
      1 (by decide +kernel)
      (by rw [MeromorphicElement.simplePole_radius]; decide +kernel)
      (by rw [MeromorphicElement.simplePole_radius]; decide +kernel)
    Eqv S.residue zero := by
  intro G F S
  have hRes := residue_shiftByFunctionalEq 1 G F
    (by rw [MeromorphicElement.simplePole_center, MeromorphicElement.simplePole_center]; decide +kernel)
    1 (by decide +kernel)
    (by rw [MeromorphicElement.simplePole_radius]; decide +kernel)
    (by rw [MeromorphicElement.simplePole_radius]; decide +kernel)
    (n := 1) (by rw [MeromorphicElement.simplePole_poleOrder, MeromorphicElement.simplePole_poleOrder])
  have hZero : Eqv (prefixSum (fun j => ComplexVal.mul (G.regular.coeff j) (F.regular.coeff (1 - j))) 2) zero := by
    change Eqv (ComplexVal.add (ComplexVal.add zero
      (ComplexVal.mul (G.regular.coeff 0) (F.regular.coeff 1)))
      (ComplexVal.mul (G.regular.coeff 1) (F.regular.coeff 0))) zero
    rw [MeromorphicElement.simplePole_regular, MeromorphicElement.simplePole_regular,
      const_coeff_zero, const_coeff_zero, const_coeff_succ, const_coeff_succ]
    exact eqv_trans (add_congr (eqv_trans (zero_add _) (ComplexVal.mul_zero one))
      (ComplexVal.zero_mul one)) (ComplexVal.add_zero zero)
  exact eqv_trans hRes hZero

/-- General path-homotopy obstruction: `sqrtMonodromyLoop` and `sqrtDoubleLoop` start from the
same germ `sqrtE0` but reach inequivalent terminal germs (`sqrtE8` vs `sqrtE0`), so they are
not discretely homotopic. -/
theorem regression_not_homotopic_of_terminal_ne :
    IsEmpty (ChainHomotopy sqrtMonodromyLoop sqrtDoubleLoop) :=
  not_homotopic_of_terminal_ne sqrtMonodromyLoop sqrtDoubleLoop
    (coeffEqv_refl sqrtE0) sqrtMonodromy_nontrivial

end TestPurelib.Calculus.Analytic.ContinuationAndMonodromy
