module

import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Field
import Purelib.Examples.Geometry.Poncelet.WorkedExamples

/-!
# Regressions for quadrance-only bicentric polygons (Euler/Fuss), confocal billiards, and extensions

Covers:
- quadrance-only Euler (`n = 3`) and Fuss (`n = 4, 5, 6`) bicentric polygon criteria (additional
  families and negative refutations beyond `WorkedExamples`);
- confocal elliptic billiard Wildberger cross-multiplied equal-spread reflection, unconditional
  elliptic-caustic period-4 closure, Cayley field-embedding invariance, and minimal-period
  divisibility.
-/

namespace TestPurelib.Geometry.Poncelet.BicentricAndBilliards

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Poncelet
open Purelib.Examples.Geometry.Poncelet.WorkedExamples

/-- Euler (`n = 3`) bicentric circle criterion verified on `(9, 16/9, 1)` and refuted on
`(25, 4, 1)`. -/
theorem regression_euler_bicentric :
    let C2 := outerCircle (9 : Rational) (by decide +kernel)
    let D2 := innerCircle (16 / 9 : Rational) (by decide +kernel) 1
    let hSm2 : PencilSmooth C2 D2 := by unfold PencilSmooth; decide +kernel
    let C3 := outerCircle (25 : Rational) (by decide +kernel)
    let D3 := innerCircle (4 : Rational) (by decide +kernel) 1
    let hSm3 : PencilSmooth C3 D3 := by unfold PencilSmooth; decide +kernel
    ponceletDivPoly C2 D2 hSm2 3 = 0 ∧
    ponceletDivPoly C3 D3 hSm3 3 ≠ 0 := by
  intro C2 D2 hSm2 C3 D3 hSm3
  refine ⟨(euler_bicentric_divPoly_iff hSm2).mpr (by decide +kernel), ?_⟩
  intro h0
  exact (by decide +kernel : ((25 : Rational) - 1 ^ 2) ^ 2 ≠ 4 * 25 * 4)
    ((euler_bicentric_divPoly_iff hSm3).mp h0)

/-- Fuss `n = 4` verified on a second circle family `(9, 16/5, 1)`, plus explicit vanishing of
`fuss5Poly` and `fuss6Factor` on `(24, 25/24, 3)` and `(6, 25/12, 1)`. -/
theorem regression_fuss_4_5_6 :
    let C4b := outerCircle (9 : Rational) (by decide +kernel)
    let D4b := innerCircle (16 / 5 : Rational) (by decide +kernel) 1
    let hSm4b : PencilSmooth C4b D4b := by unfold PencilSmooth; decide +kernel
    ponceletDivPoly C4b D4b hSm4b 4 = 0 ∧
    fuss5Poly (24 : Rational) (25 / 24) (3 ^ 2) = 0 ∧
    fuss6Factor (6 : Rational) (25 / 12) (1 ^ 2) = 0 := by
  intro C4b D4b hSm4b
  exact ⟨(fuss4_bicentric_divPoly_iff twoNeQ hSm4b).mpr (by decide +kernel),
    by decide +kernel, by decide +kernel⟩

/-- Confocal elliptic billiard reflection satisfies Wildberger's cross-multiplied equal-spread law
on `billiard4FlagY` at `(0, 1)`. -/
theorem regression_billiard_equal_spread :
    let qY := billiard4FlagY
    let qY' := qY.sigma2 twoNeQ
    let nY := confocalNormal (4 : Rational) 1 0 1
    (qY.line.coords.t * nY.1 + qY.line.coords.r * nY.2) ^ 2 *
        (qY'.line.coords.t ^ 2 + qY'.line.coords.r ^ 2) =
      (qY'.line.coords.t * nY.1 + qY'.line.coords.r * nY.2) ^ 2 *
        (qY.line.coords.t ^ 2 + qY.line.coords.r ^ 2) := by
  intro qY qY' nY
  have hEq := confocal_reflection_spread_eq_cross twoNeQ (a := (4 : Rational)) (b := 1)
    (lam := 4 / 5) (ha := by decide +kernel) (hb := by decide +kernel)
    (hal := by decide +kernel) (hbl := by decide +kernel) qY (by decide +kernel)
  have hx : qY.point.coords.t / qY.point.coords.s = 0 := by decide +kernel
  have hy : qY.point.coords.r / qY.point.coords.s = 1 := by decide +kernel
  rw [hx, hy] at hEq
  exact hEq

/-- Confocal period-3 (`(72, 45, 40)`), period-4 (`(6, 3, 2)` and `(4, 1, 4/5)` via
`confocal_billiard_four_elliptic_caustic`), Cayley field-embedding invariance over `ℚ(√2)`, and
minimal-period divisibility `n` closes iff `3 ∣ n` on the Euler pair. -/
theorem regression_billiard_periods_and_quadratic_ext :
    let C3 := confocalOuter (72 : Rational) 45 (by decide +kernel) (by decide +kernel)
    let D3 := confocalInner (72 : Rational) 45 40 (by decide +kernel) (by decide +kernel)
    let hSm3 : PencilSmooth C3 D3 := by unfold PencilSmooth; decide +kernel
    let C4 := confocalOuter (6 : Rational) 3 (by decide +kernel) (by decide +kernel)
    let D4 := confocalInner (6 : Rational) 3 2 (by decide +kernel) (by decide +kernel)
    let hSm4 : PencilSmooth C4 D4 := by unfold PencilSmooth; decide +kernel
    ponceletDivPoly C3 D3 hSm3 3 = 0 ∧
    ponceletDivPoly C4 D4 hSm4 4 = 0 ∧
    (billiard4FlagY.iterateStep twoNeQ 4).Eq billiard4FlagY ∧
    ponceletCayleyDet (euler3Outer.map quadSqrt2Embed) (euler3Inner.map quadSqrt2Embed) 3 = 0 ∧
    (∀ n : Nat, (euler3Flag2.iterateStep twoNeQ n).Eq euler3Flag2 ↔ 3 ∣ n) := by
  intro C3 D3 hSm3 C4 D4 hSm4
  have hMin3 : ∀ k, 1 ≤ k → k < 3 → ¬ (euler3Flag1.iterateStep twoNeQ k).Eq euler3Flag1 := by
    intro k hk1 hk3 hC
    cases k with
    | zero => exact Nat.not_succ_le_zero 0 hk1
    | succ k' =>
      cases k' with
      | zero =>
          exact ponceletDivPoly_one_ne_zero twoNeQ euler3Outer euler3Inner euler3Smooth
            ((poncelet_closure_iff_divPoly twoNeQ euler3Smooth euler3Flag1 1).mp hC)
      | succ k'' =>
        cases k'' with
        | zero =>
            exact ponceletDivPoly_two_ne_zero twoNeQ euler3Outer euler3Inner euler3Smooth
              ((poncelet_closure_iff_divPoly twoNeQ euler3Smooth euler3Flag1 2).mp hC)
        | succ n =>
            exact False.elim (Nat.not_lt_of_ge
              (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n)))) hk3)
  refine ⟨(confocal_billiard_three_iff hSm3).mpr (by decide +kernel),
    (confocal_billiard_four_iff twoNeQ hSm4).mpr (by decide +kernel),
    confocal_billiard_four_elliptic_caustic twoNeQ billiard4Smooth (by decide +kernel) billiard4FlagY,
    by rw [ponceletCayleyDet_map, euler3_criteria.2]; rfl,
    poncelet_closure_iff_dvd_of_minimal twoNeQ euler3Smooth euler3Flag2 (by decide)
      (euler3_universal_porism euler3Flag1) hMin3⟩

end TestPurelib.Geometry.Poncelet.BicentricAndBilliards
