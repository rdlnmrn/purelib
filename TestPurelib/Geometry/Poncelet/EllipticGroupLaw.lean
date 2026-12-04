module

import Purelib.Algebra.Field.Finite.Seven
import Purelib.Algebra.Field.Finite.Thirteen
import Purelib.Curves.Elliptic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Regressions for 3-parameter Weierstrass elliptic curves, division polynomials, and Cayley–Hankel

Tests:
- abelian group laws (`add_assoc`, `add_comm`, `add_neg_cancel`, `nsmul`) and curve scaling
  (`Point.scale_add`) over `ℚ`;
- unconditional `nsmul_eq_zero_iff_divPoly_eq_zero` for orders `n = 0, 3, 5` and minimal-period
  divisibility `Point.nsmul_eq_zero_iff_dvd_of_minimal`;
- finite `mod t^{2n}` Hensel square-root congruence `henselSqrtPoly_sq_mod` and Cayley–Hankel
  determinant equivalence `nsmul_eq_zero_iff_cayleyDet_eq_zero` over `ℚ`, `𝔽₇`, and `𝔽₁₃`.
-/

namespace TestPurelib.Geometry.Poncelet.EllipticGroupLaw

open Purelib.Algebra.Field.Finite
open Purelib.Curves.Elliptic
open Purelib.Data.Rat.Fraction (Rational)

/-- `(2 : Rational) ≠ 0`. -/
theorem twoNeQ : (2 : Rational) ≠ 0 := by decide +kernel
/-- `(2 : 𝔽₁₃) ≠ 0`. -/
theorem twoNeF13 : (2 : Thirteen.Element) ≠ 0 := by decide +kernel

/-- Smooth 3-parameter rational Weierstrass curve `E : y² = x³ + (53/4) x² + 50 x + 625/16`
(from the non-closing circle pair `(25, 4, 1)`). -/
def testCurveQ : WeierstrassCurve Rational :=
  ⟨53 / 4, 50, 625 / 16, by decide +kernel⟩

/-- Point `P₁ = (0, 25/4)` on `testCurveQ`. -/
def pt1 : Point testCurveQ := Point.affine 0 (25 / 4) (by decide +kernel)
/-- Point `P₂ = 2 • P₁` on `testCurveQ`. -/
def pt2 : Point testCurveQ := Point.add pt1 pt1
/-- Point `P₃ = 3 • P₁` on `testCurveQ`. -/
def pt3 : Point testCurveQ := Point.add pt2 pt1

/-- Normalized pencil coefficients `(a₁, a₂, a₃)` for the Euler `(25, 64/25, 3)` pair over `ℚ`. -/
def eulerA1Q : Rational := 33 / 4
/-- Second normalized Euler pencil coefficient `a₂`. -/
def eulerA2Q : Rational := 1089 / 64
/-- Third normalized Euler pencil coefficient `a₃`. -/
def eulerA3Q : Rational := 625 / 64

/-- Smoothness of the Euler `(25, 64/25, 3)` pencil curve over `ℚ`. -/
theorem eulerSmoothQ : cubicDisc eulerA2Q (eulerA1Q * eulerA3Q) (eulerA3Q ^ 2) ≠ 0 := by
  decide +kernel

/-- Intrinsic pencil elliptic curve for the Euler `(25, 64/25, 3)` pair over `ℚ`. -/
def eulerCurveQ : WeierstrassCurve Rational :=
  ⟨eulerA2Q, eulerA1Q * eulerA3Q, eulerA3Q ^ 2, eulerSmoothQ⟩

/-- Base point `P₃ = (0, a₃)` of order 3 on `eulerCurveQ`. -/
def eulerPtQ : Point eulerCurveQ :=
  Point.affine 0 eulerA3Q (by unfold eulerCurveQ WeierstrassCurve.evalCubic; ring1)

/-- Associativity, commutativity, and inverse cancellation on `testCurveQ`, plus curve-scaling
isomorphism by `u = 3`. -/
theorem regression_group_law_and_scaling :
    Point.add (Point.add pt1 pt2) pt3 = Point.add pt1 (Point.add pt2 pt3) ∧
    Point.add pt1 pt2 = Point.add pt2 pt1 ∧
    Point.add pt3 pt3.neg = .zero ∧
    Point.scale (3 : Rational) (by decide +kernel) (Point.add pt1 pt2) =
      Point.add (Point.scale (3 : Rational) (by decide +kernel) pt1)
        (Point.scale (3 : Rational) (by decide +kernel) pt2) := by
  exact ⟨Point.add_assoc twoNeQ pt1 pt2 pt3, Point.add_comm pt1 pt2,
    Point.add_neg_cancel pt3, Point.scale_add (3 : Rational) (by decide +kernel) pt1 pt2⟩

/-- Exact torsion, division polynomial, Cayley–Hankel determinant, and `mod t^8` Hensel
square-root congruence on the Euler `(25, 64/25, 3)` pencil curve over `ℚ`. -/
theorem regression_divPoly_and_cayley_Q :
    Point.nsmul 3 eulerPtQ = .zero ∧
    divPoly eulerCurveQ eulerPtQ 3 = 0 ∧
    cayleyDet eulerA1Q eulerA2Q eulerA3Q 3 = 0 ∧
    cayleyDet eulerA1Q eulerA2Q eulerA3Q 4 ≠ 0 ∧
    (∀ k, k < 8 → polyCoeff (polySub (polyMul (henselSqrtPoly eulerA1Q eulerA2Q eulerA3Q 8)
      (henselSqrtPoly eulerA1Q eulerA2Q eulerA3Q 8)) [1, eulerA1Q, eulerA2Q, eulerA3Q]) k = 0) := by
  have hDiv3 : divPoly eulerCurveQ eulerPtQ 3 = 0 := by decide +kernel
  have hTor3 : Point.nsmul 3 eulerPtQ = .zero :=
    (nsmul_eq_zero_iff_divPoly_eq_zero twoNeQ eulerPtQ 3).mpr hDiv3
  have hCay3 : cayleyDet eulerA1Q eulerA2Q eulerA3Q 3 = 0 :=
    (nsmul_eq_zero_iff_cayleyDet_eq_zero twoNeQ eulerSmoothQ (by omega0)).mp hTor3
  have hCay4 : cayleyDet eulerA1Q eulerA2Q eulerA3Q 4 ≠ 0 := by decide +kernel
  have hHensel : ∀ k, k < 8 → polyCoeff (polySub (polyMul (henselSqrtPoly eulerA1Q eulerA2Q eulerA3Q 8)
      (henselSqrtPoly eulerA1Q eulerA2Q eulerA3Q 8)) [1, eulerA1Q, eulerA2Q, eulerA3Q]) k = 0 :=
    henselSqrtPoly_sq_mod twoNeQ eulerA1Q eulerA2Q eulerA3Q 8
  exact ⟨hTor3, hDiv3, hCay3, hCay4, hHensel⟩

/-- Exact torsion, division polynomial, and Cayley–Hankel agreement over `𝔽₁₃` at order `n = 5`
(from confocal `(1, 3, 2)` over `𝔽₁₃`, where `r₁ = 3, r₂ = 12`, `a₁ = 12, a₂ = 4, a₃ = 9`). -/
theorem regression_f13_order_five :
    let a1 : Thirteen.Element := 12
    let a2 : Thirteen.Element := 4
    let a3 : Thirteen.Element := 9
    let hSm : cubicDisc a2 (a1 * a3) (a3 ^ 2) ≠ 0 := by decide +kernel
    let E : WeierstrassCurve Thirteen.Element := ⟨a2, a1 * a3, a3 ^ 2, hSm⟩
    let P : Point E := Point.affine 0 a3 (by decide +kernel)
    Point.nsmul 5 P = .zero ∧
    Point.nsmul 3 P ≠ .zero ∧
    Point.nsmul 4 P ≠ .zero ∧
    divPoly E P 5 = 0 ∧
    cayleyDet a1 a2 a3 5 = 0 ∧
    cayleyDet a1 a2 a3 3 ≠ 0 ∧
    cayleyDet a1 a2 a3 4 ≠ 0 := by
  intro a1 a2 a3 hSm E P
  have hDiv5 : divPoly E P 5 = 0 := by decide +kernel
  have hTor5 : Point.nsmul 5 P = .zero :=
    (nsmul_eq_zero_iff_divPoly_eq_zero twoNeF13 P 5).mpr hDiv5
  have hCay5 : cayleyDet a1 a2 a3 5 = 0 :=
    (nsmul_eq_zero_iff_cayleyDet_eq_zero twoNeF13 hSm (by omega0)).mp hTor5
  refine ⟨hTor5, ?_, ?_, hDiv5, hCay5, by decide +kernel, by decide +kernel⟩
  · intro h3
    exact (by decide +kernel : divPoly E P 3 ≠ 0)
      ((nsmul_eq_zero_iff_divPoly_eq_zero twoNeF13 P 3).mp h3)
  · intro h4
    exact (by decide +kernel : divPoly E P 4 ≠ 0)
      ((nsmul_eq_zero_iff_divPoly_eq_zero twoNeF13 P 4).mp h4)

/-- Unconditional `n = 0` division-polynomial equivalence and divisibility characterization
`n • P = 𝒪 ↔ 3 ∣ n` on the Euler curve. -/
theorem regression_divPoly_zero_and_period_dvd :
    divPoly eulerCurveQ eulerPtQ 0 = 0 ∧
    (∀ n : Nat, Point.nsmul n eulerPtQ = .zero ↔ 3 ∣ n) := by
  have hDiv3 : divPoly eulerCurveQ eulerPtQ 3 = 0 := by decide +kernel
  have hTor3 : Point.nsmul 3 eulerPtQ = .zero :=
    (nsmul_eq_zero_iff_divPoly_eq_zero twoNeQ eulerPtQ 3).mpr hDiv3
  have hMin : ∀ k, 1 ≤ k → k < 3 → Point.nsmul k eulerPtQ ≠ .zero := by
    intro k hk1 hk3 hZ
    have hD := (nsmul_eq_zero_iff_divPoly_eq_zero twoNeQ eulerPtQ k).mp hZ
    by_cases hk1Eq : k = 1
    · subst hk1Eq; exact (by decide +kernel : divPoly eulerCurveQ eulerPtQ 1 ≠ 0) hD
    · have hk2Eq : k = 2 := by omega0
      subst hk2Eq; exact (by decide +kernel : divPoly eulerCurveQ eulerPtQ 2 ≠ 0) hD
  exact ⟨(nsmul_eq_zero_iff_divPoly_eq_zero twoNeQ eulerPtQ 0).mp rfl,
    Point.nsmul_eq_zero_iff_dvd_of_minimal twoNeQ (by omega0) hTor3 hMin⟩

/-- Closed-form Cayley determinant formulas `cayleyDet_three` and `cayleyDet_four` over `ℚ`. -/
theorem regression_cayley_closed_forms (a1 a2 a3 : Rational) :
    cayleyDet a1 a2 a3 3 = (4 * a2 - a1 ^ 2) / 8 ∧
    cayleyDet a1 a2 a3 4 = (8 * a3 - 4 * a1 * a2 + a1 ^ 3) / 16 :=
  ⟨cayleyDet_three twoNeQ a1 a2 a3, cayleyDet_four twoNeQ a1 a2 a3⟩

/-- Concrete `𝔽₇` verification of `cayleyDet_three` and `cayleyDet_four`. -/
theorem regression_f7_cayley_closed_forms :
    let a1 : Seven.Element := 3
    let a2 : Seven.Element := 5
    let a3 : Seven.Element := 2
    cayleyDet a1 a2 a3 3 = (4 * a2 - a1 ^ 2) / 8 ∧
    cayleyDet a1 a2 a3 4 = (8 * a3 - 4 * a1 * a2 + a1 ^ 3) / 16 := by
  decide +kernel

end TestPurelib.Geometry.Poncelet.EllipticGroupLaw
