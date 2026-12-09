module

import Purelib.Curves.Superelliptic.Periods
import Purelib.Curves.Superelliptic.Periods.Hyperelliptic
import Purelib.Curves.Superelliptic.Topology.RiemannHurwitz
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Nat.Positive
import Purelib.Data.Vector.Basic
import Purelib.LinearAlgebra.Gaussian.QuadraticForm
import Purelib.Polynomial.Power.Gaussian
import Purelib.Polynomial.Power.Gaussian.Bezout
import Purelib.Polynomial.Power.Gaussian.Squarefree
import Purelib.Riemann.Periods.PeriodMatrix
import TestPurelib.Curves.Superelliptic.Infinity.ClosedCubic.Fixture
import TestPurelib.Curves.Superelliptic.Inputs

/-!
# Acceptance regressions for general superelliptic covers and `m = 2` hyperelliptic recovery

Exercises the uniform curve-only entry point `Curve.preparePeriods` across:
- `m = 3, deg = 3` (`d = 3`, genus 1, non-coprime with 3 infinity components),
- `m = 4, deg = 3` (`d = 1`, genus 3, coprime 4-sheet cover),
- `m = 4, deg = 2` (`d = 2`, genus 1, composite `m` with `1 < d < m`),
- `m = 4, deg = 1` (`d = 1`, genus 0, 4-sheet linear cover),
- `m = 2, deg = 2` (`d = 2`, genus 0, higher-degree genus-0 double cover),
- `m = 2, deg = 3` (`d = 1`, genus 1, odd hyperelliptic cover),
plus `HyperellipticCurve.compareSuperellipticAndHyperelliptic` recovery against
the untouched `PeriodTheorem.riemann_period_theorem` on odd and even genera `0, 1, 2`.
-/

namespace TestPurelib.Curves.Superelliptic.Periods.GeneralCovers

open Purelib.Approximation.Matrix (sampleMatrix)
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Superelliptic
open Purelib.Data
open Purelib.Data.Vector.Basic (vectorOfFn)
open Purelib.LinearAlgebra.Gaussian.QuadraticForm
  (NonzeroVector RationalVector imaginaryQuadraticForm)
open Purelib.Polynomial
open Purelib.Riemann.Periods.PeriodMatrix
  (MatrixEquivalent ScaledInverseCertificate TailSynchronizedReading matrixMul normalize transpose)
open TestPurelib.Curves.Superelliptic.Infinity.ClosedCubic (cubicInput cubicDegree)
open TestPurelib.Curves.Superelliptic.Inputs
  (linearDoubleCurve quarticDoubleCurve quinticCurve)

/-- Build the squarefree superelliptic curve `y^sheets = x^degree - 1` for `sheets ≥ 2` and `degree ≥ 1`. -/
private def mkPowerCurve (sheets : Nat) (hSheets : 2 ≤ sheets)
    (degree : Nat.Positive.RootDegree) : Curve sheets where
  polynomial := Power.Gaussian.rootPolynomial 1 degree
  nonzero := Power.Gaussian.Bezout.polynomial_nonzero 1 degree
  squarefree := Power.Gaussian.Squarefree.squarefree
    (by decide : (1 : Gaussian.Basic.Canonical) ≠ 0) degree
  degreeShape :=
    { degreePositive := by
        rw [Power.Gaussian.rootPolynomial_degree]
        exact degree.positive
      sheetsAtLeastTwo := hSheets }

/-- `y⁴ = x³ - 1`: `m = 4, deg = 3, d = 1`, genus 3. -/
private def fourSheetCubic : Curve 4 := mkPowerCurve 4 (by decide) ⟨3, by decide⟩

/-- `y⁴ = x² - 1`: `m = 4, deg = 2, d = 2` (`1 < d < m`), genus 1. -/
private def fourSheetQuadratic : Curve 4 := mkPowerCurve 4 (by decide) ⟨2, by decide⟩

/-- `y⁴ = x - 1`: `m = 4, deg = 1, d = 1`, genus 0. -/
private def fourSheetLinear : Curve 4 := mkPowerCurve 4 (by decide) ⟨1, by decide⟩

/-- `y² = x² - 1`: `m = 2, deg = 2, d = 2`, higher-degree genus 0. -/
private def twoSheetQuadratic : Curve 2 := mkPowerCurve 2 (by decide) ⟨2, by decide⟩

/-- `y² = x³ - 1`: `m = 2, deg = 3, d = 1`, genus 1 odd hyperelliptic curve. -/
private def twoSheetCubic : Curve 2 := mkPowerCurve 2 (by decide) ⟨3, by decide⟩

/-- `y² = x³ - 1` typed as a `HyperellipticCurve 1` (odd degree). -/
private def cubicHyperelliptic : HyperellipticCurve 1 where
  polynomial := twoSheetCubic.polynomial
  nonzero := twoSheetCubic.nonzero
  squarefree := twoSheetCubic.squarefree
  degreeShape := .odd (by decide)

/-- `y² = x⁵ - 1` typed as a `HyperellipticCurve 2` (odd degree). -/
private def quinticHyperelliptic : HyperellipticCurve 2 where
  polynomial := quinticCurve.polynomial
  nonzero := quinticCurve.nonzero
  squarefree := quinticCurve.squarefree
  degreeShape := .odd (by decide)

/-- Uniform curve-only periods for every general cover fixture. -/
private def cubic3Periods : SuperellipticPeriods cubicInput := cubicInput.preparePeriods
private def fourSheetCubicPeriods : SuperellipticPeriods fourSheetCubic := fourSheetCubic.preparePeriods
private def fourSheetQuadraticPeriods : SuperellipticPeriods fourSheetQuadratic := fourSheetQuadratic.preparePeriods
private def fourSheetLinearPeriods : SuperellipticPeriods fourSheetLinear := fourSheetLinear.preparePeriods
private def twoSheetQuadraticPeriods : SuperellipticPeriods twoSheetQuadratic := twoSheetQuadratic.preparePeriods
private def twoSheetCubicPeriods : SuperellipticPeriods twoSheetCubic := twoSheetCubic.preparePeriods

/-- Exact ramification divisors `gcd(m, deg(f))` and differential dimensions across all six general covers. -/
private theorem general_ramification_and_dimensions :
    cubicInput.ramificationDivisor = 3 ∧
      cubicInput.differentialDimension = 1 ∧
      fourSheetCubic.ramificationDivisor = 1 ∧
      fourSheetCubic.differentialDimension = 3 ∧
      fourSheetQuadratic.ramificationDivisor = 2 ∧
      fourSheetQuadratic.differentialDimension = 1 ∧
      fourSheetLinear.ramificationDivisor = 1 ∧
      fourSheetLinear.differentialDimension = 0 ∧
      twoSheetQuadratic.ramificationDivisor = 2 ∧
      twoSheetQuadratic.differentialDimension = 0 ∧
      twoSheetCubic.ramificationDivisor = 1 ∧
      twoSheetCubic.differentialDimension = 1 := by
  have hCubicDiv : cubicInput.ramificationDivisor = 3 := by
    change (Nat.GCD.Extended.compute 3 cubicInput.polynomial.natDegree).gcd = 3
    rw [cubicDegree]
    decide
  have hCubicDim : cubicInput.differentialDimension = 1 := by
    rw [cubicInput.differentialDimension_eq_genus, cubicInput.genusCertificate_genus,
      cubicDegree, hCubicDiv]
  exact ⟨hCubicDiv, hCubicDim, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Exact Riemann–Hurwitz Euler characteristics across non-coprime, composite-`m`, and `m = 2` covers. -/
private theorem general_eulerCharacteristics :
    cubicInput.sewnBranchedCover.eulerCharacteristic = 0 ∧
      fourSheetCubic.sewnBranchedCover.eulerCharacteristic = -4 ∧
      fourSheetQuadratic.sewnBranchedCover.eulerCharacteristic = 0 ∧
      fourSheetLinear.sewnBranchedCover.eulerCharacteristic = 2 ∧
      twoSheetQuadratic.sewnBranchedCover.eulerCharacteristic = 2 ∧
      twoSheetCubic.sewnBranchedCover.eulerCharacteristic = 0 := by
  have hDims := general_ramification_and_dimensions
  have hG1 : cubicInput.genusCertificate.genus = 1 :=
    cubicInput.differentialDimension_eq_genus.symm.trans hDims.2.1
  have hG2 : fourSheetCubic.genusCertificate.genus = 3 :=
    fourSheetCubic.differentialDimension_eq_genus.symm.trans hDims.2.2.2.1
  have hG3 : fourSheetQuadratic.genusCertificate.genus = 1 :=
    fourSheetQuadratic.differentialDimension_eq_genus.symm.trans hDims.2.2.2.2.2.1
  have hG4 : fourSheetLinear.genusCertificate.genus = 0 :=
    fourSheetLinear.differentialDimension_eq_genus.symm.trans hDims.2.2.2.2.2.2.2.1
  have hG5 : twoSheetQuadratic.genusCertificate.genus = 0 :=
    twoSheetQuadratic.differentialDimension_eq_genus.symm.trans hDims.2.2.2.2.2.2.2.2.2.1
  have hG6 : twoSheetCubic.genusCertificate.genus = 1 :=
    twoSheetCubic.differentialDimension_eq_genus.symm.trans hDims.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [cubicInput.sewnBranchedCover_eulerCharacteristic, hG1]; decide
  · rw [fourSheetCubic.sewnBranchedCover_eulerCharacteristic, hG2]; decide
  · rw [fourSheetQuadratic.sewnBranchedCover_eulerCharacteristic, hG3]; decide
  · rw [fourSheetLinear.sewnBranchedCover_eulerCharacteristic, hG4]; decide
  · rw [twoSheetQuadratic.sewnBranchedCover_eulerCharacteristic, hG5]; decide
  · rw [twoSheetCubic.sewnBranchedCover_eulerCharacteristic, hG6]; decide

/-- Normalized period matrix defining equations `Ω = A⁻¹ B` across the general covers. -/
private theorem general_omega_equations :
    cubic3Periods.omega = normalize cubic3Periods.aMatrix cubic3Periods.bMatrix cubic3Periods.aInverse ∧
      fourSheetCubicPeriods.omega =
        normalize fourSheetCubicPeriods.aMatrix fourSheetCubicPeriods.bMatrix fourSheetCubicPeriods.aInverse ∧
      fourSheetQuadraticPeriods.omega =
        normalize fourSheetQuadraticPeriods.aMatrix fourSheetQuadraticPeriods.bMatrix
          fourSheetQuadraticPeriods.aInverse :=
  ⟨cubic3Periods.omega_eq, fourSheetCubicPeriods.omega_eq, fourSheetQuadraticPeriods.omega_eq⟩

/-- Normalized period matrix symmetry and first bilinear relation across all six general covers. -/
private def general_symmetry_and_relation :
    MatrixEquivalent cubic3Periods.omega (transpose cubic3Periods.omega) ×
      MatrixEquivalent fourSheetCubicPeriods.omega (transpose fourSheetCubicPeriods.omega) ×
      MatrixEquivalent fourSheetQuadraticPeriods.omega (transpose fourSheetQuadraticPeriods.omega) ×
      MatrixEquivalent fourSheetLinearPeriods.omega (transpose fourSheetLinearPeriods.omega) ×
      MatrixEquivalent twoSheetQuadraticPeriods.omega (transpose twoSheetQuadraticPeriods.omega) ×
      MatrixEquivalent twoSheetCubicPeriods.omega (transpose twoSheetCubicPeriods.omega) ×
      MatrixEquivalent (matrixMul fourSheetQuadraticPeriods.aMatrix (transpose fourSheetQuadraticPeriods.bMatrix))
        (matrixMul fourSheetQuadraticPeriods.bMatrix (transpose fourSheetQuadraticPeriods.aMatrix)) :=
  ⟨cubic3Periods.symmetry, fourSheetCubicPeriods.symmetry, fourSheetQuadraticPeriods.symmetry,
    fourSheetLinearPeriods.symmetry, twoSheetQuadraticPeriods.symmetry, twoSheetCubicPeriods.symmetry,
    fourSheetQuadraticPeriods.periodRelation⟩

/-- Strict positivity of `Im(Ω)` for `m = 4, deg = 2` (`1 < d < m`), `m = 4, deg = 3`, `m = 3, deg = 3`,
and `m = 2, deg = 3` on unit nonzero vectors at paid synchronized stages. -/
private theorem general_strict_positivity (index : Nat)
    (paidC3 : cubic3Periods.rawEnergy.threshold ≤ cubic3Periods.scalarFloor.threshold + index)
    (paidF43 : fourSheetCubicPeriods.rawEnergy.threshold ≤ fourSheetCubicPeriods.scalarFloor.threshold + index)
    (paidF42 : fourSheetQuadraticPeriods.rawEnergy.threshold ≤ fourSheetQuadraticPeriods.scalarFloor.threshold + index)
    (paidT23 : twoSheetCubicPeriods.rawEnergy.threshold ≤ twoSheetCubicPeriods.scalarFloor.threshold + index) :
    let vC3 : RationalVector cubicInput.differentialDimension := vectorOfFn (fun _ => 1)
    let vF43 : RationalVector fourSheetCubic.differentialDimension := vectorOfFn (fun _ => 1)
    let vF42 : RationalVector fourSheetQuadratic.differentialDimension := vectorOfFn (fun _ => 1)
    let vT23 : RationalVector twoSheetCubic.differentialDimension := vectorOfFn (fun _ => 1)
    0 < imaginaryQuadraticForm vC3 (sampleMatrix cubic3Periods.synchronized.values index) ∧
      0 < imaginaryQuadraticForm vF43 (sampleMatrix fourSheetCubicPeriods.synchronized.values index) ∧
      0 < imaginaryQuadraticForm vF42 (sampleMatrix fourSheetQuadraticPeriods.synchronized.values index) ∧
      0 < imaginaryQuadraticForm vT23 (sampleMatrix twoSheetCubicPeriods.synchronized.values index) := by
  have hDims := general_ramification_and_dimensions
  have hC3Pos : 0 < cubicInput.differentialDimension := by
    rw [hDims.2.1]; decide
  let vC3 : RationalVector cubicInput.differentialDimension := vectorOfFn (fun _ => 1)
  let nzC3 : NonzeroVector vC3 := ⟨⟨0, hC3Pos⟩, by
    change (vectorOfFn (fun _ : Fin cubicInput.differentialDimension => (1 : Rat.Fraction.Rational)))
      ⟨0, hC3Pos⟩ ≠ 0
    rw [Vector.Basic.vectorOfFn_apply]
    decide⟩
  let vF43 : RationalVector fourSheetCubic.differentialDimension := vectorOfFn (fun _ => 1)
  let nzF43 : NonzeroVector vF43 := ⟨⟨0, by decide⟩, by decide⟩
  let vF42 : RationalVector fourSheetQuadratic.differentialDimension := vectorOfFn (fun _ => 1)
  let nzF42 : NonzeroVector vF42 := ⟨⟨0, by decide⟩, by decide⟩
  let vT23 : RationalVector twoSheetCubic.differentialDimension := vectorOfFn (fun _ => 1)
  let nzT23 : NonzeroVector vT23 := ⟨⟨0, by decide⟩, by decide⟩
  exact ⟨cubic3Periods.synchronized_imaginaryQuadraticForm_pos vC3 nzC3 index paidC3,
    fourSheetCubicPeriods.synchronized_imaginaryQuadraticForm_pos vF43 nzF43 index paidF43,
    fourSheetQuadraticPeriods.synchronized_imaginaryQuadraticForm_pos vF42 nzF42 index paidF42,
    twoSheetCubicPeriods.synchronized_imaginaryQuadraticForm_pos vT23 nzT23 index paidT23⟩

/-- Joint `m = 2` hyperelliptic recovery across genus 0 (odd), genus 1 (odd & even), and genus 2 (odd). -/
private def hyperellipticRecovery :
    HyperellipticPeriodComparison linearDoubleCurve ×
      HyperellipticPeriodComparison cubicHyperelliptic ×
      HyperellipticPeriodComparison quarticDoubleCurve ×
      HyperellipticPeriodComparison quinticHyperelliptic :=
  ⟨HyperellipticCurve.compareSuperellipticAndHyperelliptic linearDoubleCurve,
    HyperellipticCurve.compareSuperellipticAndHyperelliptic cubicHyperelliptic,
    HyperellipticCurve.compareSuperellipticAndHyperelliptic quarticDoubleCurve,
    HyperellipticCurve.compareSuperellipticAndHyperelliptic quinticHyperelliptic⟩

/-- Exact dimension, genus, and Euler agreement between `Curve.preparePeriods` and
`PeriodTheorem.riemann_period_theorem` for odd and even hyperelliptic curves of genera `0, 1, 2`. -/
private theorem hyperelliptic_recovery_agreement :
    linearDoubleCurve.differentialDimension = 0 ∧
      cubicHyperelliptic.differentialDimension = 1 ∧
      quarticDoubleCurve.differentialDimension = 1 ∧
      quinticHyperelliptic.differentialDimension = 2 ∧
      linearDoubleCurve.sewnBranchedCover.eulerCharacteristic =
        linearDoubleCurve.cellModel.eulerCharacteristic ∧
      cubicHyperelliptic.sewnBranchedCover.eulerCharacteristic =
        cubicHyperelliptic.cellModel.eulerCharacteristic ∧
      quarticDoubleCurve.sewnBranchedCover.eulerCharacteristic =
        quarticDoubleCurve.cellModel.eulerCharacteristic ∧
      quinticHyperelliptic.sewnBranchedCover.eulerCharacteristic =
        quinticHyperelliptic.cellModel.eulerCharacteristic :=
  ⟨hyperellipticRecovery.1.dimension_eq,
    hyperellipticRecovery.2.1.dimension_eq,
    hyperellipticRecovery.2.2.1.dimension_eq,
    hyperellipticRecovery.2.2.2.dimension_eq,
    hyperellipticRecovery.1.euler_eq,
    hyperellipticRecovery.2.1.euler_eq,
    hyperellipticRecovery.2.2.1.euler_eq,
    hyperellipticRecovery.2.2.2.euler_eq⟩

/-- Exercise the strengthened `SuperellipticPeriods` operational links (`A Ω ≈ B`, `Ω ≈ synchronized`,
and quantitative finite positive reading) on a non-coprime higher-degree curve. -/
private def fourSheetCubic_strengthened_links
    (v : RationalVector fourSheetCubic.differentialDimension) (nz : NonzeroVector v)
    (eps : Rat.Fraction.Rational) (hEps : 0 < eps) :
    MatrixEquivalent (matrixMul fourSheetCubicPeriods.aMatrix fourSheetCubicPeriods.omega)
        fourSheetCubicPeriods.bMatrix ×
      MatrixEquivalent fourSheetCubicPeriods.omega
        (ScaledInverseCertificate.geometricNamedMatrix fourSheetCubicPeriods.synchronized.values) ×
      TailSynchronizedReading fourSheetCubicPeriods.synchronized.values v eps :=
  ⟨fourSheetCubicPeriods.aMatrix_mul_omega_equivalent_bMatrix,
    fourSheetCubicPeriods.omega_equivalent_synchronized,
    fourSheetCubicPeriods.prepareReading v nz eps hEps⟩

end TestPurelib.Curves.Superelliptic.Periods.GeneralCovers
