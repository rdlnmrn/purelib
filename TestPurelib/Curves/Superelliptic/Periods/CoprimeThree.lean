module

import Purelib.Curves.Superelliptic.Periods
import Purelib.Curves.Superelliptic.Topology.RiemannHurwitz
import Purelib.Data.Vector.Basic
import Purelib.LinearAlgebra.Gaussian.QuadraticForm
import Purelib.Riemann.Periods.PeriodMatrix
import TestPurelib.Curves.Superelliptic.Inputs

/-!
# Acceptance regressions for three-sheet coprime superelliptic periods

Exercises the uniform curve-only entry point `Curve.preparePeriods` across
`y³ = x^n - 1` for degrees `n ∈ {1, 2, 4, 5}` (genera `0, 1, 3, 4`, covering
both coprime residue classes modulo 3), checking dimensions, genus, Riemann–
Hurwitz Euler characteristic, bilinear relation, normalized period symmetry,
and strict positivity on mixed denominator-family vectors (`y` and `y²`).
-/

namespace TestPurelib.Curves.Superelliptic.Periods.CoprimeThree

open Purelib.Approximation.Matrix (sampleMatrix)
open Purelib.Curves.Superelliptic
open Purelib.Data.Vector.Basic (vectorOfFn)
open Purelib.LinearAlgebra.Gaussian.QuadraticForm
  (NonzeroVector RationalVector imaginaryQuadraticForm)
open Purelib.Riemann.Periods.PeriodMatrix
  (MatrixEquivalent matrixMul normalize transpose)
open TestPurelib.Curves.Superelliptic.Inputs
  (linearCurve quadraticCurve quarticCurve quinticCurve)

/-- Uniform curve-only period package for `y³ = x - 1` (degree 1, genus 0). -/
private def linearPeriods : SuperellipticPeriods linearCurve.toCurve :=
  linearCurve.toCurve.preparePeriods

/-- Uniform curve-only period package for `y³ = x² - 1` (degree 2, genus 1). -/
private def quadraticPeriods : SuperellipticPeriods quadraticCurve.toCurve :=
  quadraticCurve.toCurve.preparePeriods

/-- Uniform curve-only period package for `y³ = x⁴ - 1` (degree 4, genus 3). -/
private def quarticPeriods : SuperellipticPeriods quarticCurve.toCurve :=
  quarticCurve.toCurve.preparePeriods

/-- Uniform curve-only period package for `y³ = x⁵ - 1` (degree 5, genus 4). -/
private def quinticPeriods : SuperellipticPeriods quinticCurve.toCurve :=
  quinticCurve.toCurve.preparePeriods

/-- Exact differential dimensions, genera, and residue classes modulo 3 across degrees `1, 2, 4, 5`. -/
private theorem dimensions_and_residues :
    linearCurve.toCurve.differentialDimension = 0 ∧
      linearCurve.polynomial.natDegree % 3 = 1 ∧
      quadraticCurve.toCurve.differentialDimension = 1 ∧
      quadraticCurve.polynomial.natDegree % 3 = 2 ∧
      quarticCurve.toCurve.differentialDimension = 3 ∧
      quarticCurve.polynomial.natDegree % 3 = 1 ∧
      quinticCurve.toCurve.differentialDimension = 4 ∧
      quinticCurve.polynomial.natDegree % 3 = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- Exact Riemann–Hurwitz Euler characteristics (`2, 0, -4, -6`) for degrees `1, 2, 4, 5`. -/
private theorem riemannHurwitz_eulerCharacteristics :
    linearCurve.toCurve.sewnBranchedCover.eulerCharacteristic = 2 ∧
      quadraticCurve.toCurve.sewnBranchedCover.eulerCharacteristic = 0 ∧
      quarticCurve.toCurve.sewnBranchedCover.eulerCharacteristic = -4 ∧
      quinticCurve.toCurve.sewnBranchedCover.eulerCharacteristic = -6 := by
  have hLin : linearCurve.toCurve.genusCertificate.genus = 0 := by
    rw [← linearCurve.toCurve.differentialDimension_eq_genus]; decide
  have hQuad : quadraticCurve.toCurve.genusCertificate.genus = 1 := by
    rw [← quadraticCurve.toCurve.differentialDimension_eq_genus]; decide
  have hQuar : quarticCurve.toCurve.genusCertificate.genus = 3 := by
    rw [← quarticCurve.toCurve.differentialDimension_eq_genus]; decide
  have hQuin : quinticCurve.toCurve.genusCertificate.genus = 4 := by
    rw [← quinticCurve.toCurve.differentialDimension_eq_genus]; decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [linearCurve.toCurve.sewnBranchedCover_eulerCharacteristic, hLin]; decide
  · rw [quadraticCurve.toCurve.sewnBranchedCover_eulerCharacteristic, hQuad]; decide
  · rw [quarticCurve.toCurve.sewnBranchedCover_eulerCharacteristic, hQuar]; decide
  · rw [quinticCurve.toCurve.sewnBranchedCover_eulerCharacteristic, hQuin]; decide

/-- All four prepared period packages satisfy `Ω = A⁻¹ B`. -/
private theorem omega_equations :
    linearPeriods.omega = normalize linearPeriods.aMatrix linearPeriods.bMatrix linearPeriods.aInverse ∧
      quadraticPeriods.omega = normalize quadraticPeriods.aMatrix quadraticPeriods.bMatrix quadraticPeriods.aInverse ∧
      quarticPeriods.omega = normalize quarticPeriods.aMatrix quarticPeriods.bMatrix quarticPeriods.aInverse ∧
      quinticPeriods.omega = normalize quinticPeriods.aMatrix quinticPeriods.bMatrix quinticPeriods.aInverse :=
  ⟨linearPeriods.omega_eq, quadraticPeriods.omega_eq, quarticPeriods.omega_eq, quinticPeriods.omega_eq⟩

/-- First Riemann bilinear relation `A Bᵀ = B Aᵀ` for all four coprime degrees. -/
private def bilinear_relations :
    MatrixEquivalent (matrixMul linearPeriods.aMatrix (transpose linearPeriods.bMatrix))
        (matrixMul linearPeriods.bMatrix (transpose linearPeriods.aMatrix)) ×
      MatrixEquivalent (matrixMul quadraticPeriods.aMatrix (transpose quadraticPeriods.bMatrix))
        (matrixMul quadraticPeriods.bMatrix (transpose quadraticPeriods.aMatrix)) ×
      MatrixEquivalent (matrixMul quarticPeriods.aMatrix (transpose quarticPeriods.bMatrix))
        (matrixMul quarticPeriods.bMatrix (transpose quarticPeriods.aMatrix)) ×
      MatrixEquivalent (matrixMul quinticPeriods.aMatrix (transpose quinticPeriods.bMatrix))
        (matrixMul quinticPeriods.bMatrix (transpose quinticPeriods.aMatrix)) :=
  ⟨linearPeriods.periodRelation, quadraticPeriods.periodRelation,
    quarticPeriods.periodRelation, quinticPeriods.periodRelation⟩

/-- Normalized period matrix symmetry `Ω = Ωᵀ` for all four coprime degrees. -/
private def symmetries :
    MatrixEquivalent linearPeriods.omega (transpose linearPeriods.omega) ×
      MatrixEquivalent quadraticPeriods.omega (transpose quadraticPeriods.omega) ×
      MatrixEquivalent quarticPeriods.omega (transpose quarticPeriods.omega) ×
      MatrixEquivalent quinticPeriods.omega (transpose quinticPeriods.omega) :=
  ⟨linearPeriods.symmetry, quadraticPeriods.symmetry,
    quarticPeriods.symmetry, quinticPeriods.symmetry⟩

/-- Mixed-family rational vector on the quartic curve with nonzero entries in both `y` and `y²` families. -/
private def quarticMixedVector : RationalVector quarticCurve.toCurve.differentialDimension :=
  vectorOfFn (fun _ => 1)

/-- The quartic mixed-family vector is nonzero in the first (`y`) differential family. -/
private def quarticMixedNonzero : NonzeroVector quarticMixedVector where
  index := ⟨0, by decide⟩
  coefficient_nonzero := by decide

/-- Mixed-family rational vector on the quintic curve with nonzero entries in both `y` and `y²` families. -/
private def quinticMixedVector : RationalVector quinticCurve.toCurve.differentialDimension :=
  vectorOfFn (fun _ => 1)

/-- The quintic mixed-family vector is nonzero in the mixed (`y²`) differential family. -/
private def quinticMixedNonzero : NonzeroVector quinticMixedVector where
  index := ⟨3, by decide⟩
  coefficient_nonzero := by decide

/-- Strict positivity of `Im(Ω)` holds on paid synchronized samples for mixed-family vectors on
both `y³ = x⁴ - 1` (residue 1 mod 3) and `y³ = x⁵ - 1` (residue 2 mod 3), as well as any nonzero
vector on `y³ = x² - 1` and vacuously on `y³ = x - 1`. -/
private theorem strict_positivity_all_four
    (quadVec : RationalVector quadraticCurve.toCurve.differentialDimension)
    (quadNz : NonzeroVector quadVec)
    (linVec : RationalVector linearCurve.toCurve.differentialDimension)
    (linNz : NonzeroVector linVec)
    (index : Nat)
    (paidQuad : quadraticPeriods.rawEnergy.threshold ≤ quadraticPeriods.scalarFloor.threshold + index)
    (paidQuar : quarticPeriods.rawEnergy.threshold ≤ quarticPeriods.scalarFloor.threshold + index)
    (paidQuin : quinticPeriods.rawEnergy.threshold ≤ quinticPeriods.scalarFloor.threshold + index) :
    0 < imaginaryQuadraticForm linVec (sampleMatrix linearPeriods.synchronized.values index) ∧
      0 < imaginaryQuadraticForm quadVec (sampleMatrix quadraticPeriods.synchronized.values index) ∧
      0 < imaginaryQuadraticForm quarticMixedVector (sampleMatrix quarticPeriods.synchronized.values index) ∧
      0 < imaginaryQuadraticForm quinticMixedVector (sampleMatrix quinticPeriods.synchronized.values index) :=
  ⟨linearPeriods.zero_dim_positive_sample (by decide) linVec linNz index,
    quadraticPeriods.synchronized_imaginaryQuadraticForm_pos quadVec quadNz index paidQuad,
    quarticPeriods.synchronized_imaginaryQuadraticForm_pos quarticMixedVector quarticMixedNonzero index paidQuar,
    quinticPeriods.synchronized_imaginaryQuadraticForm_pos quinticMixedVector quinticMixedNonzero index paidQuin⟩

end TestPurelib.Curves.Superelliptic.Periods.CoprimeThree
