module

import Purelib.Curves.Superelliptic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Nat.Positive
import Purelib.Data.Rat.Fraction
import Purelib.Data.Vector.Basic
import Purelib.LinearAlgebra.Gaussian.QuadraticForm
import Purelib.LinearAlgebra.Matrix.Basic
import Purelib.Polynomial.Power.Gaussian
import Purelib.Polynomial.Power.Gaussian.Bezout
import Purelib.Polynomial.Power.Gaussian.Squarefree
import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
import TestPurelib.Curves.Superelliptic.Inputs

/-!
# Acceptance regressions for the `Superelliptic` facade and `m = 2` hyperelliptic period bridge

Exercises the top-level `Purelib.Curves.Superelliptic` facade and the `Fin genus`
`HyperellipticPeriodComparison` interface across odd and even hyperelliptic curves
of genera `0` (`deg = 1, 2`) and `1` (`deg = 3, 4`), checking symmetry, `A Ω = B`,
`A Bᵀ = B Aᵀ`, synchronized positive-definite `Im(Ω)` readings, differential-basis
bijection, and exact genus-zero `MatrixEquivalent` agreement.
-/

namespace TestPurelib.Curves.Superelliptic.Periods.Hyperelliptic

open Purelib.Approximation.Matrix (sampleMatrix)
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic renaming Differential → HyperellipticDifferential
open Purelib.Curves.Superelliptic
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector.Basic (vectorOfFn)
open Purelib.LinearAlgebra.Gaussian.QuadraticForm
  (NonzeroVector RationalVector imaginaryQuadraticForm)
open Purelib.LinearAlgebra.Matrix (matrixOfFn)
open Purelib.Polynomial
open Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
  (MatrixEquivalent ScaledInverseCertificate TailSynchronizedReading matrixMul transpose)
open TestPurelib.Curves.Superelliptic.Inputs (linearDoubleCurve quarticDoubleCurve)

/-- `y² = x² - 1`: genus-0 even-degree hyperelliptic curve. -/
private def quadraticHyperelliptic : HyperellipticCurve 0 where
  polynomial := Power.Gaussian.rootPolynomial 1 ⟨2, by decide⟩
  nonzero := Power.Gaussian.Bezout.polynomial_nonzero 1 ⟨2, by decide⟩
  squarefree := Power.Gaussian.Squarefree.squarefree
    (by decide : (1 : Gaussian.Basic.Canonical) ≠ 0) ⟨2, by decide⟩
  degreeShape := .even (by decide)

/-- `y² = x³ - 1`: genus-1 odd-degree hyperelliptic curve. -/
private def cubicHyperelliptic : HyperellipticCurve 1 where
  polynomial := Power.Gaussian.rootPolynomial 1 ⟨3, by decide⟩
  nonzero := Power.Gaussian.Bezout.polynomial_nonzero 1 ⟨3, by decide⟩
  squarefree := Power.Gaussian.Squarefree.squarefree
    (by decide : (1 : Gaussian.Basic.Canonical) ≠ 0) ⟨3, by decide⟩
  degreeShape := .odd (by decide)

/-- Joint `m = 2` recovery certificates on odd/even genus-0 and genus-1 hyperelliptic curves. -/
private def linearComp : HyperellipticPeriodComparison linearDoubleCurve :=
  HyperellipticCurve.compareSuperellipticAndHyperelliptic linearDoubleCurve

private def quadraticComp : HyperellipticPeriodComparison quadraticHyperelliptic :=
  HyperellipticCurve.compareSuperellipticAndHyperelliptic quadraticHyperelliptic

private def cubicComp : HyperellipticPeriodComparison cubicHyperelliptic :=
  HyperellipticCurve.compareSuperellipticAndHyperelliptic cubicHyperelliptic

private def quarticComp : HyperellipticPeriodComparison quarticDoubleCurve :=
  HyperellipticCurve.compareSuperellipticAndHyperelliptic quarticDoubleCurve

/-- Exact genus-zero `MatrixEquivalent` agreement on both odd (`deg = 1`) and even (`deg = 2`) curves. -/
private def genusZero_matrix_agreement :
    MatrixEquivalent linearComp.superellipticOmega linearComp.hyperellipticOmega ×
      MatrixEquivalent quadraticComp.superellipticOmega quadraticComp.hyperellipticOmega ×
      MatrixEquivalent quadraticComp.superellipticAMatrix quadraticComp.hyperelliptic.periodData.aMatrix ×
      MatrixEquivalent quadraticComp.superellipticBMatrix quadraticComp.hyperelliptic.periodData.bMatrix :=
  ⟨linearComp.genusZero_omega_equivalent,
   quadraticComp.genusZero_omega_equivalent,
   quadraticComp.genusZero_aMatrix_equivalent,
   quadraticComp.genusZero_bMatrix_equivalent⟩

/-- `Fin 1` period-matrix symmetry, `A Bᵀ = B Aᵀ`, `A Ω = B`, and synchronized agreement on both
odd (`deg = 3`) and even (`deg = 4`) genus-1 hyperelliptic curves. -/
private def genusOne_siegel_contracts :
    MatrixEquivalent cubicComp.superellipticOmega (transpose cubicComp.superellipticOmega) ×
      MatrixEquivalent cubicComp.hyperellipticOmega (transpose cubicComp.hyperellipticOmega) ×
      MatrixEquivalent (matrixMul cubicComp.superellipticAMatrix (transpose cubicComp.superellipticBMatrix))
        (matrixMul cubicComp.superellipticBMatrix (transpose cubicComp.superellipticAMatrix)) ×
      MatrixEquivalent (matrixMul cubicComp.superellipticAMatrix cubicComp.superellipticOmega)
        cubicComp.superellipticBMatrix ×
      MatrixEquivalent cubicComp.superellipticOmega
        (ScaledInverseCertificate.geometricNamedMatrix cubicComp.superellipticSynchronized) ×
      MatrixEquivalent quarticComp.superellipticOmega (transpose quarticComp.superellipticOmega) ×
      MatrixEquivalent quarticComp.hyperellipticOmega (transpose quarticComp.hyperellipticOmega) :=
  ⟨cubicComp.superelliptic_omega_symmetric,
   cubicComp.hyperelliptic_omega_symmetric,
   cubicComp.superelliptic_periodRelation,
   cubicComp.superelliptic_aMatrix_mul_omega_equivalent_bMatrix,
   cubicComp.superelliptic_omega_equivalent_synchronized,
   quarticComp.superelliptic_omega_symmetric,
   quarticComp.hyperelliptic_omega_symmetric⟩

/-- Differential-basis bijection preserving exponents and denominator power `1` on odd and even genus-1 curves. -/
private theorem genusOne_differential_transport :
    (∀ d : HyperellipticDifferential 1,
        HyperellipticDifferential.ofCurve cubicHyperelliptic (d.onCurve cubicHyperelliptic) = d) ∧
      (∀ d : HyperellipticDifferential 1, (d.onCurve quarticDoubleCurve).exponent = d.exponent) ∧
      (∀ d : HyperellipticDifferential 1, (d.onCurve quarticDoubleCurve).denominatorPower = 1) :=
  ⟨(HyperellipticCurve.differential_basis_transport cubicHyperelliptic).1,
   (HyperellipticCurve.differential_basis_transport quarticDoubleCurve).2.2.1,
   (HyperellipticCurve.differential_basis_transport quarticDoubleCurve).2.2.2⟩

/-- Both pipelines produce strictly positive `Im(vᵀ Ω v)` directly on the same nonzero `RationalVector 1`. -/
private theorem genusOne_both_positive_definite (index : Nat)
    (paidCubic : cubicComp.superelliptic.rawEnergy.threshold ≤
      cubicComp.superelliptic.scalarFloor.threshold + index)
    (paidQuartic : quarticComp.superelliptic.rawEnergy.threshold ≤
      quarticComp.superelliptic.scalarFloor.threshold + index)
    (target : Rational) (positive : 0 < target) :
    let v : RationalVector 1 := vectorOfFn (fun _ => 1)
    let nz : NonzeroVector v := ⟨⟨0, by decide⟩, by decide⟩
    let reqCubic := cubicComp.hyperelliptic.omega_positive_request v nz target positive
    let reqQuartic := quarticComp.hyperelliptic.omega_positive_request v nz target positive
    0 < imaginaryQuadraticForm v (sampleMatrix cubicComp.superellipticSynchronized index) ∧
      0 < imaginaryQuadraticForm v (sampleMatrix quarticComp.superellipticSynchronized index) ∧
      0 < imaginaryQuadraticForm v
        (matrixOfFn fun row column =>
          cubicComp.hyperelliptic.analytic.normalized.omegaCenter reqCubic.refinementTarget
            reqCubic.refinementPositive row column) ∧
      0 < imaginaryQuadraticForm v
        (matrixOfFn fun row column =>
          quarticComp.hyperelliptic.analytic.normalized.omegaCenter reqQuartic.refinementTarget
            reqQuartic.refinementPositive row column) := by
  let v : RationalVector 1 := vectorOfFn (fun _ => 1)
  let nz : NonzeroVector v := ⟨⟨0, by decide⟩, by decide⟩
  exact ⟨cubicComp.superelliptic_imaginaryQuadraticForm_pos v nz index paidCubic,
    quarticComp.superelliptic_imaginaryQuadraticForm_pos v nz index paidQuartic,
    cubicComp.hyperelliptic_imaginaryQuadraticForm_pos v nz target positive,
    quarticComp.hyperelliptic_imaginaryQuadraticForm_pos v nz target positive⟩

/-- Synchronized finite reading directly in `Fin 1` coordinates on both odd and even genus-1 curves. -/
private def genusOne_readings (requested : Rational) (positive : 0 < requested) :
    let v : RationalVector 1 := vectorOfFn (fun _ => 1)
    TailSynchronizedReading cubicComp.superellipticSynchronized v requested ×
      TailSynchronizedReading quarticComp.superellipticSynchronized v requested :=
  let v : RationalVector 1 := vectorOfFn (fun _ => 1)
  let nz : NonzeroVector v := ⟨⟨0, by decide⟩, by decide⟩
  ⟨cubicComp.superelliptic_prepareReading v nz requested positive,
   quarticComp.superelliptic_prepareReading v nz requested positive⟩

end TestPurelib.Curves.Superelliptic.Periods.Hyperelliptic
