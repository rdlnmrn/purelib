module

import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Comparison
public import Purelib.Curves.Superelliptic.Differentials.Combination
public import Purelib.Approximation.Gaussian.Geometric.Apart
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Geometric

/-! # The original weighted affine coefficient at a fixed base and moving sheet -/

namespace Purelib.Curves.Superelliptic.Curve.RowPolynomials

open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Approximation.Gaussian
open Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Name.Coherent
open Name.Coherent.CoherentNamed
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Approximation.Gaussian.Evaluation.Geometric (polynomialEval polynomialEval_sample)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {coefficients : GaussianVector curve.differentialDimension}

/-- Read the complete affine coefficient on the original division-safe sheet tail.

The original cleared polynomial is fixed at this exact affine point.
Its reciprocal product is prepared once, with an exact sample law at the
same original sheet clock and a comparison to the complete named sum.
-/
public def prepareAffineReading (rows : curve.RowPolynomials coefficients) (point : Canonical)
    {sheet : GeometricApproximation} (tail : GeometricApproximation.ApartTail sheet) :
    (output : {value : GeometricApproximation // ∀ stage,
      value.sample stage = sumFin (fun row => (rows.val row).eval point *
        (sheet.sample (max tail.1 stage))⁻¹ ^ (row.val + 1))}) ×
    NamedEquivalent output.val.toApproximation.toNamed
      (curve.coefficientCombination (fun index => Coherence.exact (coefficients index))
        (Coherence.exact point) tail.value tail.apart).name := by
  let polynomial := curve.clearedPolynomial coefficients rows point
  let input := tail.samples
  let modeled := polynomialEval polynomial input
  let programs := prepareReciprocalPrograms (sheets := sheets) polynomial input tail.2 modeled
    (polynomialEval_sample polynomial input)
  have samples (stage : Nat) : programs.output.sample stage = sumFin (fun row => (rows.val row).eval point *
      (sheet.sample (max tail.1 stage))⁻¹ ^ (row.val + 1)) :=
    rows.reciprocalPrograms_sample point polynomial rfl input tail.2 programs stage
  exact ⟨⟨programs.output, samples⟩,
    (rows.reciprocalPrograms_equivalent point polynomial rfl input tail.2 tail.value rfl tail.apart
      _ rfl programs).symm⟩

end Purelib.Curves.Superelliptic.Curve.RowPolynomials
