module

public import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Boundary.Energy

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian

/-! # Fixed source ceilings for the same actual retained mixed models -/

namespace Purelib.Curves.Superelliptic.Curve.RowPolynomials

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Dense.Gaussian
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Roots.Power.Frame.Preparation
open Region.Budget
open Region.Budget.Mesh
open Purelib.Integration.InverseModel

variable {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {coefficients : GaussianVector curve.differentialDimension}
  {baseAmbient : Box} {cell : Geometry.Grid.ClearGrid.Cell curve.polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance curve.polynomial cell.box}
  {budget : Region.Budget cell clearance degree} {mesh : Mesh budget} {coordinates : Coordinates mesh}
  {position : Coordinates.FaceIndex coordinates} {outer inner : Fraction.Rational}
  {outerUnit : 0 ≤ outer ∧ outer ≤ 1} {innerUnit : 0 ≤ inner ∧ inner ≤ 1}
  {query : Coordinates.QueryAt budget mesh coordinates position outer inner outerUnit innerUnit}
  {current start : Nat}

namespace BoundaryPrimitive

open Purelib.Polynomial.Dense.Gaussian.GCD (derivative)
open Clearance.Box.Region (RegionClearance)
open InverseModelDerivativeBounds (DerivativeBounds)

/-- Compute the two inverse ceilings determined by the fixed original source.

The same inverse value ceiling supplies the derivative forcing term for
every row vector over the source ambient.
-/
@[expose] public def sourceInverseCeilings (actual : Curve degree.value DegreeShape)
    (ambient : Box) (half : Fraction.Rational) : Fraction.Rational × Fraction.Rational :=
  let inverseUpper := 1 + 4 / half
  let inverseDerivative := 4 * Canonical.normSq (InverseRootPolynomial.Power.inverse degree) *
    Bounds.Box.denseEvalNormBound (derivative actual.polynomial) ambient * inverseUpper ^ (degree.value + 1)
  ⟨inverseUpper, inverseDerivative⟩

/-- Compute the mixed value and derivative ceilings on the original source ambient. -/
@[expose] public def ceilingsOn (rows : curve.RowPolynomials coefficients)
    (ambient : Box) (inverse : Fraction.Rational × Fraction.Rational) : Fraction.Rational × Fraction.Rational :=
  ⟨valueCeiling rows ambient inverse.1, PowerSum.derivativeBound rows.val ambient inverse.1 inverse.2⟩

/-- Compute the mixed value and derivative ceilings from the fixed original source. -/
@[expose] public def sourceCeilings (rows : curve.RowPolynomials coefficients)
    (ambient : Box) (half : Fraction.Rational) : Fraction.Rational × Fraction.Rational :=
  ceilingsOn rows ambient (sourceInverseCeilings curve ambient half)

set_option cleanup.letToHave false in
/-- The actual retained model fits the enclosing source's mixed value and derivative ceilings.

The source ambient and half-clearance are checked readbacks of the given
model. The complete original mixed rows and seed are used in both bounds.
-/
public theorem source_ceilings (rows : curve.RowPolynomials coefficients)
    (retained : Coordinates.QueryAt.BoundaryPreparation query current start)
    (ambient : Box) (half : Fraction.Rational)
    (ambientRead : retained.source.1.val = ambient) (halfRead : retained.region.bound = half) :
    let bounds := prepareDerivativeBounds retained
    let ceilings := sourceCeilings rows ambient half
    valueCeiling rows retained.aligned.domain.2.val bounds.inverseUpper ≤ ceilings.1 ∧
      PowerSum.derivativeBound rows.val retained.aligned.domain.2.val bounds.inverseUpper bounds.bound ≤
        ceilings.2 := by
  let bounds := prepareDerivativeBounds retained
  let inverseUpper := 1 + 4 / half
  have inverseRead : bounds.inverseUpper = inverseUpper :=
    bounds.inverseUpper_eq.trans (congrArg (fun value : Fraction.Rational => 1 + 4 / value) halfRead)
  have upperNonnegative : 0 ≤ inverseUpper :=
    add_nonneg (by decide) (Field.div_nonneg_direct (by decide) (retained.region.positive.le.trans_eq halfRead))
  have original := retained.aligned.domain.2.property.2.2.1.trans
    (retained.aligned.seed.domain.2.property.2.2.1.trans retained.source.2.2.2.1.property.2.2.2)
  have refines : retained.aligned.domain.2.val.Refines ambient :=
    (congrArg (fun value : Box => retained.aligned.domain.2.val.Refines value) ambientRead).mp original
  have localUpper : 0 ≤ bounds.initialUpper :=
    (Bounds.Box.denseHornerNormBounds_nonneg bounds.initialDerivative _).1.trans_eq bounds.initialUpper_eq.symm
  have polynomialUpper : 0 ≤ bounds.polynomialUpper :=
    (Bounds.Box.denseHornerNormBounds_nonneg bounds.polynomialDerivative _).1.trans_eq bounds.polynomialUpper_eq.symm
  have forcing : 0 ≤ 4 * Canonical.normSq (InverseRootPolynomial.Power.inverse degree) *
      bounds.polynomialUpper * bounds.inverseUpper ^ (degree.value + 1) :=
    Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct
        (Arithmetic.mul_nonneg_direct (by decide) (Canonical.normSq_nonneg _)) polynomialUpper)
      (Arithmetic.pow_nonneg_direct (upperNonnegative.trans_eq inverseRead.symm) _)
  have boundNonnegative : 0 ≤ bounds.bound :=
    (add_nonneg localUpper forcing).trans_eq
      (bounds.bound_power_eq (InverseRootPolynomial.Power.inverse degree) rfl).symm
  let forcingCeiling (box : Box) (lower : Fraction.Rational) :=
    4 * Canonical.normSq (InverseRootPolynomial.Power.inverse degree) *
      Bounds.Box.denseEvalNormBound (derivative curve.polynomial) box * (1 + 4 / lower) ^ (degree.value + 1)
  have derivativeLe : bounds.bound ≤ forcingCeiling ambient half :=
    (inverse_derivative_le_ambient retained).trans_eq (congrArg₂ forcingCeiling ambientRead halfRead)
  refine ⟨?_, ?_⟩
  · exact (congrArg (valueCeiling rows retained.aligned.domain.2.val) inverseRead).trans_le
      (valueCeiling_le_of_refines rows refines upperNonnegative)
  · exact (congrArg (fun value => PowerSum.derivativeBound rows.val
        retained.aligned.domain.2.val value bounds.bound) inverseRead).trans_le
      (PowerSum.derivativeBound_le_of_refines rows.val refines upperNonnegative boundNonnegative derivativeLe)

end BoundaryPrimitive

end Purelib.Curves.Superelliptic.Curve.RowPolynomials
