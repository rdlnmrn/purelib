module

public import Purelib.Curves.Superelliptic.Differentials.BranchCharts.Error.Request
public import Purelib.Integration.Energy.AffineTriangle
public import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy
import Purelib.Data.Gaussian.Norm.Bounds

/-! # Paid branch density in the signed energy of an original primitive triangle -/

namespace Purelib.Curves.Superelliptic.Curve.RowPolynomials.BranchPolynomial.DensityPreparation

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_eq_canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Integration.Energy
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy (TriangleProductBudget)
open Branches.Neighborhoods (Cap)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {coefficients : GaussianVector curve.differentialDimension}
  {original : Branches.Neighborhoods curve} {index : Fin curve.polynomial.natDegree}
  {rows : curve.RowPolynomials coefficients} {sourceCap : Cap original index} {floor : Nat} {allowance : Rational}

/-- Read the same smaller cap retained by the spatial and center-stage payment. -/
@[expose] public def cap (paid : DensityPreparation rows sourceCap floor allowance) : Cap original index :=
  paid.refined.val

/-- Read the same finite center stage without repeating the residual search. -/
@[expose] public def stage (paid : DensityPreparation rows sourceCap floor allowance) : Nat :=
  paid.centerStage.val

/-- Read the original center model at the selected stage of this retained payment. -/
@[expose] public def model (paid : DensityPreparation rows sourceCap floor allowance) :
    rows.BranchPolynomial sourceCap.center.coordinate paid.stage :=
  paid.centerModel

/-- Transport a stored model across equality of its complete retained branch center. -/
private def retagCenter {first last : Branches.Neighborhoods curve}
    (owner : first = last)
    {source : Cap.Point first index 0 (first.zero_inside index)}
    {target : Cap.Point last index 0 (last.zero_inside index)} (centers : HEq source target)
    {sample : Nat} (model : rows.BranchPolynomial source.coordinate sample) :
    {retained : rows.BranchPolynomial target.coordinate sample // HEq retained model} := by
  subst last
  cases eq_of_heq centers
  exact ⟨model, HEq.rfl⟩

/-- Read the same paid model at the refined cap's actual stored center.

The refinement preserves the complete center realization. The scalar
readings, row polynomial and derivative cache are transported as one
value, retaining its original model identity.
-/
public def modelOnCap (paid : DensityPreparation rows sourceCap floor allowance) :
    {retained : rows.BranchPolynomial paid.cap.center.coordinate paid.stage // HEq retained paid.model} :=
  retagCenter (sourceCap.neighborhoods_eq.trans paid.cap.neighborhoods_eq.symm)
    paid.refined.property.2.2.1.symm paid.model

/-- The original paid density bounds the signed energy of the same three primitive readings.

The first reading is taken at its actual saved branch coordinate and
at a stage above the same center-stage floor. The coefficient discrepancy
uses the cap payment; the independent Taylor half uses the supplied
primitive and the two actual displacements from that first corner.
-/
public theorem primitive_energy_lower (paid : DensityPreparation rows sourceCap floor allowance)
    (primitive : DensePrimitive paid.model.polynomial paid.cap.box)
    {first second third : Canonical} {inside : (sourceCap.neighborhoods.box index).Contains first}
    (coordinate : sourceCap.neighborhoods.Coordinate index first inside)
    (sampleStage : Nat) (later : paid.stage ≤ sampleStage)
    (firstValue secondValue thirdValue : Canonical)
    (firstRead : firstValue = primitive.value.eval first)
    (secondRead : secondValue = primitive.value.eval second)
    (thirdRead : thirdValue = primitive.value.eval third)
    (firstInside : paid.cap.box.Contains first) (secondInside : paid.cap.box.Contains second)
    (thirdInside : paid.cap.box.Contains third)
    (epsilon span : Rational) (epsilonNonnegative : 0 ≤ epsilon) (epsilonUnit : epsilon ≤ 1)
    (secondSpan : normSq (second - first) ≤ span) (thirdSpan : normSq (third - first) ≤ span)
    (taylor : primitive.remainderBound * span ≤ epsilon ^ 2 / 2)
    (density : allowance ≤ epsilon ^ 2 / 2) :
    let reading := paid.model.readingAt coordinate sampleStage
    coordinateTriangleArea first second third * normSq reading -
        epsilon * span * (2 * normSq reading + 3) ≤
      AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint firstValue)
        (Polygon.energyPrimitivePoint secondValue) (Polygon.energyPrimitivePoint thirdValue) := by
  intro reading
  have modelError := paid.model.errorAt paid.cap.box coordinate firstInside sampleStage later
  have allowancePaid : paid.model.errorBound paid.cap.box ≤ allowance :=
    paid.errorBound.property.1.symm ▸ paid.errorBound.property.2
  have approximation : normSq (paid.model.polynomial.eval first - reading) ≤ allowance :=
    (Gaussian.Norm.Bounds.normSq_sub_symm _ _).trans_le (modelError.trans allowancePaid)
  have nonnegative : 0 ≤ span := (Gaussian.Norm.Basic.normSq_nonneg _).trans secondSpan
  have signed := TriangleProductBudget.uniform_primitive_energy_lower primitive reading first second third
    firstValue secondValue thirdValue firstInside secondInside thirdInside firstRead secondRead thirdRead
    allowance ((normSq_eq_canonical _).symm.trans_le approximation) epsilon span epsilonNonnegative epsilonUnit
    nonnegative ((normSq_eq_canonical _).symm.trans_le secondSpan)
    ((normSq_eq_canonical _).symm.trans_le thirdSpan) taylor density
  simpa only [normSq_eq_canonical] using signed

end Purelib.Curves.Superelliptic.Curve.RowPolynomials.BranchPolynomial.DensityPreparation
