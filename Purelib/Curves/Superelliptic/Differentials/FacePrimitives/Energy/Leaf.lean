module

public import Purelib.Curves.Superelliptic.Differentials.FacePrimitives.Energy
public import Purelib.Curves.Superelliptic.Differentials.FacePrimitives.Canonical.Reference
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate

/-!
# Positive contributions of the original whole-leaf mixed primitive

One original local energy payment sets the whole-leaf error target. The
already retained canonical observation is compared with the given leaf
model at its own later stage. Restriction keeps the whole-leaf primitive's
literal polynomial and clips a positive triangle in the original paid
center square, which is contained in the leaf domain.
-/

public section

namespace Purelib.Curves.Superelliptic.Curve.RowPolynomials.FaceEvaluation.AlignedInversePreparation

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Polynomial
open Dense.Gaussian
open Basic.CanonicalCoefficients (CoefficientPolynomial)
open Primitive.Certificate (DensePrimitive)
open Purelib.Riemann.Readings
open Purelib.Geometry.Rational
open Purelib.Approximation.Rational.Geometric
open Purelib.RootIsolation.Power.Frame.Preparation
open Region.Budget
open Region.Budget.Mesh
open Purelib.Riemann.Normalization
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector NonzeroGaussianVector)
open Purelib.Algebra.FiniteSum.Fin

variable {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {coefficients : GaussianVector curve.differentialDimension}
  {baseAmbient : Box} {cell : Geometry.Grid.ClearGrid.Cell curve.polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance curve.polynomial cell.box}
  {budget : Region.Budget cell clearance degree} {mesh : Mesh budget} {coordinates : Coordinates mesh}
  {rows : curve.RowPolynomials coefficients} {nonzero : NonzeroGaussianVector coefficients}
  {prepared : FaceEvaluation rows nonzero budget mesh coordinates} {sourcePolynomial : CoefficientPolynomial}
  {current : Nat} {sampled : Sampling prepared sourcePolynomial current}
  {value : Value prepared sourcePolynomial sampled} {cap : Fraction.Rational}
  {neighborhood : Neighborhood prepared sourcePolynomial sampled value cap} {start : Nat}

open Purelib.Approximation.Gaussian.Equivalence

variable {outer inner : Fraction.Rational} {outerUnit : 0 ≤ outer ∧ outer ≤ 1}
  {innerUnit : 0 ≤ inner ∧ inner ≤ 1}
  {spatialStart : Nat} {spatialCap : Fraction.Rational}
  {spatial : SpatialNeighborhood prepared sourcePolynomial sampled value spatialStart spatialCap}
  {query : Coordinates.QueryAt budget mesh coordinates
    ⟨Coordinates.firstRow mesh coordinates, sampled.physicalSheet, 0⟩ outer inner outerUnit innerUnit}
  {mixedPayment : SpatialNeighborhood.MixedPayment spatial}
  {coefficient : SpatialNeighborhood.MixedAt (rows := rows) query mixedPayment}

namespace CanonicalPrimitive

variable {retained : AlignedInversePreparation neighborhood start} {payment : RefinementPayment retained}
  {bounds : PrimitivePayment retained} {program : SpatialNeighborhood.MixedAt.ReciprocalProgram coefficient}
  {canonicalStart : Nat} {tolerance : Fraction.Rational} {positive : 0 < tolerance}

open Coordinates.QueryAt (BoundaryPreparation)

variable {leafOuter leafInner : Fraction.Rational}
  {leafOuterUnit : 0 ≤ leafOuter ∧ leafOuter ≤ 1} {leafInnerUnit : 0 ≤ leafInner ∧ leafInner ≤ 1}
  {anchor : Coordinates.QueryAt budget mesh coordinates
    ⟨Coordinates.firstRow mesh coordinates, sampled.physicalSheet, 0⟩
    leafOuter leafInner leafOuterUnit leafInnerUnit}
  {leafCurrent leafStart : Nat}

/-- An actual positive triangle of the supplied whole-leaf primitive inside the original paid center square.

The restriction retains the primitive polynomial literally and records the
box inclusion. The triangle uses the same original paid epsilon and the
actual canonical coefficient stored at its unchanged right index.
-/
@[expose] def LeafTriangle {polynomial : CoefficientPolynomial} {whole : Box}
    (primitive : DensePrimitive polynomial whole) (localBox : Box) (center : Canonical)
    (radius epsilon : Fraction.Rational) (reading : Canonical) : Type :=
  (restricted : {value : DensePrimitive polynomial localBox //
    value.value = primitive.value ∧ localBox.Refines whole}) ×
  PrimitiveTriangleEnergy.PreparedTriangle restricted.val center radius epsilon reading

/-- Construct the paid positive triangle from the actual original center observation and a retained leaf primitive. -/
def prepareLeafTriangle (energy : EnergyPayment coefficient)
    (saved : CanonicalPrimitive retained payment bounds coefficient program canonicalStart tolerance positive)
    (target : tolerance = energy.2.val ^ 2 / 2)
    (leaf : BoundaryPreparation anchor leafCurrent leafStart)
    (leafBounds : rows.PrimitivePayment leaf.aligned.domain.2.val leaf.region.bound)
    {requested : Fraction.Rational} (leafPayment : leaf.RefinementBudget requested)
    (afforded : requested ≤ leafTolerance tolerance leafBounds.2.2.val)
    (index : Nat) (mixed : rows.BoundaryPrimitive leaf index)
    (refined : leafPayment.refinement.stage ≤ index)
    (center : query.input.sample 0 = prepared.point)
    (within : retained.domain.2.val.Refines leaf.aligned.domain.2.val) :
    LeafTriangle mixed.primitive retained.domain.2.val prepared.point retained.domain.1.val
      energy.2.val saved.reading := by
  let localBox := retained.domain.2.val
  let wholeBox := leaf.aligned.domain.2.val
  let primitive : DensePrimitive mixed.polynomial localBox := mixed.primitive.onBox localBox
  have centerInside : localBox.Contains prepared.point := retained.domain.2.property.2.2.2.1
  have inside : wholeBox.Contains (query.input.sample 0) :=
    (congrArg wholeBox.Contains center).mpr (within.contains centerInside)
  have original := saved.leaf_coefficient_paid leaf leafBounds leafPayment afforded index mixed refined inside
  have bound := original.trans_eq target
  have approximation := (congrArg (fun point => normSq (mixed.polynomial.eval point - saved.reading))
     center.symm).trans_le bound
  let triangle := PrimitiveTriangleEnergy.preparePositiveTriangle primitive prepared.point
    retained.domain.1.val retained.domain.1.property.2 retained.domain.2.property.1
    saved.reading mixedPayment.lower energy.2.val energy.2.property.2.1 energy.2.property.2.2
    approximation saved.reading_lower (energy_paid coefficient energy saved.reading saved.reading_bounded)
  exact ⟨⟨primitive, mixed.primitive.onBox_value retained.domain.2.val, within⟩, triangle⟩

end CanonicalPrimitive

end Purelib.Curves.Superelliptic.Curve.RowPolynomials.FaceEvaluation.AlignedInversePreparation
