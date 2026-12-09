module

public import Purelib.Curves.Superelliptic.Differentials.FacePrimitives.Canonical.Reference

/-! # Original whole-leaf coefficient at the protected center -/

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
open Purelib.Geometry.Rational
open Purelib.RootIsolation.Power.Frame.Preparation
open Region.Budget
open Region.Budget.Mesh
open Purelib.Riemann.Normalization
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector NonzeroGaussianVector)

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

/-- The paid whole-leaf coefficient reads the actual canonical scalar at its protected center. -/
public theorem leaf_coefficient_paid_at_center
    (saved : CanonicalPrimitive retained payment bounds coefficient program canonicalStart tolerance positive)
    (leaf : BoundaryPreparation anchor leafCurrent leafStart)
    (leafBounds : rows.PrimitivePayment leaf.aligned.domain.2.val leaf.region.bound)
    {requested : Fraction.Rational} (leafPayment : leaf.RefinementBudget requested)
    (afforded : requested ≤ leafTolerance tolerance leafBounds.2.2.val)
    (index : Nat) (mixed : rows.BoundaryPrimitive leaf index)
    (refined : leafPayment.refinement.stage ≤ index)
    (centerRead : query.input.sample 0 = prepared.point)
    (inside : leaf.aligned.domain.2.val.Contains prepared.point) :
    normSq (mixed.polynomial.eval prepared.point - saved.reading) ≤ tolerance := by
  have queryInside := (congrArg leaf.aligned.domain.2.val.Contains centerRead).mpr inside
  have charged := saved.leaf_coefficient_paid leaf leafBounds leafPayment afforded index mixed refined queryInside
  exact (congrArg (fun point => normSq (mixed.polynomial.eval point - saved.reading)) centerRead.symm).trans_le charged

end CanonicalPrimitive

end Purelib.Curves.Superelliptic.Curve.RowPolynomials.FaceEvaluation.AlignedInversePreparation
