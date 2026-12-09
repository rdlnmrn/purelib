module

public import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Boundary

/-! # Read the saved boundary primitive at its original mixed model type -/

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
open Purelib.RootIsolation.Power.Frame.Preparation
open Region.Budget
open Region.Budget.Mesh
open Purelib.Riemann.Normalization
open Purelib.Approximation.Rational.Geometric
open Purelib.Algebra.FiniteSum.Fin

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

/-- Read the same retained complete primitive over its original saved model. -/
@[expose] public def mixedPrimitive (rows : curve.RowPolynomials coefficients)
    {retained : Coordinates.QueryAt.BoundaryPreparation query current start} {index : Nat}
    (primitive : rows.BoundaryPrimitive retained index) :
    rows.MixedPrimitive retained.aligned.model retained.aligned.scalars.inverse
      retained.aligned.scalars.inverseData.property index :=
  primitive

end BoundaryPrimitive

end Purelib.Curves.Superelliptic.Curve.RowPolynomials
