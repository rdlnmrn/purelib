module

public import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Boundary
public import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Primitive.Remainder

import Purelib.Polynomial.Dense.Gaussian.PowerSum.Envelope

-- The value readback reduces the genuine prepared boundary and mixed primitive constructors.
import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Boundary
import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Primitive

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian

/-! # The exact retained boundary primitive under a normalized coefficient ceiling -/

namespace Purelib.Curves.Superelliptic.Curve.RowPolynomials

open Purelib
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Dense.Gaussian.Antiderivative (denseAntiderivative)
open Dense.Gaussian.Bounds.Box.Taylor (denseTaylorRemainderBound)
open Purelib.Roots.Power.Frame.Preparation
open Region.Budget
open Region.Budget.Mesh
open Mesh.Coordinates (QueryAt)
open Mesh.Coordinates.QueryAt (BoundaryPreparation)

variable {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {coefficients : GaussianVector curve.differentialDimension}
  {baseAmbient : Box} {cell : Geometry.Grid.ClearGrid.Cell curve.polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance curve.polynomial cell.box}
  {budget : Region.Budget cell clearance degree} {mesh : Mesh budget} {coordinates : Coordinates mesh}
  {position : Coordinates.FaceIndex coordinates} {outer inner : Rational}
  {outerUnit : 0 ≤ outer ∧ outer ≤ 1} {innerUnit : 0 ≤ inner ∧ inner ≤ 1}
  {query : QueryAt budget mesh coordinates position outer inner outerUnit innerUnit} {current start : Nat}

/-- The actual prepared boundary primitive retains the literal zero-constant antiderivative. -/
public theorem prepareBoundaryPrimitive_value (rows : curve.RowPolynomials coefficients)
    (retained : BoundaryPreparation query current start) (index : Nat) :
    let mixed := rows.prepareBoundaryPrimitive retained index
    mixed.primitive.value = denseAntiderivative mixed.polynomial := by
  dsimp only [prepareBoundaryPrimitive, prepareMixedPrimitive]
  exact Purelib.Polynomial.Dense.Gaussian.PowerSum.prepareMixedPrimitive_value_eq curve.polynomial rfl rows.val
    retained.aligned.model retained.aligned.scalars.inverse retained.aligned.scalars.inverseData.property index

/-- The coefficient-independent ceiling at the same original boundary Model index and target box. -/
@[expose] public def boundaryPrimitiveRemainderBound (retained : BoundaryPreparation query current start)
    (index : Nat) (box : Box) : Rational :=
  let exact := retained.aligned.model.refinePower retained.aligned.scalars.inverse
    retained.aligned.scalars.inverseData.property index
  curve.reciprocalPrimitiveRemainderBound exact.value box

/-- The original prepared primitive's exact local Horner remainder is bounded at every normalized coefficient vector.

The coefficient vector is permitted to vary while the original boundary
Model, common refinement index and local target box are fixed.
-/
public theorem prepareBoundaryPrimitive_remainderBound_le (rows : curve.RowPolynomials coefficients)
    (bounded : ∀ coordinate, normSq (coefficients coordinate) ≤ 2)
    (retained : BoundaryPreparation query current start) (index : Nat) (box : Box) :
    ((rows.prepareBoundaryPrimitive retained index).primitive.onBox box).remainderBound ≤
      boundaryPrimitiveRemainderBound retained index box := by
  let mixed := rows.prepareBoundaryPrimitive retained index
  let exact := retained.aligned.model.refinePower retained.aligned.scalars.inverse
    retained.aligned.scalars.inverseData.property index
  have modelRead : mixed.model.value = exact.value :=
    congrArg InverseRootPolynomial.Model.value mixed.1.property
  have polynomialRead : mixed.polynomial = rows.reciprocalPolynomial exact.value :=
    mixed.polynomial_eq.trans (congrArg rows.reciprocalPolynomial modelRead)
  have valueRead : mixed.primitive.value = denseAntiderivative (rows.reciprocalPolynomial exact.value) :=
    (prepareBoundaryPrimitive_value rows retained index).trans (congrArg denseAntiderivative polynomialRead)
  change denseTaylorRemainderBound mixed.primitive.value box ≤ curve.reciprocalPrimitiveRemainderBound exact.value box
  exact (congrArg (fun polynomial => denseTaylorRemainderBound polynomial box) valueRead).trans_le
    (rows.reciprocalPrimitiveRemainderBound_le bounded exact.value box)

end Purelib.Curves.Superelliptic.Curve.RowPolynomials
