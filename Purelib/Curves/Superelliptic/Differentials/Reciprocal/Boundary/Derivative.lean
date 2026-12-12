module

public import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Boundary
public import Purelib.Polynomial.Dense.Gaussian.PowerSum
public import Purelib.Integration.InverseModel.InverseModelDerivativeBounds
import Purelib.Polynomial.Dense.Gaussian.Primitive.DerivativeBound
import Purelib.Integration.InverseModel.InverseModelDerivativeBounds.Constant

open Purelib.Integration.InverseModel

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian

/-! # Stage-uniform derivative control for the original boundary primitives -/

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

variable {rows : curve.RowPolynomials coefficients}
  {retained : Coordinates.QueryAt.BoundaryPreparation query current start} {index : Nat}

/-- The original positive clearance restricted to the actual retained aligned primitive box. -/
@[expose] public def alignedClearance (retained : Coordinates.QueryAt.BoundaryPreparation query current start) :
    RegionClearance curve.polynomial retained.aligned.domain.2.val :=
  ⟨retained.region.bound, retained.region.positive, fun point inside => retained.region.lower point
    ((retained.aligned.domain.2.property.2.2.1.trans
      retained.aligned.seed.domain.2.property.2.2.1).contains inside)⟩

/-- Prepare the uniform inverse derivative data once on the original box and initial model. -/
public def prepareDerivativeBounds (retained : Coordinates.QueryAt.BoundaryPreparation query current start) :
    DerivativeBounds (alignedClearance retained) retained.aligned.model :=
  DerivativeBounds.build (alignedClearance retained) retained.aligned.model

/-- Bound the exact aligned inverse derivative cache by the original source ambient and clearance.

The alignment retains a restriction of its original constant seed. The
actual aligned box refines its original source square inside the same
ambient, so the forcing coefficient can be formed on that ambient.
-/
public theorem inverse_derivative_le_ambient
    (retained : Coordinates.QueryAt.BoundaryPreparation query current start) :
    (prepareDerivativeBounds retained).bound ≤
      4 * Gaussian.Basic.Canonical.normSq (InverseRootPolynomial.Power.inverse degree) *
        Bounds.Box.denseEvalNormBound (derivative curve.polynomial) retained.source.1.val *
        (1 + 4 / retained.region.bound) ^ (degree.value + 1) := by
  have seed := retained.aligned.model_value.trans retained.aligned.seed.model_value
  have refines := retained.aligned.domain.2.property.2.2.1.trans
    (retained.aligned.seed.domain.2.property.2.2.1.trans retained.source.2.2.2.1.property.2.2.2)
  exact DerivativeBounds.constant_bound_le_of_refines (alignedClearance retained) retained.aligned.model seed
    refines

set_option cleanup.letToHave false in
/-- The original complete mixed polynomial has a stage-independent derivative ceiling.

The reciprocal value and derivative estimates use the same initial Model
and aligned box. The polynomial and refinement readbacks select the exact
primitive at the supplied index and preserve all original rows.
-/
public theorem derivative_le (mixed : rows.BoundaryPrimitive retained index)
    (bounds : DerivativeBounds (alignedClearance retained) retained.aligned.model)
    (point : Canonical) (inside : retained.aligned.domain.2.val.Contains point) :
    normSq ((derivative mixed.polynomial).eval point) ≤
      PowerSum.derivativeBound rows.val retained.aligned.domain.2.val bounds.inverseUpper bounds.bound := by
  let box := retained.aligned.domain.2.val
  have valueBound : normSq (mixed.model.value.eval point) ≤ bounds.inverseUpper :=
    ((Gaussian.Norm.Basic.normSq_eq_canonical _).trans_le
      (InverseModelDerivativeBounds.Model.power_value_le (alignedClearance retained) mixed.model inside)).trans_eq
      bounds.inverseUpper_eq.symm
  have inverseSlope : normSq ((derivative mixed.model.value).eval point) ≤ bounds.bound :=
    ((congrArg (fun model : InverseRootPolynomial.Model curve.polynomial box degree =>
      normSq ((derivative model.value).eval point)) mixed.1.property).trans_le
      ((Gaussian.Norm.Basic.normSq_eq_canonical _).trans_le
        (bounds.refinePower_derivative_le retained.aligned.scalars.inverse
          retained.aligned.scalars.inverseData.property index inside)))
  have polynomial := mixed.polynomial_eq.trans (rows.reciprocalPolynomial_values mixed.model.value)
  exact (congrArg (fun current : CoefficientPolynomial => normSq ((derivative current).eval point)) polynomial).trans_le
    (PowerSum.derivative_le rows.val mixed.model.value box bounds.inverseUpper bounds.bound point inside
      valueBound inverseSlope)

set_option cleanup.letToHave false in
/-- The same retained primitive's affine error has a stage-uniform quadratic remainder ceiling.

Both endpoints are in the supplied primitive's exact aligned box. The
original primitive value is used unchanged and its Horner remainder need
not supply the bound for these increments.
-/
public theorem increment_derivative_bound (mixed : rows.BoundaryPrimitive retained index)
    (bounds : DerivativeBounds (alignedClearance retained) retained.aligned.model)
    {first last : Canonical} (firstInside : retained.aligned.domain.2.val.Contains first)
    (lastInside : retained.aligned.domain.2.val.Contains last) :
    normSq (mixed.primitive.value.eval last - mixed.primitive.value.eval first -
      mixed.polynomial.eval first * (last - first)) ≤
      4 * PowerSum.derivativeBound rows.val retained.aligned.domain.2.val bounds.inverseUpper bounds.bound *
        normSq (last - first) ^ 2 :=
  mixed.primitive.increment_bound_of_derivative firstInside lastInside _
    ((Gaussian.Norm.Basic.normSq_nonneg _).trans (mixed.derivative_le bounds first firstInside))
    (fun point inside => mixed.derivative_le bounds point inside)

set_option cleanup.letToHave false in
/-- Certify the original primitive with a remainder from the original inverse derivative bounds.

The primitive polynomial and its derivative are retained. The Taylor
ceiling uses the fixed aligned box and initial inverse-model bounds for
every stage of the original refinement.
-/
public def withDerivativeBounds (mixed : rows.BoundaryPrimitive retained index)
    (bounds : DerivativeBounds (alignedClearance retained) retained.aligned.model) :
    Primitive.Certificate.DensePrimitive mixed.polynomial retained.aligned.domain.2.val :=
  { value := mixed.primitive.value
    derivative_eq := mixed.primitive.derivative_eq
    remainderBound :=
      4 * PowerSum.derivativeBound rows.val retained.aligned.domain.2.val bounds.inverseUpper bounds.bound
    remainderBound_nonnegative := Arithmetic.mul_nonneg_direct (by decide)
      ((Gaussian.Norm.Basic.normSq_nonneg _).trans
        (mixed.derivative_le bounds (query.input.sample 0) retained.center_inside))
    increment_bound := fun firstInside lastInside =>
      mixed.increment_derivative_bound bounds firstInside lastInside }

/-- The certified derivative ceiling leaves the original primitive value unchanged. -/
public theorem withDerivativeBounds_value (mixed : rows.BoundaryPrimitive retained index)
    (bounds : DerivativeBounds (alignedClearance retained) retained.aligned.model) :
    (mixed.withDerivativeBounds bounds).value = mixed.primitive.value := (rfl)

/-- The certified remainder depends on the fixed aligned box and initial inverse-model bounds. -/
public theorem withDerivativeBounds_remainderBound (mixed : rows.BoundaryPrimitive retained index)
    (bounds : DerivativeBounds (alignedClearance retained) retained.aligned.model) :
    (mixed.withDerivativeBounds bounds).remainderBound =
      4 * PowerSum.derivativeBound rows.val retained.aligned.domain.2.val bounds.inverseUpper bounds.bound := (rfl)

end BoundaryPrimitive

end Purelib.Curves.Superelliptic.Curve.RowPolynomials
