module

public import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Boundary.Energy
public import Purelib.Geometry.Rational.Affine.Segment.Directions
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Polynomial.Dense.Gaussian.Derivative.Bounds

/-! # Stage-uniform primitive increments on the actual aligned mixed chart -/

namespace Purelib.Curves.Superelliptic.Curve.RowPolynomials

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg)
open Purelib.Geometry.Rational.Affine.Segment.ForwardDirection
  (coordinateLength coordinateLength_le_of_normSq_le)
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Dense.Gaussian
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.RootIsolation.Power.Frame.Preparation
open Region.Budget
open Region.Budget.Mesh
open Purelib.Riemann.Normalization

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

open InverseModelDerivativeBounds (DerivativeBounds)

variable {rows : curve.RowPolynomials coefficients}
  {retained : Coordinates.QueryAt.BoundaryPreparation query current start} {index : Nat}

set_option cleanup.letToHave false in
/-- Bound the original primitive increment using only the fixed aligned chart coefficient ceiling.

Both endpoints use the same retained box and primitive at the chosen
stage. The derivative identity of that exact primitive supplies the
coefficient bound throughout the intervening segment.
-/
public theorem increment_quadrance_le (mixed : rows.BoundaryPrimitive retained index)
    (bounds : DerivativeBounds (alignedClearance retained) retained.aligned.model)
    {first last : Canonical} (firstInside : retained.aligned.domain.2.val.Contains first)
    (lastInside : retained.aligned.domain.2.val.Contains last) :
    normSq (mixed.primitive.value.eval last - mixed.primitive.value.eval first) ≤
      2 * valueCeiling rows retained.aligned.domain.2.val bounds.inverseUpper * normSq (last - first) := by
  let bound := valueCeiling rows retained.aligned.domain.2.val bounds.inverseUpper
  exact Derivative.Bounds.eval_sub_eval_le_of_derivative_bound mixed.primitive.value firstInside lastInside bound
    (fun point inside => (congrArg normSq (mixed.primitive.derivative_eq point)).trans_le
      (mixed.value_le bounds point inside))

/-- The aligned box gives a fixed coordinate length ceiling for every stage of its original primitive.

The coefficient ceiling and box diagonal are determined by the retained
boundary preparation. The stage contributes only the already selected mixed
primitive and the two points contained in the aligned box.
-/
public theorem increment_length_le (mixed : rows.BoundaryPrimitive retained index)
    (bounds : DerivativeBounds (alignedClearance retained) retained.aligned.model)
    {first last : Canonical} (firstInside : retained.aligned.domain.2.val.Contains first)
    (lastInside : retained.aligned.domain.2.val.Contains last) :
    coordinateLength (mixed.primitive.value.eval last - mixed.primitive.value.eval first) ≤
      1 + 2 * (2 * valueCeiling rows retained.aligned.domain.2.val bounds.inverseUpper *
        retained.aligned.domain.2.val.diagonalSq) := by
  let ceiling := valueCeiling rows retained.aligned.domain.2.val bounds.inverseUpper
  have nonnegative : 0 ≤ ceiling := (normSq_nonneg _).trans (mixed.value_le bounds first firstInside)
  have scale := Arithmetic.mul_nonneg_direct (by decide : (0 : Fraction.Rational) ≤ 2) nonnegative
  have movement := Box.normSq_sub_le_diagonalSq lastInside firstInside
  have quadrance := (mixed.increment_quadrance_le bounds firstInside lastInside).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct movement scale)
  exact coordinateLength_le_of_normSq_le _ quadrance

end BoundaryPrimitive

end Purelib.Curves.Superelliptic.Curve.RowPolynomials
