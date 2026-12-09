module

public import Purelib.Curves.Superelliptic.Differentials.BranchCharts.FixedSlope.CornerValues
public import Purelib.Geometry.Rational.Affine.Segment.Directions
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Polynomial.Dense.Gaussian.Derivative.Bounds
import Purelib.Tactic.Ring

/-! # A stage-uniform bound for the original fixed-slope primitive spans -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.Cap.FixedSlopeSupport

open Purelib.Data
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq)
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Purelib.Geometry.Rational.Affine.Segment.ForwardDirection
  (coordinateLength coordinateLength_le_of_normSq_le)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian
open Basic.CanonicalCoefficients (CoefficientPolynomial)
open Primitive.Certificate (DensePrimitive)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {original : Neighborhoods curve}
  {index : Fin curve.polynomial.natDegree} {source : Cap original index}
  {higher : 1 < curve.polynomial.natDegree}
  {coefficients : GaussianVector curve.differentialDimension}

/-- A common coordinate length allowance for the fixed primitive at every model depth.

The derivative value ceiling and original support diagonal bound the
coordinate length between any two points in the same support.
-/
public def primitiveSpanCeiling (support : FixedSlopeSupport source higher)
    (rows : curve.RowPolynomials coefficients) : Rational :=
  1 + 2 * (2 * support.densityValueCeiling rows * support.cap.box.diagonalSq)

/-- The original fixed-slope primitive span is below the common stage-independent allowance. -/
public theorem primitive_increment_length_le (support : FixedSlopeSupport source higher)
    (rows : curve.RowPolynomials coefficients) {depth : Nat}
    (primitive : DensePrimitive
      (rows.polynomialDensity support.anchor source.neighborhoods.sheetsPositive (2 * depth) depth) support.cap.box)
    {first last : Canonical} (firstInside : support.cap.box.Contains first)
    (lastInside : support.cap.box.Contains last) :
    coordinateLength (primitive.value.eval last - primitive.value.eval first) ≤ support.primitiveSpanCeiling rows := by
  let ceiling := support.densityValueCeiling rows
  have increment := Derivative.Bounds.eval_sub_eval_le_of_derivative_bound primitive.value
    firstInside lastInside ceiling (fun point inside => (congrArg normSq (primitive.derivative_eq point)).trans_le
      (support.density_value_le rows inside depth))
  have nonnegative := Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2)
    (support.densityValueCeiling_nonnegative rows)
  exact coordinateLength_le_of_normSq_le _
    (increment.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (support.cap.box.normSq_sub_le_diagonalSq lastInside firstInside) nonnegative))

/-- The same shared cap primitive pays the span between any two stored centered corners. -/
public theorem CornerValues.span_le {support : FixedSlopeSupport source higher}
    {rows : curve.RowPolynomials coefficients} {count depth : Nat}
    {parameters : Data.Vector (PrimitiveValues 3) count}
    (table : support.CornerValues rows parameters depth) (face : Fin count) (first last : Fin 3)
    (firstInside : support.cap.box.Contains (parameters.get face first))
    (lastInside : support.cap.box.Contains (parameters.get face last)) :
    coordinateLength (table.values.get face last - table.values.get face first) ≤
      support.primitiveSpanCeiling rows := by
  let read (corner : Fin 3) := table.primitive.value.eval (parameters.get face corner)
  let center := table.zeroValue.val
  have difference : table.values.get face last - table.values.get face first = read last - read first :=
    (congrArg₂ (· - ·) (table.value_eq face last) (table.value_eq face first)).trans
      (show (read last - center) - (read first - center) = read last - read first by ring1)
  exact (congrArg coordinateLength difference).trans_le
    (support.primitive_increment_length_le rows table.primitive firstInside lastInside)

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.Cap.FixedSlopeSupport
