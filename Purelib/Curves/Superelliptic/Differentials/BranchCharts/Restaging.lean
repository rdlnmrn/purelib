module

public import Purelib.Curves.Superelliptic.Differentials.BranchCharts.Error
public import Purelib.Curves.Superelliptic.Differentials.BranchCharts.Span
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Derivative
import Purelib.Polynomial.Dense.Gaussian.Derivative.Bounds
import Purelib.Tactic.Ring

/-! # Primitive increments at independently restaged branch-center and endpoint readings -/

namespace Purelib.Curves.Superelliptic.Curve.RowPolynomials.BranchPolynomial

open Purelib.Data
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq)
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Dense.Gaussian
open Dense.Derivative (eval_derivative_sub)
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Primitive.Certificate (DensePrimitive)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Branches.Neighborhoods

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {coefficients : GaussianVector curve.differentialDimension}
  {neighborhoods : Branches.Neighborhoods curve} {index : Fin curve.polynomial.natDegree}
  {center : neighborhoods.Coordinate index 0 (neighborhoods.zero_inside index)}
  {rows : curve.RowPolynomials coefficients} {stage : Nat}

set_option cleanup.letToHave false in
/-- Compare two actual branch primitive increments on the same fixed endpoints.

Their original center stages use the common chart and independent original
model values. The uniform center error controls the derivative of their
difference on the whole retained support.
-/
public theorem primitive_increment_center_gap_le {later floor : Nat}
    (first : rows.BranchPolynomial center stage) (last : rows.BranchPolynomial center later)
    (higher : 1 < curve.polynomial.natDegree) (firstFloor : floor ≤ stage) (lastFloor : floor ≤ later)
    {region support : Box}
    (firstPrimitive : DensePrimitive first.polynomial region)
    (lastPrimitive : DensePrimitive last.polynomial region)
    {origin finish : Canonical} (originInside : support.Contains origin) (finishInside : support.Contains finish) :
    normSq ((lastPrimitive.value.eval finish - lastPrimitive.value.eval origin) -
      (firstPrimitive.value.eval finish - firstPrimitive.value.eval origin)) ≤
      2 * quarterRadius (centerStageScale rows center higher support) floor * normSq (finish - origin) := by
  let difference := lastPrimitive.value - firstPrimitive.value
  have derivative (point : Canonical) : (GCD.derivative difference).eval point =
      last.polynomial.eval point - first.polynomial.eval point :=
    (eval_derivative_sub lastPrimitive.value firstPrimitive.value point).trans
      (congrArg₂ (· - ·) (lastPrimitive.derivative_eq point) (firstPrimitive.derivative_eq point))
  have bound := Derivative.Bounds.eval_sub_eval_le_of_derivative_bound difference originInside finishInside
    (quarterRadius (centerStageScale rows center higher support) floor) fun point contained =>
      (congrArg normSq (derivative point)).trans_le
        (first.center_stage_gap_of_floors_le last higher firstFloor lastFloor contained)
  have increment :
      (lastPrimitive.value.eval finish - lastPrimitive.value.eval origin) -
        (firstPrimitive.value.eval finish - firstPrimitive.value.eval origin) =
      difference.eval finish - difference.eval origin := by
    unfold difference
    rw [Dense.Basic.DensePolynomial.eval_sub, Dense.Basic.DensePolynomial.eval_sub]
    ring1
  exact (congrArg normSq increment).trans_le bound

set_option cleanup.letToHave false in
/-- Compare directed branch increments at independently restaged models and endpoints.

The center error is paid on the earlier fixed chord. The same later
primitive's uniform derivative ceiling pays movement of both endpoints
within the original support.
-/
public theorem primitive_increment_stage_gap_le {later floor : Nat}
    (first : rows.BranchPolynomial center stage) (last : rows.BranchPolynomial center later)
    (higher : 1 < curve.polynomial.natDegree) (firstFloor : floor ≤ stage) (lastFloor : floor ≤ later)
    {region support : Box}
    (firstPrimitive : DensePrimitive first.polynomial region)
    (lastPrimitive : DensePrimitive last.polynomial region)
    {origin finish laterOrigin laterFinish : Canonical}
    (originInside : support.Contains origin) (finishInside : support.Contains finish)
    (laterOriginInside : support.Contains laterOrigin) (laterFinishInside : support.Contains laterFinish)
    {originError finishError : Rational}
    (originGap : normSq (laterOrigin - origin) ≤ originError)
    (finishGap : normSq (laterFinish - finish) ≤ finishError) :
    normSq ((lastPrimitive.value.eval laterFinish - lastPrimitive.value.eval laterOrigin) -
      (firstPrimitive.value.eval finish - firstPrimitive.value.eval origin)) ≤
      2 * (4 * valueCeiling rows neighborhoods higher support * (originError + finishError) +
        2 * quarterRadius (centerStageScale rows center higher support) floor * normSq (finish - origin)) := by
  let value := lastPrimitive.value
  let ceiling := valueCeiling rows neighborhoods higher support
  have derivative (point : Canonical) (inside : support.Contains point) :
      normSq ((GCD.derivative value).eval point) ≤ ceiling :=
    (congrArg normSq (lastPrimitive.derivative_eq point)).trans_le (last.value_le higher inside)
  have nonnegative : 0 ≤ 2 * ceiling := Arithmetic.mul_nonneg_direct (by decide)
    ((Gaussian.Norm.Basic.normSq_nonneg _).trans (last.value_le higher originInside))
  have originMove := (Derivative.Bounds.eval_sub_eval_le_of_derivative_bound value
    originInside laterOriginInside ceiling derivative).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct originGap nonnegative)
  have finishMove := (Derivative.Bounds.eval_sub_eval_le_of_derivative_bound value
    finishInside laterFinishInside ceiling derivative).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct finishGap nonnegative)
  have regroup : (value.eval laterFinish - value.eval laterOrigin) - (value.eval finish - value.eval origin) =
      (value.eval laterFinish - value.eval finish) - (value.eval laterOrigin - value.eval origin) := by
    ring1
  have moved := ((congrArg normSq regroup).trans_le (Gaussian.Norm.Bounds.normSq_sub_le_two _ _)).trans
    ((Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct finishMove originMove)
      (by decide)).trans_eq (show 2 * (2 * ceiling * finishError + 2 * ceiling * originError) =
        4 * ceiling * (originError + finishError) by ring1))
  have centerBound := first.primitive_increment_center_gap_le last higher firstFloor lastFloor
    firstPrimitive lastPrimitive
    originInside finishInside
  exact (Gaussian.Norm.Bounds.normSq_sub_le_via
    (value.eval laterFinish - value.eval laterOrigin) (value.eval finish - value.eval origin)
    (firstPrimitive.value.eval finish - firstPrimitive.value.eval origin)).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct moved centerBound) (by decide))

end Purelib.Curves.Superelliptic.Curve.RowPolynomials.BranchPolynomial
