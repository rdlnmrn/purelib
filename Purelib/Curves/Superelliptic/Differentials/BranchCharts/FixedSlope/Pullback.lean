module

public import Purelib.Curves.Superelliptic.Differentials.BranchCharts.FixedSlope
public import Purelib.Curves.Superelliptic.Differentials.BranchCharts.Pullback
public import Purelib.Curves.Superelliptic.Differentials.Reciprocal
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Curves.Superelliptic.Differentials.Polynomial.Variation
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # The fixed original branch primitive on an ordinary overlap -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.Cap.FixedSlopeSupport

open Purelib.Geometry.Rational (Box)
open Purelib.Integration.Polynomial.Gaussian.Cell.Primitive
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_mul normSq_nonneg)
open Purelib.Data.Gaussian.Norm.Bounds (normSq_sub_le_via normSq_sub_symm)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {original : Neighborhoods curve}
  {index : Fin curve.polynomial.natDegree} {source : Cap original index}
  {higher : 1 < curve.polynomial.natDegree}

/-- The fixed branch polynomial approximates the ordinary density times the branch slope at one paid point.

The ordinary density uses every original row evaluated at the same paid
base and reciprocal sheet parameter. The slope uses the same paid curve
derivative. The estimate is valid away from the branch center.
-/
public theorem density_error_le_reciprocal_mul_slope (support : FixedSlopeSupport source higher)
    {coefficients : GaussianVector curve.differentialDimension} (rows : curve.RowPolynomials coefficients)
    {parameter : Canonical} (insideCap : support.cap.box.Contains parameter)
    {inside : (support.cap.neighborhoods.box index).Contains parameter}
    (coordinate : Coordinate support.cap.neighborhoods index parameter inside)
    (nonzero : parameter ≠ 0)
    (inverseDepth reciprocalDepth stage : Nat) (paid : quarterRadius 1 stage ≤ support.anchor.targetBudget) :
    let base := coordinate.paidReading stage
    let ordinary := sumFin (fun row => (rows.val row).eval base * parameter⁻¹ ^ (row.val + 1))
    normSq ((rows.polynomialDensity support.anchor source.neighborhoods.sheetsPositive
      inverseDepth reciprocalDepth).eval parameter - ordinary * coordinate.paidSlope.sample stage) ≤
      rows.polynomialDensityError support.anchor support.cap.box inverseDepth reciprocalDepth stage := by
  intro base ordinary
  have read : (sheets : Canonical) * ((curve.clearedPolynomial coefficients rows base).eval parameter /
      (GCD.derivative curve.polynomial).eval base) = ordinary * coordinate.paidSlope.sample stage := by
    rw [rows.cleared_eq_reciprocal base parameter nonzero, coordinate.paidSlope_sample stage]
    change (sheets : Canonical) * ((ordinary * parameter ^ (sheets - 1)) *
      ((GCD.derivative curve.polynomial).eval base)⁻¹) =
      ordinary * (((sheets : Canonical) * parameter ^ (sheets - 1)) *
        ((GCD.derivative curve.polynomial).eval base)⁻¹)
    ring1
  rw [← read]
  exact support.density_error_le rows insideCap coordinate inverseDepth reciprocalDepth stage paid

/-- Compare the original paid branch tangent coefficient to its ordinary reciprocal polynomial.

The actual cap coordinate supplies the paid base and the original inverse
sheet parameter. The ordinary model uses its own host point and inverse
value there. The estimate retains both the base and reciprocal discrepancies.
-/
public theorem ordinary_tangentCoefficient_gap_le
    {coefficients : GaussianVector curve.differentialDimension} (rows : curve.RowPolynomials coefficients)
    {parameter : Canonical} {inside : (original.box index).Contains parameter}
    (coordinate : Coordinate original index parameter inside) (stage : Nat)
    (inverse : CoefficientPolynomial) (box : Box) (host : Canonical) (hostInside : box.Contains host)
    (baseInside : box.Contains (coordinate.paidReading stage))
    (radius : Rational) (radiusNonnegative : 0 ≤ radius)
    (ordinaryBound : normSq (inverse.eval host) ≤ radius) (actualBound : normSq parameter⁻¹ ≤ radius) :
    let base := coordinate.paidReading stage
    let reading := sumFin (fun row => (rows.val row).eval base * parameter⁻¹ ^ (row.val + 1))
    let slope := coordinate.paidSlope.sample stage
    let baseSlope := ((sheets - 1 : Nat) : Rational) *
      sumFin (fun row => Bounds.Box.denseLipschitzBound (rows.val row) box * radius ^ (row.val + 1))
    normSq (reading * slope - (rows.reciprocalPolynomial inverse).eval host * slope) ≤
      2 * (baseSlope * normSq (base - host) +
        rows.reciprocalVariationBound box radius * normSq (inverse.eval host - parameter⁻¹)) * normSq slope := by
  intro base reading slope baseSlope
  let common := sumFin (fun row => (rows.val row).eval host * parameter⁻¹ ^ (row.val + 1))
  let modeled := (rows.reciprocalPolynomial inverse).eval host
  have baseError := rows.reciprocal_x_variation box base host parameter⁻¹ baseInside hostInside radius actualBound
  have inverseError := rows.reciprocalPolynomial_error inverse box radius radiusNonnegative
    (rows.reciprocalVariationBound box radius) rfl host parameter⁻¹ hostInside ordinaryBound actualBound
  have gap := (normSq_sub_le_via reading common modeled).trans
    (mul_le_mul_of_nonneg_left_direct
      (add_le_add_direct baseError ((normSq_sub_symm common modeled).trans_le inverseError)) (by decide))
  have difference : reading * slope - modeled * slope = (reading - modeled) * slope := by ring1
  change normSq (reading * slope - modeled * slope) ≤ _
  rw [difference, normSq_mul]
  exact mul_le_mul_of_nonneg_right_direct gap (normSq_nonneg slope)

/-- Compare the fixed branch increment and the opposite affine increment at their original endpoints.

The regular density is read from the same paid inverse point as the
branch slope. Away from the branch center it is the original full
reciprocal sum times that slope. The bound retains the actual coefficient
and chord discrepancies with the affine primitive's own readings.
-/
public theorem signed_pullback_error (support : FixedSlopeSupport source higher)
    {coefficients : GaussianVector curve.differentialDimension} (rows : curve.RowPolynomials coefficients)
    {first last : Canonical} (firstInside : support.cap.box.Contains first)
    (lastInside : support.cap.box.Contains last)
    {inside : (support.cap.neighborhoods.box index).Contains first}
    (coordinate : Coordinate support.cap.neighborhoods index first inside) (nonzero : first ≠ 0)
    (inverseDepth reciprocalDepth stage : Nat) (paid : quarterRadius 1 stage ≤ support.anchor.targetBudget)
    (primitive : DensePrimitive
      (rows.polynomialDensity support.anchor source.neighborhoods.sheetsPositive inverseDepth reciprocalDepth)
      support.cap.box)
    {ordinaryCoefficient : CoefficientPolynomial} {ordinaryBox : Box}
    (ordinary : DensePrimitive ordinaryCoefficient ordinaryBox) {ordinaryStart ordinaryStop : Canonical}
    (ordinaryFirstInside : ordinaryBox.Contains ordinaryStart)
    (ordinaryLastInside : ordinaryBox.Contains ordinaryStop) :
    let base := coordinate.paidReading stage
    let reading := sumFin (fun row => (rows.val row).eval base * first⁻¹ ^ (row.val + 1))
    let slope := coordinate.paidSlope.sample stage
    normSq ((primitive.value.eval last - primitive.value.eval first) +
        (ordinary.value.eval ordinaryStop - ordinary.value.eval ordinaryStart)) ≤
      signedPullbackError primitive ordinary first last ordinaryStart ordinaryStop slope
        (reading * slope)
        (rows.polynomialDensityError support.anchor support.cap.box inverseDepth reciprocalDepth stage) := by
  intro base reading slope
  have width := support.density_error_le_reciprocal_mul_slope rows firstInside coordinate nonzero
    inverseDepth reciprocalDepth stage paid
  exact signed_pullback_pair_error_le primitive ordinary firstInside lastInside ordinaryFirstInside ordinaryLastInside
    slope (reading * slope) _ ((normSq_sub_symm _ _).trans_le width)

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.Cap.FixedSlopeSupport
