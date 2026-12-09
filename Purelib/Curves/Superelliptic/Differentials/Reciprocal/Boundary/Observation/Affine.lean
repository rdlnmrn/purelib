module

public import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Boundary.Observation
import Purelib.Data.Gaussian.Norm.Reciprocal
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Complete affine coefficient from a paid reciprocal observation -/

namespace Purelib.Curves.Superelliptic.Curve.RowPolynomials.BoundaryPrimitive

open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_mul normSq_nonneg)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {coefficients : GaussianVector curve.differentialDimension}

/-- Pay the complete reciprocal row difference at the actual fixed ordinary point.

The fixed Model bound and the original positive denominator floor
supply a common radius independent of the observation tolerance. Every
weighted row is read at the same point with the same signed tangent.
-/
public theorem affineCoefficient_gap_le_of_observation
    (rows : curve.RowPolynomials coefficients)
    (inverse polynomial : CoefficientPolynomial) (read : polynomial = rows.reciprocalPolynomial inverse)
    (box : Box) (point : Canonical) (inside : box.Contains point)
    (modelBound : Rational) (modelUpper : normSq (inverse.eval point) ≤ modelBound)
    {remote ordinary : GeometricApproximation} {ordinaryLower tolerance target : Rational}
    {remoteStart ordinaryStart : Nat} (ordinaryPositive : 0 < ordinaryLower)
    (observed : ReciprocalObservation remote ordinary (inverse.eval point) ordinaryLower tolerance
      remoteStart ordinaryStart target)
    (stage : Nat) (later : observed.1.leftIndex ≤ stage) (tangent : Canonical) :
    let radius := max modelBound (ordinaryLower / 4)⁻¹
    let reading := sumFin (fun row => (rows.val row).eval point * (remote.sample stage)⁻¹ ^ (row.val + 1))
    normSq (polynomial.eval point * tangent - reading * tangent) ≤
      rows.reciprocalVariationBound box radius * (2 * (tolerance + target)) * normSq tangent := by
  intro radius reading
  let bound := rows.reciprocalVariationBound box radius
  have modelPaid : normSq (inverse.eval point) ≤ radius := modelUpper.trans (Basic.le_max_left _ _)
  have radiusNonnegative := (normSq_nonneg (inverse.eval point)).trans modelPaid
  have actual := observed.2.2.property.2.2 stage later
  have floorPositive : 0 < ordinaryLower / 4 :=
    Field.div_pos_direct ordinaryPositive (by decide)
  have reciprocalPaid := (Purelib.Data.Gaussian.Norm.Reciprocal.normSq_le floorPositive actual.1).trans
    (Basic.le_max_right modelBound _)
  have raw := rows.reciprocalPolynomial_error inverse box radius radiusNonnegative bound rfl point
    (remote.sample stage)⁻¹ inside modelPaid reciprocalPaid
  have polynomialRead := congrArg (fun p : CoefficientPolynomial => normSq (p.eval point - reading)) read
  have paid := polynomialRead.trans_le
    (raw.trans (mul_le_mul_of_nonneg_left_direct actual.2.2
      (rows.reciprocalVariationBound_nonnegative box radius radiusNonnegative)))
  have factored : polynomial.eval point * tangent - reading * tangent =
      (polynomial.eval point - reading) * tangent := by ring1
  rw [factored, normSq_mul]
  exact mul_le_mul_of_nonneg_right_direct paid (normSq_nonneg tangent)

end Purelib.Curves.Superelliptic.Curve.RowPolynomials.BoundaryPrimitive
