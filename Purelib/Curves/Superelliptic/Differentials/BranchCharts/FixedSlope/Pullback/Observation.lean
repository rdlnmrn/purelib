module

import Purelib.Curves.Superelliptic.Differentials.BranchCharts.FixedSlope.Pullback
public import Purelib.Curves.Superelliptic.Differentials.BranchCharts.Pullback
public import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Boundary.Observation
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # Tangent coefficient error from the original paid reciprocal and base observations -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.Cap.FixedSlopeSupport

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_zero)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_le_direct)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Curve.RowPolynomials.BoundaryPrimitive (ReciprocalObservation)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {original : Neighborhoods curve} {index : Fin curve.polynomial.natDegree}
  {coefficients : GaussianVector curve.differentialDimension}

/-- The reciprocal row variation multiplies the base and reciprocal errors at the retained branch tangent.

The common box controls variation of the original base rows. The same
reciprocal radius bounds the powers of both inverse readings; the
original paid tangent multiplies the resulting coefficient error.
-/
@[expose] public def ordinaryTangentCoefficientError (rows : curve.RowPolynomials coefficients) (box : Box)
    (radius baseError reciprocalError : Rational) (slope : Canonical) : Rational :=
  let baseSlope := ((sheets - 1 : Nat) : Rational) * sumFin (fun row =>
    Bounds.Box.denseLipschitzBound (rows.val row) box * radius ^ (row.val + 1))
  2 * (baseSlope * baseError + rows.reciprocalVariationBound box radius * reciprocalError) * normSq slope

/-- Bound the tangent coefficient at the same cap observation and ordinary host as the saved comparison.

The coordinate reads the actual cap sample at a stage covered by the
reciprocal payment. The base comparison and the slope use the same
coordinate at the same inverse stage. The ordinary polynomial is the
stored complete-row polynomial of the retained inverse value.
-/
public theorem ordinary_tangentCoefficient_gap_le_of_observation (rows : curve.RowPolynomials coefficients)
    {cap ordinary : GeometricApproximation} {capStage : Nat}
    {inside : (original.box index).Contains (cap.sample capStage)}
    (coordinate : Coordinate original index (cap.sample capStage) inside) (pointStage : Nat)
    (inverse ordinaryPolynomial : CoefficientPolynomial)
    (ordinaryRead : ordinaryPolynomial = rows.reciprocalPolynomial inverse) (box : Box)
    (host : Canonical) (hostInside : box.Contains host) (baseInside : box.Contains (coordinate.paidReading pointStage))
    {ordinaryLower tolerance : Rational} {capStart ordinaryStart : Nat} {reciprocalTarget : Rational}
    (observed : ReciprocalObservation cap ordinary (inverse.eval host) ordinaryLower tolerance
      capStart ordinaryStart reciprocalTarget)
    (later : observed.1.leftIndex ≤ capStage) (baseError : Rational)
    (basePaid : normSq (coordinate.paidReading pointStage - host) ≤ baseError) :
    let base := coordinate.paidReading pointStage
    let slope := coordinate.paidSlope.sample pointStage
    let reading := sumFin (fun row => (rows.val row).eval base * (cap.sample capStage)⁻¹ ^ (row.val + 1))
    normSq (reading * slope - ordinaryPolynomial.eval host * slope) ≤
      ordinaryTangentCoefficientError rows box observed.2.2.val baseError
        (2 * (tolerance + reciprocalTarget)) slope := by
  intro base slope reading
  let radius := observed.2.2.val
  let variation := rows.reciprocalVariationBound box radius
  let weight (row : Fin (sheets - 1)) := Bounds.Box.denseLipschitzBound (rows.val row) box * radius ^ (row.val + 1)
  let baseSlope := ((sheets - 1 : Nat) : Rational) * sumFin weight
  have nonnegative := observed.2.2.property.1
  have modeled := observed.2.2.property.2.1
  have actual := observed.2.2.property.2.2 capStage later
  have weightNonnegative (row : Fin (sheets - 1)) : 0 ≤ weight row :=
    mul_nonneg_direct (Bounds.Box.denseLipschitzBound_pos (rows.val row) box).le
      (pow_nonneg_direct nonnegative (row.val + 1))
  have sumNonnegative : 0 ≤ sumFin weight :=
    (sumFin_zero (n := sheets - 1) (K := Rational)).symm.trans_le
      (sumFin_le (left := fun _ => 0) (right := weight) weightNonnegative)
  have baseSlopeNonnegative : 0 ≤ baseSlope :=
    mul_nonneg_direct (natCast_le_direct (Nat.zero_le _)) sumNonnegative
  have variationNonnegative : 0 ≤ variation := rows.reciprocalVariationBound_nonnegative box radius nonnegative
  have original := ordinary_tangentCoefficient_gap_le rows coordinate pointStage inverse box host
    hostInside baseInside radius nonnegative modeled actual.2.1
  have scalar := add_le_add_direct (mul_le_mul_of_nonneg_left_direct basePaid baseSlopeNonnegative)
    (mul_le_mul_of_nonneg_left_direct actual.2.2 variationNonnegative)
  have scaled := mul_le_mul_of_nonneg_right_direct
    (mul_le_mul_of_nonneg_left_direct scalar (by decide : (0 : Rational) ≤ 2)) (normSq_nonneg slope)
  have read := congrArg (fun p : CoefficientPolynomial => normSq (reading * slope - p.eval host * slope))
    ordinaryRead
  exact read.trans_le (original.trans scaled)

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.Cap.FixedSlopeSupport
