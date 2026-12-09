module

public import Purelib.Curves.Superelliptic.Differentials.BranchCharts.Pullback
import Purelib.Curves.Superelliptic.Charts.Branch.Inverse
import Purelib.Data.Gaussian.Norm.Reciprocal
import Purelib.Data.Gaussian.Power
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # A uniform tangent ceiling on the original branch parameter box -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.Coordinate

open Purelib.Data
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq normSq_mul normSq_nonneg)
open Rat.Fraction.Order.Arithmetic
open Purelib.Geometry.Rational
open Purelib.Polynomial.Dense.Gaussian
open Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation.Track.Inverse.Neighborhood (CoordinateSamples Sample)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {family : Neighborhoods curve}
  {index : Fin curve.polynomial.natDegree} {point : Canonical} {inside : (family.box index).Contains point}

/-- A bounded parameter power and a positive denominator floor pay the tangent product. -/
private theorem normSq_rate_le (scale point denominator : Canonical) (exponent : Nat)
    {upper floor : Rat.Fraction.Rational} (pointBound : normSq point ≤ upper) (positive : 0 < floor)
    (lower : floor ≤ normSq denominator) :
    normSq ((scale * point ^ exponent) * denominator⁻¹) ≤ normSq scale * (upper ^ exponent * floor⁻¹) := by
  have reciprocal : normSq denominator⁻¹ ≤ floor⁻¹ :=
    Gaussian.Norm.Reciprocal.normSq_le positive lower
  have power : normSq point ^ exponent ≤ upper ^ exponent :=
    pow_le_pow_direct (normSq_nonneg point) pointBound exponent
  have upperPower : 0 ≤ upper ^ exponent := pow_nonneg_direct ((normSq_nonneg point).trans pointBound) exponent
  have product := mul_le_mul_direct power reciprocal (normSq_nonneg denominator⁻¹) upperPower
  calc
    _ = normSq scale * (normSq point ^ exponent * normSq denominator⁻¹) := by
      rw [normSq_mul, normSq_mul, Gaussian.Power.normSq_pow, Rat.Fraction.Field.mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left_direct product (normSq_nonneg scale)

set_option cleanup.letToHave false in
/-- The paid tangent at any original parameter has a stage-independent norm-square ceiling.

The original parameter box bounds the power derivative. The same paid
inverse coordinate uses the positive derivative floor of its original
higher-degree separation at every observation stage.
-/
public theorem paidSlope_normSq_le (coordinate : Coordinate family index point inside)
    (higher : 1 < curve.polynomial.natDegree) (stage : Nat) :
    normSq (coordinate.paidSlope.sample stage) ≤ normSq (sheets : Canonical) *
      ((family.box index).diagonalSq ^ (sheets - 1) * (family.separation higher).margin⁻¹) := by
  let inverse := family.inverseNeighborhood higher index
  let cache := coordinate.inverseCoordinate higher
  let samples := CoordinateSamples.ofCoordinate (neighborhood := inverse) cache
  let sample := Sample.ofCoordinate (neighborhood := inverse) cache stage
  let denominator := (GCD.derivative curve.polynomial).eval (coordinate.paidReading stage)
  have read : samples.geometric.sample stage = coordinate.paidReading stage :=
    coordinate.inverseSample_reading higher stage
  have lower : (family.separation higher).margin ≤ normSq denominator := by
    have paid := sample.reading_derivative_lower
    change (family.separation higher).margin ≤
      normSq ((GCD.derivative curve.polynomial).eval (samples.geometric.sample stage)) at paid
    rw [read] at paid
    exact paid
  have pointBound := (family.box index).normSq_sub_le_diagonalSq inside (family.zero_inside index)
  rw [Gaussian.Basic.sub_zero] at pointBound
  have measured := normSq_rate_le (sheets : Canonical) point denominator (sheets - 1)
    pointBound (family.separation higher).margin_pos lower
  exact (congrArg normSq (coordinate.paidSlope_sample stage)).trans_le measured

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.Coordinate
