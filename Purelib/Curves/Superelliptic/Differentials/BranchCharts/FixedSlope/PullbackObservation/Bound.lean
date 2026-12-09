module

public import Purelib.Curves.Superelliptic.Differentials.BranchCharts.FixedSlope.Pullback.Observation
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # Uniform bounds on the errors and measured tangent of one reciprocal row -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.Cap.FixedSlopeSupport

open Purelib.Data
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_zero)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq normSq_nonneg)
open Rat.Fraction (Rational)
open Rat.Fraction.Cast.Order (natCast_le_direct)
open Rat.Fraction.Order.Arithmetic
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (denseLipschitzBound denseLipschitzBound_pos)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {coefficients : GaussianVector curve.differentialDimension}

set_option cleanup.letToHave false in
/-- Uniform error ceilings and a tangent ceiling bound the same ordinary coefficient estimate.

The common reciprocal radius stays fixed. The two absolute reading
errors and the paid tangent quadrance are bounded independently while
the same saved row-polynomial variation coefficients are retained.
-/
public theorem ordinaryTangentCoefficientError_le (rows : curve.RowPolynomials coefficients) (box : Box)
    {radius baseError reciprocalError baseUpper reciprocalUpper slopeUpper : Rational}
    (radiusNonnegative : 0 ≤ radius) (baseNonnegative : 0 ≤ baseError) (reciprocalNonnegative : 0 ≤ reciprocalError)
    (basePaid : baseError ≤ baseUpper) (reciprocalPaid : reciprocalError ≤ reciprocalUpper)
    (slope : Canonical) (slopePaid : normSq slope ≤ slopeUpper) :
    let baseSlope := ((sheets - 1 : Nat) : Rational) * sumFin (fun row =>
      denseLipschitzBound (rows.val row) box * radius ^ (row.val + 1))
    ordinaryTangentCoefficientError rows box radius baseError reciprocalError slope ≤
      2 * (baseSlope * baseUpper + rows.reciprocalVariationBound box radius * reciprocalUpper) * slopeUpper := by
  intro baseSlope
  let weight (row : Fin (sheets - 1)) := denseLipschitzBound (rows.val row) box * radius ^ (row.val + 1)
  let variation := rows.reciprocalVariationBound box radius
  have weightNonnegative (row : Fin (sheets - 1)) : 0 ≤ weight row :=
    mul_nonneg_direct (denseLipschitzBound_pos (rows.val row) box).le (pow_nonneg_direct radiusNonnegative _)
  have sumNonnegative : 0 ≤ sumFin weight :=
    (sumFin_zero (n := sheets - 1) (K := Rational)).symm.trans_le
      (sumFin_le (left := fun _ => 0) (right := weight) weightNonnegative)
  have baseSlopeNonnegative : 0 ≤ baseSlope :=
    mul_nonneg_direct (natCast_le_direct (Nat.zero_le _)) sumNonnegative
  have variationNonnegative := rows.reciprocalVariationBound_nonnegative box radius radiusNonnegative
  have total := add_le_add_direct (mul_le_mul_of_nonneg_left_direct basePaid baseSlopeNonnegative)
    (mul_le_mul_of_nonneg_left_direct reciprocalPaid variationNonnegative)
  have upperSum : 0 ≤ baseSlope * baseUpper + variation * reciprocalUpper := by
    have both := add_le_add_direct
      (mul_nonneg_direct baseSlopeNonnegative (baseNonnegative.trans basePaid))
      (mul_nonneg_direct variationNonnegative (reciprocalNonnegative.trans reciprocalPaid))
    exact (show (0 : Rational) = 0 + 0 from rfl).trans_le both
  have upperNonnegative := mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) upperSum
  change 2 * (baseSlope * baseError + variation * reciprocalError) * normSq slope ≤ _
  exact mul_le_mul_direct (mul_le_mul_of_nonneg_left_direct total (by decide : (0 : Rational) ≤ 2))
    slopePaid (normSq_nonneg slope) upperNonnegative

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.Cap.FixedSlopeSupport
