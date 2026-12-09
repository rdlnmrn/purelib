module

public import Purelib.Curves.Superelliptic.Infinity.CapRim.Movement.SpatialAngularDepth.Original
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # Angular and chord requests under a finer original refinement -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments

open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_antitone)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Integration.Energy.AffineTriangle (angularBudgetCoefficient angularBudgetCoefficient_nonnegative)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

variable {sheets : Nat} {curve : Curve sheets} {products : RootProducts curve}
  {charts : ComponentCoordinates products} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}

open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction.Order.Arithmetic (mul_le_mul_of_nonneg_left_direct sq_nonneg_direct)

/-- A finer depth retains the original angular and chord requests.

The same signed source capacity and angular floor determine the cutoff.
Both original radius estimates remain strict at the finer depth.
-/
public theorem originalRimAngularDepth_paid_of_le
    (grid : BoundaryGrid retained neighborhoods higher movementStart)
    (maximum : Rational) (positive : 0 < maximum) (minimum depth : Nat)
    (covered : (prepareOriginalRimAngularDepth grid maximum positive minimum).val ≤ depth) :
    let capacity := grid.prepareAngularCapacity
    let angular := grid.prepareAngularFloor
    let rate : Rational := 2 * (1024 + 1)
    angularBudgetCoefficient capacity.val rate * quarterRadius 1 depth < (angular.val / 4) ^ 2 ∧
      quarterRadius ((1024 : Rational) ^ 2) depth < (maximum / 2) ^ 2 ∧
      quarterRadius 1 depth < maximum / 2 := by
  intro capacity angular rate
  let selected := prepareOriginalRimAngularDepth grid maximum positive minimum
  have smaller : quarterRadius 1 depth ≤ quarterRadius 1 selected.val :=
    quarterRadius_antitone (by decide) covered
  refine ⟨?_, ?_, smaller.trans_lt selected.property.2.2.2⟩
  · exact (mul_le_mul_of_nonneg_left_direct smaller
      (angularBudgetCoefficient_nonnegative _ _)).trans_lt selected.property.2.1
  · exact (quarterRadius_antitone (sq_nonneg_direct (1024 : Rational)) covered).trans_lt
      selected.property.2.2.1

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
