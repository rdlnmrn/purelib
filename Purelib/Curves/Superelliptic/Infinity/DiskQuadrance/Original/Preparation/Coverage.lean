module

import Purelib.Curves.Superelliptic.Infinity.CapRim.Movement.SpatialAngularDepthOriginal.Coverage
public import Purelib.Curves.Superelliptic.Infinity.CapRim.Movement.SpatialAngularDepth.Original

/-! # Angular and chord bounds at the original rim refinement depth -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments

open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Integration.Energy.AffineTriangle (angularBudgetCoefficient)

variable {sheets : Nat} {curve : Curve sheets} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree}

variable {products : RootProducts curve} {charts : ComponentCoordinates products}
  {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start} {movementStart : Nat}

set_option cleanup.letToHave false in
/-- The scalar angular and chord bounds paid by the original refinement depth.

The grid supplies its original angular capacity and floor. The paid
chord maximum bounds the squared displacement and tail at that depth.
-/
@[expose] public def OriginalDiskRimDepthPaid
    (grid : BoundaryGrid retained neighborhoods higher movementStart)
    (maximum : Rational) (depth : Nat) : Prop :=
  let capacity := grid.prepareAngularCapacity
  let angular := grid.prepareAngularFloor
  let rate : Rational := 2 * (1024 + 1)
  0 ≤ maximum ∧
    angularBudgetCoefficient capacity.val rate * quarterRadius 1 depth < (angular.val / 4) ^ 2 ∧
    quarterRadius ((1024 : Rational) ^ 2) depth ≤ (maximum / 2) ^ 2 ∧
    quarterRadius 1 depth ≤ maximum / 2

set_option cleanup.letToHave false in
/-- The original covered refinement pays the scalar bounds for the disk-chord maximum. -/
public theorem originalDiskRimDepthPaid_of_le
    (grid : BoundaryGrid retained neighborhoods higher movementStart)
    (maximum : Rational) (positive : 0 < maximum) (minimum depth : Nat)
    (covered : (prepareOriginalRimAngularDepth grid maximum positive minimum).val ≤ depth) :
    OriginalDiskRimDepthPaid grid maximum depth := by
  have paid := originalRimAngularDepth_paid_of_le grid maximum positive minimum depth covered
  exact ⟨positive.le, paid.1, paid.2.1.le, paid.2.2.le⟩

universe u

/-- Supply the original depth payment to a construction at the same scalar maximum. -/
@[inline] public def withOriginalDiskRimDepthPaid {Result : Sort u}
    (grid : BoundaryGrid retained neighborhoods higher movementStart)
    (maximum : Rational) (positive : 0 < maximum) (minimum depth : Nat)
    (covered : (prepareOriginalRimAngularDepth grid maximum positive minimum).val ≤ depth)
    (produce : OriginalDiskRimDepthPaid grid maximum depth → Result) : Result :=
  produce (originalDiskRimDepthPaid_of_le grid maximum positive minimum depth covered)

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
