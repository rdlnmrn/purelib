module

import Purelib.Curves.Superelliptic.Infinity.CapRim.Movement.Spatial.AngularDepth
public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.RimParameters.Orientation.AngularFloor
public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.RimParameters.Orientation.AngularCapacity
public import Purelib.Integration.Energy.AffineTriangle.InversePowerOrientation.AngularBudget
import Purelib.LinearAlgebra.Gaussian.Energy

/-! # Select the original rim's common depth from its retained angular payments -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments

open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Integration.Energy.AffineTriangle (angularBudgetCoefficient angularBudgetCoefficient_nonnegative)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

variable {sheets : Nat} {curve : Curve sheets} {products : RootProducts curve}
  {charts : ComponentCoordinates products} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}

/-- Select a common extra depth paying every original signed source's relative angular budget.

The finite signed source table gives the common positive coefficient.
The existing reciprocal chart indices and ordinary ambient box give
the shared capacity. The original chord request and spatial floor
remain inputs to the same depth choice.
-/
public def prepareOriginalRimAngularDepth
    (grid : BoundaryGrid retained neighborhoods higher movementStart)
    (maximum : Rational) (positive : 0 < maximum) (minimum : Nat) :
    let angular := grid.prepareAngularFloor
    let capacity := grid.prepareAngularCapacity
    let rate : Rational := 2 * (1024 + 1)
    {depth : Nat // minimum ≤ depth ∧
      angularBudgetCoefficient capacity.val rate * quarterRadius 1 depth < (angular.val / 4) ^ 2 ∧
      quarterRadius ((1024 : Rational) ^ 2) depth < (maximum / 2) ^ 2 ∧
      quarterRadius 1 depth < maximum / 2} := by
  intro angular capacity rate
  exact prepareRimAngularDepth angular.val (angularBudgetCoefficient capacity.val rate) maximum angular.property.1
    (angularBudgetCoefficient_nonnegative _ _) positive minimum

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
