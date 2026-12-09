module

public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.RimParameters.Orientation.AngularFloor
public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.RimParameters.Orientation.AngularCapacity
import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.RimParameters.Orientation.ClockWidth
public import Purelib.Integration.Energy.AffineTriangle.InversePowerOrientation.AngularBudget
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-! # Pay the exact signed source child's orientation from its common rim budgets -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments

open Purelib.Data
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq)
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Affine.Segment.ForwardDirection (coordinateLength)
open Purelib.Integration.Energy.AffineTriangle
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)

variable {sheets : Nat} {curve : Curve sheets} {products : RootProducts curve}
  {charts : ComponentCoordinates products} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}

set_option cleanup.letToHave false in
/-- The uniform depth, endpoint, and chord bounds pay the actual affine source child.

The exact signed determinant and exact two base points come from the
retained original source. The squared clock width identifies the
common depth. The same reciprocal chart and its original ambient
lower floor supply the nonlinear coefficients.
-/
public theorem sourceChild_joinedInversePowerPaid
    (grid : BoundaryGrid retained neighborhoods higher movementStart)
    (source : Fin grid.sources.positions.length) (depth : Nat)
    (edge : Subdivision.ParameterEdge) (member : edge ∈ Subdivision.dyadicEdges depth .first .last)
    (chart : Fin products.components.components.length) (first successor : Canonical)
    (angular capacity rate allowance firstError finishError : Rational)
    (positive : 0 < angular) (sourceAngular : angular ≤ grid.angularCoefficient source)
    (capacityOne : 1 ≤ capacity) (rateNonnegative : 0 ≤ rate)
    (baseCapacity : grid.framed.bank.ambient.normSqBound ≤ capacity)
    (chartCapacity : inversePowerChartCapacity ⟨curve.infinityBasePower, curve.infinityBasePower_pos⟩
      (retained.seed chart).domain grid.angularQuadranceFloor ≤ capacity)
    (firstLower : grid.angularQuadranceFloor ≤ normSq first)
    (allowanceNonneg : 0 ≤ allowance) (joinBound : allowance ≤ quarterRadius 1 depth)
    (firstErrorNonnegative : 0 ≤ firstError)
    (startBound : firstError ≤ (quarterRadius 1 depth) ^ 2)
    (finishBound : finishError ≤ (quarterRadius 1 depth) ^ 2)
    (chord : coordinateLength (first - successor) ≤ rate * (edge.right.parameter - edge.left.parameter))
    (cutoff : angularBudgetCoefficient capacity rate * quarterRadius 1 depth < (angular / 4) ^ 2) :
    let occurrence := grid.occurrences.get source
    let delta := edge.right.parameter - edge.left.parameter
    let angle := (delta * Affine.Triangle.determinant 0 occurrence.key.1 occurrence.key.2) / 4
    JoinedInversePowerPaid ⟨curve.infinityBasePower, curve.infinityBasePower_pos⟩ (retained.seed chart).domain
      first successor (occurrence.point edge.left.parameter) (occurrence.point edge.right.parameter)
      grid.angularQuadranceFloor allowance firstError finishError angle := by
  intro occurrence delta angle
  let degree : Nat.Positive.RootDegree := ⟨curve.infinityBasePower, curve.infinityBasePower_pos⟩
  let box := (retained.seed chart).domain
  let lower := grid.angularQuadranceFloor
  have widths := originalChild_clockWidth depth edge member
  have widthPositive : 0 < delta := widths.1
  have angleRead : grid.angularCoefficient source * delta = angle := by
    change Affine.Triangle.determinant 0 occurrence.key.1 occurrence.key.2 / 4 * delta = _
    dsimp only [angle]
    simp only [Rat.Fraction.Field.div_eq_mul_inv_direct]
    ring1
  have paidAngle : angular * delta ≤ angle :=
    (Arithmetic.mul_le_mul_of_nonneg_right_direct sourceAngular widthPositive.le).trans_eq angleRead
  have startCapacity := (grid.sourcePoint_normSq_le source edge.left.inside).trans baseCapacity
  have finishCapacity := (grid.sourcePoint_normSq_le source edge.right.inside).trans baseCapacity
  have joinCapacity := (inversePowerChartCapacity_join_le degree box lower).trans chartCapacity
  have taylorCapacity := (inversePowerChartCapacity_remainder_le degree box grid.angularQuadranceFloor_pos
    firstLower).trans chartCapacity
  have fourth : (quarterRadius 1 depth) ^ 2 = delta ^ 4 :=
    (congrArg (fun value : Rational => value ^ (2 : Nat)) widths.2.2.symm).trans (by ring1)
  have widthCutoff : angularBudgetCoefficient capacity rate * delta ^ 2 < (angular / 4) ^ 2 :=
    (congrArg (angularBudgetCoefficient capacity rate * ·) widths.2.2).trans_lt cutoff
  exact joinedInversePowerPaid_of_dyadicBudget degree box grid.angularQuadranceFloor_pos positive widthPositive
    widths.2.1 capacityOne rateNonnegative paidAngle startCapacity finishCapacity joinCapacity taylorCapacity
    allowanceNonneg (joinBound.trans_eq widths.2.2.symm) firstErrorNonnegative (startBound.trans_eq fourth)
    (finishBound.trans_eq fourth) chord widthCutoff

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
