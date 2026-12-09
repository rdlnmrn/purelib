module

import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.RimParameters.Orientation.Payment
public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.RimParameters.Orientation.AngularFloor
public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.RimParameters.Orientation.AngularCapacity
public import Purelib.Integration.Energy.AffineTriangle.InversePowerOrientation.AngularBudget
import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.RimParameters.Orientation
import Purelib.Data.Gaussian.Norm.Basic
/-! # Positive orientation of the original source child and its joined successor -/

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
/-- A common angular depth and endpoint observation orient the actual joined source child.

The two inverse-power endpoint estimates read the child's exact directed
affine points. The actual terminal-to-successor join and the relative
chord bound use the same sampled points in the original chart.
-/
public theorem sourceChild_reverseCrossEnergy_pos_of_budgets
    (grid : BoundaryGrid retained neighborhoods higher movementStart)
    (source : Fin grid.sources.positions.length) (depth : Nat)
    (intervals : List Subdivision.ParameterEdge)
    (intervalsRead : intervals = Subdivision.dyadicEdges depth .first .last)
    (ordinal : Fin intervals.length)
    (chart : Fin products.components.components.length) (first terminal successor : Canonical)
    (allowance firstError finishError : Rational) :
    let angular := grid.prepareAngularFloor
    let capacity := grid.prepareAngularCapacity
    let rate : Rational := 2 * (1024 + 1)
    let degree : Nat.Positive.RootDegree := ⟨curve.infinityBasePower, curve.infinityBasePower_pos⟩
    let box := (retained.seed chart).domain
    let lower := grid.angularQuadranceFloor
    let edge := intervals.get ordinal
    let occurrence := grid.occurrences.get source
    let baseStart := occurrence.point edge.left.parameter
    let baseFinish := occurrence.point edge.right.parameter
    box.Contains first → box.Contains terminal → box.Contains successor →
    lower ≤ normSq first → lower ≤ normSq terminal → lower ≤ normSq successor →
    coordinateLength (terminal - successor) ≤ allowance →
    0 ≤ allowance → allowance ≤ quarterRadius 1 depth →
    normSq ((first ^ degree.value)⁻¹ - baseStart) ≤ firstError →
    normSq ((terminal ^ degree.value)⁻¹ - baseFinish) ≤ finishError →
    firstError ≤ (quarterRadius 1 depth) ^ 2 → finishError ≤ (quarterRadius 1 depth) ^ 2 →
    coordinateLength (first - successor) ≤ rate * (edge.right.parameter - edge.left.parameter) →
    angularBudgetCoefficient capacity.val rate * quarterRadius 1 depth < (angular.val / 4) ^ 2 →
    0 < crossEnergy successor first := by
  intro angular capacity rate degree box lower edge occurrence baseStart baseFinish firstInside terminalInside
    successorInside firstLower terminalLower successorLower join allowanceNonnegative allowanceWidth startRead
    finishRead startBound finishBound chord cutoff
  have geometry := sourceChild_crossEnergy_margin (grid := grid) source depth intervals intervalsRead ordinal
  have member : edge ∈ Subdivision.dyadicEdges depth .first .last :=
    Eq.mp (congrArg (fun word => edge ∈ word) intervalsRead) (List.getElem_mem ordinal.isLt)
  have rateNonnegative : 0 ≤ rate := by decide +kernel
  have errorNonnegative : 0 ≤ firstError := (Gaussian.Norm.Basic.normSq_nonneg _).trans startRead
  have paid := sourceChild_joinedInversePowerPaid grid source depth edge member chart first successor
    angular.val capacity.val rate allowance firstError finishError angular.property.1 (angular.property.2 source)
    capacity.property.1 rateNonnegative capacity.property.2.1 (capacity.property.2.2 chart) firstLower
    allowanceNonnegative allowanceWidth errorNonnegative startBound finishBound chord cutoff
  exact reverse_crossEnergy_pos_of_joined_inversePower_payment degree box grid.angularQuadranceFloor_pos geometry.1
    firstInside terminalInside successorInside firstLower terminalLower successorLower join geometry.2
    startRead finishRead paid

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
