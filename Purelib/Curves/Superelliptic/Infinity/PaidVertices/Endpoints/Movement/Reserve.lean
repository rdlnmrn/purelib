module

import Purelib.Curves.Superelliptic.Infinity.PaidVertices.Endpoints.Movement.Native
public import Purelib.Curves.Superelliptic.Infinity.PaidVertices.Endpoints
public import Purelib.Curves.Superelliptic.Infinity.PaidVertices.NativeTransport.Reserve
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativeTransport.Movement
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Repay the complete original trace at a strict spatial child reserve -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.ComponentSampling.PaidVertices

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open SourceComponentSampling (BranchPayments)

open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat
open Fraction.Order
open Fraction (Rational)
open Purelib.Approximation.Rational.Budget
open ComponentPoint.NativeTransport.WithChords (countError_lt)
open Purelib.Geometry.Rational.Affine.Segment.ForwardDirection (coordinateLength)
open ComponentPoint (boundaryParameterAt castWord)
open ComponentPoint.NativeSteps (Chords)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {initial requested : Nat}
  (radius : ParameterRadius retained movementStart) (branch : BranchPayments retained radius)
  {degree : Nat.Positive.RootDegree}
  {budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
    (saved.framed.bank.radius ^ 2)⁻¹ degree}
  (vertices : PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
    (sheet := sheet) radius branch initial requested degree budget)
  (intervals : List Subdivision.ParameterEdge) {spatialDepth : Nat}
  (intervalsRead : intervals = Subdivision.dyadicEdges spatialDepth .first .last)
  (additional : Nat) (depthRead : depth radius branch vertices = spatialDepth + additional)

open Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision
  (Endpoint EndpointWord dyadicEdges dyadicTargets)

set_option cleanup.letToHave false in
/-- The actual paid source reserves one strict error allowance for every original spatial subdivision. -/
@[expose] public def NativeMovementReserveBound : Prop :=
  ∀ (reserve : Rational) (_positive : 0 < reserve)
    (held : NativeMovement radius branch vertices (nativeMovementTolerance radius branch vertices reserve))
    (stage : Nat) (_later : held.val ≤ stage) (child : Fin intervals.length),
    let first := leftEndpoint radius branch vertices intervals intervalsRead additional depthRead child
    let last := rightEndpoint radius branch vertices intervals intervalsRead additional depthRead child
    let edge := intervals.get child
    let rate := Chords.movementRate saved source
    coordinateLength (first.boundaryParameter.sample stage - last.boundaryParameter.sample stage) <
      2 * (rate * (edge.right.parameter - edge.left.parameter)) + reserve

set_option cleanup.letToHave false in
/-- The same original native comparison stage pays each retained spatial child below its strict reserve.

The original spatial count does not exceed the selected complete native
count. The common trace comparison already controls every original
native step, and the per-term schedule pays the complete possible sum.
-/
public theorem childMovement_lt_reserve :
    NativeMovementReserveBound radius branch vertices intervals intervalsRead additional depthRead := by
  intro reserve positive held stage later child first last edge rate
  let actual : Transport radius branch vertices := transport radius branch vertices
  let trace := actual.2.2.2.2.2.1
  let error := nativeMovementTolerance radius branch vertices reserve
  let parameterAt := vertices.parameter.val
  let lower := actual.1
  let path := held.property stage later
  have movement := childMovement_le radius branch vertices intervals intervalsRead additional depthRead child
    parameterAt lower actual.2.2.2.2.1.val trace.val trace.property.1 rate error stage path
  let width := 2 ^ additional
  let count := 2 ^ depth radius branch vertices
  have laterDepth : additional ≤ depth radius branch vertices :=
    (Nat.le_add_left _ _).trans_eq depthRead.symm
  have countBound : width ≤ count := Nat.pow_le_pow_right (by decide) laterDepth
  let halfPositive := Field.div_pos_direct positive (by decide : (0 : Rational) < 2)
  have errorNonnegative : 0 ≤ error := (Aggregate.perTerm_positive halfPositive count).le
  have allowed : (width : Rational) * error ≤ (count : Rational) * error :=
    Arithmetic.mul_le_mul_of_nonneg_right_direct (Fraction.Cast.Order.natCast_le_direct countBound) errorNonnegative
  have remainder : 2 * ((width : Rational) * error) < reserve :=
    (Arithmetic.mul_le_mul_of_nonneg_left_direct allowed (by decide : (0 : Rational) ≤ 2)).trans_lt
      (countError_lt reserve positive count)
  let spatial := rate * (edge.right.parameter - edge.left.parameter)
  have total := Arithmetic.add_lt_add_left_direct remainder (2 * spatial)
  have shape : 2 * (spatial + (width : Rational) * error) =
      2 * spatial + 2 * ((width : Rational) * error) := by ring1
  exact (movement.trans_eq shape).trans_lt total

end BoundaryGrid.ComponentSampling.PaidVertices
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
