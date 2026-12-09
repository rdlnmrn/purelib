module

import Purelib.Curves.Superelliptic.Infinity.PaidVertices.Endpoints.Native
public import Purelib.Curves.Superelliptic.Infinity.PaidVertices.Endpoints
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativeSteps.Chords.Span
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.TracePayment
import Purelib.Curves.Superelliptic.Infinity.PaidVertices.Points
import Purelib.Data.Rat.Fraction.Order.Basic

/-! # The native movement bound on one exact original spatial child -/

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
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Affine.Segment.ForwardDirection (coordinateLength)
open ComponentPoint (boundaryParameterAt castWord)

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

/-- Transfer one checked native comparison through two program and clock readings. -/
private theorem transfer_movement (first last : GeometricApproximation)
    (start finish : Rational) (nativeFirst nativeLast : GeometricApproximation)
    (nativeStart nativeFinish : Rational) (rate error : Rational) (count stage : Nat)
    (firstRead : first = nativeFirst) (lastRead : last = nativeLast)
    (startRead : nativeStart = start) (finishRead : nativeFinish = finish)
    (bound : coordinateLength (nativeFirst.sample stage - nativeLast.sample stage) ≤
      2 * (rate * (nativeFinish - nativeStart) + (count : Rational) * error)) :
    coordinateLength (first.sample stage - last.sample stage) ≤
      2 * (rate * (finish - start) + (count : Rational) * error) := by
  cases firstRead
  cases lastRead
  cases startRead
  cases finishRead
  exact bound

set_option cleanup.letToHave false in
/-- A bounded original native movement comparison applies to the same spatial child.

The stored target equality transports both paid program readings. The
two supplied finite ordinals identify the exact native start and finish
of this child, and the scalar comparison retains that child's step count.
-/
@[expose] public def ChildMovementBound (child : Fin intervals.length) : Prop :=
  ∀ (word : List Endpoint) (wordRead : word = targets radius branch vertices)
    (first last : Fin (word.length + 1))
    (_firstRead : first.val = 2 ^ additional * child.val)
    (_lastRead : last.val = 2 ^ additional * (child.val + 1))
    (rate error : Rational) (stage : Nat)
    (_bound :
      let points := boundaryParameterAt .first vertices.endpoints.val.1 word
        (castWord wordRead.symm (targetEntries radius branch vertices))
      let clocks := Endpoint.first :: word
      coordinateLength ((points first).sample stage - (points last).sample stage) ≤
        2 * (rate * ((clocks.get last).parameter - (clocks.get first).parameter) +
          ((2 ^ additional : Nat) : Rational) * error)),
    let left := leftEndpoint radius branch vertices intervals intervalsRead additional depthRead child
    let right := rightEndpoint radius branch vertices intervals intervalsRead additional depthRead child
    let edge := intervals.get child
    coordinateLength (left.boundaryParameter.sample stage - right.boundaryParameter.sample stage) ≤
      2 * (rate * (edge.right.parameter - edge.left.parameter) + ((2 ^ additional : Nat) : Rational) * error)

set_option cleanup.letToHave false in
/-- The exact program and clock readbacks transport the original span bound to its retained child. -/
public theorem childMovement_of_nativeBound (child : Fin intervals.length) :
    ChildMovementBound radius branch vertices intervals intervalsRead additional depthRead child := by
  intro word wordRead first last firstRead lastRead rate error stage bound left right edge
  let points := boundaryParameterAt .first vertices.endpoints.val.1 word
    (castWord wordRead.symm (targetEntries radius branch vertices))
  let clocks := Endpoint.first :: word
  let selected := rightEndpointIndex radius branch vertices intervals intervalsRead additional depthRead child
  let finish := Fin.cast (congrArg (fun targets : List Endpoint => targets.length + 1) wordRead.symm) selected.succ
  have selectedRead : finish.val = 2 ^ additional * (child.val + 1) :=
    rightEndpointIndex_succ_val radius branch vertices intervals intervalsRead additional depthRead child
  have same : finish = last := Fin.ext (selectedRead.trans lastRead.symm)
  have leftPoint := leftEndpoint_nativeProgram radius branch vertices intervals intervalsRead
    additional depthRead child word wordRead first firstRead
  have rightPoint := rightEndpoint_nativeProgram radius branch vertices intervals intervalsRead
    additional depthRead child word wordRead
  have firstClock := leftEndpoint_nativeClock radius branch vertices intervals intervalsRead
    additional depthRead child word wordRead first firstRead
  have lastClock := rightEndpoint_nativeClock radius branch vertices intervals intervalsRead
    additional depthRead child word wordRead
  have rightRead : right.boundaryParameter = points last := rightPoint.trans (congrArg points same)
  have finishRead : (clocks.get last).parameter = edge.right.parameter :=
    congrArg Endpoint.parameter ((congrArg clocks.get same.symm).trans lastClock)
  exact transfer_movement left.boundaryParameter right.boundaryParameter edge.left.parameter edge.right.parameter
    (points first) (points last) (clocks.get first).parameter (clocks.get last).parameter
    rate error (2 ^ additional) stage leftPoint rightRead (congrArg Endpoint.parameter firstClock) finishRead bound

end BoundaryGrid.ComponentSampling.PaidVertices
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
