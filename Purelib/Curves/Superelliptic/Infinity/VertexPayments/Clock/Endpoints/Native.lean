module

import Purelib.Curves.Superelliptic.Infinity.VertexPayments.Clock.Endpoints.Parameters
public import Purelib.Curves.Superelliptic.Infinity.VertexPayments.Clock
public import Purelib.Curves.Superelliptic.Infinity.PaidVertices.Endpoints

/-! # Scheduled programs of the original paid spatial endpoints -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib.Data
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open SourceComponentSampling (BranchPayments)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {initial requested : Nat}

namespace SourceVertexPayments

variable {branch : BranchPayments retained saved.radius} {bank : Fibres.ParameterBank saved requested}

open ComponentSampling (PaidVertices)
open Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision (Endpoint)
open Purelib.Approximation.Gaussian.Equivalence (Equivalent)

variable (payments : SourceVertexPayments saved branch source coordinates sheet initial requested bank)

variable {spatialDepth : Nat} (intervals : List Subdivision.ParameterEdge)
  (intervalsRead : intervals = Subdivision.dyadicEdges spatialDepth .first .last)
  (additional : Nat) (depthRead : PaidVertices.depth saved.radius branch payments.values = spatialDepth + additional)

set_option cleanup.letToHave false in
/-- Compare the scheduled right program with its original bounded spatial endpoint program. -/
public def scheduledRight_parameterEquivalent (child : Fin intervals.length) (clock : Endpoint)
    (read : clock.parameter = (intervals.get child).right.parameter) :
    let owner := atScheduledClock curve prepared charts rows retained payments clock
    let scheduled := ScheduledPoint.point payments owner
    let native := PaidVertices.rightEndpoint saved.radius branch payments.values intervals intervalsRead
      additional depthRead child
    Equivalent scheduled.boundaryParameter.toApproximation native.boundaryParameter.toApproximation := by
  intro owner scheduled native
  let target := PaidVertices.rightEndpointIndex saved.radius branch payments.values intervals intervalsRead
    additional depthRead child
  have targetRead := congrArg Endpoint.parameter
    (PaidVertices.rightEndpointIndex_clock saved.radius branch payments.values intervals intervalsRead
      additional depthRead child)
  have nativeRead := PaidVertices.rightEndpoint_refinedParameter saved.radius branch payments.values intervals
    intervalsRead additional depthRead child
  rw [nativeRead]
  exact scheduledTarget_parameterEquivalent payments clock target (targetRead.trans read.symm)

set_option cleanup.letToHave false in
/-- Compare the scheduled left program with its original bounded spatial endpoint program.

The first child uses the actual saved source. Every other child uses its
preceding child's retained right target at the shared native clock.
-/
public def scheduledLeft_parameterEquivalent (child : Fin intervals.length) (clock : Endpoint)
    (read : clock.parameter = (intervals.get child).left.parameter) :
    let owner := atScheduledClock curve prepared charts rows retained payments clock
    let scheduled := ScheduledPoint.point payments owner
    let native := PaidVertices.leftEndpoint saved.radius branch payments.values intervals intervalsRead
      additional depthRead child
    Equivalent scheduled.boundaryParameter.toApproximation native.boundaryParameter.toApproximation := by
  intro owner scheduled native
  by_cases first : child.val = 0
  · have initialRead := congrArg Endpoint.parameter (PaidVertices.originalFirst intervals intervalsRead child first)
    have clockRead := scheduled_initial_program payments clock (read.trans initialRead)
    have nativeRead := PaidVertices.leftEndpoint_initialParameter saved.radius branch payments.values intervals
      intervalsRead additional depthRead child first
    rw [clockRead, nativeRead]
    exact Equivalent.refl payments.values.endpoints.val.1.boundaryParameter.toApproximation
  · have positive := Nat.zero_lt_of_ne_zero first
    let before : Fin intervals.length := ⟨child.val - 1, (Nat.sub_lt positive (by decide)).trans child.isLt⟩
    have step : before.val + 1 = child.val := Nat.sub_add_cancel (Nat.succ_le_of_lt positive)
    have shared := congrArg Endpoint.parameter (PaidVertices.originalAdjacent intervals intervalsRead before child step)
    have nativeRead := PaidVertices.endpointParameter_adjacent saved.radius branch payments.values intervals
      intervalsRead additional depthRead before child step
    rw [nativeRead]
    exact scheduledRight_parameterEquivalent payments intervals intervalsRead additional depthRead before clock
      (read.trans shared.symm)

end SourceVertexPayments
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
