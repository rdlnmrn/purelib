module

public import Purelib.Curves.Superelliptic.Infinity.PaidVertices.Endpoints
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativeSteps.Chords.Span
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.TracePayment
import Purelib.Curves.Superelliptic.Infinity.PaidVertices.Points

/-! # Read original paid spatial endpoints through the actual native trace word -/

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
/-- The right endpoint program is the originally held program at its transported terminal ordinal.

The target word and its equality to the paid word are the only indexing
evidence used. The same stored Point spine supplies the parameter read.
-/
public theorem rightEndpoint_nativeProgram (child : Fin intervals.length)
    (word : List Endpoint) (wordRead : word = targets radius branch vertices) :
    let index := rightEndpointIndex radius branch vertices intervals intervalsRead additional depthRead child
    let paid := targetEntries radius branch vertices
    let ordinal := Fin.cast (congrArg (fun points : List Endpoint => points.length + 1) wordRead.symm) index.succ
    (rightEndpoint radius branch vertices intervals intervalsRead additional depthRead child).boundaryParameter =
      ComponentPoint.boundaryParameterAt .first vertices.endpoints.val.1 word
        (ComponentPoint.castWord wordRead.symm paid) ordinal := by
  intro index paid ordinal
  have tagged := rightEndpoint_refinedParameter radius branch vertices intervals intervalsRead
    additional depthRead child
  let program (entry : ComponentPoint saved radius.payment source coordinates sheet requested
      ((targets radius branch vertices).get index)) := entry.boundaryParameter
  have cache := congrArg program (targetPoint_get radius branch vertices index)
  have fixed := ComponentPoint.boundaryParameterAt_castWord wordRead.symm .first
    vertices.endpoints.val.1 paid index.succ
  exact tagged.trans (cache.trans fixed.symm)

/-- Reindex the original endpoint word without changing the exact scalar clock. -/
private theorem native_clock_cast {word targets : List Endpoint} (same : targets = word)
    (index : Fin (targets.length + 1)) :
    (Endpoint.first :: word).get
      (Fin.cast (congrArg (fun values : List Endpoint => values.length + 1) same) index) =
      (Endpoint.first :: targets).get index := by
  cases same
  rfl

/-- The native word reads the actual original terminal clock of the retained child. -/
public theorem rightEndpoint_nativeClock (child : Fin intervals.length)
    (word : List Endpoint) (wordRead : word = targets radius branch vertices) :
    let index := rightEndpointIndex radius branch vertices intervals intervalsRead additional depthRead child
    let ordinal := Fin.cast (congrArg (fun points : List Endpoint => points.length + 1) wordRead.symm) index.succ
    (Endpoint.first :: word).get ordinal = (intervals.get child).right := by
  intro index ordinal
  have held := native_clock_cast wordRead.symm index.succ
  exact held.trans (rightEndpointIndex_clock radius branch vertices intervals intervalsRead additional depthRead child)

set_option cleanup.letToHave false in
/-- The left endpoint program is the original native program at the initial ordinal of its block.

The first block uses the original retained signed anchor. Every following
block uses the terminal program of the actual preceding block.
-/
public theorem leftEndpoint_nativeProgram (child : Fin intervals.length)
    (word : List Endpoint) (wordRead : word = targets radius branch vertices)
    (ordinal : Fin (word.length + 1)) (position : ordinal.val = 2 ^ additional * child.val) :
    let paid := targetEntries radius branch vertices
    (leftEndpoint radius branch vertices intervals intervalsRead additional depthRead child).boundaryParameter =
      ComponentPoint.boundaryParameterAt .first vertices.endpoints.val.1 word
        (ComponentPoint.castWord wordRead.symm paid) ordinal := by
  intro paid
  let reading (index : Fin (word.length + 1)) :=
    ComponentPoint.boundaryParameterAt .first vertices.endpoints.val.1 word
      (ComponentPoint.castWord wordRead.symm paid) index
  by_cases first : child.val = 0
  · have zero : ordinal = 0 := Fin.ext (position.trans ((congrArg (2 ^ additional * ·) first).trans (Nat.mul_zero _)))
    exact (leftEndpoint_initialParameter radius branch vertices intervals intervalsRead additional depthRead
      child first).trans (congrArg reading zero).symm
  · let positive := Nat.zero_lt_of_ne_zero first
    let before : Fin intervals.length := ⟨child.val - 1, (Nat.sub_lt positive (by decide)).trans child.isLt⟩
    have next : before.val + 1 = child.val := Nat.sub_add_cancel (Nat.succ_le_of_lt positive)
    let index := rightEndpointIndex radius branch vertices intervals intervalsRead additional depthRead before
    let prior := Fin.cast (congrArg (fun points : List Endpoint => points.length + 1) wordRead.symm) index.succ
    have same : prior = ordinal := Fin.ext
      ((rightEndpointIndex_succ_val radius branch vertices intervals intervalsRead additional depthRead before).trans
        ((congrArg (2 ^ additional * ·) next).trans position.symm))
    have shared := endpointParameter_adjacent radius branch vertices intervals intervalsRead
      additional depthRead before child next
    exact shared.trans ((rightEndpoint_nativeProgram radius branch vertices intervals intervalsRead
      additional depthRead before word wordRead).trans (congrArg reading same))

include intervalsRead depthRead in
/-- The native word reads the actual original initial clock of the retained child. -/
public theorem leftEndpoint_nativeClock (child : Fin intervals.length)
    (word : List Endpoint) (wordRead : word = targets radius branch vertices)
    (ordinal : Fin (word.length + 1)) (position : ordinal.val = 2 ^ additional * child.val) :
    (Endpoint.first :: word).get ordinal = (intervals.get child).left := by
  let clock (index : Fin (word.length + 1)) := (Endpoint.first :: word).get index
  by_cases first : child.val = 0
  · have zero : ordinal = 0 := Fin.ext (position.trans ((congrArg (2 ^ additional * ·) first).trans (Nat.mul_zero _)))
    exact (congrArg clock zero).trans (originalFirst intervals intervalsRead child first).symm
  · let positive := Nat.zero_lt_of_ne_zero first
    let before : Fin intervals.length := ⟨child.val - 1, (Nat.sub_lt positive (by decide)).trans child.isLt⟩
    have next : before.val + 1 = child.val := Nat.sub_add_cancel (Nat.succ_le_of_lt positive)
    let index := rightEndpointIndex radius branch vertices intervals intervalsRead additional depthRead before
    let prior := Fin.cast (congrArg (fun points : List Endpoint => points.length + 1) wordRead.symm) index.succ
    have same : prior = ordinal := Fin.ext
      ((rightEndpointIndex_succ_val radius branch vertices intervals intervalsRead additional depthRead before).trans
        ((congrArg (2 ^ additional * ·) next).trans position.symm))
    exact (congrArg clock same.symm).trans
      ((rightEndpoint_nativeClock radius branch vertices intervals intervalsRead additional depthRead
        before word wordRead).trans (originalAdjacent intervals intervalsRead before child next))

end BoundaryGrid.ComponentSampling.PaidVertices
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
