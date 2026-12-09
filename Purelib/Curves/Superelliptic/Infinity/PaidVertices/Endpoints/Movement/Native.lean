module

import Purelib.Curves.Superelliptic.Infinity.PaidVertices.Endpoints.Movement
public import Purelib.Curves.Superelliptic.Infinity.PaidVertices.Endpoints
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativeSteps.Chords.Movement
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
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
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
/-- One spatial child consumes precisely its original consecutive native steps.

The same trace's target-word equality supplies the index cast. Its
initial and terminal clock readings match the retained spatial child,
and the movement bound uses exactly that child's own native step count.
-/
@[expose] public def NativeChildMovement (child : Fin intervals.length) : Prop :=
  ∀ (parameterAt : Rational → Canonical)
    (lower : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      saved.framed.bank.ambient.normSqBound⁻¹ ≤ normSq (parameterAt time))
    (fibre : ParameterBudget.Fibre budget parameterAt lower .first)
    (trace : ParameterBudget.Trace budget parameterAt lower .first fibre)
    (wordRead : trace.targets = targets radius branch vertices)
    (rate error : Rational) (stage : Nat)
    (_paid : Chords.MovementAt degree budget parameterAt lower rate error stage
      .first vertices.endpoints.val.1 fibre trace (castWord wordRead.symm (targetEntries radius branch vertices))),
    let first := leftEndpoint radius branch vertices intervals intervalsRead additional depthRead child
    let last := rightEndpoint radius branch vertices intervals intervalsRead additional depthRead child
    let edge := intervals.get child
    coordinateLength (first.boundaryParameter.sample stage - last.boundaryParameter.sample stage) ≤
      2 * (rate * (edge.right.parameter - edge.left.parameter) + ((2 ^ additional : Nat) : Rational) * error)

set_option cleanup.letToHave false in
/-- The actual original trace supplies the bounded native movement of the retained spatial child. -/
public theorem childMovement_le (child : Fin intervals.length) :
    NativeChildMovement radius branch vertices intervals intervalsRead additional depthRead child := by
  intro parameterAt lower fibre trace wordRead rate error stage paid
  let width := 2 ^ additional
  let entries := castWord wordRead.symm (targetEntries radius branch vertices)
  let selected := rightEndpointIndex radius branch vertices intervals intervalsRead additional depthRead child
  let right := Fin.cast (congrArg (fun points : List Endpoint => points.length + 1) wordRead.symm) selected.succ
  have ordinal : right.val = width * (child.val + 1) :=
    rightEndpointIndex_succ_val radius branch vertices intervals intervalsRead additional depthRead child
  have count : width * child.val + width = right.val := (Nat.mul_succ _ _).symm.trans ordinal.symm
  let left : Fin (trace.targets.length + 1) :=
    ⟨width * child.val, (Nat.le_add_right _ _).trans_lt (count.trans_lt right.isLt)⟩
  have inside : left.val + width < trace.targets.length + 1 := count.trans_lt right.isLt
  let terminal : Fin (trace.targets.length + 1) := ⟨left.val + width, inside⟩
  have terminalRead : terminal.val = (2 ^ additional) * (child.val + 1) := (Nat.mul_succ _ _).symm
  have measured := Chords.indexedSpanMovement_le degree budget parameterAt lower rate error stage
    .first vertices.endpoints.val.1 fibre trace entries paid left width inside
  exact childMovement_of_nativeBound radius branch vertices intervals intervalsRead additional depthRead child
    trace.targets wordRead left terminal rfl terminalRead rate error stage measured

end BoundaryGrid.ComponentSampling.PaidVertices
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
