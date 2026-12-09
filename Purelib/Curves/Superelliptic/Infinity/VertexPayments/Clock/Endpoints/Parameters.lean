module

import Purelib.Curves.Superelliptic.Infinity.VertexPayments.Clock.Endpoints
public import Purelib.Curves.Superelliptic.Infinity.VertexPayments.Clock
public import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial.Parameter.Retag
import Purelib.Curves.Superelliptic.Infinity.PaidVertices.Terminal.Parameters

/-! # Original parameter programs read by an exact scheduled clock -/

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
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)

variable (payments : SourceVertexPayments saved branch source coordinates sheet initial requested bank)

/-- At zero the original scheduler reads exactly the saved source boundary program. -/
public theorem scheduled_initial_program (endpoint : Endpoint) (atZero : endpoint.parameter = 0) :
    (ScheduledPoint.point payments
      (atScheduledClock curve prepared charts rows retained payments endpoint)).boundaryParameter =
        payments.values.endpoints.val.1.boundaryParameter :=
  (congrArg ComponentPoint.boundaryParameter (scheduled_initial_point payments endpoint atZero)).trans
    (ComponentPoint.atParameter_boundaryParameter _ _)

set_option cleanup.letToHave false in
/-- Compare the scheduler's program to the original paid target at the same bounded clock.

At an interior clock both programs read the same target Point. At the
unit clock the scheduler uses its separate saved terminal Point, which
compares to the paid word's terminal target through the original images.
-/
public def scheduledTarget_parameterEquivalent (endpoint : Endpoint)
    (index : Fin (PaidVertices.targets saved.radius branch payments.values).length)
    (atClock : ((PaidVertices.targets saved.radius branch payments.values).get index).parameter = endpoint.parameter) :
    let owner := atScheduledClock curve prepared charts rows retained payments endpoint
    let scheduled := ScheduledPoint.point payments owner
    let native := PaidVertices.targetPoint saved.radius branch payments.values index
    Equivalent scheduled.boundaryParameter.toApproximation native.boundaryParameter.toApproximation := by
  intro owner scheduled native
  let vertices := payments.values
  by_cases atOne : endpoint.parameter = 1
  · let terminal := PaidVertices.terminalTargetIndex saved.radius branch vertices
    have terminalClock := congrArg Endpoint.parameter
      (PaidVertices.terminalTarget_endpoint saved.radius branch vertices)
    have sameIndex : index = terminal :=
      paid_target_index_eq payments _ _ (atClock.trans (atOne.trans terminalClock.symm))
    have scheduledRead : scheduled.boundaryParameter = vertices.endpoints.val.2.boundaryParameter :=
      (congrArg ComponentPoint.boundaryParameter (scheduled_final_point payments endpoint atOne)).trans
        (ComponentPoint.atParameter_boundaryParameter _ _)
    have nativeRead : native.boundaryParameter =
        (PaidVertices.targetPoint saved.radius branch vertices terminal).boundaryParameter :=
      congrArg (fun i => (PaidVertices.targetPoint saved.radius branch vertices i).boundaryParameter) sameIndex
    rw [scheduledRead, nativeRead]
    exact PaidVertices.terminalEndpoint_parameterEquivalent saved.radius branch vertices
  · have positive := atClock ▸ paid_target_parameter_pos payments index
    have notZero : endpoint.parameter ≠ 0 := fun zero =>
      let impossible : (0 : Purelib.Data.Rat.Fraction.Rational) < 0 := zero ▸ positive
      impossible.2 (Purelib.Data.Rat.Fraction.Order.Basic.le_refl 0)
    have scheduledRead : scheduled.boundaryParameter = native.boundaryParameter :=
      (congrArg ComponentPoint.boundaryParameter
        (scheduled_target_point payments endpoint notZero atOne index atClock)).trans
          (ComponentPoint.atParameter_boundaryParameter _ _)
    rw [scheduledRead]
    exact Equivalent.refl native.boundaryParameter.toApproximation

end SourceVertexPayments
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
