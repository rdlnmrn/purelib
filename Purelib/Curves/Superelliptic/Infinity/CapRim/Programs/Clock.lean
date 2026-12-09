module

public import Purelib.Curves.Superelliptic.Infinity.CapRim.Child
import Purelib.Curves.Superelliptic.Infinity.VertexPayments.Clock.Endpoints.Native
public import Purelib.Curves.Superelliptic.Infinity.VertexPayments.Clock

/-! # Scheduled endpoint programs on the actual signed capped child -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments

open Purelib.Geometry.Rational (Box)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open BranchGrid (Framed LiftedMeshes)
open BranchGrid.Framed (ChartDomains)
open BranchGrid.LiftedMeshes.VertexPreparation (Collars)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps (FrameAttachment)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement
open Exteriors.Sewing.Vertices.Meshes (Incidence)
open Exteriors.Sewing.Vertices.Meshes.Incidence.BoundaryPreparation

variable {sheets : Nat} {curve : Curve sheets} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree}

variable {products : RootProducts curve} {charts : ComponentCoordinates products}
  {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start} {movementStart : Nat}
  {grid : BoundaryGrid retained neighborhoods higher movementStart} {sourceFloor frameRequest : Nat}

variable {source : BranchGrid neighborhoods higher} {domains : ChartDomains source}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {collarStart : Nat} {collarRequest : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {collars : Collars (domains := domains) realized collarStart collarRequest squareAt}
  {fine : collars.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps collars fine fineRealized} {attached : FrameAttachment fineRealized caps}

open ComponentSampling (PaidVertices)
open SourceVertexPayments
  (atScheduledClock ScheduledPoint scheduledLeft_parameterEquivalent scheduledRight_parameterEquivalent)
open Purelib.Approximation.Gaussian.Equivalence (Equivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision (Endpoint EndpointWord)

set_option cleanup.letToHave false in
/-- Compare a prepared word's endpoints with the same original capped child on its propagated incoming sheet.

The retained fine source decodes its original coarse source and native
interval ordinal. Both program names read the same `atIncoming` payment
selected by the actual seed and that original source.
-/
public def cappedChildClockParameters (payments : SourcePayments grid (Nat.max sourceFloor fine.1) frameRequest)
    (sameOrdinary :
      (⟨⟨grid.source, grid.framed⟩, grid.meshes, grid.realized⟩ : OrdinaryRealization neighborhoods higher) =
        ⟨⟨source, domains.val⟩, prepared, realized⟩)
    (seed : Fin sheets) (fineSource : Fin attached.2.1.positions.length)
    (intervals : List Subdivision.ParameterEdge)
    (intervalsRead : intervals = Subdivision.dyadicEdges fine.1 .first .last) {depth : Nat} :
    let child : Fin grid.sources.positions.length × Fin (2 ^ fine.1) :=
      rimChildSource grid sameOrdinary (attached := attached) fineSource
    let width := (congrArg List.length intervalsRead).trans (Subdivision.dyadicEdges_length fine.1 .first .last)
    let ordinal : Fin intervals.length := Fin.cast width.symm child.2
    let actual := atIncoming payments payments.incoming seed child.1
    (endpoints : EndpointWord depth (intervals.get ordinal).left (intervals.get ordinal).right) →
    let first := ScheduledPoint.point actual
      (atScheduledClock curve products charts rows retained actual (endpoints.get endpoints.first))
    let finish := ScheduledPoint.point actual
      (atScheduledClock curve products charts rows retained actual (endpoints.get endpoints.last))
    let native := cappedChildParameters (sourceFloor := sourceFloor) (attached := attached)
      payments sameOrdinary seed fineSource intervals intervalsRead
    Equivalent first.boundaryParameter.toApproximation native.2.1.val.toApproximation ×
      Equivalent finish.boundaryParameter.toApproximation native.2.2.val.toApproximation := by
  intro child width ordinal actual endpoints first finish native
  let bounded := Purelib.Data.Nat.Order.le_max_right sourceFloor fine.1
  let additional := PaidVertices.depth grid.radius payments.branch actual.values - fine.1
  let depthRead := atIncoming_spatialDepth payments seed child.1 bounded
  have reads := childRimParameters_programs payments seed child.1 bounded intervals intervalsRead ordinal
  let left := scheduledLeft_parameterEquivalent actual intervals intervalsRead additional depthRead ordinal
    (endpoints.get endpoints.first) (congrArg Endpoint.parameter endpoints.get_first)
  let right := scheduledRight_parameterEquivalent actual intervals intervalsRead additional depthRead ordinal
    (endpoints.get endpoints.last) (congrArg Endpoint.parameter endpoints.get_last)
  exact ⟨Eq.mpr (congrArg (fun program : GeometricApproximation =>
      Equivalent first.boundaryParameter.toApproximation program.toApproximation) reads.1) left,
    Eq.mpr (congrArg (fun program : GeometricApproximation =>
      Equivalent finish.boundaryParameter.toApproximation program.toApproximation) reads.2) right⟩

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
