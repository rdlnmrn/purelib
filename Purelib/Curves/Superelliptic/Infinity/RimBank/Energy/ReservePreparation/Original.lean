module

import Purelib.Curves.Superelliptic.Infinity.RimBank.Energy.Reserve.Preparation
public import Purelib.Curves.Superelliptic.Infinity.RimBank.Energy.ReservePreparation.Signature
/-! # Select the original placed disk loss stage from the same signed source payments -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments

universe u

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

open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat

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

set_option cleanup.letToHave false in
/-- Select a common loss stage for the original installed disk programs in their retained chart order. -/
@[expose] public def OriginalCappedDiskEnergyReservePreparation : Type _ :=
  ∀ (held : SourcePayments.WithChords.{u} grid (Nat.max sourceFloor fine.1) frameRequest)
    (sameOrdinary :
      (⟨⟨grid.source, grid.framed⟩, grid.meshes, grid.realized⟩ : OrdinaryRealization neighborhoods higher) =
        ⟨⟨source, domains.val⟩, prepared, realized⟩)
    (sameMesh :
      let Mesh := fun frame : (base : BoundaryGrid.Source neighborhoods higher) × BoundaryGrid.Framing base =>
        BoundaryGrid.Meshes frame.2
      (⟨⟨grid.source, grid.framed⟩, grid.meshes⟩ : Sigma Mesh) = ⟨⟨source, domains.val⟩, prepared⟩)
    (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (intervals : List Subdivision.ParameterEdge)
    (intervalsRead : intervals = Subdivision.dyadicEdges fine.1 .first .last)
    (observationFloor modelStage : Nat) (reserve : Rational),
    let chart := (attachedComponentBijection held.1 sameMesh perimeter).val.forward
    let rim := fun disk position =>
      cappedRimParameters (sourceFloor := sourceFloor) held.1 sameOrdinary sameMesh
        perimeter disk position intervals intervalsRead
    stagePrimitiveCeiling retained modelStage * ((sheets : Rational) * 1024 + 1) *
      (2 * grid.radius.payment.inner.val) < reserve →
    {stage : Nat // observationFloor ≤ stage ∧
      ∀ later, stage ≤ later → InstalledDiskLossAt perimeter closed chart rim later modelStage reserve}

set_option cleanup.letToHave false in
/-- The strict reserve at a common observation stage of the same original installed charts.

The chart map is the original attached component correspondence. Both
rim programs at each position are the original ones selected by the
physical capped refinement and its original signed source payments.
-/
public def prepareOriginalCappedDiskEnergyReserve :
    OriginalCappedDiskEnergyReservePreparation.{u} (grid := grid) (attached := attached)
      (sourceFloor := sourceFloor) (frameRequest := frameRequest) :=
  fun held sameOrdinary sameMesh perimeter closed intervals intervalsRead observationFloor modelStage reserve => by
    intro chart rim paidRadius
    exact prepareCappedDiskEnergyReserve (sourceFloor := sourceFloor) held sameOrdinary sameMesh perimeter
      closed chart rim intervals intervalsRead (fun _ _ => ⟨rfl, rfl⟩) observationFloor modelStage reserve paidRadius

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
