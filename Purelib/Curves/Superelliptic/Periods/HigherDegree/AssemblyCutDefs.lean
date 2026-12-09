module

public import Purelib.Curves.Superelliptic.Periods.HigherDegree.BaseContext
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.FreeCutSources

/-! # Cut-polygon helper definitions parameterized by `BaseContext` -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.Topology.Polygon.Stokes (Triangulation)
open Purelib.Topology.Surface.Boundary.BoundaryContactSources (BoundaryContactBank)
open Purelib.Topology.Surface.Cut.BoundaryWord (ClosedCutWord)
open Purelib.Topology.Surface.Sewing (SewingForest)
open Purelib.Topology.Surface.Sewing.SewingConnected.SewingForest (SinglePolygon)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (ContactBank)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.LiftedMeshes.VertexPreparation (EnergyCollars)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps (FrameAttachment)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (Coordinates)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Coordinates (LeafModels)
open Purelib.Curves.Superelliptic.Charts.Infinity
open RootProducts.ComponentCoordinates
open ReciprocalPreparation
open BoundaryGrid
open BoundaryGrid.SourcePayments

attribute [local irreducible]
  freeCutWedgeStageForTarget

/-- Pure `Type 0` equality asserting `contacts = BoundaryContactBank.build` (avoids `isDefEq` over cut indices). -/
@[expose] public def contactsBuildEq {v f : Nat} {tri : Triangulation v f}
    {forest : SewingForest tri.faces} (polygon : SinglePolygon forest)
    (cycles : ClosedCutWord.CyclePreparation
      polygon.patch.cut.vertexLabels polygon.patch.cut.boundary polygon.patch.cut.anchor)
    (contacts : BoundaryContactBank polygon.patch.cut cycles.1.pairing) : Prop :=
  contacts = BoundaryContactBank.build polygon.patch.cut cycles.1.pairing

set_option cleanup.letToHave false in
/-- Capped-rim angular movement stage computed with explicit arguments on `BaseContext` and atomic fine owners. -/
@[expose] public def rimMoveStageAt (b : BaseContext)
    (energyCollars : EnergyCollars (domains := b.frame.domains) b.realized b.frame.paidAt 3 1
      (uniformCapSlope b.frame) (branchEnergyReserve b.uniformOrdinary.ordinaryFloor b.curve.polynomial.natDegree))
    {fine : energyCollars.val.Refinement}
    {fineRealized : b.prepared.VertexPreparation ⟨b.prepared.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps energyCollars.val fine fineRealized}
    (attached : FrameAttachment fineRealized caps)
    (perimeter : attached.Perimeter)
    (heldPayments : SourcePayments.WithChords.{0} b.saved (Nat.max 7 fine.1) 11) : Nat :=
  (@prepareOriginalCappedRimAngularMovement.{0}
    b.sheets b.curve b.neighborhoods b.higher b.products b.charts
    (referenceCoefficients b.curve) b.refRows 3 (prepareReciprocals b.charts b.refRows 3) 7 b.saved 7 11
    b.saved.source b.frame.domains b.prepared b.realized 3 1 _ energyCollars.val fine fineRealized caps attached
    heldPayments b.sameOrdinary b.sameMesh perimeter
    (Subdivision.dyadicEdges fine.1 .first .last) rfl 0).val

set_option cleanup.letToHave false in
/-- Closed-cut polygon computed once per `cutBody` so theorem signatures do not re-unify `prepareClosedCut`. -/
@[expose] public def preparedCutAt (b : BaseContext)
    (energyCollars : EnergyCollars (domains := b.frame.domains) b.realized b.frame.paidAt 3 1
      (uniformCapSlope b.frame) (branchEnergyReserve b.uniformOrdinary.ordinaryFloor b.curve.polynomial.natDegree))
    {fine : energyCollars.val.Refinement}
    {fineRealized : b.prepared.VertexPreparation ⟨b.prepared.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps energyCollars.val fine fineRealized}
    {fineCoords : Coordinates fine.2.val}
    (attached : FrameAttachment fineRealized caps)
    (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (cutBody : ClosedCutBody fineCoords attached perimeter closed) :=
  perimeter.prepareClosedCut closed fineCoords cutBody.finiteCut.2

set_option cleanup.letToHave false in
/-- Source-wedge stage wrapper parameterized by `BaseContext` and a free `SinglePolygon`. -/
@[expose] public def cutWedgeAt (b : BaseContext)
    (energyCollars : EnergyCollars (domains := b.frame.domains) b.realized b.frame.paidAt 3 1
      (uniformCapSlope b.frame) (branchEnergyReserve b.uniformOrdinary.ordinaryFloor b.curve.polynomial.natDegree))
    {fine : energyCollars.val.Refinement}
    {fineRealized : b.prepared.VertexPreparation ⟨b.prepared.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps energyCollars.val fine fineRealized}
    {fineCoords : Coordinates fine.2.val}
    (models : LeafModels (degree := ⟨b.sheets, b.neighborhoods.sheetsPositive⟩) fineCoords b.scalars.2.2 0 0)
    (attached : FrameAttachment fineRealized caps)
    (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (payments : SourcePayments.{0} b.saved (Nat.max 7 fine.1) 11)
    (cutBody : ClosedCutBody fineCoords attached perimeter closed)
    (banks : caps.CornerBanks)
    {forest : SewingForest closed.2.val.attachment.indexed.triangulation.faces}
    (polygon : SinglePolygon forest)
    (cycles2 : ClosedCutWord.CyclePreparation
      polygon.patch.cut.vertexLabels polygon.patch.cut.boundary polygon.patch.cut.anchor)
    (bank : ContactBank polygon.patch.assembly) :
    Fin b.curve.differentialDimension → Fin b.curve.differentialDimension →
      (target : Rational) → 0 < target → Nat → Nat :=
  @freeCutWedgeStageForTarget b.sheets b.curve b.neighborhoods b.higher b.products b.charts b.refRows
    b.saved b.frame b.prepared b.realized _ energyCollars.val fine _ b.scalars.1 b.scalars.2.1 b.scalars.2.2
    fineRealized caps fineCoords models attached perimeter closed payments b.sameOrdinary b.sameMesh
    cutBody.fineInternal cutBody.fineLocations cutBody.fineContacts banks forest polygon cycles2 bank

end Purelib.Curves.Superelliptic.Periods.HigherDegree
