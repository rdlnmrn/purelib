module

import Purelib.Curves.Superelliptic.Branches.Caps.AnnularSecants.Stage
import Purelib.Curves.Superelliptic.Periods.HigherDegree.AssemblyPacks
import Purelib.Curves.Superelliptic.Periods.HigherDegree.FreeCutEnergyProofs
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Curves.Superelliptic.Periods.HigherDegree.FreeCutContactOpaque
import Purelib.Curves.Superelliptic.Periods.HigherDegree.FreeCutWedge
import Purelib.Curves.Superelliptic.Periods.HigherDegree.CutBodyClocks
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.BaseContext
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.AssemblyClocks

/-! # Post-closure `PureAssemblyData` construction and separated validity theorem -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

section

open Purelib
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Topology.Surface.Boundary.BoundaryContactSources (BoundaryContactBank)
open Purelib.Topology.Surface.Cut.BoundaryWord (ClosedCutWord)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (ContactBank)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.LiftedMeshes.VertexPreparation (EnergyCollars)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps (FixedSlopeSupportRadii FrameAttachment)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (Coordinates)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Coordinates (LeafModels prepareLeafModels)
open Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
open BoundaryGrid
open BoundaryGrid.SourcePayments

attribute [local irreducible]
  SourceWedgeSmallAt
  basisCapDepthClock
  basisCapSampleClock
  basisDiskModelClock
  basisDiskObsClock
  freeCutOrdSources
  freeCutCapSources
  freeCutDiskSources
  freeCutOrdComb
  freeCutCapComb
  freeCutDiskComb
  freeCutCapLoss
  freeCutDiskLoss
  freeCutWedgeStageForTarget
  PureAssemblyData.Valid
  PureAssemblyData.of

set_option cleanup.letToHave false in
/-- Prove `Valid` for `cutPackAt ... (buildClocks ...)` in a single opaque step. -/
private theorem cutValid (b : BaseContext)
    (energyCollars : EnergyCollars (domains := b.frame.domains) b.realized b.frame.paidAt 3 1
      (uniformCapSlope b.frame) (branchEnergyReserve b.uniformOrdinary.ordinaryFloor b.curve.polynomial.natDegree))
    (radiusBound : FixedSlopeSupportRadii b.frame energyCollars.val)
    {fine : energyCollars.val.Refinement}
    (fineOrdered : b.scalars.2.2.depth ≤ b.prepared.cells.depth + fine.1)
    {fineRealized : b.prepared.VertexPreparation ⟨b.prepared.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps energyCollars.val fine fineRealized}
    {fineCoords : Coordinates fine.2.val}
    (models : LeafModels (degree := ⟨b.sheets, b.neighborhoods.sheetsPositive⟩) fineCoords b.scalars.2.2 0 0)
    (hMod : models = prepareLeafModels ⟨b.sheets, b.neighborhoods.sheetsPositive⟩ b.prepared.cells
      (b.prepared.cells.depth + fine.1) fine.2.val fineCoords b.scalars.2.2 fineOrdered 0 0)
    (hOrdDepth : b.uniformOrdinary.minimumDepth ≤ b.prepared.cells.depth + fine.1)
    (hDiskDepth : (prepareOriginalRimAngularDepth b.saved b.diskChordMax.val
      b.diskChordMax.property.1 b.uniformOrdinary.minimumDepth).val ≤ fine.1)
    (attached : FrameAttachment fineRealized caps)
    (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (heldPayments : SourcePayments.WithChords.{0} b.saved (Nat.max 7 fine.1) 11)
    (cutBody : ClosedCutBody fineCoords attached perimeter closed)
    (banks : caps.CornerBanks)
    (cycles2 : ClosedCutWord.CyclePreparation
      (preparedCutAt b energyCollars attached perimeter closed cutBody).2.patch.cut.vertexLabels
      (preparedCutAt b energyCollars attached perimeter closed cutBody).2.patch.cut.boundary
      (preparedCutAt b energyCollars attached perimeter closed cutBody).2.patch.cut.anchor)
    (cyclesCount2 : cycles2.2.1.2.pivots.length = b.curve.differentialDimension)
    (bank : ContactBank (preparedCutAt b energyCollars attached perimeter closed cutBody).2.patch.assembly)
    (contacts : BoundaryContactBank
      (preparedCutAt b energyCollars attached perimeter closed cutBody).2.patch.cut cycles2.1.pairing)
    (hContacts : contactsBuildEq (preparedCutAt b energyCollars attached perimeter closed cutBody).2 cycles2 contacts)
    (ordFloorPos : 0 < b.uniformOrdinary.ordinaryFloor)
    (annularStage : Nat) (hAnnular : annularStage = (caps.prepareAnnularSecantBanks 0).stage)
    (rimMoveStage : Nat) (hMove : rimMoveStage = rimMoveStageAt b energyCollars attached perimeter heldPayments) :
    (cutPackAt b energyCollars radiusBound fineOrdered models attached perimeter closed heldPayments.1
      cutBody banks (preparedCutAt b energyCollars attached perimeter closed cutBody).2
      cycles2 cyclesCount2 bank contacts ordFloorPos annularStage rimMoveStage
      (@buildClocks b.sheets b.curve b.neighborhoods b.higher b.products b.charts b.refRows
        b.saved b.frame b.prepared b.realized b.scalars b.uniformOrdinary energyCollars radiusBound
        fine fineOrdered fineRealized caps fineCoords models
        attached perimeter heldPayments.1 b.sameOrdinary b.sameMesh
        cutBody.fineInternal cutBody.fineLocations cutBody.fineContacts banks
        (fun k => bank.perContactAllowance (quarterRadius 1 k)) (freeCut_alPos bank)
        annularStage rimMoveStage)).Valid :=
  @valid_of_clocks b.sheets b.curve b.neighborhoods b.higher b.products b.charts b.refRows
    b.saved b.frame b.prepared b.realized b.scalars b.uniformOrdinary energyCollars radiusBound
    fine fineOrdered fineRealized caps fineCoords models
    attached perimeter heldPayments.1 b.sameOrdinary b.sameMesh
    cutBody.fineInternal cutBody.fineLocations cutBody.fineContacts banks
    (fun k => bank.perContactAllowance (quarterRadius 1 k)) (freeCut_alPos bank)
    annularStage rimMoveStage b.curve.differentialDimension
    (cutPackAt b energyCollars radiusBound fineOrdered models attached perimeter closed heldPayments.1
      cutBody banks (preparedCutAt b energyCollars attached perimeter closed cutBody).2
      cycles2 cyclesCount2 bank contacts ordFloorPos annularStage rimMoveStage)
    (fun cl hPos hEq => by
      refine cutPackAt_valid b energyCollars radiusBound fineOrdered models
        attached perimeter closed heldPayments.1 cutBody banks
        (preparedCutAt b energyCollars attached perimeter closed cutBody).2
        cycles2 cyclesCount2 bank contacts ordFloorPos annularStage rimMoveStage cl ?_
      have hWedge := freeCut_wedgeOnSources b.charts b.saved b.frame energyCollars.val radiusBound
        fineOrdered models attached perimeter closed heldPayments.1 b.sameOrdinary b.sameMesh
        cutBody.fineInternal cutBody.fineContacts banks
        (preparedCutAt b energyCollars attached perimeter closed cutBody).2 cycles2 bank contacts hContacts
        cl.ordTol cl.ordPaid cl.capSample cl.capDepth cl.diskObs cl.diskModel cl.cb
      exact
        {
          contact := freeCut_contactOnSources b.charts b.saved b.frame b.uniformOrdinary energyCollars radiusBound
            fineOrdered models attached perimeter closed heldPayments b.sameOrdinary b.sameMesh
            cutBody.fineInternal cutBody.fineContacts banks cutBody.finiteCut.2 bank contacts hContacts
            annularStage rimMoveStage cl.ordTol hPos cl.ordPaid cl.capDepth cl.capSample cl.diskModel cl.diskObs
            hEq cl.cb
          energy := freeCut_energyOnSources b.charts b.saved b.frame b.uniformOrdinary b.diskChordMax
            energyCollars radiusBound fineOrdered models hMod hOrdDepth hDiskDepth attached perimeter closed
            heldPayments b.sameOrdinary b.sameMesh banks annularStage rimMoveStage hAnnular hMove
            cl.ordTol cl.ordPaid cl.capSample cl.capDepth cl.diskObs cl.diskModel cl.cb
          wedgeFloor := fun first last target targetPos floor =>
            (hWedge first last target targetPos floor).1
          wedgeSmall := fun first last target targetPos floor =>
            (hWedge first last target targetPos floor).2
        })

end

section

open Purelib
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Topology.Surface.Boundary.BoundaryContactSources (BoundaryContactBank)
open Purelib.Topology.Surface.Cut.BoundaryWord (ClosedCutWord)
open Purelib.Topology.Surface.Sewing (SewingForest)
open Purelib.Topology.Surface.Sewing.SewingConnected.SewingForest (SinglePolygon)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (ContactBank)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.LiftedMeshes.VertexPreparation (EnergyCollars)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps (FixedSlopeSupportRadii FrameAttachment)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (Coordinates Exteriors)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Coordinates (LeafModels LeafRefinements prepareLeafModels)
open Purelib.Curves.Superelliptic.Charts.Infinity
open RootProducts.ComponentCoordinates
open ReciprocalPreparation
open BoundaryGrid
open BoundaryGrid.SourcePayments

attribute [local irreducible]
  PureAssemblyData.Valid
  PureAssemblyData.of

set_option cleanup.letToHave false in
/-- Build `PureAssemblyData` from `BaseContext`, atomic fine-closure owners, and an abstract `ClosedCutBody`. -/
private def assemblyDataFromCut (b : BaseContext)
    (energyCollars : EnergyCollars (domains := b.frame.domains) b.realized b.frame.paidAt 3 1
      (uniformCapSlope b.frame) (branchEnergyReserve b.uniformOrdinary.ordinaryFloor b.curve.polynomial.natDegree))
    {fine : energyCollars.val.Refinement}
    (fineOrdered : b.scalars.2.2.depth ≤ b.prepared.cells.depth + fine.1)
    {fineRealized : b.prepared.VertexPreparation ⟨b.prepared.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps energyCollars.val fine fineRealized}
    {fineCoords : Coordinates fine.2.val}
    (models : LeafModels (degree := ⟨b.sheets, b.neighborhoods.sheetsPositive⟩) fineCoords b.scalars.2.2 0 0)
    (attached : FrameAttachment fineRealized caps)
    (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (heldPayments : SourcePayments.WithChords.{0} b.saved (Nat.max 7 fine.1) 11)
    (cutBody : ClosedCutBody fineCoords attached perimeter closed) :
    PureAssemblyData b.curve.differentialDimension :=
  let cycles2 := @transportCutCycles _ _ closed.2.val.attachment.indexed.triangulation
    cutBody.closedCut.val (preparedCutAt b energyCollars attached perimeter closed cutBody)
    cutBody.closedCut.property cutBody.cycles.val
  let bank := ContactBank.build (preparedCutAt b energyCollars attached perimeter closed cutBody).2.patch.assembly
  let contacts := BoundaryContactBank.build
    (preparedCutAt b energyCollars attached perimeter closed cutBody).2.patch.cut cycles2.1.pairing
  let radiusBound := radiusBound_of b.frame energyCollars
  let banks := caps.prepareCornerBanks
  let annularStage := (caps.prepareAnnularSecantBanks 0).stage
  let rimMoveStage := rimMoveStageAt b energyCollars attached perimeter heldPayments
  cutPackAt b energyCollars radiusBound fineOrdered models attached perimeter closed heldPayments.1
    cutBody banks (preparedCutAt b energyCollars attached perimeter closed cutBody).2
    cycles2 (cutBody_cyclesCount_of closed cutBody) bank contacts b.ordFloorPos annularStage rimMoveStage
    (@buildClocks b.sheets b.curve b.neighborhoods b.higher b.products b.charts b.refRows
      b.saved b.frame b.prepared b.realized b.scalars b.uniformOrdinary energyCollars radiusBound
      fine fineOrdered fineRealized caps fineCoords models
      attached perimeter heldPayments.1 b.sameOrdinary b.sameMesh
      cutBody.fineInternal cutBody.fineLocations cutBody.fineContacts banks
      (fun k => bank.perContactAllowance (quarterRadius 1 k)) (freeCut_alPos bank)
      annularStage rimMoveStage)

set_option cleanup.letToHave false in
/-- Prove `Valid` for `assemblyDataFromCut` on an abstract `ClosedCutBody`. -/
private theorem valid_of_fromCut (b : BaseContext)
    (energyCollars : EnergyCollars (domains := b.frame.domains) b.realized b.frame.paidAt 3 1
      (uniformCapSlope b.frame) (branchEnergyReserve b.uniformOrdinary.ordinaryFloor b.curve.polynomial.natDegree))
    {fine : energyCollars.val.Refinement}
    (fineOrdered : b.scalars.2.2.depth ≤ b.prepared.cells.depth + fine.1)
    {fineRealized : b.prepared.VertexPreparation ⟨b.prepared.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps energyCollars.val fine fineRealized}
    {fineCoords : Coordinates fine.2.val}
    (models : LeafModels (degree := ⟨b.sheets, b.neighborhoods.sheetsPositive⟩) fineCoords b.scalars.2.2 0 0)
    (hMod : models = prepareLeafModels ⟨b.sheets, b.neighborhoods.sheetsPositive⟩ b.prepared.cells
      (b.prepared.cells.depth + fine.1) fine.2.val fineCoords b.scalars.2.2 fineOrdered 0 0)
    (hOrdDepth : b.uniformOrdinary.minimumDepth ≤ b.prepared.cells.depth + fine.1)
    (hDiskDepth : (prepareOriginalRimAngularDepth b.saved b.diskChordMax.val
      b.diskChordMax.property.1 b.uniformOrdinary.minimumDepth).val ≤ fine.1)
    (attached : FrameAttachment fineRealized caps)
    (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (heldPayments : SourcePayments.WithChords.{0} b.saved (Nat.max 7 fine.1) 11)
    (cutBody : ClosedCutBody fineCoords attached perimeter closed) :
    (assemblyDataFromCut b energyCollars fineOrdered models attached perimeter closed heldPayments cutBody).Valid :=
  let cycles2 := @transportCutCycles _ _ closed.2.val.attachment.indexed.triangulation
    cutBody.closedCut.val (preparedCutAt b energyCollars attached perimeter closed cutBody)
    cutBody.closedCut.property cutBody.cycles.val
  let bank := ContactBank.build (preparedCutAt b energyCollars attached perimeter closed cutBody).2.patch.assembly
  let contacts := BoundaryContactBank.build
    (preparedCutAt b energyCollars attached perimeter closed cutBody).2.patch.cut cycles2.1.pairing
  cutValid b energyCollars (radiusBound_of b.frame energyCollars) fineOrdered models
    hMod hOrdDepth hDiskDepth attached perimeter closed heldPayments cutBody caps.prepareCornerBanks
    cycles2 (cutBody_cyclesCount_of closed cutBody) bank contacts rfl b.ordFloorPos
    (caps.prepareAnnularSecantBanks 0).stage rfl (rimMoveStageAt b energyCollars attached perimeter heldPayments) rfl

attribute [local irreducible] assemblyDataFromCut

set_option cleanup.letToHave false in
/-- Construct the pure `Type 0` topological assembly data after disk closure. -/
public def assemblyDataAfterClosure (b : BaseContext)
    (energyCollars : EnergyCollars (domains := b.frame.domains) b.realized b.frame.paidAt 3 1
      (uniformCapSlope b.frame) (branchEnergyReserve b.uniformOrdinary.ordinaryFloor b.curve.polynomial.natDegree))
    {fine : energyCollars.val.Refinement}
    (fineOrdered : b.scalars.2.2.depth ≤ b.prepared.cells.depth + fine.1)
    {fineRealized : b.prepared.VertexPreparation ⟨b.prepared.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps energyCollars.val fine fineRealized}
    {fineCoords : Coordinates fine.2.val}
    (models : LeafModels (degree := ⟨b.sheets, b.neighborhoods.sheetsPositive⟩) fineCoords b.scalars.2.2 0 0)
    (attached : FrameAttachment fineRealized caps)
    (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (heldPayments : SourcePayments.WithChords.{0} b.saved (Nat.max 7 fine.1) 11) :
    PureAssemblyData b.curve.differentialDimension :=
  assemblyDataFromCut b energyCollars fineOrdered models attached perimeter closed heldPayments
    (@prepareCutBody b.sheets b.curve b.higher b.neighborhoods b.products b.charts b.refRows
      (prepareReciprocals b.charts b.refRows 3) b.saved.source b.frame.domains b.saved b.prepared
      b.realized b.sameOrdinary _ energyCollars.val fine fineRealized caps fineCoords
      attached perimeter closed heldPayments.1)

set_option cleanup.letToHave false in
/-- Prove `Valid` for `assemblyDataAfterClosure` without unfolding `assemblyDataFromCut`. -/
public theorem assemblyDataAfterClosure_valid (b : BaseContext)
    (energyCollars : EnergyCollars (domains := b.frame.domains) b.realized b.frame.paidAt 3 1
      (uniformCapSlope b.frame) (branchEnergyReserve b.uniformOrdinary.ordinaryFloor b.curve.polynomial.natDegree))
    {fine : energyCollars.val.Refinement}
    (fineOrdered : b.scalars.2.2.depth ≤ b.prepared.cells.depth + fine.1)
    {fineRealized : b.prepared.VertexPreparation ⟨b.prepared.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps energyCollars.val fine fineRealized}
    {fineCoords : Coordinates fine.2.val}
    (models : LeafModels (degree := ⟨b.sheets, b.neighborhoods.sheetsPositive⟩) fineCoords b.scalars.2.2 0 0)
    (hMod : models = prepareLeafModels ⟨b.sheets, b.neighborhoods.sheetsPositive⟩ b.prepared.cells
      (b.prepared.cells.depth + fine.1) fine.2.val fineCoords b.scalars.2.2 fineOrdered 0 0)
    (hOrdDepth : b.uniformOrdinary.minimumDepth ≤ b.prepared.cells.depth + fine.1)
    (hDiskDepth : (prepareOriginalRimAngularDepth b.saved b.diskChordMax.val
      b.diskChordMax.property.1 b.uniformOrdinary.minimumDepth).val ≤ fine.1)
    (attached : FrameAttachment fineRealized caps)
    (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (heldPayments : SourcePayments.WithChords.{0} b.saved (Nat.max 7 fine.1) 11) :
    (assemblyDataAfterClosure b energyCollars fineOrdered models attached perimeter closed heldPayments).Valid :=
  valid_of_fromCut b energyCollars fineOrdered models hMod hOrdDepth hDiskDepth attached perimeter closed
    heldPayments
    (@prepareCutBody b.sheets b.curve b.higher b.neighborhoods b.products b.charts b.refRows
      (prepareReciprocals b.charts b.refRows 3) b.saved.source b.frame.domains b.saved b.prepared
      b.realized b.sameOrdinary _ energyCollars.val fine fineRealized caps fineCoords
      attached perimeter closed heldPayments.1)

end

end Purelib.Curves.Superelliptic.Periods.HigherDegree
