module

public import Purelib.Curves.Superelliptic.Periods.HigherDegree.AssemblyClocks
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.BaseContext
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.FreeCutSources

/-! # Region-pack helpers for assembling `PureAssemblyData` from `PureClocks` -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Topology.Polygon.Stokes (OrientedEdge OrientedTriangle Triangulation)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (DiskClosure)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure.NativePath (ChartSourceFamily)
open Purelib.Topology.Surface.Boundary.BoundaryContactSources (BoundaryContactBank)
open Purelib.Topology.Surface.Cut.BoundaryWord (ClosedCutWord)
open Purelib.Topology.Surface.Sewing (SewingForest)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Topology.Surface.Sewing.SewingConnected.SewingForest (SinglePolygon)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (ContactBank)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid (LiftedMeshes)
open BranchGrid.Framed (FixedSlopeFrame)
open BranchGrid.LiftedMeshes.VertexPreparation (Collars EnergyCollars)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps ModelScalars)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps
  (FixedSlopeSupportRadii FrameAttachment rowTriangles)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (Coordinates)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Coordinates (LeafModels LeafRefinements)
open Purelib.Curves.Superelliptic.Charts.Infinity
open RootProducts
open RootProducts.ComponentCoordinates
open ReciprocalPreparation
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

/-- Pure `Type 0` pair of ordinary chart source families and linear combinations. -/
private structure OrdRegionPack (g sourceCount : Nat) where
  /-- Ordinary chart source families. -/
  sources : Fin g → ChartSourceFamily sourceCount
  /-- Ordinary linear combination primitive values. -/
  comb : Nat → GaussianVector g → Fin sourceCount → PrimitiveValues 3

/-- Pure `Type 0` triple of cap chart source families, linear combinations, and energy loss budget. -/
private structure CapRegionPack {finiteVertices : Nat} (g capCount : Nat)
    (triangles : Fin capCount → List (OrientedTriangle finiteVertices)) where
  /-- Cap chart source families. -/
  sources : Fin g → (row : Fin capCount) → ChartSourceFamily (triangles row).length
  /-- Cap linear combination primitive values. -/
  comb : Nat → GaussianVector g → (row : Fin capCount) → Fin (triangles row).length → PrimitiveValues 3
  /-- Per-cap energy loss budget. -/
  loss : Fin capCount → Rational

/-- Pure `Type 0` triple of infinity-disk chart source families, linear combinations, and energy loss budget. -/
private structure DiskRegionPack {finiteVertices sourceCount diskCount : Nat}
    {surface : Triangulation finiteVertices sourceCount}
    {words : Fin diskCount → List (OrientedEdge finiteVertices)}
    (g : Nat) (closed : DiskClosure surface words) where
  /-- Infinity-disk chart source families. -/
  sources : Fin g → (row : Fin diskCount) → ChartSourceFamily (closed.1.get row).1.length
  /-- Infinity-disk linear combination primitive values. -/
  comb : Nat → GaussianVector g → (row : Fin diskCount) → Fin (closed.1.get row).1.length → PrimitiveValues 3
  /-- Per-disk energy loss budget. -/
  loss : Nat → GaussianVector g → Fin diskCount → Rational

/-- Combined pure `Type 0` bundle of ordinary, cap, and infinity-disk region packs. -/
private structure AllRegionPacks {vertices finiteVertices sourceCount capCount diskCount : Nat}
    {surface : Triangulation vertices sourceCount} {embed : Fin vertices → Fin finiteVertices}
    {selected remaining : List (List (OrientedEdge vertices))}
    {triangles : Fin capCount → List (OrientedTriangle finiteVertices)}
    {finite : FamilyPreparation surface embed selected remaining capCount triangles}
    {words : Fin diskCount → List (OrientedEdge finiteVertices)}
    (g : Nat) (closed : DiskClosure finite.attachment.indexed.triangulation words) where
  /-- Ordinary region pack. -/
  ord : OrdRegionPack g sourceCount
  /-- Cap region pack. -/
  cap : CapRegionPack g capCount triangles
  /-- Infinity-disk region pack. -/
  disk : DiskRegionPack g closed

/-- Construct `PureAssemblyData` from pure `Type 0` `AllRegionPacks` and `wedgeStage` (zero superelliptic binders). -/
private def PureAssemblyData.ofPacks
    {vertices finiteVertices sourceCount capCount diskCount g : Nat}
    {surface : Triangulation vertices sourceCount} {embed : Fin vertices → Fin finiteVertices}
    {selected remaining : List (List (OrientedEdge vertices))}
    {triangles : Fin capCount → List (OrientedTriangle finiteVertices)}
    (finite : FamilyPreparation surface embed selected remaining capCount triangles)
    {words : Fin diskCount → List (OrientedEdge finiteVertices)}
    (closed : DiskClosure finite.attachment.indexed.triangulation words)
    {forest : SewingForest closed.2.val.attachment.indexed.triangulation.faces}
    (polygon : SinglePolygon forest)
    (cycles : ClosedCutWord.CyclePreparation
      polygon.patch.cut.vertexLabels polygon.patch.cut.boundary polygon.patch.cut.anchor)
    (count : cycles.2.1.2.pivots.length = g)
    (bank : ContactBank polygon.patch.assembly)
    (contacts : BoundaryContactBank polygon.patch.cut cycles.1.pairing)
    (ordFloor : Rational) (ordFloorPos : 0 < ordFloor)
    (packs : AllRegionPacks g closed)
    (wedgeStage : Fin g → Fin g → (target : Rational) → 0 < target → Nat → Nat) :
    PureAssemblyData g :=
  PureAssemblyData.of finite closed polygon cycles count
    packs.ord.sources packs.cap.sources packs.disk.sources
    bank contacts ordFloor ordFloorPos
    packs.ord.comb packs.cap.comb packs.disk.comb
    packs.cap.loss packs.disk.loss wedgeStage

set_option cleanup.letToHave false in
/-- Pack the ordinary region source and linear-combination families into `OrdRegionPack`. -/
private def buildOrdPack {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {original : BranchGrid neighborhoods higher} {frame : FixedSlopeFrame original}
    {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation}
    {scalars : ModelScalars prepared}
    {squareAt : Fin prepared.faces.holes.length → Geometry.Rational.Box}
    {collars : Collars (domains := frame.domains) realized 3 1 squareAt}
    {fine : collars.Refinement}
    (fineOrdered : scalars.2.2.depth ≤ prepared.cells.depth + fine.1)
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps collars fine fineRealized} {fineCoords : Coordinates fine.2.val}
    (models : LeafModels (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) fineCoords scalars.2.2 0 0)
    (attached : FrameAttachment fineRealized caps)
    {uniformTol : Rational} {annularStage rimMoveStage : Nat}
    (cl : PureClocks (LeafRefinements (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) models)
      uniformTol annularStage rimMoveStage) :
    OrdRegionPack curve.differentialDimension attached.1.val.assembly.count :=
  {
    sources := freeCutOrdSources fineOrdered models attached cl.ordTol cl.ordPaid cl.cb
    comb := freeCutOrdComb models attached cl.ordTol cl.ordPaid
  }

set_option cleanup.letToHave false in
/-- Pack the cap region source, linear-combination, and energy-loss families into `CapRegionPack`. -/
private def buildCapPack {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {original : BranchGrid neighborhoods higher}
    (frame : FixedSlopeFrame original)
    {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation}
    {squareAt : Fin prepared.faces.holes.length → Geometry.Rational.Box}
    {collars : Collars (domains := frame.domains) realized 3 1 squareAt}
    (radiusBound : FixedSlopeSupportRadii frame collars)
    {fine : collars.Refinement}
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    (caps : Caps collars fine fineRealized)
    (banks : caps.CornerBanks)
    (ordFloor : Rational)
    {Paid : Rational → Type _} {uniformTol : Rational} {annularStage rimMoveStage : Nat}
    (cl : PureClocks Paid uniformTol annularStage rimMoveStage) :
    CapRegionPack curve.differentialDimension caps.counts.count (rowTriangles fineRealized caps) :=
  {
    sources := freeCutCapSources frame radiusBound caps banks cl.capSample cl.capDepth cl.cb
    comb := freeCutCapComb frame radiusBound caps banks cl.capSample cl.capDepth
    loss := freeCutCapLoss caps ordFloor
  }

set_option cleanup.letToHave false in
/-- Pack the infinity-disk region source, linear-combination, and energy-loss families into `DiskRegionPack`. -/
private def buildDiskPack {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {products : RootProducts curve} (charts : ComponentCoordinates products)
    {refRows : curve.RowPolynomials (referenceCoefficients curve)}
    (saved : BoundaryGrid (prepareReciprocals charts refRows 3) neighborhoods higher 7)
    {frame : FixedSlopeFrame saved.source}
    {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation}
    {squareAt : Fin prepared.faces.holes.length → Geometry.Rational.Box}
    {collars : Collars (domains := frame.domains) realized 3 1 squareAt}
    {fine : collars.Refinement}
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps collars fine fineRealized}
    {attached : FrameAttachment fineRealized caps}
    (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (payments : SourcePayments.{0} saved (Nat.max 7 fine.1) 11)
    (sameOrdinary : SameOrdinary saved saved.source frame.domains ⟨prepared, realized⟩)
    (sameMesh :
      let Mesh := fun f : (base : BoundaryGrid.Source neighborhoods higher) × BoundaryGrid.Framing base =>
        BoundaryGrid.Meshes f.2
      (⟨⟨saved.source, saved.framed⟩, saved.meshes⟩ : Sigma Mesh) = ⟨⟨saved.source, frame.domains.val⟩, prepared⟩)
    {Paid : Rational → Type _} {uniformTol : Rational} {annularStage rimMoveStage : Nat}
    (cl : PureClocks Paid uniformTol annularStage rimMoveStage) :
    DiskRegionPack curve.differentialDimension closed :=
  {
    sources := freeCutDiskSources charts saved perimeter closed payments sameOrdinary sameMesh
      cl.diskObs cl.diskModel cl.cb
    comb := freeCutDiskComb charts saved perimeter closed payments sameOrdinary sameMesh
      cl.diskObs cl.diskModel
    loss := freeCutDiskLoss charts saved perimeter closed payments sameOrdinary sameMesh
      cl.diskObs cl.diskModel
  }

set_option cleanup.letToHave false in
/-- Pack all three region families from `PureClocks` (independent of cut, cycles, bank, and contacts). -/
private def buildAllPacks {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {products : RootProducts curve} (charts : ComponentCoordinates products)
    {refRows : curve.RowPolynomials (referenceCoefficients curve)}
    (saved : BoundaryGrid (prepareReciprocals charts refRows 3) neighborhoods higher 7)
    (frame : FixedSlopeFrame saved.source)
    {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation}
    {scalars : ModelScalars prepared}
    (uniformOrdinary : UniformOrdinaryFloor prepared scalars)
    (energyCollars : EnergyCollars (domains := frame.domains) realized frame.paidAt 3 1
      (uniformCapSlope frame) (branchEnergyReserve uniformOrdinary.ordinaryFloor curve.polynomial.natDegree))
    (radiusBound : FixedSlopeSupportRadii frame energyCollars.val)
    {fine : energyCollars.val.Refinement}
    (fineOrdered : scalars.2.2.depth ≤ prepared.cells.depth + fine.1)
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps energyCollars.val fine fineRealized}
    {fineCoords : Coordinates fine.2.val}
    (models : LeafModels (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) fineCoords scalars.2.2 0 0)
    (attached : FrameAttachment fineRealized caps)
    (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (payments : SourcePayments.{0} saved (Nat.max 7 fine.1) 11)
    (sameOrdinary : SameOrdinary saved saved.source frame.domains ⟨prepared, realized⟩)
    (sameMesh :
      let Mesh := fun f : (base : BoundaryGrid.Source neighborhoods higher) × BoundaryGrid.Framing base =>
        BoundaryGrid.Meshes f.2
      (⟨⟨saved.source, saved.framed⟩, saved.meshes⟩ : Sigma Mesh) = ⟨⟨saved.source, frame.domains.val⟩, prepared⟩)
    (banks : caps.CornerBanks)
    {annularStage rimMoveStage : Nat}
    (cl : PureClocks (LeafRefinements (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) models)
      uniformOrdinary.tolerance annularStage rimMoveStage) :
    AllRegionPacks curve.differentialDimension closed :=
  {
    ord := buildOrdPack fineOrdered models attached cl
    cap := buildCapPack frame radiusBound caps banks uniformOrdinary.ordinaryFloor cl
    disk := buildDiskPack charts saved perimeter closed payments sameOrdinary sameMesh cl
  }

set_option cleanup.letToHave false in
/-- Pack `PureAssemblyData` from `BaseContext`, atomic fine-closure owners, a free `SinglePolygon`, and `PureClocks`. -/
public def cutPackAt (b : BaseContext)
    (energyCollars : EnergyCollars (domains := b.frame.domains) b.realized b.frame.paidAt 3 1
      (uniformCapSlope b.frame) (branchEnergyReserve b.uniformOrdinary.ordinaryFloor b.curve.polynomial.natDegree))
    (radiusBound : FixedSlopeSupportRadii b.frame energyCollars.val)
    {fine : energyCollars.val.Refinement}
    (fineOrdered : b.scalars.2.2.depth ≤ b.prepared.cells.depth + fine.1)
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
    (cyclesCount2 : cycles2.2.1.2.pivots.length = b.curve.differentialDimension)
    (bank : ContactBank polygon.patch.assembly)
    (contacts : BoundaryContactBank polygon.patch.cut cycles2.1.pairing)
    (ordFloorPos : 0 < b.uniformOrdinary.ordinaryFloor)
    (annularStage rimMoveStage : Nat)
    (cl : PureClocks (LeafRefinements (degree := ⟨b.sheets, b.neighborhoods.sheetsPositive⟩) models)
      b.uniformOrdinary.tolerance annularStage rimMoveStage) :
    PureAssemblyData b.curve.differentialDimension :=
  PureAssemblyData.ofPacks
    (embed := Fin.castAdd caps.counts.total)
    (triangles := rowTriangles fineRealized caps)
    attached.1.val.family
    (words := perimeter.componentWordAt) closed
    polygon cycles2 cyclesCount2 bank contacts b.uniformOrdinary.ordinaryFloor ordFloorPos
    (@buildAllPacks b.sheets b.curve b.neighborhoods b.higher b.products b.charts b.refRows
      b.saved b.frame b.prepared b.realized b.scalars b.uniformOrdinary energyCollars radiusBound fine
      fineOrdered fineRealized caps fineCoords models
      attached perimeter closed payments b.sameOrdinary b.sameMesh banks annularStage rimMoveStage cl)
    (cutWedgeAt b energyCollars models attached perimeter closed payments cutBody banks polygon cycles2 bank)

set_option cleanup.letToHave false in
/-- Prove `Valid` for `cutPackAt` directly from `ClosedSurfacePeriodProofs` while keeping `cutPackAt` opaque. -/
public theorem cutPackAt_valid (b : BaseContext)
    (energyCollars : EnergyCollars (domains := b.frame.domains) b.realized b.frame.paidAt 3 1
      (uniformCapSlope b.frame) (branchEnergyReserve b.uniformOrdinary.ordinaryFloor b.curve.polynomial.natDegree))
    (radiusBound : FixedSlopeSupportRadii b.frame energyCollars.val)
    {fine : energyCollars.val.Refinement}
    (fineOrdered : b.scalars.2.2.depth ≤ b.prepared.cells.depth + fine.1)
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
    (cyclesCount2 : cycles2.2.1.2.pivots.length = b.curve.differentialDimension)
    (bank : ContactBank polygon.patch.assembly)
    (contacts : BoundaryContactBank polygon.patch.cut cycles2.1.pairing)
    (ordFloorPos : 0 < b.uniformOrdinary.ordinaryFloor)
    (annularStage rimMoveStage : Nat)
    (cl : PureClocks (LeafRefinements (degree := ⟨b.sheets, b.neighborhoods.sheetsPositive⟩) models)
      b.uniformOrdinary.tolerance annularStage rimMoveStage)
    (h : ClosedSurfacePeriodProofs attached.1.val.family closed polygon
      (freeCutOrdSources fineOrdered models attached cl.ordTol cl.ordPaid cl.cb)
      (freeCutCapSources b.frame radiusBound caps banks cl.capSample cl.capDepth cl.cb)
      (freeCutDiskSources b.charts b.saved perimeter closed payments b.sameOrdinary b.sameMesh
        cl.diskObs cl.diskModel cl.cb)
      bank contacts b.uniformOrdinary.ordinaryFloor
      (freeCutOrdComb models attached cl.ordTol cl.ordPaid)
      (freeCutCapComb b.frame radiusBound caps banks cl.capSample cl.capDepth)
      (freeCutDiskComb b.charts b.saved perimeter closed payments b.sameOrdinary b.sameMesh cl.diskObs cl.diskModel)
      (freeCutCapLoss caps b.uniformOrdinary.ordinaryFloor)
      (freeCutDiskLoss b.charts b.saved perimeter closed payments b.sameOrdinary b.sameMesh cl.diskObs cl.diskModel)
      (cutWedgeAt b energyCollars models attached perimeter closed payments cutBody banks polygon cycles2 bank)) :
    (cutPackAt b energyCollars radiusBound fineOrdered models attached perimeter closed payments
      cutBody banks polygon cycles2 cyclesCount2 bank contacts ordFloorPos annularStage rimMoveStage cl).Valid :=
  h

end Purelib.Curves.Superelliptic.Periods.HigherDegree
