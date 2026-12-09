module

public import Purelib.Curves.Superelliptic.Periods.HigherDegree.AssemblyClocks
import Purelib.Curves.Superelliptic.Periods.HigherDegree.FreeCutContactOpaque
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.FreeCutSources
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.SplitAssemble
import Purelib.Curves.Superelliptic.Periods.HigherDegree.FreeCutWedge
import Purelib.Data.Rat.Geometric.QuarterRadius

/-! # Theorem-only closed-surface period proof bundle on the higher-degree closed cut -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.Topology.Surface.Boundary.BoundaryContactSources (BoundaryContactBank)
open Purelib.Topology.Surface.Cut.BoundaryWord (ClosedCutWord)
open Purelib.Topology.Surface.Sewing (SewingForest)
open Purelib.Topology.Surface.Sewing.SewingConnected.SewingForest (SinglePolygon)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (ContactBank)
open Purelib.Topology.Surface.Word.ProjectedEdgePairs (ProjectedEdgePairing)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid (LiftedMeshes)
open BranchGrid.Framed (FixedSlopeFrame)
open BranchGrid.LiftedMeshes.VertexPreparation (Collars EnergyCollars)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps ModelScalars)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps (FixedSlopeSupportRadii FrameAttachment)
open BranchGrid.PuncturedFaces.CellMeshes (InverseSources)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (Coordinates Exteriors)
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
  prepareOrdinaryChartSources
  prepareFixedSlopeTablesOnBanks
  prepareFixedSlopeChartSources
  DiskRimPreparation.prepareClosureChartSources

set_option cleanup.letToHave false in
/-- Contact-mismatch bundle stated over the packaged source helpers. -/
public theorem freeCut_contactOnSources {sheets : Nat} {curve : Curve sheets}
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
    (heldPayments : SourcePayments.WithChords.{0} saved (Nat.max 7 fine.1) 11)
    (sameOrdinary : SameOrdinary saved saved.source frame.domains ⟨prepared, realized⟩)
    (sameMesh :
      let Mesh := fun f : (base : BoundaryGrid.Source neighborhoods higher) × BoundaryGrid.Framing base =>
        BoundaryGrid.Meshes f.2
      (⟨⟨saved.source, saved.framed⟩, saved.meshes⟩ : Sigma Mesh) = ⟨⟨saved.source, frame.domains.val⟩, prepared⟩)
    (fineInternal : fineCoords.InternalContacts)
    {fineLocations : Exteriors.Sewing.Coordinates fineRealized.sewn.2 fineCoords}
    (fineContacts : Exteriors.Sewing.Contacts fineRealized.sewn.2 fineCoords fineLocations)
    (banks : caps.CornerBanks)
    {finiteForest : SewingForest attached.1.val.family.attachment.indexed.triangulation.faces}
    (finitePolygon : SinglePolygon finiteForest)
    (bank : ContactBank (perimeter.prepareClosedCut closed fineCoords finitePolygon).2.patch.assembly)
    {pairing : ProjectedEdgePairing
      (perimeter.prepareClosedCut closed fineCoords finitePolygon).2.patch.cut.vertexLabels
      (perimeter.prepareClosedCut closed fineCoords finitePolygon).2.patch.cut.boundary}
    (contacts : BoundaryContactBank (perimeter.prepareClosedCut closed fineCoords finitePolygon).2.patch.cut pairing)
    (hContacts : contacts = BoundaryContactBank.build
      (perimeter.prepareClosedCut closed fineCoords finitePolygon).2.patch.cut pairing)
    (annularStage rimMoveStage : Nat)
    (ordTol : Nat → Rational) (ordTolPos : ∀ s, 0 < ordTol s)
    (ordPaid : ∀ s, LeafRefinements (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) models (ordTol s))
    (capDepth capSample diskModel diskObs : Nat → Nat)
    (hEq : ClockEqs charts saved frame energyCollars.val radiusBound
      fineOrdered models attached perimeter heldPayments.1 sameOrdinary sameMesh
      fineInternal fineContacts banks
      (fun k => bank.perContactAllowance (quarterRadius 1 k))
      (freeCut_alPos bank)
      annularStage rimMoveStage
      uniformOrdinary.tolerance uniformOrdinary.tolerance_pos
      ordTol ordTolPos ordPaid capDepth capSample diskModel diskObs)
    (cb : ClockBoundsPack uniformOrdinary.tolerance annularStage rimMoveStage
      ordTol capSample capDepth diskObs diskModel) :
    RegionContactProofs attached.1.val.family closed (perimeter.prepareClosedCut closed fineCoords finitePolygon).2
      (freeCutOrdSources fineOrdered models attached ordTol ordPaid cb)
      (freeCutCapSources frame radiusBound caps banks capSample capDepth cb)
      (freeCutDiskSources charts saved perimeter closed heldPayments.1 sameOrdinary sameMesh diskObs diskModel cb)
      bank contacts :=
  freeCut_contactOpaque charts saved frame energyCollars.val radiusBound fineOrdered
    models attached perimeter closed heldPayments.1 sameOrdinary sameMesh fineInternal fineContacts
    banks finitePolygon bank contacts hContacts annularStage rimMoveStage
    uniformOrdinary.tolerance uniformOrdinary.tolerance_pos
    ordTol ordTolPos ordPaid capDepth capSample diskModel diskObs hEq
    cb.hOrdQuarter cb.hCapSampleSelf cb.hCapDepthSelf cb.hDiskObsSelf cb.hDiskModelSelf cb.hDiskObsMono

set_option cleanup.letToHave false in
/-- Source-wedge floor and smallness bundle stated over the packaged source helpers. -/
public theorem freeCut_wedgeOnSources {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {products : RootProducts curve} (charts : ComponentCoordinates products)
    {refRows : curve.RowPolynomials (referenceCoefficients curve)}
    (saved : BoundaryGrid (prepareReciprocals charts refRows 3) neighborhoods higher 7)
    (frame : FixedSlopeFrame saved.source)
    {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation}
    {squareAt : Fin prepared.faces.holes.length → Geometry.Rational.Box}
    (collars : Collars (domains := frame.domains) realized 3 1 squareAt)
    (radiusBound : FixedSlopeSupportRadii frame collars)
    {fine : collars.Refinement}
    {poly : Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
    {consts : Riemann.Normalization.InverseRootComparison.Power.MismatchConstants
      ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceil : {v : Rational //
      v = Riemann.Normalization.InverseRootPolynomial.Power.threshold
        ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < v}}
    {sources : InverseSources prepared.cells poly consts ceil}
    (fineOrdered : sources.depth ≤ prepared.cells.depth + fine.1)
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps collars fine fineRealized}
    {fineCoords : Coordinates fine.2.val}
    (models : LeafModels (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) fineCoords sources 0 0)
    (attached : FrameAttachment fineRealized caps)
    (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (payments : SourcePayments.{0} saved (Nat.max 7 fine.1) 11)
    (sameOrdinary : SameOrdinary saved saved.source frame.domains ⟨prepared, realized⟩)
    (sameMesh :
      let Mesh := fun f : (base : BoundaryGrid.Source neighborhoods higher) × BoundaryGrid.Framing base =>
        BoundaryGrid.Meshes f.2
      (⟨⟨saved.source, saved.framed⟩, saved.meshes⟩ : Sigma Mesh) = ⟨⟨saved.source, frame.domains.val⟩, prepared⟩)
    (fineInternal : fineCoords.InternalContacts)
    {fineLocations : Exteriors.Sewing.Coordinates fineRealized.sewn.2 fineCoords}
    (fineContacts : Exteriors.Sewing.Contacts fineRealized.sewn.2 fineCoords fineLocations)
    (banks : caps.CornerBanks)
    {forest : SewingForest closed.2.val.attachment.indexed.triangulation.faces}
    (polygon : SinglePolygon forest)
    (cycles2 : ClosedCutWord.CyclePreparation polygon.patch.cut.vertexLabels polygon.patch.cut.boundary
      polygon.patch.cut.anchor)
    (bank : ContactBank polygon.patch.assembly)
    (contacts : BoundaryContactBank polygon.patch.cut cycles2.1.pairing)
    (hContacts : contacts = BoundaryContactBank.build polygon.patch.cut cycles2.1.pairing)
    {uniformTol : Rational} {annularFloor rimMoveFloor : Nat}
    (ordTol : Nat → Rational)
    (ordPaid : ∀ s, LeafRefinements (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) models (ordTol s))
    (capSample capDepth diskObs diskModel : Nat → Nat)
    (cb : ClockBoundsPack uniformTol annularFloor rimMoveFloor ordTol capSample capDepth diskObs diskModel)
    (first last : Fin curve.differentialDimension) (target : Rational) (targetPos : 0 < target) (floor : Nat) :
    let stage := freeCutWedgeStageForTarget charts saved frame collars models attached perimeter closed
      payments sameOrdinary sameMesh fineInternal fineContacts banks polygon cycles2 bank
      first last target targetPos floor
    floor ≤ stage ∧
      SourceWedgeSmallAt attached.1.val.family closed
        (freeCutOrdSources fineOrdered models attached ordTol ordPaid cb)
        (freeCutCapSources frame radiusBound caps banks capSample capDepth cb)
        (freeCutDiskSources charts saved perimeter closed payments sameOrdinary sameMesh diskObs diskModel cb)
        first last target stage := by
  let chartAt := (attachedComponentBijection payments sameMesh perimeter).val.forward
  let refRim := fun row pos => cappedRimParameters (sourceFloor := 7) payments sameOrdinary sameMesh
    perimeter row pos (Subdivision.dyadicEdges fine.1 .first .last) rfl
  let rimAt (j : Fin curve.differentialDimension)
      (row : Fin perimeter.decomposition.components.length)
      (pos : Fin (perimeter.componentWordAt row).length) :
      CappedRimParameters (prepareReciprocals charts (basisRows curve j) 3) perimeter row pos (chartAt row) :=
    let orig := refRim row pos
    ⟨orig.1, orig.2.1, transportChildRim refRows (basisRows curve j) orig.2.2⟩
  let tData := sourceWedgeCommonTarget closed.2.val.attachment.triangles.length
    bank.entries.length cycles2.1.pairing.pairs.length target targetPos
  refine ⟨?_, ?_⟩
  · exact selectWedgeStage_ge_floor charts saved frame collars models attached perimeter
      fineInternal fineContacts banks chartAt (fun j c p => (rimAt j c p).2.2.2.1.val)
      first last tData.val tData.property.1 floor
  · exact freeCut_sourceWedgeSmall charts saved frame collars radiusBound fineOrdered
      models attached perimeter closed payments sameOrdinary sameMesh fineInternal fineContacts
      banks polygon bank cycles2.1.1.property contacts hContacts
      ordTol cb.ordTolPos cb.hOrdQuarter ordPaid capSample capDepth diskObs diskModel
      cb.hCapSampleSelf cb.hCapDepthSelf cb.hDiskObsSelf cb.hDiskModelSelf cb.hDiskObsMono
      first last target targetPos floor

end Purelib.Curves.Superelliptic.Periods.HigherDegree
