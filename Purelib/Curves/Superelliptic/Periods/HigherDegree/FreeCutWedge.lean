module

import Purelib.Curves.Superelliptic.Periods.HigherDegree.WedgeDisk
import Purelib.Curves.Superelliptic.Periods.HigherDegree.FreeCutWedgeFinite
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.SplitAssemble
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.SourceRefinement.Periods.Closure
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.ClockHelpers
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.RimVal
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.FreeCutStage
import Purelib.Curves.Superelliptic.Periods.HigherDegree.WedgeRim
import Purelib.Data.Rat.Geometric.QuarterRadius
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.AssemblyClocks
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.FreeCutSources

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Source-wedge smallness theorem for the higher-degree closed cut with opaque clocks -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

section

open Purelib
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.ClearSheetContinuation (Subdivision)
open Purelib.Integration.InverseModel
open Purelib.Roots
open Purelib.Topology.Surface.Boundary.BoundaryContactSources (BoundaryContactBank)
open Purelib.Topology.Surface.Sewing (SewingForest)
open Purelib.Topology.Surface.Sewing.SewingConnected.SewingForest (SinglePolygon)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (ContactBank)
open Purelib.Topology.Surface.Word.ProjectedEdgePairs (ProjectedEdgePairing)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid (LiftedMeshes)
open BranchGrid.Framed (FixedSlopeFrame)
open BranchGrid.LiftedMeshes.VertexPreparation (Collars)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps
  (FixedSlopeSupportRadii FrameAttachment)
open BranchGrid.PuncturedFaces.CellMeshes (InverseSources)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (Coordinates Exteriors)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Coordinates
  (LeafModels LeafRefinements prepareLeafPrimitives)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
open Purelib.Curves.Superelliptic.Charts.Infinity
open RootProducts
open RootProducts.ComponentCoordinates
open ReciprocalPreparation
open BoundaryGrid
open BoundaryGrid.SourcePayments

attribute [local irreducible]
  SourceWedgeSmallAt
  DiskWedgeValid
  RimWedgeValid
  transportChildRim
  prepareOrdinaryChartSources
  prepareFixedSlopeChartSources
  DiskRimPreparation.prepareClosureChartSources

set_option cleanup.letToHave false in
/-- Prove `SourceWedgeSmallAt` at `selectWedgeStage` on the higher-degree closed cut, taking opaque clocks. -/
public theorem freeCut_sourceWedgeSmall {sheets : Nat} {curve : Curve sheets}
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
    {ordinaryPolynomial : CoefficientPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceiling : {value : Rational //
      value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
    {sources : InverseSources prepared.cells ordinaryPolynomial constants ceiling}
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
    (bank : ContactBank polygon.patch.assembly)
    {pairing : ProjectedEdgePairing polygon.patch.cut.vertexLabels polygon.patch.cut.boundary}
    (emptyBoundary : pairing.boundary = [])
    (contacts : BoundaryContactBank polygon.patch.cut pairing)
    (originalContacts : contacts = BoundaryContactBank.build polygon.patch.cut pairing)
    (ordTol : Nat → Rational) (ordTolPos : ∀ s, 0 < ordTol s)
    (hOrdQuarter : ∀ s, ordTol s ≤ quarterRadius 1 s)
    (ordPaid : ∀ s, LeafRefinements (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) models (ordTol s))
    (capSample capDepth diskObs diskModel : Nat → Nat)
    (hCapSampleGe : ∀ s, s ≤ capSample s) (hCapDepthGe : ∀ s, s ≤ capDepth s)
    (hDiskObsGe : ∀ s, s ≤ diskObs s) (hDiskModelGe : ∀ s, s ≤ diskModel s)
    (hDiskObsMono : ∀ {a b}, a ≤ b → diskObs a ≤ diskObs b)
    (first last : Fin curve.differentialDimension) (target : Rational) (targetPos : 0 < target) (floor : Nat) :
    let chartAt := (attachedComponentBijection payments sameMesh perimeter).val.forward
    let refRim := fun row pos => cappedRimParameters (sourceFloor := 7) payments sameOrdinary sameMesh
      perimeter row pos (Subdivision.dyadicEdges fine.1 .first .last) rfl
    let rimAt (j : Fin curve.differentialDimension)
        (row : Fin perimeter.decomposition.components.length)
        (pos : Fin (perimeter.componentWordAt row).length) :
        CappedRimParameters (prepareReciprocals charts (basisRows curve j) 3) perimeter row pos (chartAt row) :=
      let orig := refRim row pos
      ⟨orig.1, orig.2.1, transportChildRim refRows (basisRows curve j) orig.2.2⟩
    let diskBankAt (j : Fin curve.differentialDimension) (s : Nat) :=
      (prepareCappedDiskPrimitiveBank charts (prepareReciprocals charts (basisRows curve j) 3)
        perimeter closed chartAt (rimAt j) (diskObs s) (diskModel s)).val
    let tData := sourceWedgeCommonTarget closed.2.val.attachment.triangles.length
      bank.entries.length pairing.pairs.length target targetPos
    SourceWedgeSmallAt attached.1.val.family closed
      (fun j => prepareOrdinaryChartSources ordTol hOrdQuarter ordPaid
        (fun s => prepareLeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
          (basisRows curve j) models (ordPaid s).stage) attached.1.val.assembly fineOrdered)
      (fun j row => prepareFixedSlopeChartSources frame caps banks radiusBound (basisRows curve j)
        capSample capDepth hCapSampleGe hCapDepthGe row)
      (fun j row => DiskRimPreparation.prepareClosureChartSources
        (closed := closed)
        (saved := fun r s => (diskBankAt j s).get r)
        (zero := fun r => (prepareReciprocals charts (basisRows curve j) 3).prepareMixed (chartAt r) 0)
        hDiskObsGe hDiskModelGe hDiskObsMono row)
      first last target
      (selectWedgeStage charts saved frame collars models attached perimeter
        fineInternal fineContacts banks chartAt (fun j c p => (rimAt j c p).2.2.2.1.val)
        first last tData.val tData.property.1 floor) := by
  intro chartAt refRim rimAt diskBankAt tData
  exact freeCut_sourceWedge_of_disk_rim charts saved frame collars radiusBound fineOrdered
    models attached perimeter closed payments sameOrdinary sameMesh fineInternal fineContacts
    banks polygon bank emptyBoundary contacts originalContacts
    ordTol ordTolPos hOrdQuarter ordPaid capSample capDepth diskObs diskModel
    hCapSampleGe hCapDepthGe hDiskObsGe hDiskModelGe
    (fun j row => DiskRimPreparation.prepareClosureChartSources
      (closed := closed)
      (saved := fun r s => (diskBankAt j s).get r)
      (zero := fun r => (prepareReciprocals charts (basisRows curve j) 3).prepareMixed (chartAt r) 0)
      hDiskObsGe hDiskModelGe hDiskObsMono row)
    first last target tData.val tData.property.1 tData.property.2 floor
    (freeCut_wedgeDisk_sources charts saved frame collars models attached perimeter
      closed payments sameOrdinary sameMesh fineInternal fineContacts banks diskObs diskModel
      hDiskObsGe hDiskModelGe hDiskObsMono
      first last tData.val tData.property.1 floor)
    (freeCut_wedgeRim charts saved frame collars fineOrdered models attached perimeter
      closed payments sameOrdinary sameMesh fineInternal fineContacts banks ordTol ordTolPos
      hOrdQuarter ordPaid capSample capDepth diskObs diskModel
      hCapSampleGe hCapDepthGe hDiskObsGe hDiskModelGe
      first last tData.val tData.property.1 floor)

end

section

open Purelib
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.ClearSheetContinuation (Subdivision)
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
    {consts : InverseRootComparison.Power.MismatchConstants
      ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceil : {v : Rational //
      v = InverseRootPolynomial.Power.threshold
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

end

end Purelib.Curves.Superelliptic.Periods.HigherDegree
