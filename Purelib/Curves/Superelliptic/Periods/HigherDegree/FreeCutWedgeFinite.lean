module

public import Purelib.Curves.Superelliptic.Branches.Caps.CornerQueries
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.Assemble
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.ClockHelpers
import Purelib.Curves.Superelliptic.Periods.HigherDegree.FiniteWedge
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.FixedSlopeSources
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.FreeCutStage
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.RimVal
import Purelib.Curves.Superelliptic.Periods.HigherDegree.SourceWedgeCapContacts
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Curves.Superelliptic.Periods.HigherDegree.AssembleClocks
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.SplitAssemble
public import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.OrdinaryHosts

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Finite-region discharge step for the higher-degree closed-cut source-wedge theorem -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

section

open Purelib
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.ClearSheetContinuation (Subdivision)
open Purelib.Integration.InverseModel
open Purelib.Roots
open Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces (corner)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid (LiftedMeshes)
open BranchGrid.Framed (FixedSlopeFrame)
open BranchGrid.LiftedMeshes.VertexPreparation (Collars)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps (FixedSlopeSupportRadii FrameAttachment)
open BranchGrid.PuncturedFaces.CellMeshes (InverseSources)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (Coordinates Exteriors)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Coordinates
  (LeafModels LeafRefinements prepareLeafPrimitives)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
open ParameterPath.Polygon.Collar.SeparatedBalancedPreparation (FaceQuery)
open Purelib.Curves.Superelliptic.Charts.Infinity
open RootProducts
open RootProducts.ComponentCoordinates
open ReciprocalPreparation
open BoundaryGrid
open BoundaryGrid.SourcePayments

attribute [local irreducible]
  ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.localPreparation
  prepareFixedSlopeTablesOnBanks

set_option cleanup.letToHave false in
/-- Finite-region wedge validity at `selectWedgeStage` aligned to the `ChartSourceFamily` readback. -/
public theorem freeCut_wedgeFinite_sources {sheets : Nat} {curve : Curve sheets}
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
    (perimeter : attached.Perimeter)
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
    (ordTol : Nat → Rational) (ordTolPos : ∀ s, 0 < ordTol s)
    (hOrdQuarter : ∀ s, ordTol s ≤ quarterRadius 1 s)
    (ordPaid : ∀ s, LeafRefinements (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) models (ordTol s))
    (capSample capDepth diskObs diskModel : Nat → Nat)
    (hCapSampleGe : ∀ s, s ≤ capSample s) (hCapDepthGe : ∀ s, s ≤ capDepth s)
    (hDiskObsGe : ∀ s, s ≤ diskObs s) (hDiskModelGe : ∀ s, s ≤ diskModel s)
    (first last : Fin curve.differentialDimension) (t : Rational) (ht : 0 < t) (floor : Nat) :
    let chartAt := (attachedComponentBijection payments sameMesh perimeter).val.forward
    let refRim := fun row pos => cappedRimParameters (sourceFloor := 7) payments sameOrdinary sameMesh
      perimeter row pos (Subdivision.dyadicEdges fine.1 .first .last) rfl
    let rimAt (j : Fin curve.differentialDimension)
        (row : Fin perimeter.decomposition.components.length)
        (pos : Fin (perimeter.componentWordAt row).length) :
        CappedRimParameters (prepareReciprocals charts (basisRows curve j) 3) perimeter row pos (chartAt row) :=
      let orig := refRim row pos
      ⟨orig.1, orig.2.1, transportChildRim refRows (basisRows curve j) orig.2.2⟩
    let s := selectWedgeStage charts saved frame collars models attached perimeter
      fineInternal fineContacts banks chartAt (fun j c p => (rimAt j c p).2.2.2.1.val) first last t ht floor
    FiniteWedgeValid attached.1.val.family
      (fun st j => (prepareOrdinaryChartSources ordTol hOrdQuarter ordPaid
        (fun k => prepareLeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
          (basisRows curve j) models (ordPaid k).stage) attached.1.val.assembly fineOrdered).1 st)
      (fun st j r => (prepareFixedSlopeChartSources frame caps banks radiusBound (basisRows curve j)
        capSample capDepth hCapSampleGe hCapDepthGe r).1 st)
      (fun r => (collars.2.2.get (Fin.cast caps.counts.count_eq r)).geometry.collar.count)
      (fun r _ => (caps.get (Fin.cast caps.counts.count_eq r)).interior + 1)
      (fun r i k => (collars.2.2.get (Fin.cast caps.counts.count_eq r)).outerFanHostSource
        (caps.get (Fin.cast caps.counts.count_eq r)) i k attached.1.val.assembly)
      (fun r i k => ⟨(caps.get (Fin.cast caps.counts.count_eq r)).annularIndex i k.castSucc, 0, 1⟩)
      first last t s
      (fun f w =>
        ⟨((prepareLeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
            (basisRows curve first) models (ordPaid s).stage).facePolynomial attached.1.val.assembly f).eval w,
         ((prepareLeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
            (basisRows curve last) models (ordPaid s).stage).facePolynomial attached.1.val.assembly f).eval w⟩)
      (fun r _ w =>
        let hole := Fin.cast caps.counts.count_eq r
        ⟨((prepareFixedSlopeTablesOnBanks frame caps banks radiusBound (basisRows curve first)
            (capSample s) (capDepth s)).get hole).2.primitive.value.eval w,
         ((prepareFixedSlopeTablesOnBanks frame caps banks radiusBound (basisRows curve last)
            (capSample s) (capDepth s)).get hole).2.primitive.value.eval w⟩)
      (fun f idx => fineRealized.vertices.coordinate (corner (attached.1.val.assembly.triangulation.faces f) idx))
      (fun r face idx =>
        let hole := Fin.cast caps.counts.count_eq r
        FaceQuery.chartParameter (collars.2.2.get hole).geometry (caps.get hole)
          (FaceQuery.CornerBank.queries (collars.2.2.get hole).geometry (caps.get hole)
            (banks.get hole) face idx) (capSample s))
      (ordFaceDepth (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
        models (basisRows curve first) (basisRows curve last) attached.1.val.assembly t ht)
      (capFaceAndRowDepth frame (basisRows curve first) (basisRows curve last) t ht) := by
  intro chartAt refRim rimAt s
  have b := selectWedgeStage_bounds charts saved frame collars models attached perimeter
    fineInternal fineContacts banks ordTol hOrdQuarter capSample capDepth diskObs diskModel
    hCapSampleGe hCapDepthGe hDiskObsGe hDiskModelGe
    chartAt (fun j c p => (rimAt j c p).2.2.2.1.val) first last t ht floor
  exact finiteRegion_sourceWedge frame collars caps radiusBound attached.1.val models
    fineOrdered fineInternal fineContacts banks (basisRows curve first) (basisRows curve last)
    (ordTolPos s) (ordPaid s)
    (prepareLeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (basisRows curve first) models (ordPaid s).stage)
    (prepareLeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (basisRows curve last) models (ordPaid s).stage)
    (capSample s) (capDepth s) t ht
    b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2.1 b.2.2.2.2.2.1

end

section

open Purelib
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.ClearSheetContinuation (Subdivision)
open Purelib.Integration.InverseModel
open Purelib.Roots
open Purelib.Topology.Polygon.Stokes (PrimitivePoint)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure.NativePath (ChartSourceFamily)
open Purelib.Topology.Surface.Boundary.BoundaryContactSources (BoundaryContactBank)
open Purelib.Topology.Surface.Sewing (SewingForest)
open Purelib.Topology.Surface.Sewing.SewingConnected.SewingForest (SinglePolygon)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (ContactBank)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces (corner)
open Purelib.Topology.Surface.Word.ProjectedEdgePairs (ProjectedEdgePairing)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid (LiftedMeshes)
open BranchGrid.Framed (FixedSlopeFrame)
open BranchGrid.LiftedMeshes.VertexPreparation (Collars)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps
  (FixedSlopeSupportRadii FrameAttachment rowIndexed rowTriangles)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
  (componentOrdinaryHost)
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
  FiniteWedgeValid
  DiskWedgeValid
  RimWedgeValid
  transportChildRim
  prepareOrdinaryChartSources
  prepareFixedSlopeTablesOnBanks
  prepareFixedSlopeChartSources
  Topology.Surface.Boundary.BoundaryCaps.Attachment.FamilyPreparation.attachSource
  Topology.Surface.Boundary.BoundaryCaps.Attachment.FamilyPreparation.embedSource
  ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.localPreparation
  ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.PreparedCapAt.annularIndex
  BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.CollarPreparation.outerFanHostSource

set_option cleanup.letToHave false in
/-- Discharge the geometry and finite-region wedge obligations, leaving only disk and infinity-rim validity. -/
public theorem freeCut_sourceWedge_of_disk_rim {sheets : Nat} {curve : Curve sheets}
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
    (diskSources : Fin curve.differentialDimension →
      (row : Fin perimeter.decomposition.components.length) → ChartSourceFamily (closed.1.get row).1.length)
    (first last : Fin curve.differentialDimension) (target t : Rational) (ht : 0 < t)
    (hBudget : 2 * ((closed.2.val.attachment.triangles.length : Rational) ^ 2 * t) +
      4 * ((bank.entries.length : Rational) ^ 2 * t) +
      4 * ((pairing.pairs.length : Rational) ^ 2 * t) < (target / 4) / 4)
    (floor : Nat)
    {diskRead : (row : Fin perimeter.decomposition.components.length) →
      Fin (closed.1.get row).1.length → Canonical → PrimitivePoint}
    {diskPt : (row : Fin perimeter.decomposition.components.length) →
      Fin (closed.1.get row).1.length → Fin 3 → Canonical}
    {dDisk : Nat} :
    let chartAt := (attachedComponentBijection payments sameMesh perimeter).val.forward
    let refRim := fun row pos => cappedRimParameters (sourceFloor := 7) payments sameOrdinary sameMesh
      perimeter row pos (Subdivision.dyadicEdges fine.1 .first .last) rfl
    let rimAt (j : Fin curve.differentialDimension)
        (row : Fin perimeter.decomposition.components.length)
        (pos : Fin (perimeter.componentWordAt row).length) :
        CappedRimParameters (prepareReciprocals charts (basisRows curve j) 3) perimeter row pos (chartAt row) :=
      let orig := refRim row pos
      ⟨orig.1, orig.2.1, transportChildRim refRows (basisRows curve j) orig.2.2⟩
    let s := selectWedgeStage charts saved frame collars models attached perimeter
      fineInternal fineContacts banks chartAt (fun j c p => (rimAt j c p).2.2.2.1.val) first last t ht floor
    DiskWedgeValid (fun row => closed.1.get row) (fun st j c => (diskSources j c).1 st)
      first last t s diskRead diskPt dDisk →
    RimWedgeValid (fun row => closed.1.get row)
      (fun c => (perimeter.componentWordAt c).length)
      (fun c p =>
        let packet := perimeter.decomposition.components.get c
        let addr := perimeter.componentSourceAt packet p
        let occ := attached.2.2.get addr.val.2
        Coordinates.sourceOfHost fine.2.val attached.1.val.assembly occ.face
          (componentOrdinaryHost (attached := attached) perimeter c p))
      (fun c p => ⟨Fin.cast (closed.1.get c).word_length.symm p, 1, 2⟩) t
      (fun f w =>
        ⟨((prepareLeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
            (basisRows curve first) models (ordPaid s).stage).facePolynomial attached.1.val.assembly f).eval w,
         ((prepareLeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
            (basisRows curve last) models (ordPaid s).stage).facePolynomial attached.1.val.assembly f).eval w⟩)
      diskRead
      (fun f idx => fineRealized.vertices.coordinate (corner (attached.1.val.assembly.triangulation.faces f) idx))
      diskPt →
    SourceWedgeSmallAt attached.1.val.family closed
      (fun j => prepareOrdinaryChartSources ordTol hOrdQuarter ordPaid
        (fun k => prepareLeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
          (basisRows curve j) models (ordPaid k).stage) attached.1.val.assembly fineOrdered)
      (fun j row => prepareFixedSlopeChartSources frame caps banks radiusBound (basisRows curve j)
        capSample capDepth hCapSampleGe hCapDepthGe row)
      diskSources
      first last target s := by
  intro chartAt refRim rimAt s hDisk hRim
  exact sourceWedge_lt_of_valid
    (embed := Fin.castAdd caps.counts.total)
    (triangles := rowTriangles fineRealized caps)
    attached.1.val.family (rowIndexed fineRealized caps)
    (words := perimeter.componentWordAt) closed
    perimeter.componentWordAt_reordering
    polygon
    (fun j => prepareOrdinaryChartSources ordTol hOrdQuarter ordPaid
      (fun s => prepareLeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
        (basisRows curve j) models (ordPaid s).stage) attached.1.val.assembly fineOrdered)
    (fun j row => prepareFixedSlopeChartSources frame caps banks radiusBound (basisRows curve j)
      capSample capDepth hCapSampleGe hCapDepthGe row)
    diskSources
    bank pairing emptyBoundary contacts originalContacts
    hBudget
    (@freeCut_wedgeGeometryProofs sheets curve neighborhoods higher saved.source frame.domains
      prepared realized 3 1 squareAt collars fine fineRealized caps attached perimeter closed fineCoords)
    (freeCut_wedgeFinite_sources charts saved frame collars radiusBound fineOrdered
      models attached perimeter payments sameOrdinary sameMesh fineInternal fineContacts
      banks ordTol ordTolPos hOrdQuarter ordPaid capSample capDepth diskObs diskModel
      hCapSampleGe hCapDepthGe hDiskObsGe hDiskModelGe
      first last t ht floor)
    hDisk
    hRim

end

end Purelib.Curves.Superelliptic.Periods.HigherDegree
