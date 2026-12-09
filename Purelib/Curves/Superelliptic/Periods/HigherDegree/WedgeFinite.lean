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

/-! # `ChartSourceFamily`-aligned finite-region wedge validity at `selectWedgeStage` -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.Riemann.Normalization
open Purelib.RootIsolation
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

end Purelib.Curves.Superelliptic.Periods.HigherDegree
