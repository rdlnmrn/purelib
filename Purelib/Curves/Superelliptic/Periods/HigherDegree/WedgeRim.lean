module

public import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.OrdinaryHosts
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.Assemble
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.FreeCutStage
import Purelib.Curves.Superelliptic.Periods.HigherDegree.InfinityWedge
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.RimVal
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Fin.Cyclic.Successor

/-! # Infinity-rim mixed contact wedge validity at `selectWedgeStage` -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.Riemann.Normalization
open Purelib.RootIsolation
open Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces (corner)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid (LiftedMeshes)
open BranchGrid.Framed (ChartDomains FixedSlopeFrame)
open BranchGrid.LiftedMeshes.VertexPreparation (Collars)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps (FrameAttachment)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
  (componentOrdinaryHost)
open BranchGrid.PuncturedFaces.CellMeshes (InverseSources)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (Coordinates Exteriors)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Coordinates
  (LeafModels LeafRefinements prepareLeafPrimitives)
open Purelib.Curves.Superelliptic.Charts.Infinity
open RootProducts
open RootProducts.ComponentCoordinates
open ReciprocalPreparation
open BoundaryGrid
open BoundaryGrid.ComponentPoint (ChartParameter)
open BoundaryGrid.SourcePayments

/-- Basis differential `j` satisfies `normSq (basisVector n j i) ≤ 2` at every coordinate `i`. -/
private theorem basis_unit_normSq {n : Nat} (j i : Fin n) :
    normSq (basisVector n j i) ≤ 2 := by
  rw [basisVector_apply]
  unfold natDelta
  split
  · rw [Data.Gaussian.Norm.Basic.normSq_one]; decide
  · rw [Data.Gaussian.Norm.Basic.normSq_zero]; decide

set_option cleanup.letToHave false in
/-- Decoupled infinity-rim wedge validity at a paid `stage` (zero `FixedSlopeFrame`/`CornerBanks` binders). -/
private theorem rimWedgeValid_at {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {products : RootProducts curve} (charts : ComponentCoordinates products)
    {refRows : curve.RowPolynomials (referenceCoefficients curve)}
    (saved : BoundaryGrid (prepareReciprocals charts refRows 3) neighborhoods higher 7)
    {domains : ChartDomains saved.source}
    {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation}
    {squareAt : Fin prepared.faces.holes.length → Geometry.Rational.Box}
    {collars : Collars (domains := domains) realized 3 1 squareAt}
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
    {attached : FrameAttachment fineRealized caps}
    (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (payments : SourcePayments.{0} saved (Nat.max 7 fine.1) 11)
    (sameOrdinary : SameOrdinary saved saved.source domains ⟨prepared, realized⟩)
    (sameMesh :
      let Mesh := fun f : (base : BoundaryGrid.Source neighborhoods higher) × BoundaryGrid.Framing base =>
        BoundaryGrid.Meshes f.2
      (⟨⟨saved.source, saved.framed⟩, saved.meshes⟩ : Sigma Mesh) = ⟨⟨saved.source, domains.val⟩, prepared⟩)
    (ordTol : Nat → Rational) (ordTolPos : ∀ s, 0 < ordTol s)
    (ordPaid : ∀ s, LeafRefinements (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) models (ordTol s))
    (diskObs diskModel : Nat → Nat)
    (chartAt : Fin perimeter.decomposition.components.length → Fin products.components.components.length)
    (hChart : ∀ c, chartAt c = (attachedComponentBijection payments sameMesh perimeter).val.forward c)
    (rimAt : (j : Fin curve.differentialDimension) →
      (c : Fin perimeter.decomposition.components.length) → Fin (perimeter.componentWordAt c).length →
      ChartParameter (prepareReciprocals charts (basisRows curve j) 3) (chartAt c))
    (hRimEq : ∀ j c p, (rimAt j c p).val =
      (cappedRimParameters (sourceFloor := 7) payments sameOrdinary sameMesh
        perimeter c p (Subdivision.dyadicEdges fine.1 .first .last) rfl).2.2.2.1.val)
    (diskBankAt : (j : Fin curve.differentialDimension) → (s : Nat) →
      DependentVector fun c =>
        (prepareReciprocals charts (basisRows curve j) 3).DiskRimPreparation (chartAt c) (closed.1.get c)
          (rimAt j c) (diskObs s) (diskModel s))
    (first last : Fin curve.differentialDimension) (t : Rational) (htPos : 0 < t) (stage : Nat)
    (hRimOrd : ordTol stage ≤ (prepareRimWedgeSchedule charts saved models (basisRows curve first)
      (basisRows curve last) perimeter.decomposition.components.length
      (fun comp => (perimeter.componentWordAt comp).length)
      chartAt (fun comp pos => (rimAt first comp pos).val) t htPos).ordTol)
    (hRimModel : (prepareRimWedgeSchedule charts saved models (basisRows curve first) (basisRows curve last)
      perimeter.decomposition.components.length (fun comp => (perimeter.componentWordAt comp).length)
      chartAt (fun comp pos => (rimAt first comp pos).val) t htPos).diskModelFloor ≤ diskModel stage)
    (hRimObs : (prepareRimWedgeSchedule charts saved models (basisRows curve first) (basisRows curve last)
      perimeter.decomposition.components.length (fun comp => (perimeter.componentWordAt comp).length)
      chartAt (fun comp pos => (rimAt first comp pos).val) t htPos).diskObsStage ≤ diskObs stage) :
    let firstOrd := prepareLeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (basisRows curve first) models (ordPaid stage).stage
    let lastOrd := prepareLeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (basisRows curve last) models (ordPaid stage).stage
    let leftDisks := diskBankAt first stage
    let rightDisks := diskBankAt last stage
    RimWedgeValid (fun row => closed.1.get row)
      (fun c => (perimeter.componentWordAt c).length)
      (fun c p =>
        let packet := perimeter.decomposition.components.get c
        let addr := perimeter.componentSourceAt packet p
        let occ := attached.2.2.get addr.val.2
        Coordinates.sourceOfHost fine.2.val attached.1.val.assembly occ.face
          (componentOrdinaryHost (attached := attached) perimeter c p))
      (fun c p => ⟨Fin.cast (closed.1.get c).word_length.symm p, 1, 2⟩) t
      (fun f w => ⟨(firstOrd.facePolynomial attached.1.val.assembly f).eval w,
        (lastOrd.facePolynomial attached.1.val.assembly f).eval w⟩)
      (fun c _ w => ⟨(leftDisks.get c).2.2.1.1.val.primitive.value.eval w,
        (rightDisks.get c).2.2.1.1.val.primitive.value.eval w⟩)
      (fun f s => fineRealized.vertices.coordinate (corner (attached.1.val.assembly.triangulation.faces f) s))
      (fun c face =>
        let pos := Fin.cast (closed.1.get c).word_length face
        let next := Fin.cast (closed.1.get c).word_length.symm
          (cyclicSuccessor ((Nat.zero_le pos.val).trans_lt pos.isLt) pos)
        tripleCorner charts.site.val.center ((leftDisks.get c).2.1.val next).val
          ((leftDisks.get c).2.1.val face).val) :=
  rimRegion_sourceWedge charts saved perimeter closed payments sameOrdinary sameMesh models
    fineOrdered (basis_unit_normSq first) (basis_unit_normSq last)
    (basisRows curve first) (basisRows curve last)
    (ordTolPos stage) (ordPaid stage)
    (prepareLeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (basisRows curve first) models (ordPaid stage).stage)
    (prepareLeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (basisRows curve last) models (ordPaid stage).stage)
    (diskObs stage) (diskModel stage)
    chartAt hChart (rimAt first) (rimAt last) (hRimEq first)
    (fun c => (diskBankAt first stage).get c) (fun c => (diskBankAt last stage).get c) t htPos
    hRimOrd hRimModel hRimObs

set_option cleanup.letToHave false in
/-- Infinity-rim mixed contact wedge validity at `selectWedgeStage`. -/
public theorem freeCut_wedgeRim {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {products : RootProducts curve} (charts : ComponentCoordinates products)
    {refRows : curve.RowPolynomials (referenceCoefficients curve)}
    (saved : BoundaryGrid (prepareReciprocals charts refRows 3) neighborhoods higher 7)
    (frame : FixedSlopeFrame saved.source)
    {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation}
    {squareAt : Fin prepared.faces.holes.length → Geometry.Rational.Box}
    (collars : Collars (domains := frame.domains) realized 3 1 squareAt)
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
    let diskBankAt (j : Fin curve.differentialDimension) (s : Nat) :=
      (prepareCappedDiskPrimitiveBank charts (prepareReciprocals charts (basisRows curve j) 3)
        perimeter closed chartAt (rimAt j) (diskObs s) (diskModel s)).val
    let s := selectWedgeStage charts saved frame collars models attached perimeter
      fineInternal fineContacts banks chartAt (fun j c p => (rimAt j c p).2.2.2.1.val) first last t ht floor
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
      (fun c _ w =>
        ⟨((diskBankAt first s).get c).2.2.1.1.val.primitive.value.eval w,
         ((diskBankAt last s).get c).2.2.1.1.val.primitive.value.eval w⟩)
      (fun f idx => fineRealized.vertices.coordinate (corner (attached.1.val.assembly.triangulation.faces f) idx))
      (fun c face =>
        let pos := Fin.cast (closed.1.get c).word_length face
        let next := Fin.cast (closed.1.get c).word_length.symm
          (cyclicSuccessor ((Nat.zero_le pos.val).trans_lt pos.isLt) pos)
        tripleCorner charts.site.val.center
          (((diskBankAt first s).get c).2.1.val next).val
          (((diskBankAt first s).get c).2.1.val face).val) := by
  intro chartAt refRim rimAt diskBankAt s
  have b := selectWedgeStage_bounds charts saved frame collars models attached perimeter
    fineInternal fineContacts banks ordTol hOrdQuarter capSample capDepth diskObs diskModel
    hCapSampleGe hCapDepthGe hDiskObsGe hDiskModelGe
    chartAt (fun j c p => (rimAt j c p).2.2.2.1.val) first last t ht floor
  exact rimWedgeValid_at charts saved fineOrdered models perimeter closed payments
    sameOrdinary sameMesh ordTol ordTolPos ordPaid diskObs diskModel
    chartAt (fun _ => rfl) (fun j c p => (rimAt j c p).2.2.2.1)
    (fun j c p => transportChildRim_first_val refRows (basisRows curve j) (refRim c p).2.2)
    diskBankAt first last t ht s b.2.2.2.2.2.2.1 b.2.2.2.2.2.2.2.1 b.2.2.2.2.2.2.2.2

end Purelib.Curves.Superelliptic.Periods.HigherDegree
