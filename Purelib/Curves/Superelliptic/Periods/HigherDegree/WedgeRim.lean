module

import Purelib.Curves.Superelliptic.Periods.HigherDegree.RimWedge
import Purelib.Curves.Superelliptic.Periods.HigherDegree.SourceWedgeRimContacts
public import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.OrdinaryHosts
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.RimWedgeClocks
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.SourceWedgeFaces
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.SurfaceCuts
import Purelib.Data.Fin.Cyclic.Successor
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.Assemble
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.FreeCutStage
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.RimVal
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Geometric.QuarterRadius

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Infinity-rim mixed contact wedge validity at `selectWedgeStage` -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

section

open Purelib
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.ClearSheetContinuation (Subdivision)
open Purelib.Integration.InverseModel
open Purelib.Roots
open Purelib.Topology.Polygon.Stokes (PrimitivePoint)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces (corner)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid (LiftedMeshes)
open BranchGrid.Framed (ChartDomains)
open BranchGrid.LiftedMeshes.VertexPreparation (Collars)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps (FrameAttachment)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
  (componentOrdinaryHost)
open BranchGrid.PuncturedFaces.CellMeshes (InverseSources)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (Coordinates)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Coordinates
  (LeafModels LeafPrimitives LeafRefinements)
open Purelib.Curves.Superelliptic.Charts.Infinity
open RootProducts
open RootProducts.ComponentCoordinates
open ReciprocalPreparation
open BoundaryGrid
open BoundaryGrid.ComponentPoint (ChartParameter)
open BoundaryGrid.SourcePayments

set_option cleanup.letToHave false in
/-- Infinity-rim dyadic contact wedge bound at a paid stage (term-mode, zero `FixedSlopeFrame`/`ContactBank`
binders). -/
public theorem rimRegion_sourceWedge
    {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
    (charts : ComponentCoordinates prepared)
    {refRows : curve.RowPolynomials (referenceCoefficients curve)}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    (saved : BoundaryGrid (prepareReciprocals charts refRows 3) neighborhoods higher 7)
    {domains : ChartDomains saved.source}
    {preparedMeshes : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : preparedMeshes.VertexPreparation}
    {squareAt : Fin preparedMeshes.faces.holes.length → Box}
    {collars : Collars (domains := domains) realized 3 1 squareAt}
    {fine : collars.Refinement}
    {fineRealized : preparedMeshes.VertexPreparation ⟨preparedMeshes.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps collars fine fineRealized}
    {attached : FrameAttachment fineRealized caps}
    (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (payments : SourcePayments.{0} saved (Nat.max 7 fine.1) 11)
    (sameOrdinary : SameOrdinary saved saved.source domains ⟨preparedMeshes, realized⟩)
    (sameMesh :
      let Mesh := fun f : (base : BoundaryGrid.Source neighborhoods higher) × BoundaryGrid.Framing base =>
        BoundaryGrid.Meshes f.2
      (⟨⟨saved.source, saved.framed⟩, saved.meshes⟩ : Sigma Mesh) = ⟨⟨saved.source, domains.val⟩, preparedMeshes⟩)
    {fineCoords : Coordinates fine.2.val}
    {ordinaryPolynomial : CoefficientPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceiling : {value : Rational //
      value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
    {sources : InverseSources preparedMeshes.cells ordinaryPolynomial constants ceiling}
    {current modelStart : Nat}
    (models : LeafModels (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      fineCoords sources current modelStart)
    (ordered : sources.depth ≤ preparedMeshes.cells.depth + fine.1)
    {firstCoeffs lastCoeffs : GaussianVector curve.differentialDimension}
    (boundedFirst : ∀ basis, normSq (firstCoeffs basis) ≤ 2)
    (boundedLast : ∀ basis, normSq (lastCoeffs basis) ≤ 2)
    (firstRows : curve.RowPolynomials firstCoeffs) (lastRows : curve.RowPolynomials lastCoeffs)
    {ordTol : Rational} (ordTolPos : 0 < ordTol)
    (ordPaid : LeafRefinements (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) models ordTol)
    (firstOrd : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) firstRows models ordPaid.stage)
    (lastOrd : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) lastRows models ordPaid.stage)
    (diskObs diskModel : Nat)
    (chart : Fin perimeter.decomposition.components.length → Fin prepared.components.components.length)
    (chartEq : ∀ c, chart c = (attachedComponentBijection payments sameMesh perimeter).val.forward c)
    (firstRim : (c : Fin perimeter.decomposition.components.length) →
      Fin (perimeter.componentWordAt c).length → ChartParameter (prepareReciprocals charts firstRows 3) (chart c))
    (lastRim : (c : Fin perimeter.decomposition.components.length) →
      Fin (perimeter.componentWordAt c).length → ChartParameter (prepareReciprocals charts lastRows 3) (chart c))
    (firstRimEq : ∀ c p, (firstRim c p).val =
      (cappedRimParameters (sourceFloor := 7) payments sameOrdinary sameMesh perimeter c p
        (Subdivision.dyadicEdges fine.1 .first .last) rfl).2.2.2.1.val)
    (leftDisks : (c : Fin perimeter.decomposition.components.length) →
      (prepareReciprocals charts firstRows 3).DiskRimPreparation (chart c) (closed.1.get c)
        (firstRim c) diskObs diskModel)
    (rightDisks : (c : Fin perimeter.decomposition.components.length) →
      (prepareReciprocals charts lastRows 3).DiskRimPreparation (chart c) (closed.1.get c)
        (lastRim c) diskObs diskModel)
    (t : Rational) (htPos : 0 < t)
    (hOrdTol : ordTol ≤ (prepareRimWedgeSchedule charts saved models firstRows lastRows
      perimeter.decomposition.components.length (fun comp => (perimeter.componentWordAt comp).length)
      chart (fun comp pos => (firstRim comp pos).val) t htPos).ordTol)
    (hModel : (prepareRimWedgeSchedule charts saved models firstRows lastRows
      perimeter.decomposition.components.length (fun comp => (perimeter.componentWordAt comp).length)
      chart (fun comp pos => (firstRim comp pos).val) t htPos).diskModelFloor ≤ diskModel)
    (hObs : (prepareRimWedgeSchedule charts saved models firstRows lastRows
      perimeter.decomposition.components.length (fun comp => (perimeter.componentWordAt comp).length)
      chart (fun comp pos => (firstRim comp pos).val) t htPos).diskObsStage ≤ diskObs) :
    let ordRead (f : Fin attached.1.val.assembly.count) (w : Canonical) : PrimitivePoint :=
      ⟨(firstOrd.facePolynomial attached.1.val.assembly f).eval w,
        (lastOrd.facePolynomial attached.1.val.assembly f).eval w⟩
    let diskRead (c : Fin perimeter.decomposition.components.length) (_ : Fin (closed.1.get c).1.length)
        (w : Canonical) : PrimitivePoint :=
      ⟨(leftDisks c).2.2.1.1.val.primitive.value.eval w, (rightDisks c).2.2.1.1.val.primitive.value.eval w⟩
    let ordPt (f : Fin attached.1.val.assembly.count) (s : Fin 3) : Canonical :=
      fineRealized.vertices.coordinate (corner (attached.1.val.assembly.triangulation.faces f) s)
    let diskPt (c : Fin perimeter.decomposition.components.length) (face : Fin (closed.1.get c).1.length) :
        Fin 3 → Canonical :=
      let pos := Fin.cast (closed.1.get c).word_length face
      let next := Fin.cast (closed.1.get c).word_length.symm
        (cyclicSuccessor ((Nat.zero_le pos.val).trans_lt pos.isLt) pos)
      tripleCorner charts.site.val.center ((leftDisks c).2.1.val next).val ((leftDisks c).2.1.val face).val
    ∃ dRim : Nat, ∀ d, dRim ≤ d →
      ∀ (c : Fin perimeter.decomposition.components.length) (p : Fin (perimeter.componentWordAt c).length),
        let packet := perimeter.decomposition.components.get c
        let addr := perimeter.componentSourceAt packet p
        let occ := attached.2.2.get addr.val.2
        let host := componentOrdinaryHost (attached := attached) perimeter c p
        normSq (dyadicDefectOf ordRead ordPt d
            (Coordinates.sourceOfHost fine.2.val attached.1.val.assembly occ.face host) +
          dyadicDefectOf (diskRead c) (diskPt c) d ⟨Fin.cast (closed.1.get c).word_length.symm p, 1, 2⟩) ≤ t :=
  rim_bound_of_depth charts models firstRows lastRows firstOrd lastOrd attached.1.val.assembly
    perimeter.componentWordAt (fun c => closed.1.get c)
    (fun c p => attached.2.2.get (perimeter.componentSourceAt (perimeter.decomposition.components.get c) p).val.2)
    (fun c p =>
      let packet := perimeter.decomposition.components.get c
      let addr := perimeter.componentSourceAt packet p
      (perimeter.incoming.values addr.val.2).forward (packet.2.get addr.val.1))
    (fun c p => componentOrdinaryHost (attached := attached) perimeter c p)
    chart firstRim lastRim leftDisks rightDisks t
    (rimWedge_exists_depth (sourceFloor := 7) charts saved boundedFirst boundedLast
      firstRows lastRows perimeter closed payments sameMesh (Subdivision.dyadicEdges fine.1 .first .last) rfl
      models attached.1.val.assembly ordPaid ordTolPos firstOrd lastOrd ordered fine.2.property.1 diskObs diskModel
      chart firstRim lastRim leftDisks rightDisks
      (fun c p => @rim_edge_match_of_sameProg sheets curve prepared charts (referenceCoefficients curve) refRows
        neighborhoods higher 7 saved 7 11 saved.source domains preparedMeshes realized 3 1 squareAt collars fine
        fineRealized caps attached perimeter payments sameOrdinary sameMesh
        (Subdivision.dyadicEdges fine.1 .first .last) rfl chart chartEq (fun c' p' => (firstRim c' p').val)
        firstRimEq c p)
      t htPos hOrdTol hModel hObs)

end

section

open Purelib
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.ClearSheetContinuation (Subdivision)
open Purelib.Integration.InverseModel
open Purelib.Roots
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

end

end Purelib.Curves.Superelliptic.Periods.HigherDegree
