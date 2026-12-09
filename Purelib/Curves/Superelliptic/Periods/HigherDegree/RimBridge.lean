module

import Purelib.Curves.Superelliptic.Infinity.CapRim.Programs.Clock
import Purelib.Curves.Superelliptic.Infinity.CapRim.Programs.InstalledClock
public import Purelib.Curves.Superelliptic.Infinity.CapRim
public import Purelib.Curves.Superelliptic.Infinity.VertexPayments.Clock.WordPrimitive.Host
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame.Refinement.Children
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame.Refinement.Incoming
import Purelib.Curves.Superelliptic.Infinity.CapRim.Round
import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.Sewing
import Purelib.Data.Fin.Cyclic.Successor

/-! # Purely geometric bridge from closed-perimeter rim positions to canonical subdivision edges -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Approximation.Gaussian.Equivalence (Equivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.RootIsolation
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision (EndpointWord)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid (LiftedMeshes)
open BranchGrid.Framed (ChartDomains)
open BranchGrid.LiftedMeshes.VertexPreparation (Collars)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps (FrameAttachment)
open BranchGrid.PuncturedFaces.CellMeshes (Refinement)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (Exteriors RefinesSides)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence.BoundaryPreparation
open Purelib.Curves.Superelliptic.Charts.Infinity
open RootProducts
open RootProducts.ComponentCoordinates
open ReciprocalPreparation
open BoundaryGrid
open BoundaryGrid.SourcePayments
open BoundaryGrid.SourceVertexPayments (ScheduledPoint atScheduledClock)

set_option genInjectivity false in
/-- Propositional witness linking one fine perimeter occurrence to its canonical coarse-source subdivision edge. -/
public inductive RimEdgeMatch {sheets : Nat} {curve : Curve sheets}
    {products : RootProducts curve} (charts : ComponentCoordinates products)
    {refCoeffs : GaussianVector curve.differentialDimension}
    {refRows : curve.RowPolynomials refCoeffs} {start : Nat}
    (refRetained : ReciprocalPreparation charts refRows start)
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
    (saved : BoundaryGrid refRetained neighborhoods higher movementStart)
    {fineDepth : Nat} (fine : Refinement saved.meshes.cells fineDepth) (fineExteriors : Exteriors fine)
    (extra : Nat) (intervals : List Subdivision.ParameterEdge)
    {initial requested : Nat} (payments : SourcePayments.{0} saved initial requested)
    (occurrence : fineExteriors.Occurrence) (sheet : Fin sheets)
    (chart : Fin products.components.components.length)
    (rimFirst rimFinish : GeometricApproximation) : Prop where
  /-- Package a coarse source, subdivision edge, vertex payment, and endpoint equivalences. -/
  | mk
      (coarseSource : Fin saved.sources.positions.length)
      (coarseSheet : Fin sheets)
      (subdiv : Occurrence.Subdivision fineExteriors (saved.occurrences.get coarseSource) extra coarseSheet intervals)
      (nativeIndex : Fin subdiv.edges.length)
      (faceEq : occurrence.face = (saved.occurrences.get coarseSource).face)
      (edgeEq : Eq.ndrec (motive := fun f => OrientedEdge (fine.mesh f).vertices.count)
        (occurrence.entry.1.indexedEdge occurrence.entry.2 sheet) faceEq = subdiv.edges.get nativeIndex)
      (vertexPayments : SourceVertexPayments.{0} saved payments.branch coarseSource
        (SourcePayments.get payments coarseSource).1 coarseSheet initial requested payments.bank)
      (chartEq : vertexPayments.values.endpoints.val.1.component = chart)
      (endpointsEquiv :
        ∀ (depth : Nat)
          (endpoints : EndpointWord depth
            (intervals[nativeIndex.val]'(nativeIndex.isLt.trans_eq subdiv.intervals_length)).left
            (intervals[nativeIndex.val]'(nativeIndex.isLt.trans_eq subdiv.intervals_length)).right),
          let firstPt := ScheduledPoint.point vertexPayments
            (atScheduledClock curve products charts refRows
              refRetained vertexPayments (endpoints.get endpoints.first))
          let finishPt := ScheduledPoint.point vertexPayments
            (atScheduledClock curve products charts refRows
              refRetained vertexPayments (endpoints.get endpoints.last))
          Equivalent firstPt.boundaryParameter.toApproximation rimFirst.toApproximation ×
            Equivalent finishPt.boundaryParameter.toApproximation rimFinish.toApproximation) :
      RimEdgeMatch charts refRetained saved fine fineExteriors extra intervals payments
        occurrence sheet chart rimFirst rimFinish

/-- `RimEdgeMatch` transported to any `prepared` mesh matching `saved.meshes` via `sameMesh`. -/
@[expose] public def RimEdgeMatchAt {sheets : Nat} {curve : Curve sheets}
    {products : RootProducts curve} (charts : ComponentCoordinates products)
    {refCoeffs : GaussianVector curve.differentialDimension}
    {refRows : curve.RowPolynomials refCoeffs} {start : Nat}
    (refRetained : ReciprocalPreparation charts refRows start)
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
    (saved : BoundaryGrid refRetained neighborhoods higher movementStart)
    {original : BranchGrid neighborhoods higher} {framed : BoundaryGrid.Framing original}
    {prepared : LiftedMeshes framed.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    (sameMesh :
      let Mesh := fun f : (base : BoundaryGrid.Source neighborhoods higher) × BoundaryGrid.Framing base =>
        BoundaryGrid.Meshes f.2
      (⟨⟨saved.source, saved.framed⟩, saved.meshes⟩ : Sigma Mesh) = ⟨⟨original, framed⟩, prepared⟩)
    {fineDepth : Nat} (fine : Refinement prepared.cells fineDepth) (fineExteriors : Exteriors fine)
    (extra : Nat) (intervals : List Subdivision.ParameterEdge)
    {initial requested : Nat} (payments : SourcePayments.{0} saved initial requested)
    (occurrence : fineExteriors.Occurrence) (sheet : Fin sheets)
    (chart : Fin products.components.components.length)
    (rimFirst rimFinish : GeometricApproximation) : Prop :=
  let Mesh := fun f : (base : BoundaryGrid.Source neighborhoods higher) × BoundaryGrid.Framing base =>
    BoundaryGrid.Meshes f.2
  Eq.ndrec (motive := fun (m : Sigma Mesh) =>
      ∀ (fn : Refinement m.2.cells fineDepth) (fx : Exteriors fn), fx.Occurrence → Prop)
    (fun fn fx occ =>
      RimEdgeMatch charts refRetained saved fn fx extra intervals payments occ sheet chart rimFirst rimFinish)
    sameMesh fine fineExteriors occurrence

/-- Combine occurrence/sheet equalities with a subdivision child face/edge equality. -/
private theorem rim_occurrence_edge_eq {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {bank : BranchGrid neighborhoods higher}
    {faces : BranchGrid.PuncturedFaces bank}
    {frames : Power.Grid.FrameBank bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
    {fineDepth : Nat} {fine : Refinement cells fineDepth} {fineExteriors : Exteriors fine}
    {occ1 occ2 : fineExteriors.Occurrence} (occEq : occ1 = occ2)
    {sh1 sh2 : Fin sheets} (shEq : sh1 = sh2)
    {targetFace : Fin faces.regulars.length}
    {targetEdge : OrientedEdge (fine.mesh targetFace).vertices.count}
    (childFaceEq : occ2.face = targetFace)
    (childEdgeEq : Eq.ndrec (motive := fun f => OrientedEdge (fine.mesh f).vertices.count)
      (occ2.entry.1.indexedEdge occ2.entry.2 sh2) childFaceEq = targetEdge) :
    Eq.ndrec (motive := fun f => OrientedEdge (fine.mesh f).vertices.count)
      (occ1.entry.1.indexedEdge occ1.entry.2 sh1) ((congrArg (·.face) occEq).trans childFaceEq) =
      targetEdge := by
  cases occEq
  cases shEq
  exact childEdgeEq

/-- Transporting an `EndpointWord` across an index equality preserves its first and last endpoints. -/
private theorem endpointWord_cast_endpoints {depth : Nat} {intervals : List Subdivision.ParameterEdge}
    {i j : Fin intervals.length} (h : i = j)
    (w : EndpointWord depth (intervals.get i).left (intervals.get i).right) :
    let w' : EndpointWord depth (intervals.get j).left (intervals.get j).right := h ▸ w
    w'.get w'.first = w.get w.first ∧ w'.get w'.last = w.get w.last := by
  cases h
  exact ⟨rfl, rfl⟩

set_option cleanup.letToHave false in
/-- Core subdivision bridge on bare mesh/boundary objects with no `ChartDomains`, `Collars`, `Caps`, or `Perimeter`. -/
private theorem rim_edge_match_core {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {products : RootProducts curve} {charts : ComponentCoordinates products}
    {refCoeffs : GaussianVector curve.differentialDimension}
    {refRows : curve.RowPolynomials refCoeffs} {start : Nat}
    {refRetained : ReciprocalPreparation charts refRows start} {movementStart : Nat}
    (saved : BoundaryGrid refRetained neighborhoods higher movementStart)
    {original : BranchGrid neighborhoods higher} {framed : BoundaryGrid.Framing original}
    {prepared : LiftedMeshes framed.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation}
    (sameOrdinary :
      (⟨⟨saved.source, saved.framed⟩, saved.meshes, saved.realized⟩ : OrdinaryRealization neighborhoods higher) =
        ⟨⟨original, framed⟩, prepared, realized⟩)
    (sameMesh :
      let Mesh := fun f : (base : BoundaryGrid.Source neighborhoods higher) × BoundaryGrid.Framing base =>
        BoundaryGrid.Meshes f.2
      (⟨⟨saved.source, saved.framed⟩, saved.meshes⟩ : Sigma Mesh) = ⟨⟨original, framed⟩, prepared⟩)
    {extra : Nat} (fine : Refinement prepared.cells (prepared.cells.depth + extra))
    (refines : RefinesSides prepared.refined fine)
    (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + extra, fine⟩)
    {fineAssembly : BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
      fineRealized.meshes}
    {fineNeighbors : prepared.faces.NeighborBank}
    {fineSides : fineRealized.sewn.2.Sides fineNeighbors}
    {fineBoundary : fineAssembly.BoundaryPreparation fineSides}
    (fineSources : fineBoundary.FrameSources framed.frame framed.exterior)
    (fineOccurrences : fineSources.SourceOccurrences)
    {fineRegulars : Data.Vector.DependentVector (fun row : Fin fineSources.entries.length =>
      {face : Fin prepared.faces.regulars.length //
        (prepared.faces.regularAt face).cell = (fineSources.entries[row.val]'row.isLt).1})}
    {fineActions : fineSources.Actions fineRegulars}
    {fineWords : Data.Vector.DependentVector (fun row =>
      fineSources.Word (2 ^ (prepared.cells.depth + extra)) rfl row (fineRegulars.get row))}
    {finePrefixes : FrameSources.Prefixes fineActions}
    {fineNative : Data.Vector.DependentVector (fun row => (fineWords.get row).Prefixes)}
    (fineIncoming : FrameSources.Incoming fineWords finePrefixes fineNative)
    {initial requested : Nat} (payments : SourcePayments.{0} saved initial requested)
    (intervals : List Subdivision.ParameterEdge)
    (intervalsRead : intervals = Subdivision.dyadicEdges extra .first .last)
    (seed : Fin sheets) (fineSource : Fin fineSources.positions.length)
    (coarseSource : Fin saved.sources.positions.length) (childIdx : Fin (2 ^ extra))
    (indexEq : 2 ^ extra * coarseSource.val + childIdx.val = fineSource.val)
    (chart : Fin products.components.components.length)
    (chartEq :
      (SourcePayments.atIncoming payments payments.incoming seed coarseSource).values.endpoints.val.1.component =
      chart)
    (rimFirst rimFinish : GeometricApproximation)
    (endpointsEquiv :
      ∀ (depth : Nat)
        (ordinal : Fin intervals.length)
        (_ordEq : ordinal.val = childIdx.val)
        (endpoints : EndpointWord depth (intervals.get ordinal).left (intervals.get ordinal).right),
        let vertexPayments := SourcePayments.atIncoming payments payments.incoming seed coarseSource
        let firstPt := ScheduledPoint.point vertexPayments
          (atScheduledClock curve products charts refRows
            refRetained vertexPayments (endpoints.get endpoints.first))
        let finishPt := ScheduledPoint.point vertexPayments
          (atScheduledClock curve products charts refRows
            refRetained vertexPayments (endpoints.get endpoints.last))
        Equivalent firstPt.boundaryParameter.toApproximation rimFirst.toApproximation ×
          Equivalent finishPt.boundaryParameter.toApproximation rimFinish.toApproximation) :
    RimEdgeMatchAt charts refRetained saved sameMesh fine fineRealized.sewn.1 extra intervals payments
      (fineOccurrences.get fineSource) ((fineIncoming.values fineSource).forward seed) chart rimFirst rimFinish := by
  have hEq :
      (⟨⟨saved.source, saved.framed⟩, saved.meshes, saved.realized⟩ : OrdinaryRealization neighborhoods higher) =
        ⟨⟨original, framed⟩, prepared, realized⟩ := sameOrdinary
  cases hEq
  cases sameMesh
  let coarseSheet := (payments.incoming.values coarseSource).forward seed
  let vertexPayments := SourcePayments.atIncoming payments payments.incoming seed coarseSource
  have extraEq : extra = (saved.meshes.cells.depth + extra) - saved.meshes.cells.depth :=
    (Nat.add_sub_cancel_left saved.meshes.cells.depth extra).symm
  let subdiv := Occurrence.prepareSubdivision fineRealized.sewn.1 refines
    (saved.occurrences.get coarseSource) extra extraEq coarseSheet .first .last rfl rfl intervals intervalsRead
  let nativeIndex : Fin subdiv.edges.length := Fin.cast subdiv.edges_length.symm childIdx
  have fineSrcEq : fineSource = FrameSources.refinementSource saved.sources fineSources coarseSource childIdx :=
    Fin.ext (indexEq.symm.trans (FrameSources.refinementSource_val saved.sources fineSources
      coarseSource childIdx).symm)
  have occEq : fineOccurrences.get fineSource = subdiv.childOccurrence nativeIndex :=
    (congrArg fineOccurrences.get fineSrcEq).trans
      (FrameSources.subdivision_child saved.occurrences fineOccurrences coarseSource subdiv childIdx)
  have sheetEq : (fineIncoming.values fineSource).forward seed = subdiv.incoming nativeIndex :=
    (congrArg (fun idx => (fineIncoming.values idx).forward seed) fineSrcEq).trans
      (FrameSources.subdivision_incoming_at saved.occurrences payments.incoming fineIncoming
        refines coarseSource seed subdiv childIdx)
  have childFaceEq := subdiv.childOccurrence_face nativeIndex
  have childEdgeEq := subdiv.childOccurrence_indexedEdge nativeIndex
  have faceEq : (fineOccurrences.get fineSource).face = (saved.occurrences.get coarseSource).face :=
    (congrArg (·.face) occEq).trans childFaceEq
  have edgeEq := rim_occurrence_edge_eq occEq sheetEq childFaceEq childEdgeEq
  refine ⟨coarseSource, coarseSheet, subdiv, nativeIndex, faceEq, edgeEq, vertexPayments, chartEq, ?_⟩
  intro depth endpoints
  exact endpointsEquiv depth ⟨nativeIndex.val, nativeIndex.isLt.trans_eq subdiv.intervals_length⟩ rfl endpoints

section Bridge

variable {sheets : Nat} {curve : Curve sheets}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
  {products : RootProducts curve} {charts : ComponentCoordinates products}
  {refCoeffs : GaussianVector curve.differentialDimension}
  {refRows : curve.RowPolynomials refCoeffs} {start : Nat}
  {refRetained : ReciprocalPreparation charts refRows start} {movementStart : Nat}
  {saved : BoundaryGrid refRetained neighborhoods higher movementStart}
  {sourceFloor frameRequest : Nat}
  {source : BranchGrid neighborhoods higher} {domains : ChartDomains source}
  {preparedMeshes : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : preparedMeshes.VertexPreparation} {collarStart : Nat} {collarRequest : Rational}
  {squareAt : Fin preparedMeshes.faces.holes.length → Box}
  {collars : Collars (domains := domains) realized collarStart collarRequest squareAt}
  {fine : collars.Refinement}
  {fineRealized : preparedMeshes.VertexPreparation ⟨preparedMeshes.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps collars fine fineRealized} {attached : FrameAttachment fineRealized caps}

set_option cleanup.letToHave false in
/-- Every closed-perimeter position admits a geometric `RimEdgeMatchAt` over atomic realization variables. -/
public theorem rim_edge_match_general
    (payments : SourcePayments.{0} saved (Nat.max sourceFloor fine.1) frameRequest)
    (sameOrdinary :
      (⟨⟨saved.source, saved.framed⟩, saved.meshes, saved.realized⟩ : OrdinaryRealization neighborhoods higher) =
        ⟨⟨source, domains.val⟩, preparedMeshes, realized⟩)
    (sameMesh :
      let Mesh := fun f : (base : BoundaryGrid.Source neighborhoods higher) × BoundaryGrid.Framing base =>
        BoundaryGrid.Meshes f.2
      (⟨⟨saved.source, saved.framed⟩, saved.meshes⟩ : Sigma Mesh) = ⟨⟨source, domains.val⟩, preparedMeshes⟩)
    (perimeter : attached.Perimeter)
    (intervals : List Subdivision.ParameterEdge)
    (intervalsRead : intervals = Subdivision.dyadicEdges fine.1 .first .last)
    (component : Fin perimeter.decomposition.components.length)
    (position : Fin (perimeter.componentWordAt component).length) :
    let packet := perimeter.decomposition.components.get component
    let address := perimeter.componentSourceAt packet position
    let occurrence := attached.2.2.get address.val.2
    let sheet := (perimeter.incoming.values address.val.2).forward (packet.2.get address.val.1)
    let chart := (attachedComponentBijection payments sameMesh perimeter).val.forward component
    let nextPos := cyclicSuccessor ((Nat.zero_le position.val).trans_lt position.isLt) position
    let rimFirst := (cappedRimParameters (sourceFloor := sourceFloor) payments sameOrdinary sameMesh
      perimeter component position intervals intervalsRead).2.2.2.1.val
    let rimFinish := (cappedRimParameters (sourceFloor := sourceFloor) payments sameOrdinary sameMesh
      perimeter component nextPos intervals intervalsRead).2.2.2.1.val
    RimEdgeMatchAt charts refRetained saved sameMesh fine.2.val fineRealized.sewn.1 fine.1 intervals payments
      occurrence sheet chart rimFirst rimFinish := by
  intro packet address occurrence sheet chart nextPos rimFirst rimFinish
  let seed := packet.2.get address.val.1
  let fineSource := address.val.2
  let cert := rimChildSourceCertificate saved sameOrdinary fineSource
  let coarseSource := cert.val.1
  let childIdx := cert.val.2
  have vertChartEq :
      (SourcePayments.atIncoming payments payments.incoming seed coarseSource).values.endpoints.val.1.component =
        chart :=
    (source_component payments seed coarseSource).trans
      (attached_round_component payments sameMesh perimeter component address.val.1)
  have endpointsEquiv :
      ∀ (depth : Nat)
        (ordinal : Fin intervals.length)
        (ordEq : ordinal.val = childIdx.val)
        (endpoints : EndpointWord depth (intervals.get ordinal).left (intervals.get ordinal).right),
        let vertexPayments := SourcePayments.atIncoming payments payments.incoming seed coarseSource
        let firstPt := ScheduledPoint.point vertexPayments
          (atScheduledClock curve products charts refRows
            refRetained vertexPayments (endpoints.get endpoints.first))
        let finishPt := ScheduledPoint.point vertexPayments
          (atScheduledClock curve products charts refRows
            refRetained vertexPayments (endpoints.get endpoints.last))
        Equivalent firstPt.boundaryParameter.toApproximation rimFirst.toApproximation ×
          Equivalent finishPt.boundaryParameter.toApproximation rimFinish.toApproximation := by
    intro depth ordinal ordEq endpoints vertexPayments firstPt finishPt
    let width := (congrArg List.length intervalsRead).trans (Subdivision.dyadicEdges_length fine.1 .first .last)
    let canonOrd : Fin intervals.length := Fin.cast width.symm childIdx
    have hOrd : ordinal = canonOrd := Fin.ext ordEq
    let endpoints' : EndpointWord depth (intervals.get canonOrd).left (intervals.get canonOrd).right :=
      hOrd ▸ endpoints
    have hEnds := endpointWord_cast_endpoints hOrd endpoints
    let clockEquivs := @cappedChildClockParameters sheets curve neighborhoods higher products charts
      refCoeffs refRows start refRetained movementStart saved sourceFloor frameRequest
      source domains preparedMeshes realized collarStart collarRequest squareAt collars fine
      fineRealized caps attached payments sameOrdinary seed fineSource intervals intervalsRead depth endpoints'
    have res := @installedClockEndpointParameters sheets curve neighborhoods higher products charts
      refCoeffs refRows start refRetained movementStart saved sourceFloor frameRequest
      source domains preparedMeshes realized collarStart collarRequest squareAt collars fine
      fineRealized caps attached payments sameOrdinary sameMesh perimeter intervals intervalsRead component position
      (ScheduledPoint.point vertexPayments
        (atScheduledClock curve products charts refRows
          refRetained vertexPayments (endpoints'.get endpoints'.first))).boundaryParameter
      (ScheduledPoint.point vertexPayments
        (atScheduledClock curve products charts refRows
          refRetained vertexPayments (endpoints'.get endpoints'.last))).boundaryParameter
      clockEquivs.1 clockEquivs.2
    rw [hEnds.1, hEnds.2] at res
    exact res
  exact rim_edge_match_core saved sameOrdinary sameMesh fine.2.val fine.2.property.2.1 fineRealized
    attached.2.1 attached.2.2 perimeter.incoming payments intervals intervalsRead
    seed fineSource coarseSource childIdx cert.property.2 chart vertChartEq rimFirst rimFinish endpointsEquiv

end Bridge

/-- Zero-binder congruence over a chart index and two geometric approximation programs. -/
private theorem congr_chart_and_programs {n : Nat}
    {P : Fin n → GeometricApproximation → GeometricApproximation → Prop}
    {c1 c2 : Fin n} {p1 q1 p2 q2 : GeometricApproximation}
    (hc : c1 = c2) (h1 : p1 = q1) (h2 : p2 = q2) (h : P c1 p1 p2) : P c2 q1 q2 := by
  cases hc
  cases h1
  cases h2
  exact h

set_option cleanup.letToHave false in
/-- Transfer `rim_edge_match_general` to any chart map and rim-program family matching the canonical ones. -/
public theorem rim_edge_match_of_sameProg
    {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
    (charts : ComponentCoordinates prepared)
    {refCoeffs : GaussianVector curve.differentialDimension}
    {refRows : curve.RowPolynomials refCoeffs}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
    (saved : BoundaryGrid (prepareReciprocals charts refRows 3) neighborhoods higher movementStart)
    {sourceFloor frameRequest : Nat}
    {source : BranchGrid neighborhoods higher} {domains : ChartDomains source}
    {preparedMeshes : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : preparedMeshes.VertexPreparation}
    {collarStart : Nat} {collarRequest : Rational}
    {squareAt : Fin preparedMeshes.faces.holes.length → Box}
    {collars : Collars (domains := domains) realized collarStart collarRequest squareAt}
    {fine : collars.Refinement}
    {fineRealized : preparedMeshes.VertexPreparation ⟨preparedMeshes.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps collars fine fineRealized}
    {attached : FrameAttachment fineRealized caps}
    (perimeter : attached.Perimeter)
    (payments : SourcePayments.{0} saved (Nat.max sourceFloor fine.1) frameRequest)
    (sameOrdinary :
      (⟨⟨saved.source, saved.framed⟩, saved.meshes, saved.realized⟩ : OrdinaryRealization neighborhoods higher) =
        ⟨⟨source, domains.val⟩, preparedMeshes, realized⟩)
    (sameMesh :
      let Mesh := fun f : (base : BoundaryGrid.Source neighborhoods higher) × BoundaryGrid.Framing base =>
        BoundaryGrid.Meshes f.2
      (⟨⟨saved.source, saved.framed⟩, saved.meshes⟩ : Sigma Mesh) = ⟨⟨source, domains.val⟩, preparedMeshes⟩)
    (intervals : List Subdivision.ParameterEdge)
    (intervalsRead : intervals = Subdivision.dyadicEdges fine.1 .first .last)
    (chart : Fin perimeter.decomposition.components.length → Fin prepared.components.components.length)
    (chartEq : ∀ c, chart c = (attachedComponentBijection payments sameMesh perimeter).val.forward c)
    (rimProg : (c : Fin perimeter.decomposition.components.length) →
      Fin (perimeter.componentWordAt c).length → GeometricApproximation)
    (sameProg : ∀ c p, rimProg c p =
      (cappedRimParameters (sourceFloor := sourceFloor) payments sameOrdinary sameMesh
        perimeter c p intervals intervalsRead).2.2.2.1.val)
    (c : Fin perimeter.decomposition.components.length)
    (p : Fin (perimeter.componentWordAt c).length) :
    let packet := perimeter.decomposition.components.get c
    let address := perimeter.componentSourceAt packet p
    let occurrence := attached.2.2.get address.val.2
    let sheet := (perimeter.incoming.values address.val.2).forward (packet.2.get address.val.1)
    let next := cyclicSuccessor ((Nat.zero_le p.val).trans_lt p.isLt) p
    RimEdgeMatchAt charts (prepareReciprocals charts refRows 3) saved sameMesh fine.2.val
      fineRealized.sewn.1 fine.1 intervals payments occurrence sheet (chart c)
      (rimProg c p) (rimProg c next) := by
  intro packet address occurrence sheet next
  have hRaw := rim_edge_match_general (sourceFloor := sourceFloor) payments sameOrdinary sameMesh perimeter
    intervals intervalsRead c p
  exact congr_chart_and_programs
    (P := RimEdgeMatchAt charts (prepareReciprocals charts refRows 3) saved sameMesh fine.2.val
      fineRealized.sewn.1 fine.1 intervals payments occurrence sheet)
    (chartEq c).symm (sameProg c p).symm (sameProg c next).symm hRaw

end Purelib.Curves.Superelliptic.Periods.HigherDegree
