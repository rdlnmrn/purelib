module

import Purelib.Curves.Superelliptic.Periods.HigherDegree.RimWedge
import Purelib.Curves.Superelliptic.Periods.HigherDegree.SourceWedgeRimContacts
public import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.OrdinaryHosts
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.RimWedgeClocks
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.SourceWedgeFaces
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.SurfaceCuts
import Purelib.Data.Fin.Cyclic.Successor

/-! # Infinity-region rim dyadic wedge bound for a pair of differentials -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.Riemann.Normalization
open Purelib.RootIsolation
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

end Purelib.Curves.Superelliptic.Periods.HigherDegree
