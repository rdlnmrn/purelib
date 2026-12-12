module

import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Readback
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.SourceRefinement.Periods.Closure
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.Bundle
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.ClockBounds
import Purelib.Curves.Superelliptic.Periods.HigherDegree.ClockProofs
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.ContactSchedule
import Purelib.Curves.Superelliptic.Periods.HigherDegree.ExposedSchedule
import Purelib.Curves.Superelliptic.Periods.HigherDegree.RimMatchPaid
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.RimVal
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Vector.Basic

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Contact-mismatch proof bundle on the higher-degree closed cut -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_nonneg quarterRadius_pos)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector.Basic (vectorOfFn)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.ClearSheetContinuation (Subdivision)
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
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps (FixedSlopeSupportRadii FrameAttachment)
open BranchGrid.PuncturedFaces.CellMeshes (InverseSources)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (Coordinates Exteriors)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Coordinates (LeafModels prepareLeafPrimitives)
open Purelib.Curves.Superelliptic.Charts.Infinity
open RootProducts
open RootProducts.ComponentCoordinates
open ReciprocalPreparation
open BoundaryGrid
open BoundaryGrid.SourcePayments

attribute [local irreducible] basisCapSampleClock prepareFixedSlopeTablesOnBanks

set_option cleanup.letToHave false in
/-- Prove the `RegionContactProofs` bundle for the higher-degree closed cut. -/
public theorem freeCut_contactProofs {sheets : Nat} {curve : Curve sheets}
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
    {finiteForest : SewingForest attached.1.val.family.attachment.indexed.triangulation.faces}
    (finitePolygon : SinglePolygon finiteForest)
    (bank : ContactBank (perimeter.prepareClosedCut closed fineCoords finitePolygon).2.patch.assembly)
    {pairing : ProjectedEdgePairing
      (perimeter.prepareClosedCut closed fineCoords finitePolygon).2.patch.cut.vertexLabels
      (perimeter.prepareClosedCut closed fineCoords finitePolygon).2.patch.cut.boundary}
    (contacts : BoundaryContactBank (perimeter.prepareClosedCut closed fineCoords finitePolygon).2.patch.cut pairing)
    (originalContacts : contacts =
      BoundaryContactBank.build (perimeter.prepareClosedCut closed fineCoords finitePolygon).2.patch.cut pairing)
    (annularStage rimMovementFloor : Nat)
    (uniformTol : Rational) (uniformTolPos : 0 < uniformTol) :
    let al : Nat → Rational := fun k => bank.perContactAllowance (quarterRadius 1 k)
    let alPos : ∀ k, 0 < al k := fun k => bank.perContactAllowance_positive (quarterRadius_pos rat_one_pos k)
    let ordTol := basisOrdTol charts saved frame collars models fineInternal fineContacts al alPos uniformTol
    let ordTolPos := basisOrdTol_pos charts saved frame collars models fineInternal fineContacts
      al alPos uniformTol uniformTolPos
    let hOrdQuarter := fun s => basisOrdTol_le_quarter charts saved frame collars models
      fineInternal fineContacts al alPos uniformTol s
    let ordPaid := basisOrdPaid charts saved frame collars models fineInternal fineContacts
      al alPos uniformTol uniformTolPos
    let capDepth := basisCapDepthClock frame collars models al alPos
    let capSample := basisCapSampleClock radiusBound attached models fineOrdered banks al alPos
      ordTol ordTolPos ordPaid capDepth annularStage
    let diskModel := basisDiskModelClock charts saved frame collars models al alPos
    let diskObs := basisDiskObsClock (sourceFloor := 7) charts refRows saved attached
      payments sameOrdinary sameMesh perimeter al alPos diskModel rimMovementFloor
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
    RegionContactProofs attached.1.val.family closed (perimeter.prepareClosedCut closed fineCoords finitePolygon).2
      (fun j => prepareOrdinaryChartSources ordTol hOrdQuarter ordPaid
        (fun s => prepareLeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
          (basisRows curve j) models (ordPaid s).stage) attached.1.val.assembly fineOrdered)
      (fun j row => prepareFixedSlopeChartSources frame caps banks radiusBound (basisRows curve j)
        capSample capDepth
        (basisCapSampleClock_ge_self radiusBound attached models fineOrdered banks al alPos
          ordTol ordTolPos ordPaid capDepth annularStage)
        (self_le_makeMonotone _) row)
      (fun j row => DiskRimPreparation.prepareClosureChartSources
        (saved := fun r s => (diskBankAt j s).get r)
        (zero := fun r => (prepareReciprocals charts (basisRows curve j) 3).prepareMixed (chartAt r) 0)
        (self_le_makeMonotone _) (self_le_makeMonotone _) (fun h => makeMonotone_mono _ h) row)
      bank contacts := by
  intro al alPos ordTol ordTolPos hOrdQuarter ordPaid capDepth capSample diskModel diskObs
    chartAt refRim rimAt diskBankAt
  let hRimPaid (s : Nat) (j : Fin curve.differentialDimension) :=
    freeCut_rimPaid charts saved fineOrdered models attached perimeter closed payments
      sameOrdinary sameMesh (ordTolPos s) (ordPaid s) (diskObs s) (diskModel s) (al s) (alPos s)
      chartAt (fun _ => rfl) (fun c p => (rimAt j c p).2.2.2.1)
      (fun c p => transportChildRim_first_val refRows (basisRows curve j) (refRim c p).2.2)
      (diskBankAt j s)
      (basisOrdTol_le_rim charts saved frame collars models fineInternal fineContacts al alPos uniformTol s j)
      (basisDiskModelClock_ge charts saved frame collars models al alPos s j)
      (basisDiskObsClock_ge_rim charts saved attached payments sameOrdinary sameMesh perimeter
        al alPos diskModel rimMovementFloor s j)
  refine ⟨fun s j => ?_, fun s j idx => ?_⟩
  · exact rat_le_of_lt (basisValuesAt_totalMismatch_lt radiusBound perimeter closed models banks
      fineOrdered fineInternal fineContacts finitePolygon bank annularStage
      ordTol ordTolPos ordPaid capDepth s j
      (basisOrdTol_le_seam charts saved frame collars models fineInternal fineContacts al alPos uniformTol s j)
      (basisOrdTol_le_fan charts saved frame collars models fineInternal fineContacts al alPos uniformTol s j)
      (basisCapDepthClock_ge frame collars models al alPos s j)
      (fun r => vectorOfFn fun idx : Fin (perimeter.componentWordAt r).length =>
        ((diskBankAt j s).get r).2.2.1.2.val (Fin.cast (closed.1.get r).word_length.symm idx))
      (fun r f => ((diskBankAt j s).get r).2.2.2.val f)
      (fun r f => ((diskBankAt j s).get r).2.face_eq_cornerValues f)
      (hRimPaid s j))
  · exact rat_le_trans (basisValuesAt_exposed_le radiusBound perimeter closed models banks
      fineOrdered fineInternal fineContacts finitePolygon bank contacts originalContacts annularStage
      ordTol ordTolPos ordPaid capDepth s j
      (basisOrdTol_le_seam charts saved frame collars models fineInternal fineContacts al alPos uniformTol s j)
      (basisOrdTol_le_fan charts saved frame collars models fineInternal fineContacts al alPos uniformTol s j)
      (basisCapDepthClock_ge frame collars models al alPos s j)
      (fun r => vectorOfFn fun idx : Fin (perimeter.componentWordAt r).length =>
        ((diskBankAt j s).get r).2.2.1.2.val (Fin.cast (closed.1.get r).word_length.symm idx))
      (fun r f => ((diskBankAt j s).get r).2.2.2.val f)
      (fun r f => ((diskBankAt j s).get r).2.face_eq_cornerValues f)
      (hRimPaid s j) idx)
      (bank.perContactAllowance_le (quarterRadius_nonneg (by decide) s))

end Purelib.Curves.Superelliptic.Periods.HigherDegree
