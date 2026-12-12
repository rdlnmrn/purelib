module

import Purelib.Curves.Superelliptic.Periods.HigherDegree.ContactBundle
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.SourceRefinement.Periods.Closure
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.Bundle
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.ContactSchedule
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.RimVal
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.SurfaceCuts
import Purelib.Data.Rat.Geometric.QuarterRadius
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.AssemblyClocks
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.FreeCutSources
import Purelib.Curves.Superelliptic.Periods.HigherDegree.SplitAssemble

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Opaque-clock wrapper for `freeCut_contactProofs` -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

section

open Purelib
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_pos)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.ClearSheetContinuation (Subdivision)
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
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Coordinates
  (LeafModels LeafRefinements prepareLeafPrimitives)
open Purelib.Curves.Superelliptic.Charts.Infinity
open RootProducts
open RootProducts.ComponentCoordinates
open ReciprocalPreparation
open BoundaryGrid
open BoundaryGrid.SourcePayments

attribute [local irreducible]
  basisCapDepthClock
  basisCapSampleClock
  basisDiskModelClock
  basisDiskObsClock
  prepareOrdinaryChartSources
  prepareFixedSlopeTablesOnBanks
  prepareFixedSlopeChartSources
  DiskRimPreparation.prepareClosureChartSources

/-- Transport a goal across six clock equalities in a zero-binder context. -/
private theorem transportSixClocks
    {A1 : Type u1} {P2 : A1 → Prop} {A3 : A1 → Type u3}
    {A4 A5 A6 A7 : Type u4}
    {x1 y1 : A1} {x2 : P2 x1} {y2 : P2 y1} {x3 : A3 x1} {y3 : A3 y1}
    {x4 y4 : A4} {x5 y5 : A5} {x6 y6 : A6} {x7 y7 : A7}
    (Q : (a1 : A1) → P2 a1 → A3 a1 → A4 → A5 → A6 → A7 → Prop)
    (h1 : x1 = y1) (h3 : HEq x3 y3)
    (h4 : x4 = y4) (h5 : x5 = y5) (h6 : x6 = y6) (h7 : x7 = y7)
    (hy : Q y1 y2 y3 y4 y5 y6 y7) : Q x1 x2 x3 x4 x5 x6 x7 := by
  cases h1
  cases h3
  cases h4
  cases h5
  cases h6
  cases h7
  exact hy

/-- Congruence for a 4-argument function across equalities of its first, third, and fourth arguments. -/
private theorem congrFourClocks
    {A1 : Type u1} {P2 : A1 → Prop} {A3 : A1 → Type u3} {A4 B : Type u4}
    (f : (a1 : A1) → P2 a1 → A3 a1 → A4 → B)
    {x1 y1 : A1} {x2 : P2 x1} {y2 : P2 y1} {x3 : A3 x1} {y3 : A3 y1} {x4 y4 : A4}
    (h1 : x1 = y1) (h3 : HEq x3 y3) (h4 : x4 = y4) :
    f x1 x2 x3 x4 = f y1 y2 y3 y4 := by
  cases h1
  cases h3
  cases h4
  rfl

section

set_option cleanup.letToHave false in
/-- Closed statement transporting `freeCut_contactProofs` to opaque clock variables via `ClockEqs`. -/
@[expose] public def freeCut_contactOpaqueStatement : Prop :=
  ∀ {sheets : Nat} {curve : Curve sheets}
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
    (perimeter : attached.Perimeter)
    (closed : perimeter.Closure)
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
    (contacts : BoundaryContactBank (perimeter.prepareClosedCut closed fineCoords finitePolygon).2.patch.cut pairing),
    contacts =
      BoundaryContactBank.build (perimeter.prepareClosedCut closed fineCoords finitePolygon).2.patch.cut pairing →
    ∀ (annularStage rimMoveStage : Nat)
      (uniformTol : Rational) (uniformTolPos : 0 < uniformTol)
      (ordTol : Nat → Rational) (ordTolPos : ∀ s, 0 < ordTol s)
      (ordPaid : ∀ s, LeafRefinements (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) models (ordTol s))
      (capDepth capSample diskModel diskObs : Nat → Nat),
      ClockEqs charts saved frame collars radiusBound fineOrdered models attached perimeter
        payments sameOrdinary sameMesh fineInternal fineContacts banks
        (fun k => bank.perContactAllowance (quarterRadius 1 k))
        (fun k => bank.perContactAllowance_positive (quarterRadius_pos rat_one_pos k))
        annularStage rimMoveStage uniformTol uniformTolPos
        ordTol ordTolPos ordPaid capDepth capSample diskModel diskObs →
      ∀ (hOrdQuarter : ∀ s, ordTol s ≤ quarterRadius 1 s)
        (hCapSampleGe : ∀ s, s ≤ capSample s) (hCapDepthGe : ∀ s, s ≤ capDepth s)
        (hDiskObsGe : ∀ s, s ≤ diskObs s) (hDiskModelGe : ∀ s, s ≤ diskModel s)
        (hDiskObsMono : ∀ {a b}, a ≤ b → diskObs a ≤ diskObs b),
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
            capSample capDepth hCapSampleGe hCapDepthGe row)
          (fun j row => DiskRimPreparation.prepareClosureChartSources
            (closed := closed)
            (saved := fun r s => (diskBankAt j s).get r)
            (zero := fun r => (prepareReciprocals charts (basisRows curve j) 3).prepareMixed (chartAt r) 0)
            hDiskObsGe hDiskModelGe hDiskObsMono row)
          bank contacts

set_option cleanup.letToHave false in
/-- Transport `freeCut_contactProofs` to opaque clock variables via `ClockEqs`. -/
public theorem freeCut_contactOpaque : freeCut_contactOpaqueStatement := by
  intro sheets curve neighborhoods _higher _products charts refRows saved frame _prepared _realized _squareAt
    collars radiusBound fine _poly _consts _ceil _sources fineOrdered _fineRealized caps fineCoords models
    attached perimeter closed payments sameOrdinary sameMesh fineInternal _fineLocations fineContacts banks
    _finiteForest finitePolygon bank _pairing contacts originalContacts annularStage rimMoveStage uniformTol
    uniformTolPos ordTol ordTolPos ordPaid capDepth capSample diskModel diskObs hEq hOrdQuarter hCapSampleGe
    hCapDepthGe hDiskObsGe hDiskModelGe hDiskObsMono _chartAt _refRim _rimAt _diskBankAt
  let chartAt := (attachedComponentBijection payments sameMesh perimeter).val.forward
  let refRim := fun row pos => cappedRimParameters (sourceFloor := 7) payments sameOrdinary sameMesh
    perimeter row pos (Subdivision.dyadicEdges fine.1 .first .last) rfl
  let rimAt (j : Fin curve.differentialDimension)
      (row : Fin perimeter.decomposition.components.length)
      (pos : Fin (perimeter.componentWordAt row).length) :
      CappedRimParameters (prepareReciprocals charts (basisRows curve j) 3) perimeter row pos (chartAt row) :=
    let orig := refRim row pos
    ⟨orig.1, orig.2.1, transportChildRim refRows (basisRows curve j) orig.2.2⟩
  let diskBankAt (dObs dModel : Nat → Nat) (j : Fin curve.differentialDimension) (s : Nat) :=
    (prepareCappedDiskPrimitiveBank charts (prepareReciprocals charts (basisRows curve j) 3)
      perimeter closed chartAt (rimAt j) (dObs s) (dModel s)).val
  let Q (oTol : Nat → Rational) (_oTolPos : ∀ s, 0 < oTol s)
      (oPaid : ∀ s, LeafRefinements (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) models (oTol s))
      (cDepth cSample dModel dObs : Nat → Nat) : Prop :=
    ∀ (hq : ∀ s, oTol s ≤ quarterRadius 1 s)
      (hcs : ∀ s, s ≤ cSample s) (hcd : ∀ s, s ≤ cDepth s)
      (hdo : ∀ s, s ≤ dObs s) (hdm : ∀ s, s ≤ dModel s)
      (hdmo : ∀ {a b}, a ≤ b → dObs a ≤ dObs b),
      RegionContactProofs attached.1.val.family closed (perimeter.prepareClosedCut closed fineCoords finitePolygon).2
        (fun j => prepareOrdinaryChartSources oTol hq oPaid
          (fun s => prepareLeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
            (basisRows curve j) models (oPaid s).stage) attached.1.val.assembly fineOrdered)
        (fun j row => prepareFixedSlopeChartSources frame caps banks radiusBound (basisRows curve j)
          cSample cDepth hcs hcd row)
        (fun j row => DiskRimPreparation.prepareClosureChartSources
          (closed := closed)
          (saved := fun r s => (diskBankAt dObs dModel j s).get r)
          (zero := fun r => (prepareReciprocals charts (basisRows curve j) 3).prepareMixed (chartAt r) 0)
          hdo hdm hdmo row)
        bank contacts
  let al := fun k => bank.perContactAllowance (quarterRadius 1 k)
  let alPos := fun k => bank.perContactAllowance_positive (quarterRadius_pos rat_one_pos k)
  let oTol0 := basisOrdTol charts saved frame collars models fineInternal fineContacts al alPos uniformTol
  let oTolPos0 := basisOrdTol_pos charts saved frame collars models fineInternal fineContacts al alPos
    uniformTol uniformTolPos
  let oPaid0 := basisOrdPaid charts saved frame collars models fineInternal fineContacts al alPos
    uniformTol uniformTolPos
  let cDepth0 := basisCapDepthClock frame collars models al alPos
  let cSample0 := basisCapSampleClock radiusBound attached models fineOrdered banks al alPos
    oTol0 oTolPos0 oPaid0 cDepth0 annularStage
  let dModel0 := basisDiskModelClock charts saved frame collars models al alPos
  let dObs0 := basisDiskObsClock (sourceFloor := 7) charts refRows saved attached
    payments sameOrdinary sameMesh perimeter al alPos dModel0 rimMoveStage
  have hCS0 : capSample = cSample0 :=
    hEq.2.2.2.1.trans (congrFourClocks
      (fun x1 x2 x3 x4 => basisCapSampleClock radiusBound attached models fineOrdered banks al alPos
        x1 x2 x3 x4 annularStage)
      hEq.1 hEq.2.1 hEq.2.2.1)
  have hDO0 : diskObs = dObs0 :=
    hEq.2.2.2.2.2.trans (congrArg (fun dm => basisDiskObsClock (sourceFloor := 7) charts refRows saved attached
      payments sameOrdinary sameMesh perimeter al alPos dm rimMoveStage) hEq.2.2.2.2.1)
  exact transportSixClocks (x2 := ordTolPos) (y2 := oTolPos0) Q hEq.1 hEq.2.1 hEq.2.2.1 hCS0 hEq.2.2.2.2.1 hDO0
    (fun _ _ _ _ _ _ => freeCut_contactProofs charts saved frame collars radiusBound fineOrdered models attached
      perimeter closed payments sameOrdinary sameMesh fineInternal fineContacts banks finitePolygon
      bank contacts originalContacts annularStage rimMoveStage uniformTol uniformTolPos)
    hOrdQuarter hCapSampleGe hCapDepthGe hDiskObsGe hDiskModelGe hDiskObsMono

end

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

end

end Purelib.Curves.Superelliptic.Periods.HigherDegree
