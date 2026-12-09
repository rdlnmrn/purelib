module

import Purelib.Curves.Superelliptic.Periods.HigherDegree.EnergyBundle
public import Purelib.Curves.Superelliptic.Branches.Caps.AnnularSecants.Stage
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.Bundle
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.FreeCutSources

/-! # Energy-reserve and linearity proof bundle on the higher-degree closed cut -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid (LiftedMeshes)
open BranchGrid.Framed (FixedSlopeFrame)
open BranchGrid.LiftedMeshes.VertexPreparation (EnergyCollars)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps ModelScalars)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps (FixedSlopeSupportRadii FrameAttachment)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (Coordinates)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Coordinates (LeafModels LeafRefinements prepareLeafModels)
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

/-- Transport a uniform lower bound across a natural-number equality. -/
private theorem le_of_eq_left {a b : Nat} {f : Nat → Nat} (h : a = b) (hf : ∀ s, a ≤ f s) :
    ∀ s, b ≤ f s :=
  fun s => h ▸ hf s

set_option cleanup.letToHave false in
/-- Energy-reserve and linearity bundle stated over the packaged source and combination helpers. -/
public theorem freeCut_energyOnSources {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {products : RootProducts curve} (charts : ComponentCoordinates products)
    {refRows : curve.RowPolynomials (referenceCoefficients curve)}
    (saved : BoundaryGrid (prepareReciprocals charts refRows 3) neighborhoods higher 7)
    (frame : FixedSlopeFrame saved.source)
    {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation}
    {scalars : ModelScalars prepared}
    (uniformOrdinary : UniformOrdinaryFloor prepared scalars)
    (diskChordMax : {maximum : Rational // 0 < maximum ∧
      2 * uniformDiskSlope charts * maximum * ((sheets : Rational) * 1024 + 1) <
        closedEnergyReserve uniformOrdinary.ordinaryFloor})
    (energyCollars : EnergyCollars (domains := frame.domains) realized frame.paidAt 3 1
      (uniformCapSlope frame) (branchEnergyReserve uniformOrdinary.ordinaryFloor curve.polynomial.natDegree))
    (radiusBound : FixedSlopeSupportRadii frame energyCollars.val)
    {fine : energyCollars.val.Refinement}
    (fineOrdered : scalars.2.2.depth ≤ prepared.cells.depth + fine.1)
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps energyCollars.val fine fineRealized}
    {fineCoords : Coordinates fine.2.val}
    (models : LeafModels (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) fineCoords scalars.2.2 0 0)
    (hMod : models = prepareLeafModels ⟨sheets, neighborhoods.sheetsPositive⟩ prepared.cells
      (prepared.cells.depth + fine.1) fine.2.val fineCoords scalars.2.2 fineOrdered 0 0)
    (hOrdDepth : uniformOrdinary.minimumDepth ≤ prepared.cells.depth + fine.1)
    (hDiskDepth : (prepareOriginalRimAngularDepth saved diskChordMax.val
      diskChordMax.property.1 uniformOrdinary.minimumDepth).val ≤ fine.1)
    (attached : FrameAttachment fineRealized caps)
    (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (heldPayments : SourcePayments.WithChords.{0} saved (Nat.max 7 fine.1) 11)
    (sameOrdinary : SameOrdinary saved saved.source frame.domains ⟨prepared, realized⟩)
    (sameMesh :
      let Mesh := fun f : (base : BoundaryGrid.Source neighborhoods higher) × BoundaryGrid.Framing base =>
        BoundaryGrid.Meshes f.2
      (⟨⟨saved.source, saved.framed⟩, saved.meshes⟩ : Sigma Mesh) = ⟨⟨saved.source, frame.domains.val⟩, prepared⟩)
    (banks : caps.CornerBanks)
    (annularStage rimMoveStage : Nat)
    (hAnnular : annularStage = (caps.prepareAnnularSecantBanks 0).stage)
    (hMove : rimMoveStage = (prepareOriginalCappedRimAngularMovement (grid := saved) (attached := attached)
      (sourceFloor := 7) (frameRequest := 11) heldPayments sameOrdinary (congrArg meshOwnerAt sameOrdinary) perimeter
      (Subdivision.dyadicEdges fine.1 .first .last) rfl 0).val)
    (ordTol : Nat → Rational)
    (ordPaid : ∀ s, LeafRefinements (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) models (ordTol s))
    (capSample capDepth diskObs diskModel : Nat → Nat)
    (cb : ClockBoundsPack uniformOrdinary.tolerance annularStage rimMoveStage
      ordTol capSample capDepth diskObs diskModel) :
    RegionEnergyProofs attached.1.val.family closed
      (freeCutOrdSources fineOrdered models attached ordTol ordPaid cb)
      (freeCutCapSources frame radiusBound caps banks capSample capDepth cb)
      (freeCutDiskSources charts saved perimeter closed heldPayments.1 sameOrdinary sameMesh diskObs diskModel cb)
      uniformOrdinary.ordinaryFloor
      (freeCutOrdComb models attached ordTol ordPaid)
      (freeCutCapComb frame radiusBound caps banks capSample capDepth)
      (freeCutDiskComb charts saved perimeter closed heldPayments.1 sameOrdinary sameMesh diskObs diskModel)
      (freeCutCapLoss caps uniformOrdinary.ordinaryFloor)
      (freeCutDiskLoss charts saved perimeter closed heldPayments.1 sameOrdinary sameMesh diskObs diskModel) :=
  freeCut_energyProofs charts saved frame uniformOrdinary diskChordMax energyCollars
    fineOrdered models hMod hOrdDepth hDiskDepth attached perimeter closed heldPayments
    sameOrdinary banks ordTol cb.hOrdQuarter cb.hOrdUniform
    ordPaid capSample capDepth diskObs diskModel
    cb.hCapSampleSelf cb.hCapDepthSelf cb.hDiskObsSelf cb.hDiskModelSelf cb.hDiskObsMono
    (le_of_eq_left hAnnular cb.hAnnularGe) (le_of_eq_left hMove cb.hMoveGe)

end Purelib.Curves.Superelliptic.Periods.HigherDegree
