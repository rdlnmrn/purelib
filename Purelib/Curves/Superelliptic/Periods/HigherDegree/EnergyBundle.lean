module

import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Energy.CutRelative.BranchReserve

public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.SourceRefinement.Periods.Closure
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.Bundle
import Purelib.Curves.Superelliptic.Periods.HigherDegree.CapUniformEnergy
public import Purelib.Curves.Superelliptic.Branches.Caps.AnnularSecants.Stage
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.ClockHelpers
import Purelib.Curves.Superelliptic.Periods.HigherDegree.ClockProofs
import Purelib.Curves.Superelliptic.Periods.HigherDegree.EnergyFiniteLinear
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.FixedSlopeSources
import Purelib.Curves.Superelliptic.Periods.HigherDegree.EnergyLinear
import Purelib.Curves.Superelliptic.Periods.HigherDegree.EnergyReserves
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.RimVal
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.SurfaceCuts
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Energy.Quadrance
import Purelib.Data.Rat.Geometric.QuarterRadius

/-! # Linearity and coercivity energy-reserve proof bundle on the higher-degree closed cut -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid (LiftedMeshes)
open BranchGrid.Framed (FixedSlopeFrame)
open BranchGrid.LiftedMeshes.VertexPreparation (EnergyCollars)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps ModelScalars fixedSlope_radius_bound)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps (FixedSlopeSupportRadii FrameAttachment)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (Coordinates)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Coordinates
  (LeafModels LeafRefinements prepareLeafModels prepareLeafPrimitives)
open Purelib.Curves.Superelliptic.Charts.Infinity
open RootProducts
open RootProducts.ComponentCoordinates
open ReciprocalPreparation
open BoundaryGrid
open BoundaryGrid.SourcePayments

set_option cleanup.letToHave false in
/-- Prove the `RegionEnergyProofs` bundle for the higher-degree closed cut, taking opaque clocks. -/
public theorem freeCut_energyProofs {sheets : Nat} {curve : Curve sheets}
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
    {fine : energyCollars.val.Refinement}
    (fineOrdered : scalars.2.2.depth ≤ prepared.cells.depth + fine.1)
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps energyCollars.val fine fineRealized}
    {fineCoords : Coordinates fine.2.val}
    (models : LeafModels (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) fineCoords scalars.2.2 0 0)
    (hModels : models = prepareLeafModels ⟨sheets, neighborhoods.sheetsPositive⟩ prepared.cells
      (prepared.cells.depth + fine.1) fine.2.val fineCoords scalars.2.2 fineOrdered 0 0)
    (hOrdDepth : uniformOrdinary.minimumDepth ≤ prepared.cells.depth + fine.1)
    (hDiskDepth : (prepareOriginalRimAngularDepth saved diskChordMax.val
      diskChordMax.property.1 uniformOrdinary.minimumDepth).val ≤ fine.1)
    (attached : FrameAttachment fineRealized caps)
    (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (heldPayments : SourcePayments.WithChords.{0} saved (Nat.max 7 fine.1) 11)
    (sameOrdinary : SameOrdinary saved saved.source frame.domains ⟨prepared, realized⟩)
    (banks : caps.CornerBanks)
    (ordTol : Nat → Rational) (hOrdQuarter : ∀ s, ordTol s ≤ quarterRadius 1 s)
    (hOrdUniform : ∀ s, ordTol s ≤ uniformOrdinary.tolerance)
    (ordPaid : ∀ s, LeafRefinements (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) models (ordTol s))
    (capSample capDepth diskObs diskModel : Nat → Nat)
    (hCapSampleGe : ∀ s, s ≤ capSample s) (hCapDepthGe : ∀ s, s ≤ capDepth s)
    (hDiskObsGe : ∀ s, s ≤ diskObs s) (hDiskModelGe : ∀ s, s ≤ diskModel s)
    (hDiskObsMono : ∀ {a b}, a ≤ b → diskObs a ≤ diskObs b)
    (hAnnularGe : ∀ s, (caps.prepareAnnularSecantBanks 0).stage ≤ capSample s)
    (hMoveGe : ∀ s, (prepareOriginalCappedRimAngularMovement (grid := saved) (attached := attached)
      (sourceFloor := 7) (frameRequest := 11) heldPayments sameOrdinary (congrArg meshOwnerAt sameOrdinary) perimeter
      (Subdivision.dyadicEdges fine.1 .first .last) rfl 0).val ≤ diskObs s) :
    let sameMesh := congrArg meshOwnerAt sameOrdinary
    let radiusBound : FixedSlopeSupportRadii frame energyCollars.val :=
      fun hole => fixedSlope_radius_bound (frame := frame) energyCollars hole
    let chartAt := (attachedComponentBijection heldPayments.1 sameMesh perimeter).val.forward
    let refRim := fun row pos => cappedRimParameters (sourceFloor := 7) heldPayments.1 sameOrdinary sameMesh
      perimeter row pos (Subdivision.dyadicEdges fine.1 .first .last) rfl
    let rimAt {coeffs : GaussianVector curve.differentialDimension} (rows : curve.RowPolynomials coeffs)
        (row : Fin perimeter.decomposition.components.length)
        (pos : Fin (perimeter.componentWordAt row).length) :
        CappedRimParameters (prepareReciprocals charts rows 3) perimeter row pos (chartAt row) :=
      let orig := refRim row pos
      ⟨orig.1, orig.2.1, transportChildRim refRows rows orig.2.2⟩
    let diskBankAt {coeffs : GaussianVector curve.differentialDimension}
        (rows : curve.RowPolynomials coeffs) (s : Nat) :=
      (prepareCappedDiskPrimitiveBank charts (prepareReciprocals charts rows 3)
        perimeter closed chartAt (rimAt rows) (diskObs s) (diskModel s)).val
    let capLoss (row : Fin caps.counts.count) : Rational :=
      branchEnergyReserve uniformOrdinary.ordinaryFloor curve.polynomial.natDegree
        (prepared.faces.holes[(Fin.cast caps.counts.count_eq row).val]'
          (Fin.cast caps.counts.count_eq row).isLt).index
    RegionEnergyProofs attached.1.val.family closed
      (fun j => prepareOrdinaryChartSources ordTol hOrdQuarter ordPaid
        (fun s => prepareLeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
          (basisRows curve j) models (ordPaid s).stage) attached.1.val.assembly fineOrdered)
      (fun j row => prepareFixedSlopeChartSources frame caps banks radiusBound (basisRows curve j)
        capSample capDepth hCapSampleGe hCapDepthGe row)
      (fun j row => DiskRimPreparation.prepareClosureChartSources
        (saved := fun r s => (diskBankAt (basisRows curve j) s).get r)
        (zero := fun r => (prepareReciprocals charts (basisRows curve j) 3).prepareMixed (chartAt r) 0)
        hDiskObsGe hDiskModelGe hDiskObsMono row)
      uniformOrdinary.ordinaryFloor
      (fun s c => (prepareLeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
        (curve.prepareRowPolynomials c) models (ordPaid s).stage).cornerValues attached.1.val.assembly)
      (fun s c r f => (prepareFixedSlopeTablesOnBanks frame caps banks radiusBound
        (curve.prepareRowPolynomials c) (capSample s) (capDepth s)).primitiveTables.get r f)
      (fun s c r f => ((diskBankAt (curve.prepareRowPolynomials c) s).get r).2.2.2.val f)
      capLoss
      (fun s c comp => 2 * uniformDiskSlope charts *
        ((diskBankAt (curve.prepareRowPolynomials c) s).get comp).rimQuadrance) := by
  intro sameMesh radiusBound chartAt refRim rimAt diskBankAt capLoss
  exact
    {
      ordLinear := freeCut_ordLinear fineOrdered models attached ordTol ordPaid
      capLinear := freeCut_capLinear frame radiusBound caps banks capSample capDepth
      diskLinear := freeCut_diskLinear charts saved frame perimeter closed heldPayments.1 sameOrdinary
        diskObs diskModel
      hOrdPaid := fun s c nz unit normGe => ordinary_energy_lower_of_eq uniformOrdinary hOrdDepth
        fine.2.val fineCoords hModels (curve.prepareRowPolynomials c) nz normGe unit (hOrdUniform s)
        (ordPaid s)
        (prepareLeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
          (curve.prepareRowPolynomials c) models (ordPaid s).stage)
        attached.1.val.assembly
      hCapPaid := fun s c unit => (cap_reserves_paid_of_uniformCapSlope frame uniformOrdinary.ordinaryFloor_pos
        energyCollars caps unit
        (prepareFixedSlopeTablesOnBanks frame caps banks radiusBound (curve.prepareRowPolynomials c)
          (capSample s) (capDepth s))
        (caps.prepareAnnularSecantBanks 0) (hAnnularGe s)).1
      hCapSum := (caps.reserved_rows_sum_lt_closedEnergyReserve uniformOrdinary.ordinaryFloor_pos).le
      hDiskPaid := freeCut_diskPaid charts saved perimeter closed heldPayments sameOrdinary
        uniformOrdinary.minimumDepth diskChordMax.val
        (closedEnergyReserve uniformOrdinary.ordinaryFloor)
        diskChordMax.property.1 diskChordMax.property.2 hDiskDepth diskObs diskModel hMoveGe
      hDiskSum := freeCut_diskSum charts saved perimeter closed heldPayments sameOrdinary
        uniformOrdinary.minimumDepth diskChordMax.val
        (closedEnergyReserve uniformOrdinary.ordinaryFloor)
        diskChordMax.property.1 diskChordMax.property.2 hDiskDepth diskObs diskModel hMoveGe
    }

end Purelib.Curves.Superelliptic.Periods.HigherDegree
