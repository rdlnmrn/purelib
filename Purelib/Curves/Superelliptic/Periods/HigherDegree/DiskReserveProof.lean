module

public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive.Energy
import Purelib.Curves.Superelliptic.Periods.HigherDegree.ClockProofs

import Purelib.Curves.Superelliptic.Periods.HigherDegree.DiskReserves
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Energy.Quadrance
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.SurfaceCuts
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.RimVal

/-! # Closed-cut infinity-disk energy reserve theorem in `cornerEnergy` form -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment.FamilyPreparation (cornerEnergy)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid (LiftedMeshes)
open BranchGrid.Framed (ChartDomains)
open BranchGrid.LiftedMeshes.VertexPreparation (Collars)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps (FrameAttachment)
open Purelib.Curves.Superelliptic.Charts.Infinity
open RootProducts
open RootProducts.ComponentCoordinates
open ReciprocalPreparation
open BoundaryGrid
open BoundaryGrid.SourcePayments

set_option cleanup.letToHave false in
/-- Closed-cut infinity-disk energy reserve lower bounds in `cornerEnergy` form. -/
public theorem freeCut_diskReserves {sheets : Nat} {curve : Curve sheets}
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
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps collars fine fineRealized} {attached : FrameAttachment fineRealized caps}
    (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (heldPayments : SourcePayments.WithChords.{0} saved (Nat.max 7 fine.1) 11)
    (sameOrdinary : SameOrdinary saved saved.source domains ⟨prepared, realized⟩)
    (minimum : Nat) (maximum reserve : Rational) (maxPos : 0 < maximum)
    (strict : 2 * uniformDiskSlope charts * maximum * ((sheets : Rational) * 1024 + 1) < reserve)
    (hDiskDepth : (prepareOriginalRimAngularDepth saved maximum maxPos minimum).val ≤ fine.1)
    (obsStage modelStage : Nat)
    (hMoveGe : (prepareOriginalCappedRimAngularMovement (grid := saved) (attached := attached)
      (sourceFloor := 7) (frameRequest := 11) heldPayments sameOrdinary (congrArg meshOwnerAt sameOrdinary) perimeter
      (Subdivision.dyadicEdges fine.1 .first .last) rfl 0).val ≤ obsStage)
    {c : GaussianVector curve.differentialDimension}
    (unit : ∀ j, normSq (c j) ≤ 2)
    (rows : curve.RowPolynomials c) :
    let sameMesh := congrArg meshOwnerAt sameOrdinary
    let chartAt := (attachedComponentBijection heldPayments.1 sameMesh perimeter).val.forward
    let refRim := fun row pos => cappedRimParameters (sourceFloor := 7) heldPayments.1 sameOrdinary sameMesh
      perimeter row pos (Subdivision.dyadicEdges fine.1 .first .last) rfl
    let rim : (row : Fin perimeter.decomposition.components.length) →
        (pos : Fin (perimeter.componentWordAt row).length) →
        CappedRimParameters (prepareReciprocals charts rows 3) perimeter row pos (chartAt row) :=
      fun row pos => let orig := refRim row pos; ⟨orig.1, orig.2.1, transportChildRim refRows rows orig.2.2⟩
    let diskBank := (prepareCappedDiskPrimitiveBank charts (prepareReciprocals charts rows 3)
      perimeter closed chartAt rim obsStage modelStage).val
    let diskLoss (comp : Fin perimeter.decomposition.components.length) :=
      2 * uniformDiskSlope charts * (diskBank.get comp).rimQuadrance
    (∀ comp, -diskLoss comp ≤ sumFin fun face => cornerEnergy ((diskBank.get comp).2.2.2.val face)) ∧
      sumFin diskLoss ≤ reserve := by
  intro sameMesh chartAt refRim rim diskBank diskLoss
  let rimMove := prepareOriginalCappedRimAngularMovement (grid := saved) (attached := attached)
    (sourceFloor := 7) (frameRequest := 11) heldPayments sameOrdinary sameMesh perimeter
    (Subdivision.dyadicEdges fine.1 .first .last) rfl 0
  have hMove : RimMoveReadyAt sameOrdinary perimeter heldPayments obsStage := rimMove.property.2 obsStage hMoveGe
  have hOriented := refDiskBank_oriented charts saved perimeter closed heldPayments sameOrdinary
    minimum maximum maxPos hDiskDepth obsStage modelStage hMove
  have hRes : (∀ comp, -diskLoss comp ≤ (diskBank.get comp).signedEnergy) ∧ sumFin diskLoss ≤ reserve :=
    diskBank_reserves_paid charts saved perimeter closed sameOrdinary
      minimum maximum reserve maxPos strict hDiskDepth unit rows obsStage modelStage chartAt
      refRim rim
      (fun row pos =>
        ⟨transportChildRim_first_val refRows rows (refRim row pos).2.2,
         transportChildRim_second_val refRows rows (refRim row pos).2.2⟩)
      hMove.1 hOriented
  exact ⟨fun comp => rat_le_of_le_of_eq (hRes.1 comp) (diskRim_signedEnergy_eq (diskBank.get comp)), hRes.2⟩

end Purelib.Curves.Superelliptic.Periods.HigherDegree
