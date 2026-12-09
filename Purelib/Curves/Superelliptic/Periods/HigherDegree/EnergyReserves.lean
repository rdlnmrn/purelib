module

public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive.Energy

import Purelib.Curves.Superelliptic.Periods.HigherDegree.DiskReserveProof
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Energy.Quadrance
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.SurfaceCuts
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.RimVal

/-! # Per-disk and total-disk energy reserve projections on the higher-degree closed cut -/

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
/-- Per-disk energy lower bound extracted cleanly from `freeCut_diskReserves`. -/
public theorem freeCut_diskPaid {sheets : Nat} {curve : Curve sheets}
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
    (diskObs diskModel : Nat → Nat)
    (hMoveGe : ∀ s, (prepareOriginalCappedRimAngularMovement (grid := saved) (attached := attached)
      (sourceFloor := 7) (frameRequest := 11) heldPayments sameOrdinary (congrArg meshOwnerAt sameOrdinary) perimeter
      (Subdivision.dyadicEdges fine.1 .first .last) rfl 0).val ≤ diskObs s)
    (s : Nat) (c : GaussianVector curve.differentialDimension) (unit : ∀ j, normSq (c j) ≤ 2)
    (row : Fin perimeter.decomposition.components.length) :
    let sameMesh := congrArg meshOwnerAt sameOrdinary
    let chartAt := (attachedComponentBijection heldPayments.1 sameMesh perimeter).val.forward
    let refRim := fun r pos => cappedRimParameters (sourceFloor := 7) heldPayments.1 sameOrdinary sameMesh
      perimeter r pos (Subdivision.dyadicEdges fine.1 .first .last) rfl
    let rim (r : Fin perimeter.decomposition.components.length)
        (pos : Fin (perimeter.componentWordAt r).length) :
        CappedRimParameters (prepareReciprocals charts (curve.prepareRowPolynomials c) 3)
          perimeter r pos (chartAt r) :=
      let orig := refRim r pos
      ⟨orig.1, orig.2.1, transportChildRim refRows (curve.prepareRowPolynomials c) orig.2.2⟩
    let diskBank := (prepareCappedDiskPrimitiveBank charts
      (prepareReciprocals charts (curve.prepareRowPolynomials c) 3)
      perimeter closed chartAt rim (diskObs s) (diskModel s)).val
    (-(2 * uniformDiskSlope charts * (diskBank.get row).rimQuadrance)) ≤
      sumFin (fun face => cornerEnergy ((diskBank.get row).2.2.2.val face)) := by
  intro sameMesh chartAt refRim rim diskBank
  exact (freeCut_diskReserves charts saved perimeter closed heldPayments sameOrdinary
    minimum maximum reserve maxPos strict hDiskDepth (diskObs s) (diskModel s) (hMoveGe s)
    unit (curve.prepareRowPolynomials c)).1 row

set_option cleanup.letToHave false in
/-- Total disk energy reserve bound extracted cleanly from `freeCut_diskReserves`. -/
public theorem freeCut_diskSum {sheets : Nat} {curve : Curve sheets}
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
    (diskObs diskModel : Nat → Nat)
    (hMoveGe : ∀ s, (prepareOriginalCappedRimAngularMovement (grid := saved) (attached := attached)
      (sourceFloor := 7) (frameRequest := 11) heldPayments sameOrdinary (congrArg meshOwnerAt sameOrdinary) perimeter
      (Subdivision.dyadicEdges fine.1 .first .last) rfl 0).val ≤ diskObs s)
    (s : Nat) (c : GaussianVector curve.differentialDimension) (unit : ∀ j, normSq (c j) ≤ 2) :
    let sameMesh := congrArg meshOwnerAt sameOrdinary
    let chartAt := (attachedComponentBijection heldPayments.1 sameMesh perimeter).val.forward
    let refRim := fun r pos => cappedRimParameters (sourceFloor := 7) heldPayments.1 sameOrdinary sameMesh
      perimeter r pos (Subdivision.dyadicEdges fine.1 .first .last) rfl
    let rim (r : Fin perimeter.decomposition.components.length)
        (pos : Fin (perimeter.componentWordAt r).length) :
        CappedRimParameters (prepareReciprocals charts (curve.prepareRowPolynomials c) 3)
          perimeter r pos (chartAt r) :=
      let orig := refRim r pos
      ⟨orig.1, orig.2.1, transportChildRim refRows (curve.prepareRowPolynomials c) orig.2.2⟩
    let diskBank := (prepareCappedDiskPrimitiveBank charts
      (prepareReciprocals charts (curve.prepareRowPolynomials c) 3)
      perimeter closed chartAt rim (diskObs s) (diskModel s)).val
    sumFin (fun comp => 2 * uniformDiskSlope charts * (diskBank.get comp).rimQuadrance) ≤ reserve := by
  intro sameMesh chartAt refRim rim diskBank
  exact (freeCut_diskReserves charts saved perimeter closed heldPayments sameOrdinary
    minimum maximum reserve maxPos strict hDiskDepth (diskObs s) (diskModel s) (hMoveGe s)
    unit (curve.prepareRowPolynomials c)).2

end Purelib.Curves.Superelliptic.Periods.HigherDegree
