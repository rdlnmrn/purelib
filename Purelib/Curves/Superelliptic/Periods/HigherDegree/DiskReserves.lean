module

import Purelib.Curves.Superelliptic.Infinity.RimBank.Orientation
import Purelib.Curves.Superelliptic.Periods.HigherDegree.DiskUniformEnergy
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Energy.Quadrance
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.SurfaceCuts
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # Decoupled uniform infinity-disk energy reserve payment from rim movement -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_antitone)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Integration.Energy.AffineTriangle (angularBudgetCoefficient_nonnegative)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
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
/-- Orientation of the reference infinity disk bank from `RimMoveReadyAt` and angular depth. -/
public theorem refDiskBank_oriented {sheets : Nat} {curve : Curve sheets}
    {products : RootProducts curve} (charts : ComponentCoordinates products)
    {refRows : curve.RowPolynomials (referenceCoefficients curve)}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    (saved : BoundaryGrid (prepareReciprocals charts refRows 3) neighborhoods higher 7)
    {domains : ChartDomains saved.source}
    {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation}
    {squareAt : Fin prepared.faces.holes.length → Box}
    {collars : Collars (domains := domains) realized 3 1 squareAt}
    {fine : collars.Refinement}
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps collars fine fineRealized} {attached : FrameAttachment fineRealized caps}
    (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (heldPayments : SourcePayments.WithChords.{0} saved (Nat.max 7 fine.1) 11)
    (sameOrdinary : SameOrdinary saved saved.source domains ⟨prepared, realized⟩)
    (minimum : Nat) (maximum : Rational) (maxPos : 0 < maximum)
    (depthGe : (prepareOriginalRimAngularDepth saved maximum maxPos minimum).val ≤ fine.1)
    (obsStage modelStage : Nat)
    (rimReady : RimMoveReadyAt sameOrdinary perimeter heldPayments obsStage) :
    let sameMesh := congrArg meshOwnerAt sameOrdinary
    let intervals := Subdivision.dyadicEdges fine.1 .first .last
    let chart := (attachedComponentBijection heldPayments.1 sameMesh perimeter).val.forward
    let refRim := fun c p =>
      cappedRimParameters (sourceFloor := 7) heldPayments.1 sameOrdinary sameMesh perimeter c p intervals rfl
    let refBank := (prepareCappedDiskPrimitiveBank charts (prepareReciprocals charts refRows 3)
      perimeter closed chart refRim obsStage modelStage).val
    ∀ (disk : Fin perimeter.decomposition.components.length) (face : Fin (closed.1.get disk).1.length),
      0 ≤ coordinateTriangleArea ((refBank.get disk).cornerPoint face 0)
        ((refBank.get disk).cornerPoint face 1) ((refBank.get disk).cornerPoint face 2) := by
  intro sameMesh intervals chart refRim refBank
  let angDepth := prepareOriginalRimAngularDepth saved maximum maxPos minimum
  have hCutoff :
      Integration.Energy.AffineTriangle.angularBudgetCoefficient saved.prepareAngularCapacity.val
        (2 * (1024 + 1)) * quarterRadius 1 fine.1 < (saved.prepareAngularFloor.val / 4) ^ 2 :=
    (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (quarterRadius_antitone (by decide) depthGe)
      (angularBudgetCoefficient_nonnegative _ _)).trans_lt angDepth.property.2.1
  exact installedDiskBank_orientation (grid := saved) (attached := attached)
    (sourceFloor := 7) (frameRequest := 11) heldPayments.1 sameOrdinary sameMesh perimeter closed
    intervals rfl (fun c p => ((refRim c p).2.2.2.1.val, (refRim c p).2.2.2.2.val))
    (fun _ _ => ⟨rfl, rfl⟩) obsStage modelStage hCutoff rimReady.2 rimReady.1 refBank

set_option cleanup.letToHave false in
/-- Decoupled uniform infinity-disk energy reserve payment using `RimMoveReadyAt` and angular depth. -/
public theorem diskBank_reserves_paid {sheets : Nat} {curve : Curve sheets}
    {products : RootProducts curve} (charts : ComponentCoordinates products)
    {refRows : curve.RowPolynomials (referenceCoefficients curve)}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    (saved : BoundaryGrid (prepareReciprocals charts refRows 3) neighborhoods higher 7)
    {domains : ChartDomains saved.source}
    {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation}
    {squareAt : Fin prepared.faces.holes.length → Box}
    {collars : Collars (domains := domains) realized 3 1 squareAt}
    {fine : collars.Refinement}
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps collars fine fineRealized} {attached : FrameAttachment fineRealized caps}
    (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (sameOrdinary : SameOrdinary saved saved.source domains ⟨prepared, realized⟩)
    (minimum : Nat) (maximum reserve : Rational) (maxPos : 0 < maximum)
    (strict : 2 * uniformDiskSlope charts * maximum * ((sheets : Rational) * 1024 + 1) < reserve)
    (depthGe : (prepareOriginalRimAngularDepth saved maximum maxPos minimum).val ≤ fine.1)
    {coeffs : GaussianVector curve.differentialDimension}
    (bounded : ∀ j, normSq (coeffs j) ≤ 2)
    (rows : curve.RowPolynomials coeffs)
    (obsStage modelStage : Nat)
    (chart : Fin perimeter.decomposition.components.length → Fin products.components.components.length)
    (refRim : (disk : Fin perimeter.decomposition.components.length) →
      (position : Fin (perimeter.componentWordAt disk).length) →
      CappedRimParameters (prepareReciprocals charts refRows 3) perimeter disk position (chart disk))
    (rim : (disk : Fin perimeter.decomposition.components.length) →
      (position : Fin (perimeter.componentWordAt disk).length) →
      CappedRimParameters (prepareReciprocals charts rows 3) perimeter disk position (chart disk))
    (sameRimVal : ∀ disk pos, (rim disk pos).2.2.2.1.val = (refRim disk pos).2.2.2.1.val ∧
      (rim disk pos).2.2.2.2.val = (refRim disk pos).2.2.2.2.val)
    (paid :
      let intervals := Subdivision.dyadicEdges fine.1 .first .last
      let programs : RimObservationPrograms perimeter := fun disk position =>
        ((refRim disk position).2.2.2.1.val, (refRim disk position).2.2.2.2.val)
      let spatial := fun (disk : Fin perimeter.decomposition.components.length)
        (position : Fin (perimeter.componentWordAt disk).length) =>
        componentRimSpatialCharge sameOrdinary intervals rfl
          perimeter (perimeter.decomposition.components.get disk) position
      CappedRimMovementAt perimeter programs spatial (rimTailAllowance (attached := attached)) obsStage)
    (oriented :
      let refBank := (prepareCappedDiskPrimitiveBank charts (prepareReciprocals charts refRows 3)
        perimeter closed chart refRim obsStage modelStage).val
      ∀ (disk : Fin perimeter.decomposition.components.length) (face : Fin (closed.1.get disk).1.length),
        0 ≤ coordinateTriangleArea ((refBank.get disk).cornerPoint face 0)
          ((refBank.get disk).cornerPoint face 1) ((refBank.get disk).cornerPoint face 2)) :
    let diskBank := (prepareCappedDiskPrimitiveBank charts (prepareReciprocals charts rows 3)
      perimeter closed chart rim obsStage modelStage).val
    let diskLoss (c : Fin perimeter.decomposition.components.length) :=
      2 * uniformDiskSlope charts * (diskBank.get c).rimQuadrance
    (∀ c, -diskLoss c ≤ (diskBank.get c).signedEnergy) ∧ sumFin diskLoss ≤ reserve := by
  intro diskBank diskLoss
  let angDepth := prepareOriginalRimAngularDepth saved maximum maxPos minimum
  have hRes := @disk_reserves_paid_of_refGrid sheets curve neighborhoods higher products charts
    (referenceCoefficients curve) refRows coeffs bounded rows 7 saved saved.source domains prepared realized
    3 1 squareAt collars fine fineRealized caps attached sameOrdinary
    (Subdivision.dyadicEdges fine.1 .first .last) rfl perimeter closed chart refRim rim sameRimVal
    obsStage modelStage angDepth.val depthGe maximum reserve maxPos.le
    angDepth.property.2.2.1.le angDepth.property.2.2.2.le strict paid oriented
  exact ⟨hRes.1, hRes.2.le⟩

end Purelib.Curves.Superelliptic.Periods.HigherDegree
