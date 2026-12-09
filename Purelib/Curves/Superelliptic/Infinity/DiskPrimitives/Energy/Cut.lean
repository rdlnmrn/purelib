module

import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Energy.Closed
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Energy
public import Purelib.Topology.Surface.DiskClosure
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive.Energy
public import Purelib.Topology.Surface.Sewing.SewingConnected
import Purelib.Topology.Surface.Sewing.SewnFaceAreaComparison.Complete.Energy
public import Purelib.Topology.Surface.Sewing.SewnFaceAreaComparison
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.Totals
import Purelib.Topology.Surface.Boundary.NormalFormArea.ClosedCut
public import Purelib.Topology.Surface.Boundary.NormalFormArea
public import Purelib.Topology.Surface.Cut.BoundaryWord.Closed.Normalization
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # Signed energy on the cut boundary of the original closed attachment -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction.Order.Arithmetic (sub_le_sub_right_direct)
open Purelib.Topology.Surface.Sewing (SewingForest)
open Purelib.Topology.Surface.Sewing.SewingConnected.SewingForest (SinglePolygon)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (ContactBank)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples (CachedSample)
open Purelib.Topology.Surface.Sewing.SewnFaceAreaComparison (FaceAreaRequest localTriangleArea localTriangleArea_eq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Topology.Polygon.Stokes (OrientedEdge OrientedTriangle Triangulation)
open Purelib.Topology.Surface.Boundary (NormalFormArea)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (DiskClosure)
open Purelib.Topology.Surface.Cut.BoundaryWord (ClosedCutWord)
open Purelib.Topology.Surface.Cut.WordArea
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment.FamilyPreparation (cornerEnergy)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open BoundaryGrid.ComponentPoint (ChartParameter)

variable {sheets : Nat} {curve : Curve sheets} {products : RootProducts curve}
  {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients} {start : Nat}
  {original target sourceCount capCount diskCount : Nat}
  {source : Triangulation original sourceCount} {vertex : Fin original → Fin target}
  {selected remaining : List (List (OrientedEdge original))}
  {triangles : Fin capCount → List (OrientedTriangle target)}
  {words : Fin diskCount → List (OrientedEdge target)}

/-- The original closed cut after its finite, disk and sewing losses.

The native disk row estimates refer to the same corner values as the saved polygon sample.
-/
public theorem closedDiskEnergy_cutBoundary_lower_of_row_losses
    (finite : FamilyPreparation source vertex selected remaining capCount triangles)
    (closed : DiskClosure finite.attachment.indexed.triangulation words)
    {forest : SewingForest closed.2.val.attachment.indexed.triangulation.faces}
    (polygon : SinglePolygon forest)
    (diskValues : (row : Fin diskCount) → Fin (closed.1.get row).1.length → PrimitiveValues 3)
    (ordinaryValues : Fin sourceCount → PrimitiveValues 3)
    (capValues : (row : Fin capCount) → Fin (triangles row).length → PrimitiveValues 3)
    (ordinaryFloor : Rational) (capLoss : Fin capCount → Rational)
    (ordinaryPaid : ordinaryFloor ≤ sumFin (fun face => cornerEnergy (ordinaryValues face)))
    (capPaid : ∀ row, -capLoss row ≤ sumFin (fun face => cornerEnergy (capValues row face)))
    (diskLoss : Fin diskCount → Rational)
    (diskPaid : ∀ row, -diskLoss row ≤ sumFin (fun face => cornerEnergy (diskValues row face))) :
    let finiteValues := finite.cornerValues ordinaryValues capValues
    let values := closed.2.val.cornerValues finiteValues diskValues
    ∀ (sample : CachedSample polygon.patch values) (bank : ContactBank polygon.patch.assembly)
      {magnitude allowance : Rational}
      (request : FaceAreaRequest polygon.patch.assembly magnitude ((4 * allowance) ^ 2)),
      (∀ source index, normSq (values source index - values source 0) ≤ magnitude) →
      bank.totalMismatch values ≤ request.sewing.tolerance → 0 < allowance →
      ordinaryFloor - sumFin capLoss - sumFin diskLoss - allowance < sample.boundaryArea.im / 4 := by
  intro finiteValues values sample bank magnitude allowance request bounded paid positive
  have nativeLower : ordinaryFloor - sumFin capLoss - sumFin diskLoss ≤
      sumFin (fun face => cornerEnergy (values face)) :=
    closedDiskEnergy_lower_of_row_losses finite closed diskValues ordinaryValues capValues ordinaryFloor
      capLoss ordinaryPaid capPaid diskLoss diskPaid
  have read := sumFin_congr (fun face =>
    congrArg (fun area : Canonical => area.im / (4 : Rational)) (localTriangleArea_eq (values face)))
  have nativeRead : sumFin (fun face => (localTriangleArea (values face)).im / 4) =
      sumFin (fun face => cornerEnergy (values face)) := read
  have close := request.boundary_quarterIm_lower_of_contactTotal sample polygon.coverage bank bounded paid positive
  exact (sub_le_sub_right_direct (nativeLower.trans_eq nativeRead.symm) allowance).trans_lt close

/-- The original closed cut retains the ordinary energy floor after both chart losses and sewing loss.

The finite cap and infinity attachments use their stored ordered corners.
The complete polygon covers those same original faces once, and its
contact payment controls the boundary area of the retained sample.
-/
public theorem closedDiskEnergy_cutBoundary_lower {actual : ComponentCoordinates products}
    {retained : ReciprocalPreparation actual rows start}
    (finite : FamilyPreparation source vertex selected remaining capCount triangles)
    (closed : DiskClosure finite.attachment.indexed.triangulation words)
    {forest : SewingForest closed.2.val.attachment.indexed.triangulation.faces}
    (polygon : SinglePolygon forest)
    {chart : Fin diskCount → Fin products.components.components.length}
    {programs : (disk : Fin diskCount) → Fin (words disk).length → ChartParameter retained (chart disk)}
    {observationStage modelStage : Nat}
    (saved : DependentVector (fun disk => retained.DiskRimPreparation (chart disk)
      (closed.1.get disk) (programs disk) observationStage modelStage))
    (ordinaryValues : Fin sourceCount → PrimitiveValues 3)
    (capValues : (row : Fin capCount) → Fin (triangles row).length → PrimitiveValues 3)
    (ordinaryFloor : Rational) (capLoss : Fin capCount → Rational)
    (ordinaryPaid : ordinaryFloor ≤ sumFin (fun face => cornerEnergy (ordinaryValues face)))
    (capPaid : ∀ row, -capLoss row ≤ sumFin (fun face => cornerEnergy (capValues row face))) :
    let finiteValues := finite.cornerValues ordinaryValues capValues
    let diskValues := fun row face => (saved.get row).2.2.2.val face
    let values := closed.2.val.cornerValues finiteValues diskValues
    let diskLoss := fun row => (saved.get row).signedEnergyLoss
    ∀ (sample : CachedSample polygon.patch values) (bank : ContactBank polygon.patch.assembly)
      {magnitude allowance : Rational}
      (request : FaceAreaRequest polygon.patch.assembly magnitude ((4 * allowance) ^ 2)),
      (∀ source index, normSq (values source index - values source 0) ≤ magnitude) →
      bank.totalMismatch values ≤ request.sewing.tolerance → 0 < allowance →
      ordinaryFloor - sumFin capLoss - sumFin diskLoss - allowance < sample.boundaryArea.im / 4 :=
  closedDiskEnergy_cutBoundary_lower_of_row_losses finite closed polygon
    (fun row face => (saved.get row).2.2.2.val face)
    ordinaryValues capValues ordinaryFloor capLoss ordinaryPaid capPaid
    (fun row => (saved.get row).signedEnergyLoss) (fun row => (saved.get row).signedEnergy_lower)

/-- The original ordinary energy floor bounds the saved handle area with its full closed correction.

The signed primitive pair uses the same original complete cut. The
normal-form evaluation takes its retained generator increments, and the
actual chart and sewing losses remain explicit in the lower bound.
-/
public theorem closedDiskEnergy_cutHandles_lower {actual : ComponentCoordinates products}
    {retained : ReciprocalPreparation actual rows start}
    (finite : FamilyPreparation source vertex selected remaining capCount triangles)
    (closed : DiskClosure finite.attachment.indexed.triangulation words)
    {forest : SewingForest closed.2.val.attachment.indexed.triangulation.faces}
    (polygon : SinglePolygon forest)
    {chart : Fin diskCount → Fin products.components.components.length}
    {programs : (disk : Fin diskCount) → Fin (words disk).length → ChartParameter retained (chart disk)}
    {observationStage modelStage : Nat}
    (saved : DependentVector (fun disk => retained.DiskRimPreparation (chart disk)
      (closed.1.get disk) (programs disk) observationStage modelStage))
    (ordinaryValues : Fin sourceCount → PrimitiveValues 3)
    (capValues : (row : Fin capCount) → Fin (triangles row).length → PrimitiveValues 3)
    (ordinaryFloor : Rational) (capLoss : Fin capCount → Rational)
    (ordinaryPaid : ordinaryFloor ≤ sumFin (fun face => cornerEnergy (ordinaryValues face)))
    (capPaid : ∀ row, -capLoss row ≤ sumFin (fun face => cornerEnergy (capValues row face))) :
    let finiteValues := finite.cornerValues ordinaryValues capValues
    let diskValues := fun row face => (saved.get row).2.2.2.val face
    let values := closed.2.val.cornerValues finiteValues diskValues
    let diskLoss := fun row => (saved.get row).signedEnergyLoss
    ∀ (sample : CachedSample polygon.patch values)
      {retained : ClosedCutWord polygon.patch.cut.vertexLabels polygon.patch.cut.boundary}
      (normal : retained.Normalization)
      (area : CutBoundaryWord.AreaSample retained.word sample.energyValues
        (sample.energyValues polygon.patch.cut.anchor))
      (evaluated : NormalFormArea normal.2.normal area.values)
      (bank : ContactBank polygon.patch.assembly)
      {magnitude allowance : Rational}
      (request : FaceAreaRequest polygon.patch.assembly magnitude ((4 * allowance) ^ 2)),
      (∀ source index, normSq (values source index - values source 0) ≤ magnitude) →
      bank.totalMismatch values ≤ request.sewing.tolerance → 0 < allowance →
      ordinaryFloor - sumFin capLoss - sumFin diskLoss - allowance <
        (2 * evaluated.area + area.closedCorrection).im / 4 := by
  intro finiteValues diskValues values diskLoss sample retainedWord normal area evaluated bank magnitude allowance
    request bounded paid positive
  have boundary := sample.boundaryArea_eq.trans
    (area.closedCut_handleArea_eq normal evaluated polygon.patch.cut.closed)
  rw [← boundary]
  exact closedDiskEnergy_cutBoundary_lower finite closed polygon saved ordinaryValues capValues ordinaryFloor
    capLoss ordinaryPaid capPaid sample bank request bounded paid positive

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
