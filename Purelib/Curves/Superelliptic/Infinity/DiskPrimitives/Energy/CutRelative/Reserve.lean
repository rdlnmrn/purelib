module

import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Energy.Cut.Relative
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Energy
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive.Energy
public import Purelib.Topology.Surface.Boundary.NormalFormArea
public import Purelib.Topology.Surface.Cut.BoundaryWord.Closed.Normalization
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Span.Family
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples.ClosedWord.Requests
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Energy.Cut.Reserve

/-! # Relative handle energy after the four closed-surface payments -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational.Affine.Segment.ForwardDirection (coordinateLength)
open Purelib.Topology.Surface.Sewing (SewingForest)
open Purelib.Topology.Surface.Sewing.SewingConnected.SewingForest (SinglePolygon)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (ContactBank)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples (CachedSample)
open Purelib.Topology.Surface.Boundary.BoundaryContactSources (BoundaryContactBank)
open Purelib.Topology.Surface.Cut
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Topology.Polygon.Stokes (OrientedEdge OrientedTriangle Triangulation)
open Purelib.Topology.Surface.Boundary (NormalFormArea)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (DiskClosure)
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

set_option cleanup.letToHave false in
/-- The four closed-surface payments leave half the ordinary floor below the handle energy.

The same saved disk rows determine the signed disk payments and the relative contact requests.
-/
public theorem closedDiskEnergy_handles_half_of_row_reserves {actual : ComponentCoordinates products}
    (retained : ReciprocalPreparation actual rows start)
    (finite : FamilyPreparation source vertex selected remaining capCount triangles)
    (closed : DiskClosure finite.attachment.indexed.triangulation words)
    {forest : SewingForest closed.2.val.attachment.indexed.triangulation.faces}
    (polygon : SinglePolygon forest)
    {chart : Fin diskCount → Fin products.components.components.length}
    {programs : (disk : Fin diskCount) → Fin (words disk).length → ChartParameter retained (chart disk)}
    {observationStage modelStage : Nat}
    (initial : DependentVector (fun row => retained.Mixed (chart row) 0))
    (saved : DependentVector (fun disk => retained.DiskRimPreparation (chart disk)
      (closed.1.get disk) (programs disk) observationStage modelStage))
    (ordinaryValues : Fin sourceCount → PrimitiveValues 3)
    (capValues : (row : Fin capCount) → Fin (triangles row).length → PrimitiveValues 3)
    {ordinarySpan capSpan : Rational}
    (ordinarySpanPaid : ∀ face first last,
      coordinateLength (ordinaryValues face last - ordinaryValues face first) ≤ ordinarySpan)
    (capSpanPaid : ∀ row face first last,
      coordinateLength (capValues row face last - capValues row face first) ≤ capSpan)
    (ordinaryFloor : Rational) (capLoss : Fin capCount → Rational)
    (ordinaryPaid : ordinaryFloor ≤ sumFin (fun face => cornerEnergy (ordinaryValues face)))
    (capPaid : ∀ row, -capLoss row ≤ sumFin (fun face => cornerEnergy (capValues row face)))
    (diskLoss : Fin diskCount → Rational)
    (diskPaid : ∀ row, -diskLoss row ≤ (saved.get row).signedEnergy)
    (positive : 0 < ordinaryFloor)
    (capsCovered : sumFin capLoss ≤ closedEnergyReserve ordinaryFloor)
    (disksCovered : sumFin diskLoss ≤ closedEnergyReserve ordinaryFloor) :
    let diskValues := fun row face => (saved.get row).2.2.2.val face
    let values := closed.2.val.cornerValues (finite.cornerValues ordinaryValues capValues) diskValues
    let sample := CachedSample.build polygon.patch values
    let span := max ordinarySpan (max capSpan (retained.diskFamilySpanCeiling chart initial))
    let reserve := closedEnergyReserve ordinaryFloor
    let reservePositive := closedEnergyReserve_positive positive
    let requests := polygon.patch.prepareRelativeHandleRequests span reserve reserve reservePositive reservePositive
    ∀ {word : BoundaryWord.ClosedCutWord polygon.patch.cut.vertexLabels polygon.patch.cut.boundary}
      (normal : word.Normalization)
      (area : WordArea.CutBoundaryWord.AreaSample word.word sample.energyValues
        (sample.energyValues polygon.patch.cut.anchor))
      (evaluated : NormalFormArea normal.2.normal area.values)
      (contacts : BoundaryContactBank polygon.patch.cut word.pairing) (bank : ContactBank polygon.patch.assembly),
      bank.totalMismatch values ≤ min requests.1.sewing.tolerance requests.2.tolerance →
      (∀ index, (contacts.entries.get index).contact.mismatch values ≤ requests.2.tolerance) →
      ordinaryFloor / 2 < (2 * evaluated.area).im / 4 := by
  intro diskValues values sample span reserve reservePositive requests word normal area evaluated
    contacts bank paid matched
  exact (closedEnergyReserve_half_le capsCovered disksCovered).trans_lt
    (closedDiskEnergy_handles_lower_of_native_rows retained finite closed polygon initial saved
      ordinaryValues capValues
      ordinarySpanPaid capSpanPaid ordinaryFloor capLoss ordinaryPaid capPaid diskLoss diskPaid
      reserve reserve reservePositive
      reservePositive normal area evaluated contacts bank paid matched)

set_option cleanup.letToHave false in
/-- The four original closed-surface charges leave half the positive ordinary floor below the handle energy.

The original closed disk corners, finite corners and cached polygon sample carry the span and two contact payments.
Each cut request uses the shared reserve and each native loss sum is covered by one reserve.
-/
public theorem closedDiskEnergy_handles_half_of_reserves {actual : ComponentCoordinates products}
    (retained : ReciprocalPreparation actual rows start)
    (finite : FamilyPreparation source vertex selected remaining capCount triangles)
    (closed : DiskClosure finite.attachment.indexed.triangulation words)
    {forest : SewingForest closed.2.val.attachment.indexed.triangulation.faces}
    (polygon : SinglePolygon forest)
    {chart : Fin diskCount → Fin products.components.components.length}
    {programs : (disk : Fin diskCount) → Fin (words disk).length → ChartParameter retained (chart disk)}
    {observationStage modelStage : Nat}
    (initial : DependentVector (fun row => retained.Mixed (chart row) 0))
    (saved : DependentVector (fun disk => retained.DiskRimPreparation (chart disk)
      (closed.1.get disk) (programs disk) observationStage modelStage))
    (ordinaryValues : Fin sourceCount → PrimitiveValues 3)
    (capValues : (row : Fin capCount) → Fin (triangles row).length → PrimitiveValues 3)
    {ordinarySpan capSpan : Rational}
    (ordinarySpanPaid : ∀ face first last,
      coordinateLength (ordinaryValues face last - ordinaryValues face first) ≤ ordinarySpan)
    (capSpanPaid : ∀ row face first last,
      coordinateLength (capValues row face last - capValues row face first) ≤ capSpan)
    (ordinaryFloor : Rational) (capLoss : Fin capCount → Rational)
    (ordinaryPaid : ordinaryFloor ≤ sumFin (fun face => cornerEnergy (ordinaryValues face)))
    (capPaid : ∀ row, -capLoss row ≤ sumFin (fun face => cornerEnergy (capValues row face)))
    (positive : 0 < ordinaryFloor)
    (capsCovered : sumFin capLoss ≤ closedEnergyReserve ordinaryFloor)
    (disksCovered : sumFin (fun row => (saved.get row).signedEnergyLoss) ≤ closedEnergyReserve ordinaryFloor) :
    let diskValues := fun row face => (saved.get row).2.2.2.val face
    let values := closed.2.val.cornerValues (finite.cornerValues ordinaryValues capValues) diskValues
    let sample := CachedSample.build polygon.patch values
    let span := max ordinarySpan (max capSpan (retained.diskFamilySpanCeiling chart initial))
    let reserve := closedEnergyReserve ordinaryFloor
    let reservePositive := closedEnergyReserve_positive positive
    let requests := polygon.patch.prepareRelativeHandleRequests span reserve reserve reservePositive reservePositive
    ∀ {word : BoundaryWord.ClosedCutWord polygon.patch.cut.vertexLabels polygon.patch.cut.boundary}
      (normal : word.Normalization)
      (area : WordArea.CutBoundaryWord.AreaSample word.word sample.energyValues
        (sample.energyValues polygon.patch.cut.anchor))
      (evaluated : NormalFormArea normal.2.normal area.values)
      (contacts : BoundaryContactBank polygon.patch.cut word.pairing) (bank : ContactBank polygon.patch.assembly),
      bank.totalMismatch values ≤ min requests.1.sewing.tolerance requests.2.tolerance →
      (∀ index, (contacts.entries.get index).contact.mismatch values ≤ requests.2.tolerance) →
      ordinaryFloor / 2 < (2 * evaluated.area).im / 4 :=
  closedDiskEnergy_handles_half_of_row_reserves retained finite closed polygon initial saved
    ordinaryValues capValues ordinarySpanPaid capSpanPaid ordinaryFloor capLoss ordinaryPaid capPaid
    (fun row => (saved.get row).signedEnergyLoss) (fun row => (saved.get row).signedEnergy_lower)
    positive capsCovered disksCovered

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
