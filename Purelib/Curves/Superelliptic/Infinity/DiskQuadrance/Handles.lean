module

public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.PathModel

import Purelib.Curves.Superelliptic.Infinity.DiskQuadrance
public import Purelib.Curves.Superelliptic.Infinity.CapRim.Movement.Readings
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Energy.Ceiling
import Purelib.Curves.Superelliptic.Infinity.DiskQuadrance.Rows
import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Energy.CutRelative.Reserve
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive.Energy
public import Purelib.Topology.Surface.Boundary.NormalFormArea
public import Purelib.Topology.Surface.Cut.BoundaryWord.Closed.Normalization
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Span.Family
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples.ClosedWord.Requests
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Energy.Cut.Reserve

/-! # Relative handle energy from the original disk quadrance reserve -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments

open Purelib.Geometry.Rational (Box)
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open BranchGrid (LiftedMeshes)
open BranchGrid.Framed (ChartDomains)
open BranchGrid.LiftedMeshes.VertexPreparation (Collars)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps (rowTriangles)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps (FrameAttachment)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement

open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)

open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational.Affine.Segment.ForwardDirection (coordinateLength)
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Topology.Surface.Boundary (NormalFormArea)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment.FamilyPreparation (cornerEnergy)
open Purelib.Topology.Surface.Boundary.BoundaryContactSources (BoundaryContactBank)
open Purelib.Topology.Surface.Cut
open Purelib.Topology.Surface.Sewing (SewingForest)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Topology.Surface.Sewing.SewingConnected.SewingForest (SinglePolygon)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (ContactBank)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples (CachedSample)

variable {sheets : Nat} {curve : Curve sheets} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree}

variable {products : RootProducts curve} {charts : ComponentCoordinates products}
  {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start} {movementStart : Nat}
  {grid : BoundaryGrid retained neighborhoods higher movementStart}

variable {source : BranchGrid neighborhoods higher} {domains : ChartDomains source}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {collarStart : Nat} {collarRequest : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {collars : Collars (domains := domains) realized collarStart collarRequest squareAt}
  {fine : collars.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps collars fine fineRealized} {attached : FrameAttachment fineRealized caps}

set_option cleanup.letToHave false in
/-- The original finite and infinity payments leave half the ordinary floor below the relative handle energy.

The actual installed disk bank uses the paid chord maximum and the orientation
of each saved face. The complete cut uses the same ordered primitive corners,
original native spans and both relative contact payments.
-/
@[expose] public def CappedDiskQuadranceHandleBound : Prop :=
  ∀ (sameOrdinary :
    (⟨⟨grid.source, grid.framed⟩, grid.meshes, grid.realized⟩ : OrdinaryRealization neighborhoods higher) =
      ⟨⟨source, domains.val⟩, prepared, realized⟩)
    (intervals : List Subdivision.ParameterEdge)
    (intervalsRead : intervals = Subdivision.dyadicEdges fine.1 .first .last)
    (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (chart : Fin perimeter.decomposition.components.length → Fin products.components.components.length)
    (rim : (disk : Fin perimeter.decomposition.components.length) →
      (position : Fin (perimeter.componentWordAt disk).length) →
      CappedRimParameters retained perimeter disk position (chart disk))
    (observationStage modelStage depth : Nat) (_enough : depth ≤ fine.1)
    (maximum : Rational) (_nonnegative : 0 ≤ maximum)
    (_width : quarterRadius ((1024 : Rational) ^ 2) depth ≤ (maximum / 2) ^ 2)
    (_tail : quarterRadius 1 depth ≤ maximum / 2)
    {forest : SewingForest closed.2.val.attachment.indexed.triangulation.faces}
    (polygon : SinglePolygon forest)
    (initial : DependentVector (fun row => retained.Mixed (chart row) 0))
    (ordinaryValues : Fin attached.1.val.assembly.count → PrimitiveValues 3)
    (capValues : (row : Fin caps.counts.count) → Fin (rowTriangles fineRealized caps row).length → PrimitiveValues 3)
    {ordinarySpan capSpan : Rational}
    (_ordinarySpanPaid : ∀ face first last,
      coordinateLength (ordinaryValues face last - ordinaryValues face first) ≤ ordinarySpan)
    (_capSpanPaid : ∀ row face first last,
      coordinateLength (capValues row face last - capValues row face first) ≤ capSpan)
    (ordinaryFloor : Rational) (capLoss : Fin caps.counts.count → Rational)
    (_ordinaryPaid : ordinaryFloor ≤ sumFin (fun face => cornerEnergy (ordinaryValues face)))
    (_capPaid : ∀ row, -capLoss row ≤ sumFin (fun face => cornerEnergy (capValues row face)))
    (positive : 0 < ordinaryFloor)
    (_capsCovered : sumFin capLoss ≤ closedEnergyReserve ordinaryFloor)
    (_strict : 2 * retained.stagePrimitiveCeiling modelStage * maximum * ((sheets : Rational) * 1024 + 1) <
      closedEnergyReserve ordinaryFloor),
    let finite := attached.1.val.family
    let saved := (prepareCappedDiskPrimitiveBank charts retained perimeter closed chart rim
      observationStage modelStage).val
    let programs : RimObservationPrograms perimeter := fun disk position =>
      ((rim disk position).2.2.2.1.val, (rim disk position).2.2.2.2.val)
    let spatial := fun (disk : Fin perimeter.decomposition.components.length)
      (position : Fin (perimeter.componentWordAt disk).length) =>
      componentRimSpatialCharge sameOrdinary intervals intervalsRead
        perimeter (perimeter.decomposition.components.get disk) position
    let diskValues := fun row face => (saved.get row).2.2.2.val face
    let values := closed.2.val.cornerValues (finite.cornerValues ordinaryValues capValues) diskValues
    let sample := CachedSample.build polygon.patch values
    let span := max ordinarySpan (max capSpan (retained.diskFamilySpanCeiling chart initial))
    let reserve := closedEnergyReserve ordinaryFloor
    let reservePositive := closedEnergyReserve_positive positive
    let requests := polygon.patch.prepareRelativeHandleRequests span reserve reserve reservePositive reservePositive
    CappedRimMovementAt perimeter programs spatial (rimTailAllowance (attached := attached)) observationStage →
    (∀ row (face : Fin (closed.1.get row).1.length), 0 ≤ coordinateTriangleArea
      ((saved.get row).cornerPoint face 0) ((saved.get row).cornerPoint face 1) ((saved.get row).cornerPoint face 2)) →
    ∀ {word : BoundaryWord.ClosedCutWord polygon.patch.cut.vertexLabels polygon.patch.cut.boundary}
      (normal : word.Normalization)
      (area : WordArea.CutBoundaryWord.AreaSample word.word sample.energyValues
        (sample.energyValues polygon.patch.cut.anchor))
      (evaluated : NormalFormArea normal.2.normal area.values)
      (contacts : BoundaryContactBank polygon.patch.cut word.pairing) (bank : ContactBank polygon.patch.assembly),
      bank.totalMismatch values ≤ min requests.1.sewing.tolerance requests.2.tolerance →
      (∀ index, (contacts.entries.get index).contact.mismatch values ≤ requests.2.tolerance) →
      ordinaryFloor / 2 < (2 * evaluated.area).im / 4

set_option cleanup.letToHave false in
/-- Pay the relative handle energy from the original installed disk quadrance reserve. -/
public theorem prepareCappedDiskPrimitiveBank_handles_half_of_quadrance :
    CappedDiskQuadranceHandleBound (grid := grid) (attached := attached) := by
  intro sameOrdinary intervals intervalsRead perimeter closed chart rim observationStage modelStage depth enough
    maximum nonnegative width tail forest polygon initial ordinaryValues capValues ordinarySpan capSpan
    ordinarySpanPaid capSpanPaid ordinaryFloor capLoss ordinaryPaid capPaid positive capsCovered strict
    finite saved programs spatial diskValues values sample span reserve reservePositive requests move oriented
    word normal area evaluated contacts bank paid matched
  let diskLoss := fun disk => (saved.get disk).quadranceEnergyLoss
  have disksCovered : sumFin diskLoss ≤ reserve :=
    (prepareCappedDiskPrimitiveBank_quadranceEnergyLoss_lt (grid := grid) (attached := attached)
      sameOrdinary intervals intervalsRead perimeter closed chart rim observationStage modelStage depth enough
      maximum reserve nonnegative width tail strict move).le
  have diskPaid (disk : Fin perimeter.decomposition.components.length) :
      -diskLoss disk ≤ (saved.get disk).signedEnergy :=
    installedDisk_signedEnergy_lower_of_quadrance (retained := retained) (attached := attached)
      perimeter closed disk (chart disk) (fun position => (rim disk position).2.2.2.1)
      observationStage modelStage (saved.get disk) (oriented disk)
  exact closedDiskEnergy_handles_half_of_row_reserves retained finite closed polygon initial saved
    ordinaryValues capValues ordinarySpanPaid capSpanPaid ordinaryFloor capLoss ordinaryPaid capPaid
    diskLoss diskPaid positive capsCovered disksCovered (word := word) normal area evaluated contacts bank paid matched

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
