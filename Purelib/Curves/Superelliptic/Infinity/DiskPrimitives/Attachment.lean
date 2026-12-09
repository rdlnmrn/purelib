module

public import Purelib.Topology.Surface.DiskClosure
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.PathModel
import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive.CapContacts
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.NativeSources.Appended

/-! # The original installed disk model on a decoded signed closed source -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib.Data.Vector (DependentVector)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Topology.Polygon.Stokes (OrientedEdge Triangulation)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (DiskClosure)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceEdge)
open BoundaryGrid.ComponentPoint (ChartParameter)

variable {sheets : Nat} {curve : Curve sheets} {products : RootProducts curve}
  {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
  {start : Nat} {actual : ComponentCoordinates products} {retained : ReciprocalPreparation actual rows start}
  {original faceCount count : Nat} {surface : Triangulation original faceCount}
  {words : Fin count → List (OrientedEdge original)}

/-- The cell for a saved native disk occurrence integrates its original embedded source.

The original attached row, face and both ordered corners remain fixed.
The one prepared disk stage supplies the model and the corresponding
corner table, so this readback uses no new source lookup.
-/
public theorem closedDiskNative_pathIntegral (closed : DiskClosure surface words)
    (chart : Fin count → Fin products.components.components.length)
    (programs : (disk : Fin count) → Fin (words disk).length → ChartParameter retained (chart disk))
    (observationStage modelStage : Nat)
    (disks : DependentVector (fun disk => retained.DiskRimPreparation (chart disk)
      (closed.1.get disk) (programs disk) observationStage modelStage))
    (finite : Fin faceCount → PrimitiveValues 3)
    (row : Fin count) (edge : SourceEdge (closed.1.get row).1.length) :
    let diskValues := fun row face => (disks.get row).2.2.2.val face
    let values := FamilyPreparation.cornerValues closed.2.val finite diskValues
    ((disks.get row).sourcePathModel edge).integralSample =
      (closed.2.val.embedSource (.inr ⟨row, edge⟩)).increment values :=
  ((disks.get row).sourcePathModel_integral edge).trans
    (FamilyPreparation.cap_source_increment closed.2.val row finite
      (fun row face => (disks.get row).2.2.2.val face) edge).symm

/-- The original disk-side cell integrates its source occurrence in the installed closure.

The attachment's existing appended-source decoder retains the original
row, face and both ordered corners. The same installed disk table and
model use their original observation and model stages.
-/
public theorem closedDiskSource_pathIntegral (closed : DiskClosure surface words)
    (chart : Fin count → Fin products.components.components.length)
    (programs : (disk : Fin count) → Fin (words disk).length → ChartParameter retained (chart disk))
    (observationStage modelStage : Nat)
    (disks : DependentVector (fun disk => retained.DiskRimPreparation (chart disk)
      (closed.1.get disk) (programs disk) observationStage modelStage))
    (finite : Fin faceCount → PrimitiveValues 3)
    (edge : SourceEdge closed.2.val.attachment.triangles.length) (outside : faceCount ≤ edge.source.val) :
    let native := FamilyPreparation.readAppendedSource closed.2.val edge outside
    let values := FamilyPreparation.cornerValues closed.2.val finite (fun row face => (disks.get row).2.2.2.val face)
    ((disks.get native.val.1).sourcePathModel native.val.2).integralSample = edge.increment values := by
  intros native values
  have read := closedDiskNative_pathIntegral closed chart programs observationStage modelStage disks finite
    native.val.1 native.val.2
  have exactEdge := congrArg (fun edge : SourceEdge closed.2.val.attachment.triangles.length =>
    edge.increment values) native.property
  exact read.trans exactEdge

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
