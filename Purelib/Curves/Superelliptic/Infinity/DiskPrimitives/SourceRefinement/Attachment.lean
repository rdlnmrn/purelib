module

public import Purelib.Topology.Surface.DiskClosure
import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive.CapContacts
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.SourceRefinement

/-! # Original closed-assembly samples of a moving disk source -/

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

/-- Every coherent disk stage reads the exact signed increment of its installed closed source.

The original indexed disk stage supplies both the model and the common
corner table. The attachment retains the row, face and both ordered
corners in its original embedding.
-/
public theorem closedDiskNative_refinement_sample (closed : DiskClosure surface words)
    (chart : Fin count → Fin products.components.components.length)
    (programs : (disk : Fin count) → Fin (words disk).length → ChartParameter retained (chart disk))
    {observationClock modelClock : Nat → Nat}
    (observationFloor : ∀ stage, stage ≤ observationClock stage)
    (modelFloor : ∀ stage, stage ≤ modelClock stage)
    (observationOrdered : ∀ {earlier later}, earlier ≤ later → observationClock earlier ≤ observationClock later)
    (disks : (stage : Nat) → DependentVector (fun disk => retained.DiskRimPreparation (chart disk)
      (closed.1.get disk) (programs disk) (observationClock stage) (modelClock stage)))
    (finite : Nat → Fin faceCount → PrimitiveValues 3)
    (row : Fin count) (zero : retained.Mixed (chart row) 0)
    (edge : SourceEdge (closed.1.get row).1.length) (stage : Nat) :
    let diskValues := fun disk face => ((disks stage).get disk).2.2.2.val face
    let values := FamilyPreparation.cornerValues closed.2.val (finite stage) diskValues
    let source := DiskRimPreparation.prepareMovingSourceRefinement zero observationFloor modelFloor
      observationOrdered (fun stage => (disks stage).get row) edge
    (source.model stage).integralSample =
      (closed.2.val.embedSource (.inr ⟨row, edge⟩)).increment values :=
  (DiskRimPreparation.prepareMovingSourceRefinement_sample
    zero observationFloor modelFloor observationOrdered (fun stage => (disks stage).get row) edge stage).trans
    (FamilyPreparation.cap_source_increment closed.2.val row (finite stage)
      (fun disk face => ((disks stage).get disk).2.2.2.val face) edge).symm

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
