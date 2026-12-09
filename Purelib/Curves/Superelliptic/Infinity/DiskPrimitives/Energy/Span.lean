module

public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Span.Family
import Purelib.Topology.Surface.DiskClosure.Primitive.Span
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # Fixed magnitudes of the original closed disk sample and its local faces -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic (pow_le_pow_direct)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational.Affine.Segment.ForwardDirection
  (coordinateLength coordinateLength_nonnegative normSq_le_coordinateLength_sq)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Topology.Polygon.Stokes (OrientedEdge OrientedTriangle Triangulation)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (DiskClosure)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples (CachedSample)
open Purelib.Topology.Surface.Sewing.SewingTree (SewnPatch)
open BoundaryGrid.ComponentPoint (ChartParameter)

variable {sheets : Nat} {curve : Curve sheets} {products : RootProducts curve}
  {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
  {start : Nat} {actual : ComponentCoordinates products}
  {original target sourceCount capCount diskCount : Nat}
  {source : Triangulation original sourceCount} {vertex : Fin original → Fin target}
  {selected remaining : List (List (OrientedEdge original))}
  {triangles : Fin capCount → List (OrientedTriangle target)}
  {words : Fin diskCount → List (OrientedEdge target)}

set_option cleanup.letToHave false in
/-- The fixed original native spans pay both magnitude bounds of the actual cached closed sample.

The finite and reciprocal attachments read their original corner tables.
The fixed initial model vector supplies every disk bound independently of
both later stages. The anchor and face count belong to the same cut patch.
-/
public theorem closedDiskSample_magnitudes_le (retained : ReciprocalPreparation actual rows start)
    (finite : FamilyPreparation source vertex selected remaining capCount triangles)
    (closed : DiskClosure finite.attachment.indexed.triangulation words)
    (patch : SewnPatch closed.2.val.attachment.indexed.triangulation.faces)
    (chart : Fin diskCount → Fin products.components.components.length)
    {programs : (row : Fin diskCount) → Fin (words row).length → ChartParameter retained (chart row)}
    {observationStage modelStage : Nat}
    (initial : DependentVector (fun row => retained.Mixed (chart row) 0))
    (saved : DependentVector (fun row =>
      retained.DiskRimPreparation (chart row) (closed.1.get row) (programs row) observationStage modelStage))
    (ordinary : Fin sourceCount → PrimitiveValues 3)
    (caps : (row : Fin capCount) → Fin (triangles row).length → PrimitiveValues 3)
    {ordinarySpan capSpan : Rational}
    (ordinaryPaid : ∀ face first last, coordinateLength (ordinary face last - ordinary face first) ≤ ordinarySpan)
    (capPaid : ∀ row face first last, coordinateLength (caps row face last - caps row face first) ≤ capSpan) :
    let disks := fun row face => (saved.get row).2.2.2.val face
    let values := closed.2.val.cornerValues (finite.cornerValues ordinary caps) disks
    let span := max ordinarySpan (max capSpan (retained.diskFamilySpanCeiling chart initial))
    let sample := CachedSample.build patch values
    (∀ face index, normSq (values face index - values face 0) ≤ span ^ 2) ∧
      (∀ index, normSq (sample.sewn.values index - sample.sewn.values patch.cut.anchor) ≤
        ((patch.faceIndices.length : Rational) * span) ^ 2) := by
  intro disks values span sample
  have diskPaid := retained.diskFamily_corner_span_le closed chart initial saved
  have localSpan := closed.cornerValues_span_le finite ordinary caps disks ordinaryPaid capPaid diskPaid
  refine ⟨fun face index => ?_, closed.sample_relative_normSq_le finite patch ordinary caps disks
    ordinaryPaid capPaid diskPaid⟩
  let displacement := values face index - values face 0
  exact (normSq_le_coordinateLength_sq displacement).trans
    (pow_le_pow_direct (coordinateLength_nonnegative displacement) (localSpan face 0 index) 2)

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
