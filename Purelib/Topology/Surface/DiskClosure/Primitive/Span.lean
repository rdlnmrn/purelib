module

public import Purelib.Topology.Surface.DiskClosure.Primitive
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples.Span
import Purelib.Data.Rat.Fraction.Order.Basic

/-! # Relative spans on the original finite and disk attachments -/

namespace Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure

open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational.Affine.Segment.ForwardDirection (coordinateLength)
open Purelib.Topology.Polygon.Stokes (OrientedEdge OrientedTriangle Triangulation)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples (CachedSample)
open Purelib.Topology.Surface.Sewing.SewingTree (SewnPatch)

variable {original target sourceCount capCount diskCount : Nat}
  {source : Triangulation original sourceCount} {vertex : Fin original → Fin target}
  {selected remaining : List (List (OrientedEdge original))}
  {triangles : Fin capCount → List (OrientedTriangle target)}
  {words : Fin diskCount → List (OrientedEdge target)}

/-- The original complete corner bank inherits the spans of its three native tables.

Both attachments select their original face, and the original two corner
indices remain on the same selected primitive vector.
-/
public theorem cornerValues_span_le
    (finite : FamilyPreparation source vertex selected remaining capCount triangles)
    (closed : DiskClosure finite.attachment.indexed.triangulation words)
    (ordinary : Fin sourceCount → PrimitiveValues 3)
    (caps : (row : Fin capCount) → Fin (triangles row).length → PrimitiveValues 3)
    (disks : (row : Fin diskCount) → Fin (closed.1.get row).1.length → PrimitiveValues 3)
    {ordinarySpan capSpan diskSpan : Rational}
    (ordinaryPaid : ∀ face first last, coordinateLength (ordinary face last - ordinary face first) ≤ ordinarySpan)
    (capPaid : ∀ row face first last, coordinateLength (caps row face last - caps row face first) ≤ capSpan)
    (diskPaid : ∀ row face first last, coordinateLength (disks row face last - disks row face first) ≤ diskSpan)
    (face : Fin closed.2.val.attachment.triangles.length) (first last : Fin 3) :
    let values := closed.2.val.cornerValues (finite.cornerValues ordinary caps) disks
    coordinateLength (values face last - values face first) ≤ max ordinarySpan (max capSpan diskSpan) := by
  let span := max ordinarySpan (max capSpan diskSpan)
  let property (values : PrimitiveValues 3) := ∀ first last, coordinateLength (values last - values first) ≤ span
  have ordinaryBound : ordinarySpan ≤ span := Basic.le_max_left _ _
  have capBound : capSpan ≤ span := (Basic.le_max_left _ _).trans (Basic.le_max_right _ _)
  have diskBound : diskSpan ≤ span := (Basic.le_max_right _ _).trans (Basic.le_max_right _ _)
  have finitePaid (face) : property (finite.cornerValues ordinary caps face) :=
    finite.cornerValues_of_native ordinary caps property
      (fun face first last => (ordinaryPaid face first last).trans ordinaryBound)
      (fun row face first last => (capPaid row face first last).trans capBound) face
  exact closed.2.val.cornerValues_of_native (finite.cornerValues ordinary caps) disks property finitePaid
    (fun row face first last => (diskPaid row face first last).trans diskBound) face first last

set_option cleanup.letToHave false in
/-- The actual closed-cut sample has an anchor-relative magnitude determined by the three native spans.

The exact face count and the original assembly determine the magnitude.
The primitive readings and the cut anchor remain those of the same sample.
-/
public theorem sample_relative_normSq_le
    (finite : FamilyPreparation source vertex selected remaining capCount triangles)
    (closed : DiskClosure finite.attachment.indexed.triangulation words)
    (patch : SewnPatch closed.2.val.attachment.indexed.triangulation.faces)
    (ordinary : Fin sourceCount → PrimitiveValues 3)
    (caps : (row : Fin capCount) → Fin (triangles row).length → PrimitiveValues 3)
    (disks : (row : Fin diskCount) → Fin (closed.1.get row).1.length → PrimitiveValues 3)
    {ordinarySpan capSpan diskSpan : Rational}
    (ordinaryPaid : ∀ face first last, coordinateLength (ordinary face last - ordinary face first) ≤ ordinarySpan)
    (capPaid : ∀ row face first last, coordinateLength (caps row face last - caps row face first) ≤ capSpan)
    (diskPaid : ∀ row face first last, coordinateLength (disks row face last - disks row face first) ≤ diskSpan)
    (vertex : Fin patch.cut.count) :
    let values := closed.2.val.cornerValues (finite.cornerValues ordinary caps) disks
    let sample := CachedSample.build patch values
    normSq (sample.sewn.values vertex - sample.sewn.values patch.cut.anchor) ≤
      ((patch.faceIndices.length : Rational) * max ordinarySpan (max capSpan diskSpan)) ^ 2 :=
  CachedSample.build_relative_normSq_le
    (closed.cornerValues_span_le finite ordinary caps disks ordinaryPaid capPaid diskPaid) vertex

end Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure
