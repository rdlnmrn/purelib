module

public import Purelib.Topology.Surface.DiskClosure
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive.Bilinear

/-! # Paired primitive area of the original finite and infinity attachments -/

namespace Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure

open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Topology.Polygon.Stokes (OrientedEdge OrientedTriangle Triangulation)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment
open FamilyPreparation (pairedCornerArea)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)

variable {original target sourceCount capCount diskCount : Nat}
  {source : Triangulation original sourceCount} {vertex : Fin original → Fin target}
  {selected remaining : List (List (OrientedEdge original))}
  {triangles : Fin capCount → List (OrientedTriangle target)}
  {words : Fin diskCount → List (OrientedEdge target)}

/-- The full closed paired area is the original ordinary sum and both native chart sums.

Both corner tables are read through the original finite attachment and then
the same retained infinity disks. The sums preserve each ordered pair of
primitive corner readings at its original face.
-/
public theorem pairedCornerArea_sum
    (finite : FamilyPreparation source vertex selected remaining capCount triangles)
    (closed : DiskClosure finite.attachment.indexed.triangulation words)
    (ordinaryLeft ordinaryRight : Fin sourceCount → PrimitiveValues 3)
    (capLeft capRight : (row : Fin capCount) → Fin (triangles row).length → PrimitiveValues 3)
    (diskLeft diskRight : (row : Fin diskCount) → Fin (closed.1.get row).1.length → PrimitiveValues 3) :
    let finiteLeft := finite.cornerValues ordinaryLeft capLeft
    let finiteRight := finite.cornerValues ordinaryRight capRight
    let left := closed.2.val.cornerValues finiteLeft diskLeft
    let right := closed.2.val.cornerValues finiteRight diskRight
    sumFin (fun face => pairedCornerArea (left face) (right face)) =
      sumFin (fun face => pairedCornerArea (ordinaryLeft face) (ordinaryRight face)) +
        sumFin (fun row => sumFin (fun face => pairedCornerArea (capLeft row face) (capRight row face))) +
        sumFin (fun row => sumFin (fun face => pairedCornerArea (diskLeft row face) (diskRight row face))) := by
  intro finiteLeft finiteRight left right
  have finiteSum := finite.pairedCornerArea_sum_by_row ordinaryLeft ordinaryRight capLeft capRight
  have wholeSum := closed.2.val.pairedCornerArea_sum_by_row finiteLeft finiteRight diskLeft diskRight
  exact wholeSum.trans (congrArg (fun finiteArea =>
    finiteArea + sumFin (fun row => sumFin (fun face => pairedCornerArea (diskLeft row face) (diskRight row face))))
    finiteSum)

end Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure
