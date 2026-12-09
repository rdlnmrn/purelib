module

public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive
public import Purelib.Algebra.FiniteSum.Fin
import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.FaceSum

/-! # Paired primitive areas in the original attached face order -/

namespace Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment.FamilyPreparation

open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Topology.Polygon
open Stokes (PrimitivePoint triangleWedgeArea)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)

/-- The paired wedge of the three original left and right primitive corners. -/
@[expose] public def pairedCornerArea (left right : PrimitiveValues 3) : Canonical :=
  let pair (index : Fin 3) : PrimitivePoint := ⟨left index, right index⟩
  triangleWedgeArea (pair 0) (pair 1) (pair 2)

variable {original target sourceCount count : Nat}
  {source : Stokes.Triangulation original sourceCount} {vertex : Fin original → Fin target}
  {selected remaining : List (List (Stokes.OrientedEdge original))}
  {triangles : Fin count → List (Stokes.OrientedTriangle target)}
  (family : FamilyPreparation source vertex selected remaining count triangles)

/-- The paired area of the full attached tables includes the original prefix and each native face once.

Both left and right tables select their three ordered corners through the
same original family decoder. The two finite sums retain every native row.
-/
public theorem pairedCornerArea_sum_by_row
    (ordinaryLeft ordinaryRight : Fin sourceCount → PrimitiveValues 3)
    (capsLeft capsRight : (row : Fin count) → Fin (triangles row).length → PrimitiveValues 3) :
    sumFin (fun index => pairedCornerArea (family.cornerValues ordinaryLeft capsLeft index)
        (family.cornerValues ordinaryRight capsRight index)) =
      sumFin (fun index => pairedCornerArea (ordinaryLeft index) (ordinaryRight index)) +
        sumFin (fun row => sumFin (fun face => pairedCornerArea (capsLeft row face) (capsRight row face))) :=
  family.sum_faces_by_row _ _ _
    (fun index => congrArg₂ pairedCornerArea (family.cornerValues_ordinary ordinaryLeft capsLeft index)
      (family.cornerValues_ordinary ordinaryRight capsRight index))
    (fun row face => congrArg₂ pairedCornerArea (family.cornerValues_cap ordinaryLeft capsLeft row face)
      (family.cornerValues_cap ordinaryRight capsRight row face))

end Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment.FamilyPreparation
