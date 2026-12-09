module

public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily
import Purelib.Data.Fin.Family

/-! # Directed side readback of an original attached cap face -/

public section

namespace Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment.FamilyPreparation

open Purelib.Data
open Purelib.Topology.Polygon

/-- Appended labels starting sides in every original cap also start sides in the attached family.

The supplied label-size table belongs to the appended vertex block. Its
bounded decoder selects the exact original row and label. The original
cap-face embedding carries that row's witnessed side into the attachment.
-/
theorem appended_start_occurs {original total sourceCount count : Nat}
    {source : Stokes.Triangulation original sourceCount}
    {selected remaining : List (List (Stokes.OrientedEdge original))}
    {triangles : Fin count → List (Stokes.OrientedTriangle (original + total))}
    (family : FamilyPreparation source (Fin.castAdd total) selected remaining count triangles)
    (indexed : (row : Fin count) → BoundaryCaps.Indexed (triangles row))
    (sizes : Nat → Nat) (totalRead : total = Fin.Family.total count sizes) (side : Fin 3)
    (rowStart : ∀ (row : Fin count) (offset : Fin (sizes row.val)),
      ∃ localFace : Fin (triangles row).length,
        (((indexed row).faces localFace).edge side).start =
          Fin.cast (congrArg (Nat.add original) totalRead.symm)
            (Fin.natAdd original (Fin.Family.encode count sizes ⟨row, offset⟩)))
    (entry : Fin total) :
    ∃ face : Fin family.attachment.triangles.length,
      ((family.attachment.indexed.triangulation.faces face).edge side).start =
        Fin.natAdd original entry := by
  let code := Fin.cast totalRead entry
  let coordinate := Fin.Family.decode count sizes code
  have codeRead := Fin.Family.encode_decode count sizes code
  let label := Fin.cast (congrArg (Nat.add original) totalRead.symm)
    (Fin.natAdd original (Fin.Family.encode count sizes coordinate))
  have labelRead : label = Fin.natAdd original entry :=
    Fin.ext (congrArg (fun value : Fin (Fin.Family.total count sizes) => original + value.val) codeRead)
  obtain ⟨localFace, rowRead⟩ := rowStart coordinate.1 coordinate.2
  let encoded := Fin.cast (family.size_eq coordinate.1).symm localFace
  let face := capIndex sourceCount count family coordinate.1 encoded
  have restored : Fin.cast (family.size_eq coordinate.1) encoded = localFace := Fin.ext rfl
  have faceRead := (family.attachment.indexed.triangulation_faces face).trans
    ((cap_face sourceCount count family indexed coordinate.1 encoded).trans
      (congrArg (indexed coordinate.1).faces restored))
  exact ⟨face, (congrArg (fun triangle => (triangle.edge side).start) faceRead).trans (rowRead.trans labelRead)⟩

end Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment.FamilyPreparation

end
