module

public import Purelib.Topology.Surface.DiskClosure
public import Purelib.Topology.Surface.Boundary.BoundaryCaps.Disk.CornerValues
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive.CapContactPreimage
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts
import Purelib.Topology.Surface.Boundary.BoundaryCaps.Disk.CornerValues.Contacts
import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.FaceReadback
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Gaussian.Norm.Basic

/-! # Zero mismatch on both original signed sides of a retained disk contact -/

namespace Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure

open Purelib.Data
open Fin.Cyclic.Successor (cyclicSuccessor)
open Gaussian.Basic (Canonical)
open Purelib.Topology.Polygon.Stokes (OrientedEdge Triangulation)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceContact SourceEdge)

variable {original sourceCount count : Nat} {source : Triangulation original sourceCount}
  {word : Fin count → List (OrientedEdge original)}

set_option cleanup.letToHave false in
/-- Two signed sides from the same retained disk read exactly cancelling primitive increments.

The family decodes the original two bounded faces and preserves both
corner indices. The same centered rim bank supplies every reading on
that row of the retained closed attachment.
-/
public theorem appendedContact_mismatch_zero (closed : DiskClosure source word)
    (ordered : ∀ (row : Fin count) (index : Fin (word row).length), ((word row).get index).finish =
      ((word row).get (cyclicSuccessor ((Nat.zero_le index.val).trans_lt index.isLt) index)).start)
    (unique : ∀ row, Function.Injective (fun index : Fin (word row).length => ((word row).get index).start))
    (rim : (row : Fin count) → Data.Vector Canonical (word row).length)
    (finiteValues : Fin sourceCount → PrimitiveValues 3)
    (diskValues : (row : Fin count) → Fin (closed.1.get row).1.length → PrimitiveValues 3)
    (read : ∀ row face, diskValues row face = Disk.cornerValues (closed.1.get row) (rim row) face)
    (contact : SourceContact closed.2.val.attachment.indexed.triangulation.faces)
    (left : sourceCount ≤ contact.left.source.val) (right : sourceCount ≤ contact.right.source.val)
    (same : (closed.2.val.readAppendedSource contact.left left).val.1 =
      (closed.2.val.readAppendedSource contact.right right).val.1) :
    contact.mismatch (closed.2.val.cornerValues finiteValues diskValues) = 0 := by
  let family := closed.2.val
  let indexed := fun row => (closed.1.get row).2.val
  let actual := contact.onFaces family.attachment.indexed.triangulation_faces
  let row := (family.readAppendedSource actual.left left).val.1
  let native := (family.capContactPreimage indexed actual left right same).val
  let disk : Disk row (word row) := closed.1.get row
  let projected := native.onFaces (fun face => (disk.2.val.triangulation_faces face).symm)
  have transfer := family.capContactPreimage_mismatch indexed actual left right same finiteValues diskValues
  let orderedValues := Disk.cornerValues disk (rim row)
  have exactRead : native.mismatch (diskValues row) = projected.mismatch orderedValues := by
    unfold SourceContact.mismatch SourceEdge.increment
    change Gaussian.Norm.Basic.normSq
      ((diskValues row native.left.source native.left.last - diskValues row native.left.source native.left.first) +
        (diskValues row native.right.source native.right.last -
          diskValues row native.right.source native.right.first)) =
      Gaussian.Norm.Basic.normSq
        (orderedValues native.left.source native.left.last - orderedValues native.left.source native.left.first +
          (orderedValues native.right.source native.right.last - orderedValues native.right.source native.right.first))
    rw [read row native.left.source, read row native.right.source]
  exact transfer.trans (exactRead.trans
    (Disk.contact_mismatch_zero disk (ordered row) (unique row) (rim row) projected))

end Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure
