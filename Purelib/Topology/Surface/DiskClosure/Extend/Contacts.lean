module

public import Purelib.Topology.Surface.DiskClosure.Extend
import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.SourceEdges.Contact
import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.FaceReadback
import Purelib.Data.Fin.Cyclic.Successor

/-! # Read back a contact of two original finite faces in a disk closure -/

namespace Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure

open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Topology.Polygon.Stokes (OrientedEdge Triangulation)
open Purelib.Topology.Surface.Sewing
open SewnPrimitiveContacts (SourceContact)
open PrimitiveSewing (PrimitiveValues)

variable {original sourceCount count : Nat} {source : Triangulation original sourceCount}
  {word : Fin count → List (OrientedEdge original)}

/-- Recover the same two original ordered finite edges from an arbitrary closed contact.

The exact finite prefix map reflects their opposition. The recovered
face indices and corner order are those of the original finite attachment.
-/
public def finiteContactPreimage (closed : DiskClosure source word)
    (contact : SourceContact closed.2.val.attachment.indexed.triangulation.faces)
    (left : contact.left.source.val < sourceCount) (right : contact.right.source.val < sourceCount) :
    SourceContact source.faces :=
  let vertex : Fin original → Fin (original + count) := Fin.castAdd count
  let injective : Function.Injective vertex := fun _ _ equal =>
    Fin.ext (congrArg (fun label : Fin (original + count) => label.val) equal)
  (closed.2.val.ordinaryContactPreimage
    (fun component => (closed.1.get component).2.val) injective
    (contact.onFaces closed.2.val.attachment.indexed.triangulation_faces) left right).val

/-- The recovered finite sides keep the consecutive corner orders of the given closed contact. -/
public theorem finiteContactPreimage_cyclic (closed : DiskClosure source word)
    (contact : SourceContact closed.2.val.attachment.indexed.triangulation.faces)
    (left : contact.left.source.val < sourceCount) (right : contact.right.source.val < sourceCount)
    (first : contact.left.last = cyclicSuccessor (by decide) contact.left.first)
    (last : contact.right.last = cyclicSuccessor (by decide) contact.right.first) :
    let native := closed.finiteContactPreimage contact left right
    native.left.last = cyclicSuccessor (by decide) native.left.first ∧
      native.right.last = cyclicSuccessor (by decide) native.right.first :=
  closed.2.val.ordinaryContactPreimage_cyclic
    (fun component => (closed.1.get component).2.val)
    (fun _ _ equal => Fin.ext (congrArg (fun label : Fin (original + count) => label.val) equal))
    (contact.onFaces closed.2.val.attachment.indexed.triangulation_faces) left right first last

/-- The original finite table gives the same mismatch for both sides of the closed contact. -/
public theorem finiteContactPreimage_mismatch (closed : DiskClosure source word)
    (contact : SourceContact closed.2.val.attachment.indexed.triangulation.faces)
    (left : contact.left.source.val < sourceCount) (right : contact.right.source.val < sourceCount)
    (finiteValues : Fin sourceCount → PrimitiveValues 3)
    (diskValues : (component : Fin count) → Fin (closed.1.get component).1.length → PrimitiveValues 3) :
    contact.mismatch (closed.2.val.cornerValues finiteValues diskValues) =
      (closed.finiteContactPreimage contact left right).mismatch finiteValues := by
  let vertex : Fin original → Fin (original + count) := Fin.castAdd count
  have injective : Function.Injective vertex := fun _ _ equal =>
    Fin.ext (congrArg (fun label : Fin (original + count) => label.val) equal)
  exact closed.2.val.ordinaryContactPreimage_mismatch
    (fun component => (closed.1.get component).2.val) injective
    (contact.onFaces closed.2.val.attachment.indexed.triangulation_faces) left right
    finiteValues _ (closed.2.val.cornerValues_ordinary finiteValues diskValues)

end Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure
