module

public import Purelib.Topology.Surface.DiskClosure.Rim.Contacts
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive.CapContacts
import Purelib.Data.Gaussian.Basic

/-! # Primitive mismatch at the two signed sources of a disk rim -/

namespace Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Topology.Polygon.Stokes (OrientedEdge Triangulation)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceContact SourceEdge)

variable {original sourceCount count : Nat} {source : Triangulation original sourceCount}
  {word : Fin count → List (OrientedEdge original)}

/-- Read the original finite and disk increments at an embedded rim pairing.

Both tables are retained arguments. The finite side keeps its ordered
corners, and the disk contributes the directed difference from corner
one to corner two of the face at the original word position.
-/
public theorem rimContact_mismatch (closed : DiskClosure source word)
    (finiteValues : Fin sourceCount → PrimitiveValues 3)
    (diskValues : (row : Fin count) → Fin (closed.1.get row).1.length → PrimitiveValues 3)
    (contact : SourceContact closed.2.val.attachment.indexed.triangulation.faces)
    (finite : SourceEdge closed.2.val.attachment.triangles.length) (row : Fin count) (position : Fin (word row).length)
    (order :
      (contact.left = finite ∧ contact.right = closed.rimSource row position) ∨
      (contact.right = finite ∧ contact.left = closed.rimSource row position)) :
    let corners := diskValues row (Fin.cast (closed.1.get row).word_length.symm position)
    contact.mismatch (closed.2.val.cornerValues finiteValues diskValues) =
      normSq ((corners 2 - corners 1) + finite.increment (closed.2.val.cornerValues finiteValues diskValues)) := by
  intro corners
  let family := closed.2.val
  let values := family.cornerValues finiteValues diskValues
  let face := Fin.cast (closed.1.get row).word_length.symm position
  let signed : SourceEdge (closed.1.get row).1.length := ⟨face, 1, 2⟩
  have diskRead : (closed.rimSource row position).increment values = corners 2 - corners 1 :=
    family.cap_source_increment row finiteValues diskValues signed
  change normSq (contact.left.increment values + contact.right.increment values) = _
  exact order.elim
    (fun read => congrArg normSq
      ((congrArg₂ (fun a b : Canonical => a + b)
        (congrArg (fun edge => edge.increment values) read.1)
        ((congrArg (fun edge => edge.increment values) read.2).trans diskRead)).trans
          (add_comm (finite.increment values) (corners 2 - corners 1))))
    (fun read => congrArg normSq
      (congrArg₂ (fun a b : Canonical => a + b)
        ((congrArg (fun edge => edge.increment values) read.2).trans diskRead)
        (congrArg (fun edge => edge.increment values) read.1)))

end Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure
