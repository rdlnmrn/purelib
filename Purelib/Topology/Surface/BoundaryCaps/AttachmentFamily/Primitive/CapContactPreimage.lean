module

public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.NativeSources.Appended
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive.CapContacts
import Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces
import Purelib.Data.Gaussian.Norm.Basic

/-! # Recover the two original signed sides of one attached cap contact -/

namespace Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment.FamilyPreparation

open Purelib.Data
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open SewnPrimitiveContacts (SourceContact SourceEdge)
open SewnPrimitiveFaces (corner)
open PrimitiveSewing (PrimitiveValues)
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)

variable {original target sourceCount count : Nat}
  {source : Stokes.Triangulation original sourceCount} {vertex : Fin original → Fin target}
  {selected remaining : List (List (Stokes.OrientedEdge original))}
  {triangles : Fin count → List (Stokes.OrientedTriangle target)}
  (family : FamilyPreparation source vertex selected remaining count triangles)
  (indexed : (row : Fin count) → BoundaryCaps.Indexed (triangles row))

/-- A row equality retags the same original signed source in the dependent cap table. -/
private theorem retag_source (first last : Fin count) (same : first = last)
    (edge : SourceEdge (triangles last).length) :
    (⟨first, Eq.mpr (congrArg (fun row => SourceEdge (triangles row).length) same) edge⟩ :
      (row : Fin count) × SourceEdge (triangles row).length) = ⟨last, edge⟩ := by
  cases same
  rfl

/-- The two supplied included edges are opposite on the original indexed cap. -/
private theorem sameCap_opposite (actual : SourceContact family.attachment.indexed.faces)
    (row : Fin count) (left right : SourceEdge (triangles row).length)
    (first : family.embedSource (.inr ⟨row, left⟩) = actual.left)
    (last : family.embedSource (.inr ⟨row, right⟩) = actual.right) :
    right.project (indexed row).faces = (left.project (indexed row).faces).reverse := by
  let read (edge : SourceEdge (triangles row).length) :=
    congrArg (fun triangle => (⟨corner triangle edge.first, corner triangle edge.last⟩ : Stokes.OrientedEdge target))
      ((indexed row).triangulation_faces edge.source)
  have opposite := family.projectNative_contact indexed actual (.inr ⟨row, left⟩) (.inr ⟨row, right⟩)
    first last
  exact (read right).symm.trans (opposite.trans (congrArg Stokes.OrientedEdge.reverse (read left)))

set_option cleanup.letToHave false in
/-- Recover the exact original cap contact when both attached sides belong to that cap.

The existing source decoder provides each original bounded face and
ordered corner pair. The supplied equality identifies their retained row,
and including either recovered side recovers the corresponding input.
-/
public def capContactPreimage (actual : SourceContact family.attachment.indexed.faces)
    (leftAppended : sourceCount ≤ actual.left.source.val)
    (rightAppended : sourceCount ≤ actual.right.source.val)
    (sameRow : (family.readAppendedSource actual.left leftAppended).val.1 =
      (family.readAppendedSource actual.right rightAppended).val.1) :
    let row := (family.readAppendedSource actual.left leftAppended).val.1
    {native : SourceContact (indexed row).faces //
      family.embedSource (.inr ⟨row, native.left⟩) = actual.left ∧
        family.embedSource (.inr ⟨row, native.right⟩) = actual.right} := by
  let left := family.readAppendedSource actual.left leftAppended
  let right := family.readAppendedSource actual.right rightAppended
  let keep := Eq.mpr (congrArg (fun row => SourceEdge (triangles row).length) sameRow) right.val.2
  have retagged := retag_source left.val.1 right.val.1 sameRow right.val.2
  have last : family.embedSource (.inr ⟨left.val.1, keep⟩) = actual.right :=
    (congrArg (fun side => family.embedSource (.inr side)) retagged).trans right.property
  exact ⟨⟨left.val.2, keep, sameCap_opposite family indexed actual left.val.1 left.val.2 keep left.property last⟩,
    left.property, last⟩

/-- Both sides retain the cyclic order of the positive attached corners. -/
public theorem capContactPreimage_cyclic (actual : SourceContact family.attachment.indexed.faces)
    (leftAppended : sourceCount ≤ actual.left.source.val)
    (rightAppended : sourceCount ≤ actual.right.source.val)
    (sameRow : (family.readAppendedSource actual.left leftAppended).val.1 =
      (family.readAppendedSource actual.right rightAppended).val.1)
    (order : actual.left.last = cyclicSuccessor (by decide) actual.left.first ∧
      actual.right.last = cyclicSuccessor (by decide) actual.right.first) :
    let native := (family.capContactPreimage indexed actual leftAppended rightAppended sameRow).val
    native.left.last = cyclicSuccessor (by decide) native.left.first ∧
      native.right.last = cyclicSuccessor (by decide) native.right.first := by
  let native := family.capContactPreimage indexed actual leftAppended rightAppended sameRow
  let cyclic (edge : SourceEdge family.attachment.triangles.length) :=
    edge.last = cyclicSuccessor (by decide) edge.first
  exact ⟨Eq.mpr (congrArg cyclic native.property.1) order.1,
    Eq.mpr (congrArg cyclic native.property.2) order.2⟩

/-- The attached mismatch reads the same two increments in the recovered original cap row. -/
public theorem capContactPreimage_mismatch (actual : SourceContact family.attachment.indexed.faces)
    (leftAppended : sourceCount ≤ actual.left.source.val)
    (rightAppended : sourceCount ≤ actual.right.source.val)
    (sameRow : (family.readAppendedSource actual.left leftAppended).val.1 =
      (family.readAppendedSource actual.right rightAppended).val.1)
    (ordinary : Fin sourceCount → PrimitiveValues 3)
    (caps : (row : Fin count) → Fin (triangles row).length → PrimitiveValues 3) :
    let row := (family.readAppendedSource actual.left leftAppended).val.1
    let native := (family.capContactPreimage indexed actual leftAppended rightAppended sameRow).val
    actual.mismatch (family.cornerValues ordinary caps) = native.mismatch (caps row) := by
  let row := (family.readAppendedSource actual.left leftAppended).val.1
  let native := family.capContactPreimage indexed actual leftAppended rightAppended sameRow
  let values := family.cornerValues ordinary caps
  let increment (edge : SourceEdge family.attachment.triangles.length) := edge.increment values
  have first := (congrArg increment native.property.1).symm.trans
    (family.cap_source_increment row ordinary caps native.val.left)
  have last := (congrArg increment native.property.2).symm.trans
    (family.cap_source_increment row ordinary caps native.val.right)
  exact congrArg normSq (congrArg₂ (fun left right : Canonical => left + right) first last)

end Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment.FamilyPreparation
