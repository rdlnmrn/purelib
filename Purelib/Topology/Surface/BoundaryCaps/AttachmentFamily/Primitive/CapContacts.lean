module

public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive
import Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces
import Purelib.Data.Gaussian.Norm.Basic

/-! # Signed primitive contacts retained within an appended cap -/

namespace Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment.FamilyPreparation

open Purelib.Data
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open SewnPrimitiveContacts (SourceContact SourceEdge)
open SewnPrimitiveFaces (corner)
open PrimitiveSewing (PrimitiveValues)

variable {original target sourceCount count : Nat}
  {source : Stokes.Triangulation original sourceCount} {vertex : Fin original → Fin target}
  {selected remaining : List (List (Stokes.OrientedEdge original))}
  {triangles : Fin count → List (Stokes.OrientedTriangle target)}
  (family : FamilyPreparation source vertex selected remaining count triangles)
  (indexed : (row : Fin count) → BoundaryCaps.Indexed (triangles row))
  (row : Fin count)

/-- Include both original signed sides of one cap contact in the attached surface.

The cap row and face inclusion keep both ordered corners. The original
opposite-edge witness proves the same reversal in the complete face bank.
-/
public def embedCapContact (contact : SourceContact (indexed row).faces) :
    SourceContact family.attachment.indexed.faces :=
  let embed (edge : SourceEdge (triangles row).length) := family.embedSource (.inr ⟨row, edge⟩)
  let read (edge : SourceEdge (triangles row).length) :
      (embed edge).project family.attachment.indexed.faces = edge.project (indexed row).faces :=
    (family.embedSource_project_faces indexed (.inr ⟨row, edge⟩)).trans
      (congrArg (fun triangle => (⟨corner triangle edge.first, corner triangle edge.last⟩ :
        Stokes.OrientedEdge target)) ((indexed row).triangulation_faces edge.source))
  ⟨embed contact.left, embed contact.right,
    (read contact.right).trans (contact.opposite.trans (congrArg Stokes.OrientedEdge.reverse
      (read contact.left).symm))⟩

variable (ordinary : Fin sourceCount → PrimitiveValues 3)
  (caps : (row : Fin count) → Fin (triangles row).length → PrimitiveValues 3)

/-- An embedded cap edge uses its original face values and both original ordered corners. -/
public theorem cap_source_increment (edge : SourceEdge (triangles row).length) :
    (family.embedSource (.inr ⟨row, edge⟩)).increment (family.cornerValues ordinary caps) =
      edge.increment (caps row) :=
  congrArg (fun values : PrimitiveValues 3 => (values edge.last - values edge.first : Canonical))
    (family.cornerValues_cap ordinary caps row edge.source)

/-- The original native source decoder preserves the signed increment at the two attached corners.

The prefix keeps its original face, and each appended occurrence keeps
its original row and face. In both cases the two ordered corner indices
are unchanged.
-/
public theorem readSource_increment (edge : SourceEdge family.attachment.triangles.length) :
    edge.increment (family.cornerValues ordinary caps) =
      match (family.readSource edge).val with
      | .inl original => original.increment ordinary
      | .inr ⟨row, original⟩ => original.increment (caps row) := by
  have source := (family.readSource edge).property
  generalize native_eq : (family.readSource edge).val = native at source ⊢
  have decodedRead := congrArg (fun source : SourceEdge family.attachment.triangles.length =>
    source.increment (family.cornerValues ordinary caps)) source
  apply decodedRead.symm.trans
  cases native with
  | inl original =>
      exact congrArg (fun values : PrimitiveValues 3 => (values original.last - values original.first : Canonical))
        (family.cornerValues_ordinary ordinary caps original.source)
  | inr entry => exact family.cap_source_increment entry.1 ordinary caps entry.2

/-- The attached mismatch retains the signed increment sum of the same original cap contact. -/
public theorem embedCapContact_mismatch (contact : SourceContact (indexed row).faces) :
    (family.embedCapContact indexed row contact).mismatch (family.cornerValues ordinary caps) =
      contact.mismatch (caps row) :=
  congrArg normSq (congrArg₂ (fun left right : Canonical => left + right)
    (family.cap_source_increment row ordinary caps contact.left)
    (family.cap_source_increment row ordinary caps contact.right))

end Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment.FamilyPreparation
