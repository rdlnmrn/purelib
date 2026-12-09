module

public import Purelib.Topology.Surface.DiskClosure.Dual
public import Purelib.Topology.Surface.Sewing.SewingForest.Extend
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive
import Purelib.Topology.Surface.Sewing.Reindex
import Purelib.Topology.Surface.Sewing.SewnPatch.Relabeling
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.SourceEdges
import Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Permutation

/-! # Extend the original source cut through only the retained appended disk faces -/

public section

namespace Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure

open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Surface.Sewing
open SewingTree (SewnPatch)
open SewnPrimitiveContacts (SourceContact SourceEdge sourceContacts)
open SewnPrimitiveFaces (corner)
open PrimitiveSewing (PrimitiveValues)

variable {original sourceCount count : Nat} {source : Triangulation original sourceCount}
  {word : Fin count → List (OrientedEdge original)}

/-- Include the supplied finite patch in the exact original face block of the closed bank.

The original vertex inclusion and bounded source index map carry the same
selected cut realization and its ordered assembly into the full face bank.
-/
def embedPatch (closed : DiskClosure source word) (patch : SewnPatch source.faces) :
    SewnPatch closed.2.val.attachment.indexed.triangulation.faces :=
  let faces := closed.2.val.attachment.indexed.triangulation.faces
  let sourceFaces (index : Fin sourceCount) := faces (closed.sourceIndex index)
  let localPatch := patch.relabel (Fin.castAdd count) sourceFaces closed.source_face
  localPatch.reindex faces closed.sourceIndex (fun _ => rfl)

/-- The embedded patch retains every original face occurrence at its original prefix index. -/
private theorem embedPatch_faceIndices (closed : DiskClosure source word) (patch : SewnPatch source.faces) :
    (closed.embedPatch patch).faceIndices = patch.faceIndices.map closed.sourceIndex := by
  let faces := closed.2.val.attachment.indexed.triangulation.faces
  let sourceFaces (index : Fin sourceCount) := faces (closed.sourceIndex index)
  let localPatch := patch.relabel (Fin.castAdd count) sourceFaces closed.source_face
  exact (localPatch.reindex_faceIndices faces closed.sourceIndex (fun _ => rfl)).trans
    (congrArg (List.map closed.sourceIndex) (patch.relabel_faceIndices _ _ _))

/-- Extend the same original finite cut through the original disk faces.

The retained source patch is projected into the enlarged ambient label
bank and reindexed in the exact initial source block. Only the original
appended disk faces enter as new triangle patches. The original source
joins and cut slots are consumed directly.
-/
def extendForest (closed : DiskClosure source word) {forest : SewingForest source.faces}
    (finite : SewingConnected.SewingForest.SinglePolygon forest) :
    SewingForest closed.2.val.attachment.indexed.triangulation.faces := by
  let family := closed.2.val
  let faces := family.attachment.indexed.triangulation.faces
  let old := finite.patch
  let includeFace := closed.sourceIndex
  let initial := closed.embedPatch old
  let diskIndices := List.ofFn (fun index : Fin family.total =>
    Fin.cast family.length_eq (Fin.natAdd sourceCount index))
  have retained := closed.embedPatch_faceIndices old
  have covered : List.Perm initial.faceIndices (List.ofFn includeFace) :=
    (List.Perm.of_eq retained).trans
      ((Permutation.map includeFace finite.coverage).trans (List.Perm.of_eq OfFn.Basic.map_ofFn))
  have readAll : List.ofFn (Fin.cast family.length_eq) =
      List.ofFn (fun index : Fin family.attachment.triangles.length => index) :=
    OfFn.Basic.ofFn_congr_size family.length_eq _ _ (fun _ _ scalar => Fin.ext scalar)
  have sourceRead : List.ofFn includeFace = List.ofFn (fun index : Fin sourceCount =>
      Fin.cast family.length_eq (index.castLE (Nat.le_add_right sourceCount family.total))) :=
    OfFn.Basic.ofFn_congr (fun _ => Fin.ext rfl)
  have full : List.ofFn includeFace ++ diskIndices =
      List.ofFn (fun index : Fin family.attachment.triangles.length => index) :=
    (congrArg (fun first => first ++ diskIndices) sourceRead).trans
      (OfFn.Basic.ofFn_add (function := Fin.cast family.length_eq)).symm |>.trans readAll
  exact SewingForest.extend faces initial diskIndices ((covered.append_right diskIndices).trans (List.Perm.of_eq full))

/-- Include the same ordered source contact in the original prefix of the closed incidence. -/
def embedContact (closed : DiskClosure source word) (contact : SourceContact source.faces) :
    SourceContact closed.2.val.attachment.indexed.triangulation.faces :=
  let family := closed.2.val
  let indexed := family.attachment.indexed
  let attached := family.attachContact (fun component => (closed.1.get component).2.val) contact
  have read (edge : SourceEdge family.attachment.triangles.length) :
      edge.project indexed.triangulation.faces = edge.project indexed.faces :=
    congrArg (fun face => (⟨corner face edge.first, corner face edge.last⟩ : OrientedEdge (original + count)))
      (indexed.triangulation_faces edge.source)
  ⟨attached.left, attached.right,
    (read attached.right).trans (attached.opposite.trans (congrArg OrientedEdge.reverse (read attached.left).symm))⟩

/-- Both ordered corners are unchanged, and both source faces use the same exact prefix map. -/
theorem embedContact_sources (closed : DiskClosure source word) (contact : SourceContact source.faces) :
    let embedded := closed.embedContact contact
    (embedded.left, embedded.right) =
      (closed.2.val.attachSource contact.left, closed.2.val.attachSource contact.right) :=
  closed.2.val.attachContact_sources (fun component => (closed.1.get component).2.val) contact

/-- Reading the same finite values in their original closed prefix preserves the exact mismatch. -/
theorem embedContact_mismatch (closed : DiskClosure source word) (contact : SourceContact source.faces)
    (finiteValues : Fin sourceCount → PrimitiveValues 3)
    (closedValues : Fin closed.2.val.attachment.triangles.length → PrimitiveValues 3)
    (read : ∀ index, closedValues (closed.sourceIndex index) = finiteValues index) :
    (closed.embedContact contact).mismatch closedValues = contact.mismatch finiteValues :=
  closed.2.val.attachContact_mismatch (fun component => (closed.1.get component).2.val)
    contact finiteValues closedValues (read contact.left.source) (read contact.right.source)

/-- The actual closed corner bank preserves the original finite contact mismatch.

The existing attachment decoder reads a finite face from its original
corner table and every appended disk face from its own supplied disk row.
-/
theorem embedContact_cornerValues_mismatch (closed : DiskClosure source word)
    (contact : SourceContact source.faces) (finiteValues : Fin sourceCount → PrimitiveValues 3)
    (diskValues : (component : Fin count) → Fin (closed.1.get component).1.length → PrimitiveValues 3) :
    (closed.embedContact contact).mismatch (closed.2.val.cornerValues finiteValues diskValues) =
      contact.mismatch finiteValues :=
  closed.embedContact_mismatch contact finiteValues _ (closed.2.val.cornerValues_ordinary finiteValues diskValues)

/-- Mapping the original cut contacts gives exactly the embedded patch's ordered assembly contacts. -/
theorem embedPatch_contacts (closed : DiskClosure source word) (patch : SewnPatch source.faces) :
    sourceContacts (closed.embedPatch patch).assembly =
      (sourceContacts patch.assembly).map closed.embedContact := by
  let faces := closed.2.val.attachment.indexed.triangulation.faces
  let sourceFaces (index : Fin sourceCount) := faces (closed.sourceIndex index)
  let localPatch := patch.relabel (Fin.castAdd count) sourceFaces closed.source_face
  let read (contact : SourceContact faces) := (contact.left, contact.right)
  let includeEdge := closed.2.val.attachSource
  let includePair (pair : SourceEdge sourceCount × SourceEdge sourceCount) :=
    (includeEdge pair.1, includeEdge pair.2)
  have injective : Function.Injective read := by
    intro first last same
    cases first
    cases last
    have firstRead := congrArg Prod.fst same
    have lastRead := congrArg Prod.snd same
    cases firstRead
    cases lastRead
    rfl
  apply (Map.map_inj_right injective).mp
  let lifted := sourceContacts localPatch.assembly
  let original := sourceContacts patch.assembly
  let localRead (contact : SourceContact sourceFaces) := (contact.left, contact.right)
  let originalRead (contact : SourceContact source.faces) := (contact.left, contact.right)
  calc
    (sourceContacts (closed.embedPatch patch).assembly).map read =
        lifted.map (fun contact => includePair (localRead contact)) :=
      localPatch.assembly.sourceContact_pairs_reindex faces closed.sourceIndex (fun _ => rfl)
    _ = (lifted.map localRead).map includePair := (Map.map_map includePair localRead lifted).symm
    _ = (original.map originalRead).map includePair :=
      congrArg (List.map includePair) (patch.sourceContact_pairs_relabel _ _ _)
    _ = original.map (fun contact => includePair (originalRead contact)) :=
      Map.map_map includePair originalRead original
    _ = (original.map closed.embedContact).map read :=
      (Map.map_congr_left (fun contact _ => (closed.embedContact_sources contact).symm)).trans
        (Map.map_map read closed.embedContact original).symm

/-- The original finite contacts occur as one exact ordered block in the saved closed sole patch.

The block retains the original source occurrence order and both ordered
corners. All other contacts arise from the actual additional merges.
-/
theorem contacts_infix_extendForest (closed : DiskClosure source word) {forest : SewingForest source.faces}
    (finite : SewingConnected.SewingForest.SinglePolygon forest)
    (whole : SewingConnected.SewingForest.SinglePolygon (closed.extendForest finite)) :
    ((sourceContacts finite.patch.assembly).map closed.embedContact).IsInfix
      (sourceContacts whole.patch.assembly) := by
  have retained : (sourceContacts (closed.embedPatch finite.patch).assembly).IsInfix
      (sourceContacts whole.patch.assembly) := SewingForest.contacts_infix_extend _ _ _ whole
  exact closed.embedPatch_contacts finite.patch ▸ retained

/-- The same original finite contact keeps its paid bound on the actual closed corner bank. -/
theorem embedContact_bound_extendForest (closed : DiskClosure source word) {forest : SewingForest source.faces}
    (finite : SewingConnected.SewingForest.SinglePolygon forest)
    (whole : SewingConnected.SewingForest.SinglePolygon (closed.extendForest finite))
    (contact : SourceContact source.faces) (member : contact ∈ sourceContacts finite.patch.assembly)
    (finiteValues : Fin sourceCount → PrimitiveValues 3)
    (diskValues : (component : Fin count) → Fin (closed.1.get component).1.length → PrimitiveValues 3)
    {tolerance : Rational} (paid : contact.mismatch finiteValues ≤ tolerance) :
    closed.embedContact contact ∈ sourceContacts whole.patch.assembly ∧
      (closed.embedContact contact).mismatch (closed.2.val.cornerValues finiteValues diskValues) ≤ tolerance := by
  constructor
  · obtain ⟨before, after, exactBlock⟩ := closed.contacts_infix_extendForest finite whole
    rw [← exactBlock]
    exact Membership.mem_append.mpr (.inl (Membership.mem_append.mpr (.inr (Map.mem_map_of_mem member))))
  · exact (closed.embedContact_cornerValues_mismatch contact finiteValues diskValues).trans_le paid

/-- The fully finite contacts in the closed cut are exactly the embedded original contacts.

An appended disk face has an index at or above the finite face count.
The actual extension therefore preserves the original finite contact
list and introduces no further contact between two finite faces.
-/
theorem finiteContact_iff_extendForest (closed : DiskClosure source word) {forest : SewingForest source.faces}
    (finite : SewingConnected.SewingForest.SinglePolygon forest)
    (whole : SewingConnected.SewingForest.SinglePolygon (closed.extendForest finite))
    (contact : SourceContact closed.2.val.attachment.indexed.triangulation.faces)
    (member : contact ∈ sourceContacts whole.patch.assembly) :
    (contact.left.source.val < sourceCount ∧ contact.right.source.val < sourceCount) ↔
      ∃ native ∈ sourceContacts finite.patch.assembly, closed.embedContact native = contact := by
  constructor
  · rintro ⟨left, right⟩
    let family := closed.2.val
    let diskIndices := List.ofFn (fun index : Fin family.total =>
      Fin.cast family.length_eq (Fin.natAdd sourceCount index))
    have outside : ∀ face ∈ diskIndices, ¬face.val < sourceCount := by
      intro face present
      obtain ⟨index, same⟩ := OfFn.Basic.mem_ofFn.mp present
      subst face
      exact Nat.not_lt_of_ge (Nat.le_add_right sourceCount index.val)
    have retained := SewingForest.sourceContact_mem_extend (closed.embedPatch finite.patch) diskIndices _ whole
      (fun face => face.val < sourceCount) outside contact member left right
    rw [closed.embedPatch_contacts] at retained
    exact Map.mem_map.mp retained
  · rintro ⟨native, _, same⟩
    subst contact
    have sources := closed.embedContact_sources native
    exact ⟨(congrArg (fun pair => pair.1.source.val) sources).symm ▸
        closed.2.val.sourceIndex_lt native.left.source,
      (congrArg (fun pair => pair.2.source.val) sources).symm ▸
        closed.2.val.sourceIndex_lt native.right.source⟩

end Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure

end
