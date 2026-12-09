module

public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts
import Purelib.Data.Fin
import Purelib.Data.Fin.Family
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.List.Map
import Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces
import Purelib.Topology.Surface.Sewing.VertexSewing

/-! # Original signed source edges of a retained cap family -/

public section

namespace Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment.FamilyPreparation

open Purelib.Data
open Data.Fin (addCases addCases_left addCases_right addCases_split)
open List
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open PrimitiveSewing (PrimitiveValues)
open SewnPrimitiveContacts (SourceEdge SourceContact)
open SewnPrimitiveFaces (corner corner_map)

variable {original target sourceFaceCount count : Nat}
  {source : Stokes.Triangulation original sourceFaceCount} {vertex : Fin original → Fin target}
  {selected remaining : List (List (Stokes.OrientedEdge original))}
  {triangles : Fin count → List (Stokes.OrientedTriangle target)}
  (prepared : FamilyPreparation source vertex selected remaining count triangles)

/-- Attach the original ordinary edge while preserving both stored ordered corners. -/
@[expose] def attachSource (family : FamilyPreparation source vertex selected remaining count triangles)
    (edge : SourceEdge sourceFaceCount) : SourceEdge family.attachment.triangles.length :=
  ⟨sourceIndex sourceFaceCount count family edge.source, edge.first, edge.last⟩

/-- Read the original embedded ordinary occurrence without changing either ordered corner. -/
theorem attachSource_readbacks (family : FamilyPreparation source vertex selected remaining count triangles)
    (edge : SourceEdge sourceFaceCount) :
    let attached := family.attachSource edge
    attached.source.val = (sourceIndex sourceFaceCount count family edge.source).val ∧
      attached.first.val = edge.first.val ∧ attached.last.val = edge.last.val :=
  ⟨rfl, rfl, rfl⟩

/-- The attached ordinary source reads the same native source and its ordered corners. -/
@[expose] def OrdinarySourceReadbacks
    (family : FamilyPreparation source vertex selected remaining count triangles)
    (original : SourceEdge sourceFaceCount) (edge : SourceEdge family.attachment.triangles.length) : Prop :=
  edge.source.val = (family.attachSource original).source.val ∧
    edge.first.val = original.first.val ∧ edge.last.val = original.last.val

/-- A decoded original source index is the exact original embedding in the attached table. -/
private theorem sourceIndex_of_decode {attached : Fin prepared.attachment.triangles.length}
    {index : Fin sourceFaceCount} (decoded : decode sourceFaceCount count prepared attached = .inl index) :
    attached = sourceIndex sourceFaceCount count prepared index := by
  let Owner := Sum (Fin sourceFaceCount) (Fin.Family.Coordinate count prepared.sizes)
  let left : Fin sourceFaceCount → Owner := Sum.inl
  let right : Fin prepared.total → Owner := fun index =>
    .inr (Fin.Family.decode count prepared.sizes (Fin.cast prepared.total_eq index))
  let native := Fin.cast prepared.length_eq.symm attached
  let read := addCases left right
  have known : read native = left index := decoded
  rcases addCases_split native with ⟨original, same⟩ | ⟨appended, same⟩
  · have originalRead : read native = left original :=
      (congrArg read same).trans (addCases_left left right original)
    have indexRead : original = index := Sum.inl.inj (originalRead.symm.trans known)
    have nativeRead := same.trans (congrArg (Fin.castAdd prepared.total) indexRead)
    have scalar : native.val = (Fin.castAdd prepared.total index).val :=
      congrArg (fun value : Fin (sourceFaceCount + prepared.total) => value.val) nativeRead
    exact Fin.ext scalar
  · have appendedRead : read native = right appended :=
      (congrArg read same).trans (addCases_right left right appended)
    have impossible := appendedRead.symm.trans known
    exact nomatch impossible

/-- An attached edge decoded as an original source is its exact embedding with the same two corners. -/
theorem attachSource_of_decode (edge : SourceEdge prepared.attachment.triangles.length)
    (index : Fin sourceFaceCount) (decoded : decode sourceFaceCount count prepared edge.source = .inl index) :
    prepared.attachSource ⟨index, edge.first, edge.last⟩ = edge :=
  congrArg (fun source => (⟨source, edge.first, edge.last⟩ : SourceEdge prepared.attachment.triangles.length))
    (sourceIndex_of_decode prepared decoded).symm

/-- Both original corners of the attached source project through the same vertex inclusion. -/
theorem attachSource_project (indexed : (row : Fin count) → BoundaryCaps.Indexed (triangles row))
    (edge : SourceEdge sourceFaceCount) :
    (prepared.attachSource edge).project prepared.attachment.indexed.faces =
      VertexSewing.OrientedEdge.map vertex (edge.project source.faces) := by
  let triangle := source.faces edge.source
  let read (face : Stokes.OrientedTriangle target) : Stokes.OrientedEdge target :=
    ⟨corner face edge.first, corner face edge.last⟩
  have face := source_face sourceFaceCount count prepared indexed edge.source
  exact (congrArg read face).trans (congrArg₂ Stokes.OrientedEdge.mk
    (corner_map vertex triangle edge.first) (corner_map vertex triangle edge.last))

/-- Include the two ordered sources of a contact in the original attached face bank.

The original source indices and both corner pairs use the same attachment
inclusion. The projected edge reversal is transported by its vertex map.
-/
def attachContact (indexed : (row : Fin count) → BoundaryCaps.Indexed (triangles row))
    (contact : SourceContact source.faces) : SourceContact prepared.attachment.indexed.faces :=
  let map := VertexSewing.OrientedEdge.map vertex
  let first := contact.left.project source.faces
  let firstRead := attachSource_project prepared indexed contact.left
  let lastRead := attachSource_project prepared indexed contact.right
  ⟨prepared.attachSource contact.left, prepared.attachSource contact.right,
    lastRead.trans ((congrArg map contact.opposite).trans
      ((VertexSewing.OrientedEdge.map_reverse vertex first).trans
        (congrArg Stokes.OrientedEdge.reverse firstRead).symm))⟩

/-- Read both original attached occurrences, including their unchanged ordered corners. -/
theorem attachContact_sources (indexed : (row : Fin count) → BoundaryCaps.Indexed (triangles row))
    (contact : SourceContact source.faces) :
    let attached := prepared.attachContact indexed contact
    (attached.left, attached.right) = (prepared.attachSource contact.left, prepared.attachSource contact.right) :=
  (rfl)

/-- Decode both attached source indices back to the same ordered original faces. -/
theorem attachContact_decode (indexed : (row : Fin count) → BoundaryCaps.Indexed (triangles row))
    (contact : SourceContact source.faces) :
    let attached := prepared.attachContact indexed contact
    let decodeAt := decode sourceFaceCount count prepared
    (decodeAt attached.left.source, decodeAt attached.right.source) =
      (.inl contact.left.source, .inl contact.right.source) :=
  Prod.ext (decode_sourceIndex sourceFaceCount count prepared contact.left.source)
    (decode_sourceIndex sourceFaceCount count prepared contact.right.source)

/-- The attached mismatch reads the same norm when both actual attached source rows retain their ordinary values.

The common attachment changes only the source indices. Each stored
primitive keeps the same two ordered corner evaluations and increment.
-/
theorem attachContact_mismatch (indexed : (row : Fin count) → BoundaryCaps.Indexed (triangles row))
    (contact : SourceContact source.faces) (originalValues : Fin sourceFaceCount → PrimitiveValues 3)
    (attachedValues : Fin prepared.attachment.triangles.length → PrimitiveValues 3)
    (first : attachedValues (prepared.attachSource contact.left).source = originalValues contact.left.source)
    (last : attachedValues (prepared.attachSource contact.right).source = originalValues contact.right.source) :
    (prepared.attachContact indexed contact).mismatch attachedValues = contact.mismatch originalValues :=
  let increment := fun (first last : Fin 3) (values : PrimitiveValues 3) => values last - values first
  let firstRead := congrArg (increment contact.left.first contact.left.last) first
  let lastRead := congrArg (increment contact.right.first contact.right.last) last
  congrArg normSq (congrArg₂ (fun first last : Canonical => first + last) firstRead lastRead)

/-- An embedded source face lies strictly in the original source prefix. -/
theorem sourceIndex_lt (index : Fin sourceFaceCount) :
    (sourceIndex sourceFaceCount count prepared index).val < sourceFaceCount :=
  index.isLt

/-- Recover the original signed source edge at the supplied strict prefix occurrence.

The recovered edge retains both ordered corners, and including it
recovers the whole supplied attached edge.
-/
@[expose] def ordinaryPreimage (edge : SourceEdge prepared.attachment.triangles.length)
    (strict : edge.source.val < sourceFaceCount) :
    {native : SourceEdge sourceFaceCount //
      ⟨sourceIndex sourceFaceCount count prepared native.source, native.first, native.last⟩ = edge} :=
  let face : Fin sourceFaceCount := ⟨edge.source.val, strict⟩
  ⟨⟨face, edge.first, edge.last⟩,
    congrArg (fun index => SourceEdge.mk index edge.first edge.last) (Fin.ext rfl)⟩

/-- The original prefix index embeds back to the supplied attached face index. -/
theorem ordinaryPreimage_index (edge : SourceEdge prepared.attachment.triangles.length)
    (strict : edge.source.val < sourceFaceCount) :
    edge.source = sourceIndex sourceFaceCount count prepared (prepared.ordinaryPreimage edge strict).val.source :=
  (congrArg SourceEdge.source (prepared.ordinaryPreimage edge strict).property).symm

/-- Recovering the preimage of an included signed edge gives the same original edge. -/
theorem ordinaryPreimage_sourceIndex (edge : SourceEdge sourceFaceCount) :
    (prepared.ordinaryPreimage
      ⟨sourceIndex sourceFaceCount count prepared edge.source, edge.first, edge.last⟩
      (prepared.sourceIndex_lt edge.source)).val = edge := by
  cases edge
  rfl

/-- Recover an original signed word from the supplied strictly original attached occurrences.

The word retains the original occurrence order, including repeated edges
and their respective directions.
-/
def ordinaryWordPreimage : (edges : List (SourceEdge prepared.attachment.triangles.length)) →
    (∀ edge ∈ edges, edge.source.val < sourceFaceCount) →
    {originals : List (SourceEdge sourceFaceCount) //
      originals.map (fun edge =>
        ⟨sourceIndex sourceFaceCount count prepared edge.source, edge.first, edge.last⟩) = edges}
  | [], _ => ⟨[], rfl⟩
  | edge :: tail, strict =>
    let head := prepared.ordinaryPreimage edge (strict edge List.mem_cons_self)
    let rest := ordinaryWordPreimage tail (fun next member => strict next (List.mem_cons_of_mem edge member))
    ⟨head.val :: rest.val, congrArg₂ List.cons head.property rest.property⟩

/-- Project the recovered word through a map that preserves each original signed occurrence. -/
private theorem ordinaryWordPreimage_map {Reading Mapped : Type}
    (edges : List (SourceEdge prepared.attachment.triangles.length))
    (strict : ∀ edge ∈ edges, edge.source.val < sourceFaceCount)
    (project : SourceEdge prepared.attachment.triangles.length → Mapped)
    (original : SourceEdge sourceFaceCount → Reading) (embed : Reading → Mapped)
    (same : ∀ edge : SourceEdge sourceFaceCount,
      project ⟨sourceIndex sourceFaceCount count prepared edge.source, edge.first, edge.last⟩ =
        embed (original edge)) :
    edges.map project = ((prepared.ordinaryWordPreimage edges strict).val.map original).map embed := by
  let retained := prepared.ordinaryWordPreimage edges strict
  let native := retained.val
  let included (edge : SourceEdge sourceFaceCount) : SourceEdge prepared.attachment.triangles.length :=
    ⟨sourceIndex sourceFaceCount count prepared edge.source, edge.first, edge.last⟩
  calc
    _ = (native.map included).map project := (congrArg (List.map project) retained.property).symm
    _ = native.map (project ∘ included) := Map.map_map project included native
    _ = native.map (embed ∘ original) := Map.map_congr_left (fun edge _ => same edge)
    _ = (native.map original).map embed := (Map.map_map embed original native).symm

/-- Project the recovered signed word through the same original vertex injection.

The retained attached faces and the original face table give identical
corners at every source occurrence in their existing order.
-/
theorem ordinaryWordPreimage_project
    (indexed : (family : Fin count) → BoundaryCaps.Indexed (triangles family))
    (edges : List (SourceEdge prepared.attachment.triangles.length))
    (strict : ∀ edge ∈ edges, edge.source.val < sourceFaceCount) :
    (edges.map fun edge => edge.project prepared.attachment.indexed.faces) =
      (((prepared.ordinaryWordPreimage edges strict).val).map fun edge => edge.project source.faces).map
        (VertexSewing.OrientedEdge.map vertex) := by
  apply ordinaryWordPreimage_map
  exact prepared.attachSource_project indexed

end Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment.FamilyPreparation
