module

public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.SourceEdges
import Purelib.Data.Fin
import Purelib.Data.Fin.Family
import Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces

/-! # Original signed source occurrences of both retained attachment blocks -/

public section

namespace Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment.FamilyPreparation

open Purelib.Data
open Data.Fin (addCases addCases_left addCases_right addCases_split)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open SewnPrimitiveContacts (SourceEdge SourceContact)
open SewnPrimitiveFaces (corner)

variable {original target sourceCount count : Nat}
  {source : Stokes.Triangulation original sourceCount} {vertex : Fin original → Fin target}
  {selected remaining : List (List (Stokes.OrientedEdge original))}
  {triangles : Fin count → List (Stokes.OrientedTriangle target)}
  (family : FamilyPreparation source vertex selected remaining count triangles)

/-- A signed source on the original prefix or on one exact retained appended row. -/
abbrev NativeSource (_family : FamilyPreparation source vertex selected remaining count triangles) :=
  Sum (SourceEdge sourceCount) ((row : Fin count) × SourceEdge (triangles row).length)

/-- Include a signed source from its original block without changing either corner. -/
@[expose] def embedSource : family.NativeSource → SourceEdge family.attachment.triangles.length
  | .inl edge => family.attachSource edge
  | .inr ⟨row, edge⟩ =>
      ⟨capIndex sourceCount count family row (Fin.cast (family.size_eq row).symm edge.source), edge.first, edge.last⟩

/-- The retained face decoder inverts all actual original source and appended positions. -/
theorem index_of_decode (index : Fin family.attachment.triangles.length) :
    Sum.elim (sourceIndex sourceCount count family)
      (fun pos : Fin.Family.Coordinate count family.sizes => capIndex sourceCount count family pos.1 pos.2)
      (decode sourceCount count family index) = index := by
  let native := Fin.cast family.length_eq.symm index
  let left := @Sum.inl (Fin sourceCount) (Fin.Family.Coordinate count family.sizes)
  let right (value : Fin family.total) := Sum.inr (α := Fin sourceCount)
    (Fin.Family.decode count family.sizes (Fin.cast family.total_eq value))
  let read := addCases left right
  let encode := Sum.elim (sourceIndex sourceCount count family)
    (fun pos : Fin.Family.Coordinate count family.sizes => capIndex sourceCount count family pos.1 pos.2)
  change encode (read native) = index
  rcases addCases_split native with ⟨inside, binding⟩ | ⟨inside, binding⟩
  · have lookup := (congrArg read binding).trans (addCases_left left right inside)
    exact (congrArg encode lookup).trans (Fin.ext (congrArg Fin.val binding).symm)
  · have lookup := (congrArg read binding).trans (addCases_right left right inside)
    let position := Fin.cast family.total_eq inside
    have decoded := Fin.Family.encode_decode count family.sizes position
    have original : Fin.cast family.total_eq.symm (Fin.Family.encode count family.sizes
        (Fin.Family.decode count family.sizes position)) = inside :=
      (congrArg (Fin.cast family.total_eq.symm) decoded).trans (Fin.ext rfl)
    exact (congrArg encode lookup).trans
      ((congrArg (fun pos => Fin.cast family.length_eq (Fin.natAdd sourceCount pos)) original).trans
        (Fin.ext (congrArg Fin.val binding).symm))

/-- Recover a signed edge's bounded native occurrence from the same retained face decoder.

The result keeps both ordered corners. Re-embedding the decoded original
source or appended row returns the supplied signed edge exactly.
-/
@[expose] def readSource (edge : SourceEdge family.attachment.triangles.length) :
    {native : family.NativeSource // family.embedSource native = edge} :=
  let restore (pos : Fin.Family.Coordinate count family.sizes) :=
    capIndex sourceCount count family pos.1 pos.2
  let encode := Sum.elim (sourceIndex sourceCount count family) restore
  match assignment : decode sourceCount count family edge.source with
  | .inl index =>
      let read := (congrArg encode assignment).symm.trans (family.index_of_decode edge.source)
      ⟨.inl ⟨index, edge.first, edge.last⟩,
        congrArg (fun index => SourceEdge.mk index edge.first edge.last) read⟩
  | .inr pos =>
      let index := Fin.cast (family.size_eq pos.1) pos.2
      let read := (congrArg encode assignment).symm.trans (family.index_of_decode edge.source)
      have restored : Fin.cast (family.size_eq pos.1).symm index = pos.2 := Fin.ext rfl
      ⟨.inr ⟨pos.1, index, edge.first, edge.last⟩,
        congrArg (fun face => SourceEdge.mk face edge.first edge.last)
          ((congrArg (capIndex sourceCount count family pos.1) restored).trans read)⟩

/-- Project an original signed occurrence using its own original face and common vertex inclusion. -/
@[expose] def projectNative (indexed : (row : Fin count) → BoundaryCaps.Indexed (triangles row)) :
    family.NativeSource → Stokes.OrientedEdge target
  | .inl edge => VertexSewing.OrientedEdge.map vertex (edge.project source.faces)
  | .inr ⟨row, edge⟩ => edge.project (indexed row).triangulation.faces

/-- Native signed projection agrees with that same signed edge in the retained attachment. -/
theorem embedSource_project (indexed : (row : Fin count) → BoundaryCaps.Indexed (triangles row))
    (native : family.NativeSource) :
    (family.embedSource native).project family.attachment.indexed.triangulation.faces =
      family.projectNative indexed native := by
  let mesh := family.attachment.indexed
  cases native with
  | inl edge =>
      let embedded := family.attachSource edge
      have read := mesh.triangulation_faces embedded.source
      exact (congrArg (fun triangle => (⟨corner triangle edge.first, corner triangle edge.last⟩ :
        Stokes.OrientedEdge target)) read).trans (family.attachSource_project indexed edge)
  | inr stored =>
      let row := stored.1
      let edge := stored.2
      let position := Fin.cast (family.size_eq row).symm edge.source
      let embedded := capIndex sourceCount count family row position
      have restored : Fin.cast (family.size_eq row) position = edge.source := Fin.ext rfl
      have read := (mesh.triangulation_faces embedded).trans
        ((cap_face sourceCount count family indexed row position).trans
          ((congrArg (indexed row).faces restored).trans ((indexed row).triangulation_faces edge.source).symm))
      exact congrArg (fun triangle => (⟨corner triangle edge.first, corner triangle edge.last⟩ :
        Stokes.OrientedEdge target)) read

/-- The original indexed face table has the same signed projection as the native occurrence. -/
theorem embedSource_project_faces (indexed : (row : Fin count) → BoundaryCaps.Indexed (triangles row))
    (native : family.NativeSource) :
    (family.embedSource native).project family.attachment.indexed.faces = family.projectNative indexed native := by
  let mesh := family.attachment.indexed
  let source := family.embedSource native
  have face := mesh.triangulation_faces source.source
  have read := congrArg (fun triangle =>
    (⟨corner triangle source.first, corner triangle source.last⟩ : Stokes.OrientedEdge target)) face
  exact read.symm.trans (family.embedSource_project indexed native)

/-- The native sources of a retained signed contact still project in opposite directions.

The source and appended face table store the original signed occurrence
and both ordered corners. The exact inclusion equalities justify reading
the contact through those native owners.
-/
theorem projectNative_contact (indexed : (row : Fin count) → BoundaryCaps.Indexed (triangles row))
    (actual : SourceContact family.attachment.indexed.faces)
    (left right : family.NativeSource) (first : family.embedSource left = actual.left)
    (last : family.embedSource right = actual.right) :
    family.projectNative indexed right = (family.projectNative indexed left).reverse := by
  let read (source : SourceEdge family.attachment.triangles.length) :=
    source.project family.attachment.indexed.faces
  have leftRead := (congrArg read first).symm.trans (family.embedSource_project_faces indexed left)
  have rightRead := (congrArg read last).symm.trans (family.embedSource_project_faces indexed right)
  exact rightRead.symm.trans (actual.opposite.trans (congrArg Stokes.OrientedEdge.reverse leftRead))

end Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment.FamilyPreparation

end
