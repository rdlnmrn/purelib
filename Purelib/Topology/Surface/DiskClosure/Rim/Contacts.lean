module

public import Purelib.Topology.Surface.DiskClosure.Rim
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.NativeSources.Appended
import Purelib.Topology.Surface.Boundary.BoundaryCaps.Disk.DirectedSides
import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.SourceSides
import Purelib.Topology.Surface.Sewing.VertexSewing

/-! # Mixed finite and disk sources of an original closed rim contact -/

namespace Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure

open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Surface.Sewing
open SewnPrimitiveContacts (SourceEdge)

variable {original sourceCount count : Nat} {source : Triangulation original sourceCount}
  {word : Fin count → List (OrientedEdge original)}

/-- The signed opposite rim source has the original closed face and ordered corners one and two. -/
public abbrev rimSource (closed : DiskClosure source word)
    (component : Fin count) (position : Fin (word component).length) :
    SourceEdge closed.2.val.attachment.triangles.length :=
  ⟨closed.rimFace component position, 1, 2⟩

/-- The original signed disk rim source reads the reverse of the included original word edge. -/
public theorem rimSource_project (closed : DiskClosure source word)
    (component : Fin count) (position : Fin (word component).length) :
    (closed.rimSource component position).project closed.2.val.attachment.indexed.triangulation.faces =
      (VertexSewing.OrientedEdge.map (Fin.castAdd count) ((word component).get position)).reverse :=
  ((closed.rimSource component position).project_eq_edge (rfl)).trans (closed.rimFace_side component position)

/-- Opposite positive sources in the finite and appended blocks identify one original rim slot.

The original finite edge is exactly the signed word occurrence at the
decoded disk face position. The actual disk source uses that same closed
face and the ordered positive rim corners.
-/
public theorem mixed_rim_sources (closed : DiskClosure source word)
    (finite disk : SourceEdge closed.2.val.attachment.triangles.length)
    (inFinite : finite.source.val < sourceCount) (inDisk : sourceCount ≤ disk.source.val)
    (ordered : disk.last = cyclicSuccessor (by decide) disk.first)
    (opposite : disk.project closed.2.val.attachment.indexed.triangulation.faces =
      (finite.project closed.2.val.attachment.indexed.triangulation.faces).reverse) :
    let native := (closed.2.val.ordinaryPreimage finite inFinite).val
    let appended := (closed.2.val.readAppendedSource disk inDisk).val
    let position := Fin.cast (closed.1.get appended.1).word_length appended.2.source
    native.project source.faces = (word appended.1).get position ∧ disk = closed.rimSource appended.1 position := by
  let family := closed.2.val
  let indexed (row : Fin count) := (closed.1.get row).2.val
  let native := family.ordinaryPreimage finite inFinite
  let appended := family.readAppendedSource disk inDisk
  let retained := closed.1.get appended.val.1
  let position := Fin.cast retained.word_length appended.val.2.source
  let project (edge : SourceEdge family.attachment.triangles.length) :=
    edge.project family.attachment.indexed.triangulation.faces
  let vertex : Fin original → Fin (original + count) := Fin.castAdd count
  let map := VertexSewing.OrientedEdge.map vertex
  let originalEdge := native.val.project source.faces
  let onDisk := indexed appended.val.1
  let positive := (onDisk.triangulation.faces appended.val.2.source).edge appended.val.2.first
  have first := (congrArg project native.property).symm.trans
    (family.embedSource_project indexed (.inl native.val))
  have last := (congrArg project appended.property).symm.trans
    (family.embedSource_project indexed (.inr appended.val))
  have cyclic := family.readAppendedSource_cyclic disk inDisk ordered
  have side := appended.val.2.project_eq_edge (faces := onDisk.triangulation.faces) cyclic
  have reading : positive = (map originalEdge).reverse :=
    side.symm.trans (last.symm.trans (opposite.trans (congrArg OrientedEdge.reverse first)))
  have before : positive.start.val < original :=
    (congrArg (fun edge => edge.start.val < original) reading).symm ▸ originalEdge.finish.isLt
  have after : positive.finish.val < original :=
    (congrArg (fun edge => edge.finish.val < original) reading).symm ▸ originalEdge.start.isLt
  have firstOne := retained.side_eq_rim appended.val.2.source appended.val.2.first before after
  have lastTwo : appended.val.2.last = 2 := cyclic.trans (congrArg (cyclicSuccessor (by decide)) firstOne)
  have actualRim := (congrArg (onDisk.triangulation.faces appended.val.2.source).edge firstOne).trans
    (retained.rim_side appended.val.2.source)
  let rim := (word appended.val.1).get position
  have sameMapped : map originalEdge = map rim :=
    (map originalEdge).reverse_reverse.symm.trans
      ((congrArg OrientedEdge.reverse (reading.symm.trans actualRim)).trans (map rim).reverse_reverse)
  have injective : Function.Injective vertex := fun _ _ same =>
    Fin.ext (congrArg (fun label : Fin (original + count) => label.val) same)
  refine ⟨VertexSewing.OrientedEdge.map_injective vertex injective sameMapped, appended.property.symm.trans ?_⟩
  have restored : Fin.cast retained.word_length.symm position = appended.val.2.source := Fin.ext rfl
  change (⟨closed.diskIndex appended.val.1 appended.val.2.source, appended.val.2.first, appended.val.2.last⟩ :
      SourceEdge family.attachment.triangles.length) =
    ⟨closed.diskIndex appended.val.1 (Fin.cast retained.word_length.symm position), 1, 2⟩
  rw [firstOne, lastTwo, restored]

end Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure
