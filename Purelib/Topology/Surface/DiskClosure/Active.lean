module

public import Purelib.Topology.Surface.DiskClosure
public import Purelib.Topology.Polygon.Stokes.ActiveVertices.Compact
import Purelib.Topology.Polygon.Stokes.ActiveVertices.IncludedCount
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Topology.Polygon.Stokes.EdgeReordering
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Data.List.Flatten
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Data.List.Permutation

/-! # Actual active vertices of an indexed disk closure -/

namespace Purelib.Topology.Surface.Boundary.BoundaryCaps

open Purelib.Data.List
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Surface.Sewing
open Attachment (FamilyPreparation)

variable {original sourceCount count : Nat}
  {source : Triangulation original sourceCount} {words : Fin count → List (OrientedEdge original)}

/-- The disk face list reads the exact original rim positions in their input order. -/
private theorem disk_faces {component : Fin count} {word : List (OrientedEdge original)}
    (disk : Disk component word) :
    disk.1 = word.map (fun edge => ⟨Fin.natAdd original component,
      Fin.castAdd count edge.finish, Fin.castAdd count edge.start⟩) :=
  disk.2.property.2.trans
    (Map.map_map (fun (edge : OrientedEdge (original + count)) =>
      (⟨Fin.natAdd original component, edge.finish, edge.start⟩ : OrientedTriangle (original + count)))
      (VertexSewing.OrientedEdge.map (Fin.castAdd count)) word)

/-- An indexed disk face reads its center and the endpoints of an actual retained rim edge. -/
private theorem disk_face {component : Fin count} {word : List (OrientedEdge original)}
    (disk : Disk component word) (index : Fin disk.1.length) :
    ∃ edge ∈ word, disk.2.val.faces index = ⟨Fin.natAdd original component,
      Fin.castAdd count edge.finish, Fin.castAdd count edge.start⟩ := by
  let indexed := disk.2.val
  have table := indexed.faces_eq.trans (disk_faces disk)
  have occurs := Permutation.ofFn_mem (fun index => indexed.faces index) index
  obtain ⟨edge, contained, reads⟩ :=
    Map.mem_map.mp (Eq.mp (congrArg (fun table => indexed.faces index ∈ table) table) occurs)
  exact ⟨edge, contained, reads.symm⟩

/-- Relabeling a source triangle preserves each original side start. -/
private theorem mapped_start (face : OrientedTriangle original) (side : Fin 3) :
    ((VertexSewing.OrientedTriangle.map (Fin.castAdd count) face).edge side).start =
      Fin.castAdd count (face.edge side).start := by
  unfold OrientedTriangle.edge VertexSewing.OrientedTriangle.map
  split
  · rfl
  · split <;> rfl

/-- A retained disk face has only its one center and the endpoint labels of its original rim edge. -/
private theorem disk_start (component : Fin count) (edge : OrientedEdge original) (side : Fin 3) :
    let triangle : OrientedTriangle (original + count) := ⟨Fin.natAdd original component,
      Fin.castAdd count edge.finish, Fin.castAdd count edge.start⟩
    (triangle.edge side).start = Fin.natAdd original component ∨
      (triangle.edge side).start = Fin.castAdd count edge.finish ∨
      (triangle.edge side).start = Fin.castAdd count edge.start := by
  dsimp only
  unfold OrientedTriangle.edge
  split
  · exact .inl rfl
  · split
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)

/-- Closing with nonempty rim disks preserves exactly the active source labels and adds every center.

The final face decoder reads either an original face or one actual disk
face. Any original label on a disk face is already an endpoint of the
supplied original source boundary. Each nonempty retained disk uses its
own appended center in its first face.
-/
public theorem DiskClosure.active_count (closed : DiskClosure source words)
    (ordered : EdgeReordering source.boundary (List.ofFn words).flatten)
    (nonempty : ∀ index, 0 < (words index).length)
    (before : source.ActiveVertices) (after : closed.2.val.attachment.indexed.triangulation.ActiveVertices) :
    after.labels.length = before.labels.length + count := by
  let family := closed.2.val
  let indexed := fun component : Fin count => (closed.1.get component).2.val
  let target := family.attachment.indexed.triangulation
  let lift := Fin.castAdd (n := original) count
  let indexValue (label : Fin (original + count)) := label.val
  apply before.count_add_of_inclusion after
  · intro vertex
    constructor
    · intro member
      obtain ⟨face, side, atFace⟩ := (after.mem_iff _).mp member
      have read := (family.attachment.indexed.triangulation_faces face).trans
        (FamilyPreparation.face_decode sourceCount count family indexed face)
      cases decoded : FamilyPreparation.decode sourceCount count family face with
      | inl oldFace =>
          rw [decoded] at read
          have equality := (mapped_start (count := count) (source.faces oldFace) side).symm.trans
            ((congrArg (fun triangle => (triangle.edge side).start) read).symm.trans atFace)
          exact (before.mem_iff _).mpr ⟨oldFace, side, Fin.ext (congrArg indexValue equality)⟩
      | inr data =>
          rw [decoded] at read
          let disk := closed.1.get data.1
          obtain ⟨edge, inWord, atDisk⟩ := disk_face disk (Fin.cast (family.size_eq data.1) data.2)
          have ambientEdge := (EdgeReordering.mem_iff ordered edge).mpr
            (mem_flatten_of_mem (Permutation.ofFn_mem words data.1) inWord)
          have endpoints := before.endpoints_mem edge (Membership.mem_append.mpr (.inl ambientEdge))
          have capFace := read.trans atDisk
          have label := (congrArg (fun triangle => (triangle.edge side).start) capFace).symm.trans atFace
          rcases disk_start data.1 edge side with center | finish | start
          · have index := congrArg indexValue (center.symm.trans label)
            exact (Nat.not_lt_of_ge ((Nat.le_add_right original data.1.val).trans_eq index) vertex.isLt).elim
          · have same : edge.finish = vertex := Fin.ext (congrArg indexValue (finish.symm.trans label))
            exact same ▸ endpoints.2
          · have same : edge.start = vertex := Fin.ext (congrArg indexValue (start.symm.trans label))
            exact same ▸ endpoints.1
    · intro member
      obtain ⟨face, side, atFace⟩ := (before.mem_iff _).mp member
      let saved := FamilyPreparation.sourceIndex sourceCount count family face
      have read := (family.attachment.indexed.triangulation_faces saved).trans
        (FamilyPreparation.source_face sourceCount count family indexed face)
      exact (after.mem_iff _).mpr ⟨saved, side,
        (congrArg (fun triangle => (triangle.edge side).start) read).trans
          ((mapped_start (count := count) (source.faces face) side).trans (congrArg lift atFace))⟩
  · intro component
    let disk := closed.1.get component
    have diskLength := (congrArg List.length (disk_faces disk)).trans (Map.length_map _ _)
    have sizing := (family.size_eq component).trans diskLength
    let first : Fin (family.sizes component.val) := ⟨0, (nonempty component).trans_eq sizing.symm⟩
    let face := FamilyPreparation.capIndex sourceCount count family component first
    have read := (family.attachment.indexed.triangulation_faces face).trans
      (FamilyPreparation.cap_face sourceCount count family indexed component first)
    obtain ⟨edge, _, atDisk⟩ := disk_face disk (Fin.cast (family.size_eq component) first)
    exact (after.mem_iff _).mpr ⟨face, 0,
      congrArg OrientedTriangle.first (read.trans atDisk)⟩

/-- The retained compact Euler comparison removes the same old unused labels from both sides. -/
private theorem compactEulerFromCounts (before after compactBefore compactAfter : Int)
    (vertices activeBefore activeAfter added : Nat)
    (oldRead : compactBefore + (vertices : Int) = before + (activeBefore : Int))
    (newRead : compactAfter + ((vertices + added : Nat) : Int) = after + (activeAfter : Int))
    (euler : after = before + (added : Int)) (active : activeAfter = activeBefore + added) :
    compactAfter = compactBefore + (added : Int) := by
  omega0

/-- The compact Euler comparison on this exact original and closed incidence.

Both sides use their actual active lists and original face anchors. The
component count comes from the same appended disk vertex block.
-/
public abbrev DiskClosure.CompactEuler (closed : DiskClosure source words) : Prop :=
  ∀ (before : source.ActiveVertices) (after : closed.2.val.attachment.indexed.triangulation.ActiveVertices)
    (anchor : Fin sourceCount) (closedAnchor : Fin closed.2.val.attachment.triangles.length),
    (after.compact closedAnchor).eulerCharacteristic = (before.compact anchor).eulerCharacteristic +
      (count : Int)

/-- The compact closed mesh gains one Euler unit per retained nonempty disk.

The ambient Euler comparison and the actual active index count remove
exactly the same old unused vertices from the source and assembled mesh.
-/
public theorem DiskClosure.compact_euler_eq (closed : DiskClosure source words)
    (ordered : EdgeReordering source.boundary (List.ofFn words).flatten)
    (nonempty : ∀ index, 0 < (words index).length)
    (ambient : closed.2.val.attachment.indexed.triangulation.eulerCharacteristic =
      source.eulerCharacteristic + (count : Int)) : closed.CompactEuler :=
  fun before after anchor closedAnchor =>
    compactEulerFromCounts _ _ _ _ original _ _ count (before.compact_eulerCharacteristic anchor)
      (after.compact_eulerCharacteristic closedAnchor) ambient (closed.active_count ordered nonempty before after)

end Purelib.Topology.Surface.Boundary.BoundaryCaps
