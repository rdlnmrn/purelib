module

public import Purelib.Topology.Surface.DiskClosure
public import Purelib.Topology.Mesh.DualWalks
public import Purelib.Topology.Surface.Boundary.BoundaryCaps.Disk.Faces
import Purelib.Topology.Mesh.DualWalks.Map
import Purelib.Topology.Polygon.Stokes.Occurrences
import Purelib.Topology.Polygon.Stokes.EdgeReordering
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Data.Fin.Sum
import Purelib.Data.Fin.Family
import Purelib.Data.List.Flatten
import Purelib.Data.List.OfFn.Basic

/-! # Dual paths through the actual retained disk closure -/

public section

namespace Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure

open Purelib.Data
open Purelib.Data.List
open Purelib.Topology.Mesh.DualWalks
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Surface.Sewing

variable {original sourceCount count : Nat} {source : Triangulation original sourceCount}
  {word : Fin count → List (OrientedEdge original)}

/-- Embed an original source face in the complete indexed disk closure. -/
abbrev sourceIndex (closed : DiskClosure source word) (index : Fin sourceCount) :
    Fin closed.2.val.attachment.triangles.length :=
  Attachment.FamilyPreparation.sourceIndex sourceCount count closed.2.val index

/-- Embed the original local face of one retained disk in the complete indexed closure. -/
abbrev diskIndex (closed : DiskClosure source word) (component : Fin count)
    (face : Fin (closed.1.get component).1.length) : Fin closed.2.val.attachment.triangles.length :=
  Attachment.FamilyPreparation.capIndex sourceCount count closed.2.val component
    (Fin.cast (closed.2.val.size_eq component).symm face)

/-- The unchanged source face reads in the closure under the initial vertex inclusion. -/
theorem source_face (closed : DiskClosure source word) (index : Fin sourceCount) :
    closed.2.val.attachment.indexed.triangulation.faces (closed.sourceIndex index) =
      VertexSewing.OrientedTriangle.map (Fin.castAdd count) (source.faces index) :=
  (closed.2.val.attachment.indexed.triangulation_faces (closed.sourceIndex index)).trans
    (Attachment.FamilyPreparation.source_face sourceCount count closed.2.val
      (fun component => (closed.1.get component).2.val) index)

/-- The original appended disk face reads the same triangle in its existing position. -/
theorem disk_face (closed : DiskClosure source word) (component : Fin count)
    (face : Fin (closed.1.get component).1.length) :
    closed.2.val.attachment.indexed.triangulation.faces (closed.diskIndex component face) =
      (closed.1.get component).2.val.triangulation.faces face := by
  let size := closed.2.val.size_eq component
  let within := Fin.cast size.symm face
  let indexed := (closed.1.get component).2.val
  have restored : Fin.cast size within = face := Fin.ext rfl
  exact (closed.2.val.attachment.indexed.triangulation_faces (closed.diskIndex component face)).trans
    ((Attachment.FamilyPreparation.cap_face sourceCount count closed.2.val
      (fun row => (closed.1.get row).2.val) component within).trans
      ((congrArg indexed.faces restored).trans (indexed.triangulation_faces face).symm))

/-- The positive signed rim of a saved disk face belongs to the same original source boundary. -/
theorem source_rim_mem (closed : DiskClosure source word)
    (ordered : EdgeReordering source.boundary (List.ofFn word).flatten)
    (component : Fin count) (face : Fin (closed.1.get component).1.length) :
    let disk : Disk component (word component) := closed.1.get component
    (word component).get (Fin.cast (Disk.word_length (component := component) (word := word component) disk) face) ∈
      source.boundary := by
  let disk : Disk component (word component) := closed.1.get component
  let position := Fin.cast (Disk.word_length disk) face
  let rim := (word component).get position
  have inRow : rim ∈ word component := List.getElem_mem position.isLt
  have inRows : word component ∈ List.ofFn word := OfFn.Basic.mem_ofFn.mpr ⟨component, rfl⟩
  exact (EdgeReordering.mem_iff ordered rim).mpr (mem_flatten_of_mem inRows inRow)

/-- Each retained disk face is joined to its actual original positive rim occurrence.

The saved fan puts the opposite of that rim edge at side one. The
source's complete boundary incidence supplies the bounded host face and
side. Both faces enter through the unchanged family indices.
-/
theorem disk_step (closed : DiskClosure source word) (ordered : EdgeReordering source.boundary (List.ofFn word).flatten)
    (component : Fin count) (face : Fin (closed.1.get component).1.length) :
    ∃ host : Fin sourceCount, Nonempty (DualWalk closed.2.val.attachment.indexed.triangulation.faces
      (closed.sourceIndex host) (closed.diskIndex component face)) := by
  let indexed := closed.2.val.attachment.indexed
  let disk := closed.1.get component
  let rim := (word component).get (Fin.cast disk.word_length face)
  let vertex := Fin.castAdd (n := original) count
  let edge := VertexSewing.OrientedEdge.map vertex rim
  have inSource : rim ∈ source.boundary := closed.source_rim_mem ordered component face
  obtain ⟨host, side, reading⟩ := source.boundary_edge_occurs rim inSource
  have native : rim ∈ (source.faces host).boundary :=
    (OrientedTriangle.boundary_mem_iff _ _).mpr ⟨side, reading⟩
  have mapped : edge ∈ (VertexSewing.OrientedTriangle.map vertex (source.faces host)).boundary :=
    Eq.mpr (congrArg (fun list => edge ∈ list)
      (VertexSewing.OrientedTriangle.boundary_map vertex (source.faces host))) (Map.mem_map_of_mem native)
  have first : edge ∈ (indexed.triangulation.faces (closed.sourceIndex host)).boundary :=
    Eq.mpr (congrArg (fun triangle => edge ∈ triangle.boundary) (closed.source_face host)) mapped
  have second : edge.reverse ∈ (indexed.triangulation.faces (closed.diskIndex component face)).boundary :=
    Eq.mpr (congrArg (fun triangle => edge.reverse ∈ triangle.boundary) (closed.disk_face component face))
      (disk.rim_mem face)
  exact ⟨host, ⟨.cons edge first second (.nil _)⟩⟩

/-- The same source paths extend to every face of the original retained disk closure.

Source paths are included pointwise. Every appended target uses its
exact disk position and rim edge to attach to one source face, so the
proof needs no new disk scan, connectedness assumption, or path cache.
-/
theorem dual_paths (closed : DiskClosure source word)
    (ordered : EdgeReordering source.boundary (List.ofFn word).flatten)
    (root : Fin sourceCount) (paths : ∀ index, Nonempty (DualWalk source.faces root index)) :
    ∀ target, Nonempty (DualWalk closed.2.val.attachment.indexed.triangulation.faces
      (closed.sourceIndex root) target) := by
  let family := closed.2.val
  let faces := family.attachment.indexed.triangulation.faces
  let Reaches (index : Fin family.attachment.triangles.length) :=
    Nonempty (DualWalk faces (closed.sourceIndex root) index)
  have inSource (index : Fin sourceCount) : Reaches (closed.sourceIndex index) := by
    obtain ⟨walk⟩ := paths index
    exact ⟨walk.map faces (Fin.castAdd count) closed.sourceIndex closed.source_face⟩
  have inDisk (component : Fin count) (face : Fin (closed.1.get component).1.length) :
      Reaches (closed.diskIndex component face) := by
    obtain ⟨host, ⟨step⟩⟩ := closed.disk_step ordered component face
    obtain ⟨walk⟩ := inSource host
    exact ⟨walk.append step⟩
  have inCap (index : Fin family.total) : Reaches (Fin.cast family.length_eq (Fin.natAdd sourceCount index)) := by
    let native := Fin.cast family.total_eq index
    let decoded := Fin.Family.decode count family.sizes native
    let position := Fin.cast (family.size_eq decoded.1) decoded.2
    have restored : Fin.cast (family.size_eq decoded.1).symm position = decoded.2 := Fin.ext rfl
    have code := (congrArg (fun value => Fin.Family.encode count family.sizes ⟨decoded.1, value⟩) restored).trans
      (Fin.Family.encode_decode count family.sizes native)
    have inserted : closed.diskIndex decoded.1 position = Fin.cast family.length_eq (Fin.natAdd sourceCount index) :=
      congrArg (fun position => Fin.cast family.length_eq (Fin.natAdd sourceCount position))
        ((congrArg (Fin.cast family.total_eq.symm) code).trans (Fin.ext rfl))
    exact Eq.mp (congrArg Reaches inserted) (inDisk decoded.1 position)
  intro target
  let input := Fin.cast family.length_eq.symm target
  have paths := Fin.addCasesDependent (motive := fun index => Reaches (Fin.cast family.length_eq index))
    inSource inCap input
  have actual : Fin.cast family.length_eq input = target := Fin.ext rfl
  exact Eq.mp (congrArg Reaches actual) paths

end Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure

end
