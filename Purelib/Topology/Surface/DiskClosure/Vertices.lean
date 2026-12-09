module

public import Purelib.Topology.Surface.DiskClosure.Dual
public import Purelib.Topology.Mesh.CornerWalks
public import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Topology.Surface.Boundary.BoundaryCaps.Disk.Vertices
import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.NativeSources
import Purelib.Topology.Mesh.CornerWalks.Blocks
import Purelib.Topology.Mesh.DualWalks.Map
import Purelib.Topology.Polygon.Stokes.Occurrences
public import Purelib.Topology.Polygon.Stokes.Relabeling
import Purelib.Data.Fin
import Purelib.Data.List.Map

/-! # Vertex-star routes in the actual retained disk closure -/

namespace Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure

open Purelib.Data.Fin (addCases_split)
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Data.List
open Purelib.Topology.Mesh
open Purelib.Topology.Mesh.CornerWalks
open Purelib.Topology.Mesh.DualWalks (DualWalk)
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Surface.Sewing
open Attachment.FamilyPreparation

variable {original sourceCount count : Nat} {source : Triangulation original sourceCount}
  {word : Fin count → List (OrientedEdge original)}

/-- The exact closed face table remains indexed by the original attached triangle length. -/
private abbrev faces (closed : DiskClosure source word) :=
  closed.2.val.attachment.indexed.triangulation.faces

/-- A route in the same closed face table whose every signed crossing retains the displayed vertex. -/
private abbrev VertexWalk (closed : DiskClosure source word) (vertex : Fin (original + count))
    (first last : Fin closed.2.val.attachment.triangles.length) :=
  {path : DualWalk (faces closed) first last // DualWalk.AtVertex vertex path}

/-- Read every actual closed face in its original source or saved disk block. -/
private theorem face_cases (closed : DiskClosure source word)
    (index : Fin closed.2.val.attachment.triangles.length) :
    (∃ host, closed.sourceIndex host = index) ∨
      (∃ (component : Fin count) (face : Fin (closed.1.get component).1.length),
        closed.diskIndex component face = index) := by
  let family := closed.2.val
  let encode := Sum.elim closed.sourceIndex
    (fun position : Purelib.Data.Fin.Family.Coordinate count family.sizes =>
      capIndex sourceCount count family position.1 position.2)
  have decoded : encode (decode sourceCount count family index) = index := family.index_of_decode index
  cases read : decode sourceCount count family index with
  | inl host => exact .inl ⟨host, (congrArg encode read).symm.trans decoded⟩
  | inr position =>
      let face := Fin.cast (family.size_eq position.1) position.2
      have readback : Fin.cast (family.size_eq position.1).symm face = position.2 := Fin.ext rfl
      exact .inr ⟨position.1, face, (congrArg (capIndex sourceCount count family position.1) readback).trans
        ((congrArg encode read).symm.trans decoded)⟩

/-- The actual positive rim side joins a disk corner to an original face containing the same vertex. -/
private theorem rim_host (closed : DiskClosure source word)
    (ordered : EdgeReordering source.boundary (List.ofFn word).flatten)
    (vertex : Fin original) (component : Fin count) (face : Fin (closed.1.get component).1.length)
    (atFace : CornerWalks.OrientedTriangle.ContainsVertex
      (faces closed (closed.diskIndex component face)) (Fin.castAdd count vertex)) :
    ∃ host, CornerWalks.OrientedTriangle.ContainsVertex (source.faces host) vertex ∧
      Nonempty (VertexWalk closed (Fin.castAdd count vertex) (closed.sourceIndex host)
        (closed.diskIndex component face)) := by
  let disk := closed.1.get component
  let rim := disk.rimAt face
  let inclusion : Fin original → Fin (original + count) := Fin.castAdd count
  let edge := VertexSewing.OrientedEdge.map inclusion rim
  have read : faces closed (closed.diskIndex component face) =
      ⟨Fin.natAdd original component, inclusion rim.finish, inclusion rim.start⟩ :=
    (closed.disk_face component face).trans (disk.face_eq face)
  have endpoint : vertex = rim.start ∨ vertex = rim.finish := by
    rewrite [read] at atFace
    rcases atFace with center | target | start
    · have equal : vertex.val = original + component.val := congrArg Fin.val center
      exact (Nat.not_le_of_gt vertex.isLt ((Nat.le_add_right original component.val).trans_eq equal.symm)).elim
    · exact .inr (Fin.ext (congrArg (fun label : Fin (original + count) => label.val) target))
    · exact .inl (Fin.ext (congrArg (fun label : Fin (original + count) => label.val) start))
  obtain ⟨host, side, reading⟩ := source.boundary_edge_occurs rim (closed.source_rim_mem ordered component face)
  have native : rim ∈ (source.faces host).boundary :=
    (OrientedTriangle.boundary_mem_iff _ _).mpr ⟨side, reading⟩
  have mapped : edge ∈ (VertexSewing.OrientedTriangle.map inclusion (source.faces host)).boundary :=
    Eq.mpr (congrArg (fun list => edge ∈ list)
      (VertexSewing.OrientedTriangle.boundary_map inclusion (source.faces host))) (Map.mem_map_of_mem native)
  have first : edge ∈ (faces closed (closed.sourceIndex host)).boundary :=
    Eq.mpr (congrArg (fun triangle => edge ∈ triangle.boundary) (closed.source_face host)) mapped
  have second : edge.reverse ∈ (faces closed (closed.diskIndex component face)).boundary :=
    Eq.mpr (congrArg (fun triangle => edge.reverse ∈ triangle.boundary) (closed.disk_face component face))
      (disk.rim_mem face)
  have atEdge : inclusion vertex = edge.start ∨ inclusion vertex = edge.finish :=
    endpoint.elim (fun start => .inl (congrArg inclusion start)) (fun finish => .inr (congrArg inclusion finish))
  exact ⟨host, CornerWalks.OrientedTriangle.edge_contains native endpoint,
    ⟨⟨.cons edge first second (.nil _), atEdge, trivial⟩⟩⟩

/-- Any closed face at an original vertex reaches a source face at that same vertex. -/
private theorem source_host (closed : DiskClosure source word)
    (ordered : EdgeReordering source.boundary (List.ofFn word).flatten)
    (vertex : Fin original) (index : Fin closed.2.val.attachment.triangles.length)
    (atFace : CornerWalks.OrientedTriangle.ContainsVertex (faces closed index) (Fin.castAdd count vertex)) :
    ∃ host, CornerWalks.OrientedTriangle.ContainsVertex (source.faces host) vertex ∧
      Nonempty (VertexWalk closed (Fin.castAdd count vertex) (closed.sourceIndex host) index) := by
  rcases face_cases closed index with ⟨host, rfl⟩ | ⟨component, face, rfl⟩
  · have mapped := Eq.mp (congrArg (fun triangle =>
      CornerWalks.OrientedTriangle.ContainsVertex triangle (Fin.castAdd count vertex)) (closed.source_face host)) atFace
    let native := CornerWalks.OrientedTriangle.ContainsVertex.preimage (Fin.castAdd count)
      (source.faces host) (Fin.castAdd count vertex) mapped
    have same : native.1 = vertex :=
      Fin.ext (congrArg (fun label : Fin (original + count) => label.val) native.2.val)
    exact ⟨host, same ▸ native.2.property, ⟨⟨.nil _, trivial⟩⟩⟩
  · exact rim_host closed ordered vertex component face atFace

/-- Only the actual disk of an appended center has that vertex in any of its faces. -/
private theorem center_face (closed : DiskClosure source word)
    (component : Fin count) (index : Fin closed.2.val.attachment.triangles.length)
    (atFace : CornerWalks.OrientedTriangle.ContainsVertex (faces closed index) (Fin.natAdd original component)) :
    ∃ face, closed.diskIndex component face = index := by
  rcases face_cases closed index with ⟨host, read⟩ | ⟨selected, face, read⟩
  · have mapped := Eq.mp (congrArg (fun triangle =>
      CornerWalks.OrientedTriangle.ContainsVertex triangle (Fin.natAdd original component))
      ((congrArg (faces closed) read.symm).trans (closed.source_face host))) atFace
    let native := CornerWalks.OrientedTriangle.ContainsVertex.preimage (Fin.castAdd count)
      (source.faces host) (Fin.natAdd original component) mapped
    have equal : native.1.val = original + component.val := congrArg Fin.val native.2.val
    exact (Nat.not_le_of_gt native.1.isLt ((Nat.le_add_right original component.val).trans_eq equal.symm)).elim
  · let disk := closed.1.get selected
    have native := Eq.mp (congrArg (fun triangle =>
      CornerWalks.OrientedTriangle.ContainsVertex triangle (Fin.natAdd original component))
      ((congrArg (faces closed) read.symm).trans
        ((closed.disk_face selected face).trans (disk.face_eq face)))) atFace
    have same : component = selected := by
      rcases native with center | target | start
      · exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val center))
      · have equal : original + component.val = (disk.rimAt face).finish.val := congrArg Fin.val target
        exact (Nat.not_le_of_gt (disk.rimAt face).finish.isLt
          ((Nat.le_add_right original component.val).trans_eq equal)).elim
      · have equal : original + component.val = (disk.rimAt face).start.val := congrArg Fin.val start
        exact (Nat.not_le_of_gt (disk.rimAt face).start.isLt
          ((Nat.le_add_right original component.val).trans_eq equal)).elim
    cases same
    exact ⟨face, read⟩

/-- Close the original source vertex stars through all the saved disk faces.

A rim corner crosses its own positive source side and then uses the
supplied vertex walk in the original source. An appended center stays
in its own disk and follows its native radial sides in signed order.
Each seam belongs to both actual face boundaries at the same vertex.
-/
public theorem vertex_connection (closed : DiskClosure source word)
    (ordered : EdgeReordering source.boundary (List.ofFn word).flatten)
    (cyclic : ∀ (component : Fin count) (index : Fin (word component).length),
      ((word component).get index).finish =
      ((word component).get (cyclicSuccessor ((Nat.zero_le index.val).trans_lt index.isLt) index)).start)
    (sourcePaths : Nonempty (CornerWalks.VertexConnection source.faces)) :
    Nonempty (CornerWalks.VertexConnection closed.2.val.attachment.indexed.triangulation.faces) := by
  obtain ⟨sourceConnection⟩ := sourcePaths
  apply CornerWalks.connection_exists
  intro vertex first last firstAt lastAt
  rcases addCases_split vertex with ⟨native, rfl⟩ | ⟨component, rfl⟩
  · obtain ⟨firstHost, firstNative, ⟨before⟩⟩ := source_host closed ordered native first firstAt
    obtain ⟨lastHost, lastNative, ⟨after⟩⟩ := source_host closed ordered native last lastAt
    let originalPath := sourceConnection native firstHost lastHost firstNative lastNative
    let mapped := originalPath.val.map (faces closed) (Fin.castAdd count) closed.sourceIndex closed.source_face
    have fixed := originalPath.property.map (faces closed) (Fin.castAdd count) closed.sourceIndex closed.source_face
    exact ⟨⟨before.val.reverse.append (mapped.append after.val),
      before.property.reverse.append (fixed.append after.property)⟩⟩
  · obtain ⟨firstFace, rfl⟩ := center_face closed component first firstAt
    obtain ⟨lastFace, rfl⟩ := center_face closed component last lastAt
    let disk := closed.1.get component
    obtain ⟨route⟩ := disk.center_paths (cyclic component) firstFace lastFace
    have reads (index : Fin disk.1.length) :
        faces closed (closed.diskIndex component index) =
          VertexSewing.OrientedTriangle.map id (disk.2.val.triangulation.faces index) := by
      exact (closed.disk_face component index).trans
        (show disk.2.val.triangulation.faces index = VertexSewing.OrientedTriangle.map id
          (disk.2.val.triangulation.faces index) from rfl)
    exact ⟨⟨route.val.map (faces closed) id (closed.diskIndex component) reads,
      route.property.map (faces closed) id (closed.diskIndex component) reads⟩⟩

section

variable {compactCount : Nat}

/-- Read the first indexed disk face at a nonempty original rim. -/
private def firstDiskFace (closed : DiskClosure source word) (component : Fin count)
    (positive : 0 < (word component).length) : Fin (closed.1.get component).1.length :=
  ⟨0, positive.trans_eq (closed.1.get component).word_length.symm⟩

/-- Read a disk center from its first original face in a relabeled closed face table. -/
public def compactCenter (closed : DiskClosure source word)
    (compactFaces : Fin closed.2.val.attachment.triangles.length → OrientedTriangle compactCount)
    (component : Fin count) (positive : 0 < (word component).length) : Fin compactCount :=
  (compactFaces (closed.diskIndex component (firstDiskFace closed component positive))).first

/-- The first corner of a relabeled disk face recovers its own original center. -/
private theorem diskFirst_original (closed : DiskClosure source word)
    (compactFaces : Fin closed.2.val.attachment.triangles.length → OrientedTriangle compactCount)
    (project : Fin compactCount → Fin (original + count))
    (projection : ∀ face, (compactFaces face).map project =
      closed.2.val.attachment.indexed.triangulation.faces face)
    (component : Fin count) (face : Fin (closed.1.get component).1.length) :
    project (compactFaces (closed.diskIndex component face)).first = Fin.natAdd original component :=
  congrArg OrientedTriangle.first ((projection (closed.diskIndex component face)).trans
    ((closed.disk_face component face).trans ((closed.1.get component).face_eq face)))

/-- The selected center expands to the original single appended vertex of the disk. -/
public theorem compactCenter_original (closed : DiskClosure source word)
    (compactFaces : Fin closed.2.val.attachment.triangles.length → OrientedTriangle compactCount)
    (project : Fin compactCount → Fin (original + count))
    (projection : ∀ face, (compactFaces face).map project =
      closed.2.val.attachment.indexed.triangulation.faces face)
    (component : Fin count) (positive : 0 < (word component).length) :
    project (compactCenter closed compactFaces component positive) = Fin.natAdd original component :=
  diskFirst_original closed compactFaces project projection component (firstDiskFace closed component positive)

/-- In an injective relabeling of the closed face table a center has exactly its own disk faces. -/
public theorem compactCenter_faces (closed : DiskClosure source word)
    (compactFaces : Fin closed.2.val.attachment.triangles.length → OrientedTriangle compactCount)
    (project : Fin compactCount → Fin (original + count)) (injective : Function.Injective project)
    (projection : ∀ face, (compactFaces face).map project =
      closed.2.val.attachment.indexed.triangulation.faces face)
    (component : Fin count) (center : Fin compactCount) (centerRead : project center = Fin.natAdd original component)
    (face : Fin closed.2.val.attachment.triangles.length) :
    CornerWalks.OrientedTriangle.ContainsVertex (compactFaces face) center ↔
      ∃ localFace : Fin (closed.1.get component).1.length, closed.diskIndex component localFace = face := by
  constructor
  · intro contains
    have expanded : CornerWalks.OrientedTriangle.ContainsVertex ((compactFaces face).map project)
        (project center) := contains.map project
    let atVertex := CornerWalks.OrientedTriangle.ContainsVertex (vertexCount := original + count)
    exact center_face closed component face (Eq.mp (congr (congrArg atVertex (projection face)) centerRead) expanded)
  · rintro ⟨localFace, rfl⟩
    exact Or.inl (injective (centerRead.trans
      (diskFirst_original closed compactFaces project projection component localFace).symm))

end

end Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure
