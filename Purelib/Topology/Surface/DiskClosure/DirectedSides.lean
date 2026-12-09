module

public import Purelib.Topology.Surface.DiskClosure.Dual
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.NativeSources.Appended
import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.SourceSides
import Purelib.Topology.Surface.Boundary.BoundaryCaps.Disk.DirectedSides
import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Edges
import Purelib.Topology.Polygon.Stokes.Occurrences
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Data.List.Flatten
import Purelib.Data.List.Map
import Purelib.Data.List.Nodup
import Purelib.Data.List.OfFn.Nodup

/-! # Directed side ownership in the same retained disk closure -/

public section

namespace Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure

open Purelib.Data.List
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Surface.Sewing
open SewnPrimitiveContacts (SourceContact SourceEdge)

variable {original sourceCount count : Nat} {source : Triangulation original sourceCount}
  {word : Fin count → List (OrientedEdge original)}

/-- Original rim position readback identifies the disk and native face of equal directed sides. -/
private theorem disk_owner (closed : DiskClosure source word)
    (starts : ∀ {first last} {left : Fin (word first).length} {right : Fin (word last).length},
      ((word first).get left).start = ((word last).get right).start → first = last ∧ left.val = right.val)
    (finishes : ∀ {first last} {left : Fin (word first).length} {right : Fin (word last).length},
      ((word first).get left).finish = ((word last).get right).finish → first = last ∧ left.val = right.val)
    (first last : Fin count) (firstFace : Fin (closed.1.get first).1.length)
    (lastFace : Fin (closed.1.get last).1.length) (firstSide lastSide : Fin 3)
    (same : ((closed.1.get first).2.val.triangulation.faces firstFace).edge firstSide =
      ((closed.1.get last).2.val.triangulation.faces lastFace).edge lastSide) :
    (first = last ∧ firstFace.val = lastFace.val) ∧ firstSide = lastSide := by
  let left := closed.1.get first
  let right := closed.1.get last
  have owner := left.edge_owner right firstFace lastFace firstSide lastSide same
  refine ⟨?_, owner.1⟩
  by_cases firstRadial : firstSide = 0
  · exact finishes (Eq.mp
      (ite_eq_left firstRadial) owner.2)
  · exact starts (Eq.mp
      (ite_eq_right firstRadial) owner.2)

/-- The opposite rim excludes overlap between any mapped source side and any actual disk side. -/
private theorem source_disk_ne (closed : DiskClosure source word)
    (ordered : EdgeReordering source.boundary (List.ofFn word).flatten)
    (reversedAbsent : ∀ edge ∈ source.boundary, edge.reverse ∉ triangleEdgeOccurrences source.faces)
    (host : Fin sourceCount) (hostSide : Fin 3) (component : Fin count)
    (face : Fin (closed.1.get component).1.length) (side : Fin 3) :
    VertexSewing.OrientedEdge.map (Fin.castAdd count) ((source.faces host).edge hostSide) ≠
      ((closed.1.get component).2.val.triangulation.faces face).edge side := by
  intro same
  let sourceEdge := (source.faces host).edge hostSide
  let disk := closed.1.get component
  let target := (disk.2.val.triangulation.faces face).edge side
  let vertex : Fin original → Fin (original + count) := Fin.castAdd count
  let map := VertexSewing.OrientedEdge.map vertex
  have first : target.start.val < original :=
    Eq.mp (congrArg (fun edge : OrientedEdge (original + count) => edge.start.val < original) same)
      sourceEdge.start.isLt
  have last : target.finish.val < original :=
    Eq.mp (congrArg (fun edge : OrientedEdge (original + count) => edge.finish.val < original) same)
      sourceEdge.finish.isLt
  have positiveSide := disk.side_eq_rim face side first last
  have reversed : map sourceEdge = map (disk.rimAt face).reverse :=
    same.trans ((congrArg (fun selected => (disk.2.val.triangulation.faces face).edge selected) positiveSide).trans
      ((disk.rim_side face).trans (VertexSewing.OrientedEdge.map_reverse vertex (disk.rimAt face)).symm))
  have injective : Function.Injective vertex := fun _ _ same =>
    Fin.ext (congrArg (fun label : Fin (original + count) => label.val) same)
  have native := VertexSewing.OrientedEdge.map_injective vertex injective reversed
  exact reversedAbsent (disk.rimAt face) (closed.source_rim_mem ordered component face)
    ((triangleEdgeOccurrences_mem_iff source.faces _).mpr ⟨host, hostSide, native⟩)

/-- All positive directed side occurrences of the retained closed indexed family are distinct.

The mapped original source retains its complete directed uniqueness.
Each disk side reads one original native rim endpoint and its own
direction. The retained opposite rim excludes all source/disk repeats.
-/
theorem edgeOccurrences_nodup (closed : DiskClosure source word)
    (ordered : EdgeReordering source.boundary (List.ofFn word).flatten)
    (sourceUnique : (triangleEdgeOccurrences source.faces).Nodup)
    (reversedAbsent : ∀ edge ∈ source.boundary, edge.reverse ∉ triangleEdgeOccurrences source.faces)
    (starts : ∀ {first last} {left : Fin (word first).length} {right : Fin (word last).length},
      ((word first).get left).start = ((word last).get right).start → first = last ∧ left.val = right.val)
    (finishes : ∀ {first last} {left : Fin (word first).length} {right : Fin (word last).length},
      ((word first).get left).finish = ((word last).get right).finish → first = last ∧ left.val = right.val) :
    (triangleEdgeOccurrences closed.2.val.attachment.indexed.triangulation.faces).Nodup := by
  let family := closed.2.val
  let indexed (component : Fin count) := (closed.1.get component).2.val
  let edges (component : Fin count) := triangleEdgeOccurrences (indexed component).triangulation.faces
  let vertex : Fin original → Fin (original + count) := Fin.castAdd count
  let map := VertexSewing.OrientedEdge.map vertex
  let mapped := (triangleEdgeOccurrences source.faces).map map
  let capEdges := (List.ofFn edges).flatten
  have injective : Function.Injective vertex := fun _ _ equal =>
    Fin.ext (congrArg (fun label : Fin (original + count) => label.val) equal)
  have mappedUnique : mapped.Nodup :=
    Nodup.nodup_map_of_injective (VertexSewing.OrientedEdge.map_injective vertex injective) sourceUnique
  have uniqueDisk (component : Fin count) : (edges component).Nodup := by
    apply triangleEdgeOccurrences_nodup
    intro first firstSide last lastSide same
    have retained := closed.disk_owner starts finishes component component first last firstSide lastSide same
    exact ⟨Fin.ext retained.1.2, retained.2⟩
  have uniqueDisks : capEdges.Nodup := by
    apply OfFn.Nodup.nodup_flatten_ofFn edges uniqueDisk
    intro first last different left leftMember right rightMember same
    obtain ⟨firstFace, firstSide, leftRead⟩ :=
      (triangleEdgeOccurrences_mem_iff (indexed first).triangulation.faces left).mp leftMember
    obtain ⟨lastFace, lastSide, rightRead⟩ :=
      (triangleEdgeOccurrences_mem_iff (indexed last).triangulation.faces right).mp rightMember
    exact different (closed.disk_owner starts finishes first last firstFace lastFace firstSide lastSide
      (leftRead.trans (same.trans rightRead.symm))).1.1
  have cross : ∀ left ∈ mapped, ∀ right ∈ capEdges, left ≠ right := by
    intro left leftMember right rightMember same
    obtain ⟨originalEdge, originalMember, mappedRead⟩ := Map.mem_map.mp leftMember
    obtain ⟨host, hostSide, originalRead⟩ := (triangleEdgeOccurrences_mem_iff source.faces _).mp originalMember
    have flattened := Flatten.flatten_eq_flatMap (List.ofFn edges)
    have listed : right ∈ (List.ofFn edges).flatMap id :=
      Eq.mp (congrArg (fun word => right ∈ word) flattened) rightMember
    obtain ⟨row, rowMember, member⟩ := Flatten.mem_flatMap.mp listed
    obtain ⟨component, rowRead⟩ := (OfFn.Basic.mem_ofFn (function := edges)).mp rowMember
    have within : right ∈ edges component := Eq.mpr (congrArg (fun row => right ∈ row) rowRead) member
    obtain ⟨face, side, targetRead⟩ :=
      (triangleEdgeOccurrences_mem_iff (indexed component).triangulation.faces _).mp within
    exact closed.source_disk_ne ordered reversedAbsent host hostSide component face side
      ((congrArg map originalRead).trans (mappedRead.trans (same.trans targetRead.symm)))
  exact Eq.mpr (congrArg List.Nodup (family.edgeOccurrences_eq indexed))
    (Nodup.nodup_append mappedUnique uniqueDisks cross)

/-- Opposite sides of two retained disk faces belong to the same disk.

A radial side identifies its appended center. Two rim sides cannot be
opposite because their original finite boundary occurrences have no
reversed occurrence in the finite faces.
-/
theorem disk_component_eq_of_opposite (closed : DiskClosure source word)
    (ordered : EdgeReordering source.boundary (List.ofFn word).flatten)
    (reversedAbsent : ∀ edge ∈ source.boundary, edge.reverse ∉ triangleEdgeOccurrences source.faces)
    (first last : Fin count) (firstFace : Fin (closed.1.get first).1.length)
    (lastFace : Fin (closed.1.get last).1.length) (firstSide lastSide : Fin 3)
    (opposite : ((closed.1.get last).2.val.triangulation.faces lastFace).edge lastSide =
      (((closed.1.get first).2.val.triangulation.faces firstFace).edge firstSide).reverse) : first = last := by
  let leftDisk := closed.1.get first
  let rightDisk := closed.1.get last
  rcases leftDisk.opposite_component_or_rim rightDisk firstFace lastFace firstSide lastSide opposite with
    same | ⟨firstRim, lastRim⟩
  · exact same
  · let vertex : Fin original → Fin (original + count) := Fin.castAdd count
    let map := VertexSewing.OrientedEdge.map vertex
    let left := leftDisk.rimAt firstFace
    let right := rightDisk.rimAt lastFace
    have firstRead := (congrArg (leftDisk.2.val.triangulation.faces firstFace).edge firstRim).trans
      (leftDisk.rim_side firstFace)
    have lastRead := (congrArg (rightDisk.2.val.triangulation.faces lastFace).edge lastRim).trans
      (rightDisk.rim_side lastFace)
    have lifted : map right.reverse = map left :=
      (VertexSewing.OrientedEdge.map_reverse vertex right).trans
        (lastRead.symm.trans (opposite.trans
          ((congrArg OrientedEdge.reverse firstRead).trans (map left).reverse_reverse)))
    have injective : Function.Injective vertex := fun _ _ same =>
      Fin.ext (congrArg (fun label : Fin (original + count) => label.val) same)
    have native := VertexSewing.OrientedEdge.map_injective vertex injective lifted
    obtain ⟨host, side, reading⟩ := source.boundary_edge_occurs left (closed.source_rim_mem ordered first firstFace)
    exact (reversedAbsent right (closed.source_rim_mem ordered last lastFace)
      ((triangleEdgeOccurrences_mem_iff source.faces _).mpr ⟨host, side, reading.trans native.symm⟩)).elim

/-- Both appended sources of a positive closed contact decode to the same retained disk.

The original bounded row and both side corners are supplied by the exact
attachment decoder. The attached opposition transports to these native
sides, where the radial and rim readbacks force the common disk.
-/
theorem appendedContact_same_disk (closed : DiskClosure source word)
    (ordered : EdgeReordering source.boundary (List.ofFn word).flatten)
    (reversedAbsent : ∀ edge ∈ source.boundary, edge.reverse ∉ triangleEdgeOccurrences source.faces)
    (contact : SourceContact closed.2.val.attachment.indexed.triangulation.faces)
    (leftAppended : sourceCount ≤ contact.left.source.val)
    (rightAppended : sourceCount ≤ contact.right.source.val)
    (order : contact.left.last = cyclicSuccessor (by decide) contact.left.first ∧
      contact.right.last = cyclicSuccessor (by decide) contact.right.first) :
    (closed.2.val.readAppendedSource contact.left leftAppended).val.1 =
      (closed.2.val.readAppendedSource contact.right rightAppended).val.1 := by
  let family := closed.2.val
  let indexed (row : Fin count) := (closed.1.get row).2.val
  let left := family.readAppendedSource contact.left leftAppended
  let right := family.readAppendedSource contact.right rightAppended
  let project (edge : SourceEdge family.attachment.triangles.length) :=
    edge.project family.attachment.indexed.triangulation.faces
  have first := (congrArg project left.property).symm.trans
    (family.embedSource_project indexed (.inr left.val))
  have last := (congrArg project right.property).symm.trans
    (family.embedSource_project indexed (.inr right.val))
  have opposite := last.symm.trans (contact.opposite.trans (congrArg OrientedEdge.reverse first))
  have firstSide := left.val.2.project_eq_edge (faces := (indexed left.val.1).triangulation.faces)
    (family.readAppendedSource_cyclic contact.left leftAppended order.1)
  have lastSide := right.val.2.project_eq_edge (faces := (indexed right.val.1).triangulation.faces)
    (family.readAppendedSource_cyclic contact.right rightAppended order.2)
  exact closed.disk_component_eq_of_opposite ordered reversedAbsent left.val.1 right.val.1
    left.val.2.source right.val.2.source left.val.2.first right.val.2.first
    (lastSide.symm.trans (opposite.trans (congrArg OrientedEdge.reverse firstSide)))

end Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure

end
