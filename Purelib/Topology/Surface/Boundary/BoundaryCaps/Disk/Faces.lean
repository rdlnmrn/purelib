module

public import Purelib.Topology.Surface.Boundary.BoundaryCaps.Disk
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Topology.Polygon.Stokes.Occurrences
import Purelib.Topology.Surface.Sewing.VertexSewing

/-! # The original bounded rim position of each retained disk face -/

public section

namespace Purelib.Topology.Surface.Boundary.BoundaryCaps.Disk

open Purelib.Data.List
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Surface.Sewing

variable {original count : Nat} {component : Fin count} {word : List (OrientedEdge original)}

/-- The exact saved disk has one indexed face at each original rim position. -/
theorem word_length (disk : Disk component word) : disk.1.length = word.length :=
  (congrArg List.length disk.2.property.2).trans
    ((fan_length _ _).trans (Map.length_map _ word))

/-- Each saved disk face has its own center followed by the original rim endpoints in opposite order.

The natural face index is the same bounded position of the saved rim.
Only the original list and indexed-face readbacks are used.
-/
theorem face_eq (disk : Disk component word) (index : Fin disk.1.length) :
    let edge := word.get (Fin.cast disk.word_length index)
    disk.2.val.triangulation.faces index =
      ⟨Fin.natAdd original component, Fin.castAdd count edge.finish, Fin.castAdd count edge.start⟩ := by
  let indexed := disk.2.val
  let vertex : Fin original → Fin (original + count) := Fin.castAdd count
  let center := Fin.natAdd original component
  let face (edge : OrientedEdge (original + count)) : OrientedTriangle (original + count) :=
    ⟨center, edge.finish, edge.start⟩
  let map := VertexSewing.OrientedEdge.map vertex
  let middle := word.map map
  let source := Fin.cast disk.word_length index
  have listed : disk.1 = middle.map face := disk.2.property.2
  have atTable : index.val < (List.ofFn indexed.faces).length :=
    index.isLt.trans_eq OfFn.Basic.length_ofFn.symm
  have atMiddle : index.val < middle.length := source.isLt.trans_eq (Map.length_map map word).symm
  have atFaces : index.val < (middle.map face).length := atMiddle.trans_eq (Map.length_map face middle).symm
  have row : (List.ofFn indexed.faces)[index.val]'atTable = (middle.map face)[index.val]'atFaces :=
    getElem_congr (indexed.faces_eq.trans listed) rfl atTable
  have cell := Map.getElem_map face middle index.val atMiddle atFaces
  have rim := Map.getElem_map map word index.val source.isLt atMiddle
  exact (indexed.triangulation_faces index).trans
    ((OfFn.Basic.getElem_ofFn indexed.faces index atTable).symm.trans
      (row.trans (cell.trans (congrArg face rim))))

/-- The opposite original rim edge is side one of the same indexed disk face. -/
theorem rim_side (disk : Disk component word) (index : Fin disk.1.length) :
    (disk.2.val.triangulation.faces index).edge 1 =
      (VertexSewing.OrientedEdge.map (Fin.castAdd count) (word.get (Fin.cast disk.word_length index))).reverse :=
  (congrArg (fun face => face.edge 1) (disk.face_eq index)).trans (OrientedTriangle.edge_one _)

/-- The opposite original rim edge occurs in the same retained disk face. -/
theorem rim_mem (disk : Disk component word) (index : Fin disk.1.length) :
    (VertexSewing.OrientedEdge.map (Fin.castAdd count) (word.get (Fin.cast disk.word_length index))).reverse ∈
      (disk.2.val.triangulation.faces index).boundary :=
  (OrientedTriangle.boundary_mem_iff _ _).mpr ⟨1, disk.rim_side index⟩

end Purelib.Topology.Surface.Boundary.BoundaryCaps.Disk

end
