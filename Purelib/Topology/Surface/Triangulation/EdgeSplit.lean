module

public import Purelib.Topology.Surface.Triangulation.Insertion.Incidence
public import Purelib.Topology.Surface.Triangulation.Incidence
import Purelib.Topology.Polygon.Stokes.Relabeling
import Purelib.Topology.Mesh.EdgeCancellation
import Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces
import Purelib.Data.List.Prefix.Take
import Purelib.Data.List.Map
import Purelib.Data.List.Append
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Flatten
import Purelib.Data.Fin.Cases
import Purelib.Tactic.QuotientFreeOmega

/-!
# Splitting original boundary edge cells

The requested bounded boundary cell identifies its same original face-edge
occurrence through the original incidence cache. Two children replace that
face in its actual cyclic edge order. Both new boundary halves retain the
original cell as parent; every other original cell remains a separate bank
occurrence, and one radial cell is appended.
-/

public section

namespace Purelib.Topology.Surface.Triangulation.EdgeSplit

open Purelib.Topology.Polygon
open Purelib.Topology.Mesh (EdgeCancellation)
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Surface.Triangulation.Insertion (oldVertex newVertex faceOrder faceOrder_first)
open Purelib.Data.List
open Purelib.Data.Fin

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount (faceCount + 1)}
  {sourceGluing : Gluing owner}

/-- Split a retained oriented triangle at the outgoing edge of its given corner slot. -/
@[expose] def childrenOf (triangle : Stokes.OrientedTriangle vertexCount) (slot : Fin 3) (position : Fin 2) :
    Stokes.OrientedTriangle (vertexCount + 1) :=
  let corner := SewnPrimitiveFaces.corner triangle
  if position.val = 0 then
    ⟨oldVertex (corner slot), newVertex vertexCount, oldVertex (corner (Corner.previousPosition slot))⟩
  else
    ⟨newVertex vertexCount, oldVertex (corner (Corner.nextPosition slot)),
      oldVertex (corner (Corner.previousPosition slot))⟩

/-- The two actual child faces retain the original edge occurrence and its same opposite vertex. -/
@[expose] def children (selected : Corner owner) (position : Fin 2) : Stokes.OrientedTriangle (vertexCount + 1) :=
  childrenOf (owner.faces selected.face) selected.position position

/-- The two boundary halves retain the actual selected cell's ordered endpoints and the appended vertex. -/
@[expose] def boundaryHalves (selected : Corner owner) : List (Stokes.OrientedEdge (vertexCount + 1)) :=
  [⟨oldVertex selected.vertex, newVertex vertexCount⟩, ⟨newVertex vertexCount, oldVertex selected.next.vertex⟩]

/-- The appended radial cell joins the same inserted point to the original opposite vertex. -/
@[expose] def radialEdge (selected : Corner owner) : Stokes.OrientedEdge (vertexCount + 1) :=
  ⟨newVertex vertexCount, oldVertex selected.previous.vertex⟩

/-- Replace one original face by its two actual children while preserving the untouched original-index view. -/
@[expose] def faces (selected : Corner owner) (index : Fin (faceCount + 2)) :
    Stokes.OrientedTriangle (vertexCount + 1) :=
  if index.val = 0 then children selected 0
  else if index.val = 1 then children selected 1
  else (owner.faces ((faceOrder selected.face).forward
    ⟨index.val - 1, by have bound := index.isLt; omega0⟩)).map oldVertex

/-- Every untouched target face reads its same original bounded face through the certified view. -/
theorem faces_retained (selected : Corner owner) (index : Fin faceCount) :
    faces selected index.succ.succ =
      (owner.faces ((faceOrder selected.face).forward index.succ)).map oldVertex := by
  have notZero : index.succ.succ.val ≠ 0 := by change index.val + 1 + 1 ≠ 0; omega0
  have notOne : index.succ.succ.val ≠ 1 := by change index.val + 1 + 1 ≠ 1; omega0
  dsimp only [faces]
  rewrite [ite_eq_right notZero, ite_eq_right notOne]
  apply congrArg (Stokes.OrientedTriangle.map oldVertex)
  apply congrArg owner.faces
  apply congrArg (faceOrder selected.face).forward
  apply Fin.ext
  change index.val + 1 + 1 - 1 = index.val + 1
  omega0

/-- Embed an untouched original face by its same inverse original-index enumeration coordinate. -/
@[expose] def oldFace (selected index : Fin (faceCount + 1)) : Fin (faceCount + 2) :=
  ⟨((faceOrder selected).backward index).val + 1, by
    have bound := ((faceOrder selected).backward index).isLt
    omega0⟩

/-- Every untouched target face reads its exact original ordered vertices at its original bounded parent index. -/
theorem oldFace_readback (selected : Corner owner) (index : Fin (faceCount + 1))
    (different : index ≠ selected.face) :
    faces selected (oldFace selected.face index) = (owner.faces index).map oldVertex := by
  let frame := (faceOrder selected.face).backward index
  have positive : 0 < frame.val := by
    have nonzero : frame.val ≠ 0 := by
      intro zero
      have restored := (faceOrder selected.face).forward_backward index
      have first : frame = 0 := Fin.ext zero
      change (faceOrder selected.face).forward frame = index at restored
      rewrite [first, faceOrder_first] at restored
      exact different restored.symm
    omega0
  have notZero : (oldFace selected.face index).val ≠ 0 := by change frame.val + 1 ≠ 0; omega0
  have notOne : (oldFace selected.face index).val ≠ 1 := by change frame.val + 1 ≠ 1; omega0
  dsimp only [faces]
  rewrite [ite_eq_right notZero, ite_eq_right notOne]
  apply congrArg (Stokes.OrientedTriangle.map oldVertex)
  apply congrArg owner.faces
  have coordinate : (⟨(oldFace selected.face index).val - 1, by
      have bound := (oldFace selected.face index).isLt
      omega0⟩ : Fin (faceCount + 1)) = frame := by
    apply Fin.ext
    change frame.val + 1 - 1 = frame.val
    omega0
  exact (congrArg (faceOrder selected.face).forward coordinate).trans
    ((faceOrder selected.face).forward_backward index)

/-- Cyclic reordering starts the original selected face boundary at its requested outgoing occurrence. -/
theorem selected_boundary (selected : Corner owner) :
    Stokes.EdgeReordering (owner.faces selected.face).boundary
      [selected.edge, selected.next.edge, selected.previous.edge] := by
  let face := owner.faces selected.face
  rcases Cases.three selected.position with zero | one | two
  · cases selected with
    | mk index position =>
      cases zero
      exact EdgeCancellation.EdgeReordering.refl _
  · cases selected with
    | mk index position =>
      cases one
      exact EdgeCancellation.EdgeReordering.move_head
        ⟨face.first, face.second⟩ [⟨face.second, face.third⟩, ⟨face.third, face.first⟩] []
  · cases selected with
    | mk index position =>
      cases two
      exact (EdgeCancellation.EdgeReordering.move_head
        ⟨face.first, face.second⟩ [⟨face.second, face.third⟩, ⟨face.third, face.first⟩] []).trans
        (EdgeCancellation.EdgeReordering.move_head
          ⟨face.second, face.third⟩ [⟨face.third, face.first⟩, ⟨face.first, face.second⟩] [])

/-- The actual child boundaries contain the two boundary halves, the other two old edges and the new radial pair. -/
theorem children_reordering (selected : Corner owner) :
    Stokes.EdgeReordering (Stokes.triangleEdgeOccurrences (children selected))
      (boundaryHalves selected ++ [selected.next.edge.map oldVertex, selected.previous.edge.map oldVertex] ++
        Stokes.pairedEdgeOccurrences [radialEdge selected]) := by
  let a := oldVertex selected.vertex
  let b := oldVertex selected.next.vertex
  let c := oldVertex selected.previous.vertex
  let p := newVertex vertexCount
  have nextNext : selected.next.next.vertex = selected.previous.vertex := by
    apply congrArg Corner.vertex
    apply Corner.ext
    · rfl
    · change Corner.nextPosition (Corner.nextPosition selected.position) = Corner.previousPosition selected.position
      rcases Cases.three selected.position with position | position | position <;>
        rewrite [position] <;> rfl
  have previousNext := congrArg Corner.vertex (Corner.next_previous selected)
  rewrite [show selected.next.edge.map oldVertex = (⟨b, c⟩ : Stokes.OrientedEdge (vertexCount + 1)) from
    congrArg (fun finish => (⟨b, oldVertex finish⟩ : Stokes.OrientedEdge (vertexCount + 1))) nextNext,
    show selected.previous.edge.map oldVertex = (⟨c, a⟩ : Stokes.OrientedEdge (vertexCount + 1)) from
    congrArg (fun finish => (⟨c, oldVertex finish⟩ : Stokes.OrientedEdge (vertexCount + 1))) previousNext]
  change Stokes.EdgeReordering [⟨a, p⟩, ⟨p, c⟩, ⟨c, a⟩, ⟨p, b⟩, ⟨b, c⟩, ⟨c, p⟩]
    [⟨a, p⟩, ⟨p, b⟩, ⟨b, c⟩, ⟨c, a⟩, ⟨p, c⟩, ⟨c, p⟩]
  apply Stokes.EdgeReordering.cons ⟨a, p⟩
  apply Stokes.EdgeReordering.trans (Stokes.EdgeReordering.symm
    (EdgeCancellation.EdgeReordering.move_head ⟨p, b⟩ [⟨p, c⟩, ⟨c, a⟩] [⟨b, c⟩, ⟨c, p⟩]))
  apply Stokes.EdgeReordering.cons ⟨p, b⟩
  apply Stokes.EdgeReordering.trans (Stokes.EdgeReordering.symm
    (EdgeCancellation.EdgeReordering.move_head ⟨b, c⟩ [⟨p, c⟩, ⟨c, a⟩] [⟨c, p⟩]))
  apply Stokes.EdgeReordering.cons ⟨b, c⟩
  exact .swap ⟨p, c⟩ ⟨c, a⟩ [⟨c, p⟩]

/-- The complete target face occurrence bank keeps the two children before the same untouched original tail. -/
private theorem occurrences (selected : Corner owner) :
    Stokes.triangleEdgeOccurrences (faces selected) =
      Stokes.triangleEdgeOccurrences (children selected) ++
        Stokes.triangleEdgeOccurrences (fun index : Fin faceCount =>
          (owner.faces ((faceOrder selected.face).forward index.succ)).map oldVertex) := by
  have tail := OfFn.Basic.ofFn_congr (faces_retained selected)
  unfold Stokes.triangleEdgeOccurrences
  rewrite [OfFn.Basic.ofFn_succ, OfFn.Basic.ofFn_succ, Flatten.flatMap_cons, Flatten.flatMap_cons, tail]
  rfl

/-- Removing the exact selected boundary occurrence leaves the same original remaining incidence banks. -/
private theorem remaining_incidence (checked : Incidence sourceGluing) (index : Fin owner.boundary.length) :
    let selected := checked.corner (.boundary index)
    Stokes.EdgeReordering
      ([selected.next.edge.map oldVertex, selected.previous.edge.map oldVertex] ++
        Stokes.triangleEdgeOccurrences (fun remaining : Fin faceCount =>
          (owner.faces ((faceOrder selected.face).forward remaining.succ)).map oldVertex))
      ((owner.boundary.take index.val).map (Stokes.OrientedEdge.map oldVertex) ++
        (owner.boundary.drop (index.val + 1)).map (Stokes.OrientedEdge.map oldVertex) ++
        Stokes.pairedEdgeOccurrences (owner.internalEdges.map (Stokes.OrientedEdge.map oldVertex))) := by
  let selected := checked.corner (.boundary index)
  let tail := Stokes.triangleEdgeOccurrences (fun remaining : Fin faceCount =>
    (owner.faces ((faceOrder selected.face).forward remaining.succ)).map oldVertex)
  have old := (Stokes.triangleEdgeOccurrences_reindex (fun position => (owner.faces position).map oldVertex)
    (faceOrder selected.face)).trans ((owner.mapVertices oldVertex).incidence)
  have sourceOccurrences : Stokes.triangleEdgeOccurrences
      (fun position => (owner.faces ((faceOrder selected.face).forward position)).map oldVertex) =
      ((owner.faces selected.face).map oldVertex).boundary ++ tail := by
    unfold Stokes.triangleEdgeOccurrences
    rewrite [OfFn.Basic.ofFn_succ, faceOrder_first]
    rfl
  rewrite [sourceOccurrences] at old
  have reordered := (EdgeCancellation.EdgeReordering.append_right
    ((selected_boundary selected).map oldVertex).symm tail).trans old
  have selectedEdge : selected.edge = owner.boundary[index.val]'index.isLt := by
    have same := checked.slot_edge selected
    rewrite [checked.slot_corner] at same
    exact same.symm
  have originalSplit := Prefix.Take.take_getElem_drop owner.boundary index.val index.isLt
  have split := congrArg (List.map (Stokes.OrientedEdge.map oldVertex)) originalSplit
  rewrite [Map.map_append, List.map_cons] at split
  have cancelled : Stokes.EdgeReordering
      ((selected.edge.map oldVertex) :: (selected.next.edge.map oldVertex) ::
        (selected.previous.edge.map oldVertex) :: tail)
      ((owner.boundary.take index.val).map (Stokes.OrientedEdge.map oldVertex) ++
        (selected.edge.map oldVertex) ::
          ((owner.boundary.drop (index.val + 1)).map (Stokes.OrientedEdge.map oldVertex) ++
          Stokes.pairedEdgeOccurrences (owner.internalEdges.map (Stokes.OrientedEdge.map oldVertex)))) := by
    rewrite [← selectedEdge] at split
    dsimp only [Stokes.Triangulation.mapVertices] at reordered
    rewrite [← split] at reordered
    exact (by
      simpa only [List.map_cons, List.map_nil, List.nil_append, List.cons_append, Append.append_assoc] using reordered)
  have removed := Stokes.EdgeReordering.remove_same (beforeLeft := [])
    (beforeRight := (owner.boundary.take index.val).map (Stokes.OrientedEdge.map oldVertex))
    (afterLeft := [selected.next.edge.map oldVertex, selected.previous.edge.map oldVertex] ++ tail)
    (afterRight := (owner.boundary.drop (index.val + 1)).map (Stokes.OrientedEdge.map oldVertex) ++
      Stokes.pairedEdgeOccurrences (owner.internalEdges.map (Stokes.OrientedEdge.map oldVertex))) cancelled
  exact (by simpa only [List.nil_append, Append.append_assoc] using removed)

/-- Split the requested original boundary cell using its actual cached corner and retain all original parents. -/
@[expose] def ofBoundary (checked : Incidence sourceGluing) (index : Fin owner.boundary.length) :
    Stokes.Triangulation (vertexCount + 1) (faceCount + 2) :=
  let selected := checked.corner (.boundary index)
  let before := (owner.boundary.take index.val).map (Stokes.OrientedEdge.map oldVertex)
  let after := (owner.boundary.drop (index.val + 1)).map (Stokes.OrientedEdge.map oldVertex)
  let internalEdges := owner.internalEdges.map (Stokes.OrientedEdge.map oldVertex) ++ [radialEdge selected]
  { faces := faces selected
    boundary := boundaryHalves selected ++ before ++ after
    internalEdges
    incidence := by
      let tail := Stokes.triangleEdgeOccurrences (fun remaining : Fin faceCount =>
        (owner.faces ((faceOrder selected.face).forward remaining.succ)).map oldVertex)
      let radial := Stokes.pairedEdgeOccurrences [radialEdge selected]
      have replaced := EdgeCancellation.EdgeReordering.append_right (children_reordering selected) tail
      have moved := EdgeCancellation.EdgeReordering.append_left
        (boundaryHalves selected ++ [selected.next.edge.map oldVertex, selected.previous.edge.map oldVertex])
        (EdgeCancellation.EdgeReordering.append_swap radial tail [])
      have children : Stokes.EdgeReordering (Stokes.triangleEdgeOccurrences (faces selected))
          (boundaryHalves selected ++
            ([selected.next.edge.map oldVertex, selected.previous.edge.map oldVertex] ++ tail) ++ radial) := by
        rewrite [occurrences]
        exact replaced.trans (by simpa only [Append.append_assoc, Append.append_nil] using moved)
      have remaining := EdgeCancellation.EdgeReordering.append_left (boundaryHalves selected)
        (EdgeCancellation.EdgeReordering.append_right (remaining_incidence checked index) radial)
      rewrite [Stokes.pairedEdgeOccurrences_append]
      exact children.trans (by simpa only [Append.append_assoc] using remaining) }

/-- Actual boundary splitting replaces one boundary cell by its two halves. -/
theorem boundary_count (checked : Incidence sourceGluing) (index : Fin owner.boundary.length) :
    (ofBoundary checked index).boundary.length = owner.boundary.length + 1 := by
  change (boundaryHalves (checked.corner (.boundary index)) ++
    (owner.boundary.take index.val).map (Stokes.OrientedEdge.map oldVertex) ++
    (owner.boundary.drop (index.val + 1)).map (Stokes.OrientedEdge.map oldVertex)).length = _
  rewrite [Append.length_append, Append.length_append, Map.length_map, Map.length_map,
    Prefix.Take.length_take_of_le (Nat.le_of_lt index.isLt), Prefix.Take.length_drop]
  change 2 + index.val + (owner.boundary.length - (index.val + 1)) = _
  have bound := index.isLt
  omega0

/-- Actual boundary splitting appends one new radial cell after every unchanged original internal cell. -/
theorem internal_count (checked : Incidence sourceGluing) (index : Fin owner.boundary.length) :
    (ofBoundary checked index).internalEdges.length = owner.internalEdges.length + 1 := by
  change (owner.internalEdges.map (Stokes.OrientedEdge.map oldVertex) ++ [_]).length = _
  rewrite [Append.length_append, Map.length_map]
  rfl

/-- Independently counted vertices, faces and edge cells prove Euler preservation for the actual boundary move. -/
theorem euler_preserved (checked : Incidence sourceGluing) (index : Fin owner.boundary.length) :
    (ofBoundary checked index).eulerCharacteristic = owner.eulerCharacteristic := by
  unfold Stokes.Triangulation.eulerCharacteristic
  rewrite [boundary_count, internal_count]
  omega0

end Purelib.Topology.Surface.Triangulation.EdgeSplit
