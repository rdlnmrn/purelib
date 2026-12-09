module

public import Purelib.Topology.Polygon.Stokes.Relabeling
public import Purelib.Data.Fin.Bijection.Transposition
import Purelib.Topology.Mesh.EdgeCancellation
public import Purelib.Topology.Surface.Triangulation.Euler
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Append
import Purelib.Data.List.Map
import Purelib.Data.List.Flatten
import Purelib.Tactic.QuotientFreeOmega

/-!
# Inserting a new vertex into an original indexed face

The selected original face is replaced by its three oriented edge triangles.
Every old vertex and edge cell keeps its explicit injected index; three new
radial cells are appended after the original internal-cell bank. The original
incidence certificate derives the new incidence without an endpoint search.
-/

public section

namespace Purelib.Topology.Surface.Triangulation.Insertion

open Purelib.Topology.Polygon
open Purelib.Topology.Mesh (EdgeCancellation)
open Purelib.Data.List
open Purelib.Data.Fin (Bijection)
open Purelib.Data.Fin.Bijection

variable {vertexCount faceCount : Nat}

/-- Inject an original vertex into the enlarged bank without changing its natural index. -/
@[expose] def oldVertex (vertex : Fin vertexCount) : Fin (vertexCount + 1) := vertex.castSucc

/-- The appended vertex occupies the final position of the enlarged original vertex bank. -/
@[expose] def newVertex (vertexCount : Nat) : Fin (vertexCount + 1) := Fin.last vertexCount

/-- The three oriented children of an original face retain its old edge occurrences. -/
@[expose] def children (face : Stokes.OrientedTriangle vertexCount) (index : Fin 3) :
    Stokes.OrientedTriangle (vertexCount + 1) :=
  if index.val = 0 then ⟨oldVertex face.first, oldVertex face.second, newVertex vertexCount⟩
  else if index.val = 1 then ⟨oldVertex face.second, oldVertex face.third, newVertex vertexCount⟩
  else ⟨oldVertex face.third, oldVertex face.first, newVertex vertexCount⟩

/-- The three new radial cells are retained after the original internal cells in this order. -/
@[expose] def radialEdges (face : Stokes.OrientedTriangle vertexCount) :
    List (Stokes.OrientedEdge (vertexCount + 1)) :=
  [⟨oldVertex face.second, newVertex vertexCount⟩,
    ⟨oldVertex face.third, newVertex vertexCount⟩,
    ⟨oldVertex face.first, newVertex vertexCount⟩]

/-- A certified enumeration of the unchanged original face indices starts at the selected original face.

This is an index bijection, not a replacement triangulation. Every enumerated
index remains a route into the same original face and realization banks.
-/
@[expose] def faceOrder (selected : Fin (faceCount + 1)) : Bijection (faceCount + 1) (faceCount + 1) :=
  Transposition.transposition 0 selected

/-- The retained enumeration starts at the requested original face index. -/
theorem faceOrder_first (selected : Fin (faceCount + 1)) : (faceOrder selected).forward 0 = selected :=
  Transposition.swapIndices_left 0 selected

/-- Replace the selected original face by three children and retain each other original face through its own index. -/
@[expose] def faces (owner : Stokes.Triangulation vertexCount (faceCount + 1))
    (selected : Fin (faceCount + 1)) (index : Fin (faceCount + 3)) :
    Stokes.OrientedTriangle (vertexCount + 1) :=
  if index.val = 0 then children (owner.faces selected) 0
  else if index.val = 1 then children (owner.faces selected) 1
  else if index.val = 2 then children (owner.faces selected) 2
  else (owner.faces ((faceOrder selected).forward ⟨index.val - 2, by have bound := index.isLt; omega0⟩)).map oldVertex

/-- Every untouched enumeration entry reads its own exact original face through the retained index bijection. -/
theorem faces_retained (owner : Stokes.Triangulation vertexCount (faceCount + 1))
    (selected : Fin (faceCount + 1)) (index : Fin faceCount) :
    faces owner selected index.succ.succ.succ =
      (owner.faces ((faceOrder selected).forward index.succ)).map oldVertex := by
  have notZero : index.succ.succ.succ.val ≠ 0 := by change index.val + 1 + 1 + 1 ≠ 0; omega0
  have notOne : index.succ.succ.succ.val ≠ 1 := by change index.val + 1 + 1 + 1 ≠ 1; omega0
  have notTwo : index.succ.succ.succ.val ≠ 2 := by change index.val + 1 + 1 + 1 ≠ 2; omega0
  dsimp only [faces]
  rewrite [ite_eq_right notZero, ite_eq_right notOne, ite_eq_right notTwo]
  apply congrArg (Stokes.OrientedTriangle.map oldVertex)
  apply congrArg owner.faces
  apply congrArg (faceOrder selected).forward
  apply Fin.ext
  change index.val + 1 + 1 + 1 - 2 = index.val + 1
  omega0

/-- The actual three child boundaries give the old boundary and the three new radial pairs. -/
private theorem children_reordering (face : Stokes.OrientedTriangle vertexCount) :
    Stokes.EdgeReordering (Stokes.triangleEdgeOccurrences (children face))
      ((face.map oldVertex).boundary ++ Stokes.pairedEdgeOccurrences (radialEdges face)) := by
  let a := oldVertex face.first
  let b := oldVertex face.second
  let c := oldVertex face.third
  let p := newVertex vertexCount
  change Stokes.EdgeReordering
    [⟨a, b⟩, ⟨b, p⟩, ⟨p, a⟩, ⟨b, c⟩, ⟨c, p⟩, ⟨p, b⟩, ⟨c, a⟩, ⟨a, p⟩, ⟨p, c⟩]
    [⟨a, b⟩, ⟨b, c⟩, ⟨c, a⟩, ⟨b, p⟩, ⟨p, b⟩, ⟨c, p⟩, ⟨p, c⟩, ⟨a, p⟩, ⟨p, a⟩]
  apply Stokes.EdgeReordering.cons ⟨a, b⟩
  apply Stokes.EdgeReordering.trans (Stokes.EdgeReordering.symm
    (EdgeCancellation.EdgeReordering.move_head ⟨b, c⟩ [⟨b, p⟩, ⟨p, a⟩]
      [⟨c, p⟩, ⟨p, b⟩, ⟨c, a⟩, ⟨a, p⟩, ⟨p, c⟩]))
  apply Stokes.EdgeReordering.cons ⟨b, c⟩
  apply Stokes.EdgeReordering.trans (Stokes.EdgeReordering.symm
    (EdgeCancellation.EdgeReordering.move_head ⟨c, a⟩ [⟨b, p⟩, ⟨p, a⟩, ⟨c, p⟩, ⟨p, b⟩]
      [⟨a, p⟩, ⟨p, c⟩]))
  apply Stokes.EdgeReordering.cons ⟨c, a⟩
  apply Stokes.EdgeReordering.cons ⟨b, p⟩
  apply Stokes.EdgeReordering.trans (Stokes.EdgeReordering.symm
    (EdgeCancellation.EdgeReordering.move_head ⟨p, b⟩ [⟨p, a⟩, ⟨c, p⟩] [⟨a, p⟩, ⟨p, c⟩]))
  apply Stokes.EdgeReordering.cons ⟨p, b⟩
  apply Stokes.EdgeReordering.trans (Stokes.EdgeReordering.symm
    (EdgeCancellation.EdgeReordering.move_head ⟨c, p⟩ [⟨p, a⟩] [⟨a, p⟩, ⟨p, c⟩]))
  apply Stokes.EdgeReordering.cons ⟨c, p⟩
  apply Stokes.EdgeReordering.trans (Stokes.EdgeReordering.symm
    (EdgeCancellation.EdgeReordering.move_head ⟨p, c⟩ [⟨p, a⟩, ⟨a, p⟩] []))
  apply Stokes.EdgeReordering.cons ⟨p, c⟩
  exact .swap ⟨p, a⟩ ⟨a, p⟩ []

/-- The complete new face-edge bank separates the children from the mapped unchanged original tail. -/
private theorem occurrences (owner : Stokes.Triangulation vertexCount (faceCount + 1))
    (selected : Fin (faceCount + 1)) :
    Stokes.triangleEdgeOccurrences (faces owner selected) =
      Stokes.triangleEdgeOccurrences (children (owner.faces selected)) ++
        Stokes.triangleEdgeOccurrences (fun index : Fin faceCount =>
          (owner.faces ((faceOrder selected).forward index.succ)).map oldVertex) := by
  have tail : List.ofFn (fun index : Fin faceCount => faces owner selected index.succ.succ.succ) =
      List.ofFn (fun index : Fin faceCount => (owner.faces ((faceOrder selected).forward index.succ)).map oldVertex) :=
    OfFn.Basic.ofFn_congr (faces_retained owner selected)
  unfold Stokes.triangleEdgeOccurrences
  rewrite [OfFn.Basic.ofFn_succ, OfFn.Basic.ofFn_succ, OfFn.Basic.ofFn_succ]
  rewrite [Flatten.flatMap_cons, Flatten.flatMap_cons, Flatten.flatMap_cons]
  rewrite [tail]
  rfl

/-- Construct face insertion at the requested original index from its original occurrence banks and three new cells. -/
@[expose] def ofFace (owner : Stokes.Triangulation vertexCount (faceCount + 1))
    (selected : Fin (faceCount + 1)) :
    Stokes.Triangulation (vertexCount + 1) (faceCount + 3) where
  faces := faces owner selected
  boundary := owner.boundary.map (Stokes.OrientedEdge.map oldVertex)
  internalEdges := owner.internalEdges.map (Stokes.OrientedEdge.map oldVertex) ++ radialEdges (owner.faces selected)
  incidence := by
    let old := owner.mapVertices oldVertex
    let remaining := Stokes.triangleEdgeOccurrences
      (fun index : Fin faceCount => (owner.faces ((faceOrder selected).forward index.succ)).map oldVertex)
    let radial := Stokes.pairedEdgeOccurrences (radialEdges (owner.faces selected))
    have children := EdgeCancellation.EdgeReordering.append_right (children_reordering (owner.faces selected)) remaining
    have swapped := EdgeCancellation.EdgeReordering.append_left ((owner.faces selected).map oldVertex).boundary
      (EdgeCancellation.EdgeReordering.append_swap radial remaining [])
    dsimp only [old, Stokes.Triangulation.mapVertices, radial] at swapped
    have oldOccurrences : Stokes.triangleEdgeOccurrences
        (fun index => (owner.faces ((faceOrder selected).forward index)).map oldVertex) =
        ((owner.faces selected).map oldVertex).boundary ++ remaining := by
      unfold Stokes.triangleEdgeOccurrences
      rewrite [OfFn.Basic.ofFn_succ, faceOrder_first]
      rfl
    have replaced : Stokes.EdgeReordering (Stokes.triangleEdgeOccurrences (faces owner selected))
        (Stokes.triangleEdgeOccurrences
          (fun index => (owner.faces ((faceOrder selected).forward index)).map oldVertex) ++ radial) := by
      rewrite [occurrences, oldOccurrences]
      exact children.trans (by
        dsimp only [old, Stokes.Triangulation.mapVertices, radial]
        simpa only [Append.append_assoc, Append.append_nil] using swapped)
    have originalOrdering := Stokes.triangleEdgeOccurrences_reindex old.faces (faceOrder selected)
    have ordered := replaced.trans (EdgeCancellation.EdgeReordering.append_right
      (originalOrdering.trans old.incidence) radial)
    dsimp only [old, Stokes.Triangulation.mapVertices, radial] at ordered
    rewrite [Stokes.pairedEdgeOccurrences_append]
    exact (by simpa only [Append.append_assoc] using ordered)

/-- Face insertion retains precisely the old boundary-cell count. -/
theorem boundary_count (owner : Stokes.Triangulation vertexCount (faceCount + 1))
    (selected : Fin (faceCount + 1)) :
    (ofFace owner selected).boundary.length = owner.boundary.length := Map.length_map _ _

/-- Face insertion appends exactly the three actual new radial cells. -/
theorem internal_count (owner : Stokes.Triangulation vertexCount (faceCount + 1))
    (selected : Fin (faceCount + 1)) :
    (ofFace owner selected).internalEdges.length = owner.internalEdges.length + 3 := by
  change (owner.internalEdges.map (Stokes.OrientedEdge.map oldVertex) ++ radialEdges (owner.faces selected)).length = _
  rewrite [Append.length_append, Map.length_map]
  rfl

/-- The independently computed nominal cell counts prove Euler preservation for actual face insertion. -/
theorem euler_preserved (owner : Stokes.Triangulation vertexCount (faceCount + 1))
    (selected : Fin (faceCount + 1)) :
    (ofFace owner selected).eulerCharacteristic = owner.eulerCharacteristic := by
  unfold Stokes.Triangulation.eulerCharacteristic
  rewrite [boundary_count, internal_count]
  omega0

end Purelib.Topology.Surface.Triangulation.Insertion
