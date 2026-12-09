module
import Purelib.Data.List.Map

public import Purelib.Topology.Surface.Triangulation.EdgeSplit.Incidence
import Purelib.Topology.Surface.Triangulation.Link
import Purelib.Data.Fin.Bijection.Transposition
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Flatten
import Purelib.Data.List.Append
import Purelib.Data.List.Prefix.Take
import Purelib.Topology.Mesh.EdgeCancellation

/-!
# Original-cell interior edge subdivision

Both incident faces remain indexed by the original owner and the two original
oriented cell slots. A certified face enumeration routes its first two entries
into those same original face parents without replacing the source owner.
-/

public section

namespace Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior

open Purelib.Topology.Polygon
open Purelib.Topology.Mesh (EdgeCancellation)
open Purelib.Data.List
open Purelib.Data.Fin (Bijection)
open Purelib.Data.Fin.Bijection

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount (faceCount + 1)}
  {sourceGluing : Gluing owner}

/-- The two actual original opposite cell occurrences belong to different original distinct-vertex face parents. -/
theorem original_faces_ne (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length) :
    (checked.corner (.interior selected true)).face ≠ (checked.corner (.interior selected false)).face :=
  Corner.edge_reverse_face_ne checked.distinctFaces _ _
    (checked.mate_edge _ _ (checked.mate_internal_corner selected false))

/-- Two different original incident faces provide the bound for the second enumeration position. -/
theorem face_count (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length) :
    1 < faceCount + 1 := by
  let first := checked.corner (.interior selected false)
  let second := checked.corner (.interior selected true)
  have different := original_faces_ne checked selected
  by_cases firstZero : first.face.val = 0
  · have secondNonzero : second.face.val ≠ 0 := fun equal => different (Fin.ext (equal.trans firstZero.symm))
    have bound := second.face.isLt
    omega0
  · have bound := first.face.isLt
    omega0

/-- The second retained enumeration position has its bound derived from the actual original opposite face parents. -/
@[expose] def secondIndex (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length) :
    Fin (faceCount + 1) := ⟨1, face_count checked selected⟩

/-- Enumerate the same unchanged original faces beginning with the two actual selected opposite occurrences. -/
@[expose] def faceOrder (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length) :
    Bijection (faceCount + 1) (faceCount + 1) :=
  let first := checked.corner (.interior selected false)
  let second := checked.corner (.interior selected true)
  let initial := Transposition.transposition 0 first.face
  initial.comp (Transposition.transposition (secondIndex checked selected) (initial.backward second.face))

/-- The selected second original face has an enumeration coordinate different from the first one. -/
private theorem second_coordinate_ne_zero (checked : Incidence sourceGluing)
    (selected : Fin owner.internalEdges.length) :
    (Transposition.transposition 0 (checked.corner (.interior selected false)).face).backward
      (checked.corner (.interior selected true)).face ≠ 0 := by
  intro zero
  let initial := Transposition.transposition 0 (checked.corner (.interior selected false)).face
  have restored := initial.forward_backward (checked.corner (.interior selected true)).face
  change initial.backward (checked.corner (.interior selected true)).face = 0 at zero
  rewrite [zero] at restored
  have first : initial.forward 0 = (checked.corner (.interior selected false)).face := by
    change Transposition.swapIndices 0 (checked.corner (.interior selected false)).face 0 = _
    exact Transposition.swapIndices_left 0 (checked.corner (.interior selected false)).face
  rewrite [first] at restored
  exact original_faces_ne checked selected restored.symm

/-- The first enumeration entry reads the same original forward occurrence's face parent. -/
theorem faceOrder_first (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length) :
    (faceOrder checked selected).forward 0 = (checked.corner (.interior selected false)).face := by
  have notOne : (0 : Fin (faceCount + 1)) ≠ secondIndex checked selected := by
    intro same
    have values := congrArg Fin.val same
    exact (by decide : (0 : Nat) ≠ 1) values
  have notSecond : (0 : Fin (faceCount + 1)) ≠
      (Transposition.transposition 0 (checked.corner (.interior selected false)).face).backward
        (checked.corner (.interior selected true)).face := fun same =>
    second_coordinate_ne_zero checked selected same.symm
  dsimp only [faceOrder, Bijection.comp, Transposition.transposition]
  dsimp only [Transposition.transposition] at notSecond
  rewrite [Transposition.swapIndices_of_ne notOne notSecond]
  exact Transposition.swapIndices_left 0 (checked.corner (.interior selected false)).face

/-- The second enumeration entry reads the same original opposite occurrence's face parent. -/
theorem faceOrder_second (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length) :
    (faceOrder checked selected).forward (secondIndex checked selected) =
      (checked.corner (.interior selected true)).face := by
  dsimp only [faceOrder, Bijection.comp, Transposition.transposition]
  rewrite [Transposition.swapIndices_left]
  exact Transposition.swapIndices_involutive 0 (checked.corner (.interior selected false)).face
    (checked.corner (.interior selected true)).face

/-- Read the four children from the two retained oriented source triangles and selected slots. -/
@[expose] def childrenOfPair (first last : Stokes.OrientedTriangle vertexCount) (firstSlot lastSlot : Fin 3)
    (position : Fin 4) : Stokes.OrientedTriangle (vertexCount + 1) :=
  if forward : position.val < 2 then
    EdgeSplit.childrenOf first firstSlot ⟨position.val, forward⟩
  else EdgeSplit.childrenOf last lastSlot ⟨position.val - 2, by have bound := position.isLt; omega0⟩

/-- The four actual children retain both original opposite occurrences and the same appended vertex. -/
@[expose] def children (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (position : Fin 4) : Stokes.OrientedTriangle (vertexCount + 1) :=
  let first := checked.corner (.interior selected false)
  let last := checked.corner (.interior selected true)
  childrenOfPair (owner.faces first.face) (owner.faces last.face) first.position last.position position

/-- Each actual child position keeps its original bounded index in the enlarged face bank. -/
@[expose] def childFace (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (position : Fin 4) : Fin (faceCount + 3) :=
  ⟨position.val, by have enough := face_count checked selected; have bound := position.isLt; omega0⟩

/-- Read one enlarged face using a given ordering of the same source faces. -/
@[expose] def facesInOrder (newChildren : Fin 4 → Stokes.OrientedTriangle (vertexCount + 1))
    (forward : Fin (faceCount + 1) → Fin (faceCount + 1))
    (index : Fin (faceCount + 3)) : Stokes.OrientedTriangle (vertexCount + 1) :=
  if child : index.val < 4 then newChildren ⟨index.val, child⟩
  else (owner.faces (forward ⟨index.val - 2, by have bound := index.isLt; omega0⟩)).map Insertion.oldVertex

/-- The enlarged face bank begins with four actual children and keeps every untouched original face parent. -/
@[expose] def faces (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (index : Fin (faceCount + 3)) : Stokes.OrientedTriangle (vertexCount + 1) :=
  facesInOrder (owner := owner) (children checked selected) (faceOrder checked selected).forward index

/-- Every actual target child keeps the same original oriented parent and bounded child occurrence. -/
theorem faces_child (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (position : Fin 4) : faces checked selected (childFace checked selected position) =
      children checked selected position := by
  dsimp only [faces, facesInOrder, childFace]
  rewrite [dite_eq_left position.isLt]
  rfl

/-- An untouched original face retains its exact bounded inverse enumeration coordinate in the target bank. -/
@[expose] def oldFace (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (index : Fin (faceCount + 1)) : Fin (faceCount + 3) :=
  ⟨((faceOrder checked selected).backward index).val + 2, by
    have bound := ((faceOrder checked selected).backward index).isLt
    omega0⟩

/-- Every untouched original face follows all four actual children while retaining its same original parent. -/
theorem oldFace_not_child (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (index : Fin (faceCount + 1))
    (notFirst : index ≠ (checked.corner (.interior selected false)).face)
    (notSecond : index ≠ (checked.corner (.interior selected true)).face) :
    ¬ (oldFace checked selected index).val < 4 := by
  intro child
  let frame := (faceOrder checked selected).backward index
  have restored := (faceOrder checked selected).forward_backward index
  change (faceOrder checked selected).forward frame = index at restored
  have coordinate : frame.val < 2 := by
    change frame.val + 2 < 4 at child
    omega0
  by_cases zero : frame.val = 0
  · have first : frame = 0 := Fin.ext zero
    rewrite [first, faceOrder_first] at restored
    exact notFirst restored.symm
  · have one : frame = secondIndex checked selected := by
      apply Fin.ext
      change frame.val = 1
      omega0
    rewrite [one, faceOrder_second] at restored
    exact notSecond restored.symm

/-- Every untouched target position recovers its exact original bounded face index. -/
@[expose] def originalFace (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (index : Fin (faceCount + 3)) : Fin (faceCount + 1) :=
  (faceOrder checked selected).forward ⟨index.val - 2, by have bound := index.isLt; omega0⟩

/-- Reading the original parent of its actual injected target position recovers the same original index. -/
theorem originalFace_oldFace (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (index : Fin (faceCount + 1)) : originalFace checked selected (oldFace checked selected index) = index := by
  have coordinate : (⟨(oldFace checked selected index).val - 2, by
      have bound := (oldFace checked selected index).isLt
      omega0⟩ : Fin (faceCount + 1)) = (faceOrder checked selected).backward index := by
    apply Fin.ext
    change ((faceOrder checked selected).backward index).val + 2 - 2 = _
    omega0
  exact (congrArg (faceOrder checked selected).forward coordinate).trans
    ((faceOrder checked selected).forward_backward index)

/-- Every untouched target face reads the exact original ordered vertices through its original bounded parent. -/
theorem oldFace_readback (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (index : Fin (faceCount + 1))
    (notFirst : index ≠ (checked.corner (.interior selected false)).face)
    (notSecond : index ≠ (checked.corner (.interior selected true)).face) :
    faces checked selected (oldFace checked selected index) = (owner.faces index).map Insertion.oldVertex := by
  dsimp only [faces, facesInOrder]
  rewrite [dite_eq_right (oldFace_not_child checked selected index notFirst notSecond)]
  change (owner.faces (originalFace checked selected (oldFace checked selected index))).map Insertion.oldVertex = _
  rewrite [originalFace_oldFace]
  rfl

/-- The untouched original tail coordinate follows the two selected original faces in the same enumeration view. -/
@[expose] def sourceTailIndex (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (index : Fin (faceCount - 1)) : Fin (faceCount + 1) :=
  ⟨index.val + 2, by have enough := face_count checked selected; have bound := index.isLt; omega0⟩

/-- The same untouched tail coordinate follows all four actual children in the enlarged face bank. -/
@[expose] def tailIndex (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (index : Fin (faceCount - 1)) : Fin (faceCount + 3) :=
  ⟨index.val + 4, by have enough := face_count checked selected; have bound := index.isLt; omega0⟩

/-- Every untouched target tail entry executes its exact original ordered face through its unchanged original parent. -/
theorem faces_retained (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length)
    (index : Fin (faceCount - 1)) :
    faces checked selected (tailIndex checked selected index) =
      (owner.faces ((faceOrder checked selected).forward (sourceTailIndex checked selected index))).map
        Insertion.oldVertex := by
  have notChild : ¬ (tailIndex checked selected index).val < 4 := by
    change ¬ index.val + 4 < 4
    omega0
  dsimp only [faces, facesInOrder]
  rewrite [dite_eq_right notChild]
  apply congrArg (Stokes.OrientedTriangle.map Insertion.oldVertex)
  apply congrArg owner.faces
  apply congrArg (faceOrder checked selected).forward
  apply Fin.ext
  change index.val + 4 - 2 = index.val + 2
  omega0

/-- The actual target occurrence bank consists of its four children followed by the untouched original face tail. -/
theorem occurrences (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length) :
    Stokes.triangleEdgeOccurrences (faces checked selected) =
      Stokes.triangleEdgeOccurrences (children checked selected) ++
        Stokes.triangleEdgeOccurrences (fun index : Fin (faceCount - 1) =>
          (owner.faces ((faceOrder checked selected).forward (sourceTailIndex checked selected index))).map
            Insertion.oldVertex) := by
  cases faceCount with
  | zero => exact False.elim ((Nat.lt_irrefl 1) (face_count checked selected))
  | succ remaining =>
      have tail := OfFn.Basic.ofFn_congr (fun index : Fin remaining => by
        have same : tailIndex checked selected index = index.succ.succ.succ.succ := by
          apply Fin.ext
          change index.val + 4 = index.val + 1 + 1 + 1 + 1
          omega0
        exact (congrArg (faces checked selected) same.symm).trans (faces_retained checked selected index))
      unfold Stokes.triangleEdgeOccurrences
      rewrite [OfFn.Basic.ofFn_succ, OfFn.Basic.ofFn_succ, OfFn.Basic.ofFn_succ, OfFn.Basic.ofFn_succ,
        Flatten.flatMap_cons, Flatten.flatMap_cons, Flatten.flatMap_cons, Flatten.flatMap_cons]
      change (children checked selected 0).boundary ++ (children checked selected 1).boundary ++
        (children checked selected 2).boundary ++ (children checked selected 3).boundary ++ _ = _
      rewrite [tail]
      rfl

/-- The original reordered occurrence bank retains both selected original face parents before its untouched tail. -/
theorem source_occurrences (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length) :
    Stokes.triangleEdgeOccurrences (fun position =>
      (owner.faces ((faceOrder checked selected).forward position)).map Insertion.oldVertex) =
      ((owner.faces (checked.corner (.interior selected false)).face).map Insertion.oldVertex).boundary ++
        ((owner.faces (checked.corner (.interior selected true)).face).map Insertion.oldVertex).boundary ++
          Stokes.triangleEdgeOccurrences (fun index : Fin (faceCount - 1) =>
            (owner.faces ((faceOrder checked selected).forward (sourceTailIndex checked selected index))).map
              Insertion.oldVertex) := by
  cases faceCount with
  | zero => exact False.elim ((Nat.lt_irrefl 1) (face_count checked selected))
  | succ remaining =>
      have second : secondIndex checked selected = (0 : Fin (remaining + 1)).succ := Fin.ext rfl
      have tails := OfFn.Basic.ofFn_congr (fun index : Fin remaining => by
        have same : index.succ.succ = sourceTailIndex checked selected index := by
          apply Fin.ext
          change index.val + 1 + 1 = index.val + 2
          omega0
        exact congrArg (fun position => (owner.faces ((faceOrder checked selected).forward position)).map
          Insertion.oldVertex) same)
      unfold Stokes.triangleEdgeOccurrences
      rewrite [OfFn.Basic.ofFn_succ, OfFn.Basic.ofFn_succ, Flatten.flatMap_cons, Flatten.flatMap_cons,
        faceOrder_first, ← second, faceOrder_second, tails]
      exact (Append.append_assoc _ _ _).symm

/-- Removing both selected occurrences leaves the original boundary and every other original paired cell. -/
theorem remaining_incidence (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length) :
    let first := checked.corner (.interior selected false)
    let second := checked.corner (.interior selected true)
    Stokes.EdgeReordering
      ([first.next.edge.map Insertion.oldVertex, first.previous.edge.map Insertion.oldVertex,
        second.next.edge.map Insertion.oldVertex, second.previous.edge.map Insertion.oldVertex] ++
        Stokes.triangleEdgeOccurrences (fun index : Fin (faceCount - 1) =>
          (owner.faces ((faceOrder checked selected).forward (sourceTailIndex checked selected index))).map
            Insertion.oldVertex))
      (owner.boundary.map (Stokes.OrientedEdge.map Insertion.oldVertex) ++
        Stokes.pairedEdgeOccurrences ((owner.internalEdges.take selected.val).map
          (Stokes.OrientedEdge.map Insertion.oldVertex)) ++
        Stokes.pairedEdgeOccurrences ((owner.internalEdges.drop (selected.val + 1)).map
          (Stokes.OrientedEdge.map Insertion.oldVertex))) := by
  let first := checked.corner (.interior selected false)
  let second := checked.corner (.interior selected true)
  let tail := Stokes.triangleEdgeOccurrences (fun index : Fin (faceCount - 1) =>
    (owner.faces ((faceOrder checked selected).forward (sourceTailIndex checked selected index))).map
      Insertion.oldVertex)
  let firstWord := [first.edge.map Insertion.oldVertex, first.next.edge.map Insertion.oldVertex,
    first.previous.edge.map Insertion.oldVertex]
  let secondWord := [second.edge.map Insertion.oldVertex, second.next.edge.map Insertion.oldVertex,
    second.previous.edge.map Insertion.oldVertex]
  have old := (Stokes.triangleEdgeOccurrences_reindex
    (fun position => (owner.faces position).map Insertion.oldVertex) (faceOrder checked selected)).trans
      ((owner.mapVertices Insertion.oldVertex).incidence)
  rewrite [source_occurrences] at old
  have firstOrder : Stokes.EdgeReordering firstWord
      ((owner.faces first.face).map Insertion.oldVertex).boundary := by
    have ordered := (EdgeSplit.selected_boundary first).map Insertion.oldVertex
    exact ordered.symm
  have secondOrder : Stokes.EdgeReordering secondWord
      ((owner.faces second.face).map Insertion.oldVertex).boundary := by
    have ordered := (EdgeSplit.selected_boundary second).map Insertion.oldVertex
    exact ordered.symm
  have moved := EdgeCancellation.EdgeReordering.append_left
    ((owner.faces first.face).map Insertion.oldVertex).boundary
    (EdgeCancellation.EdgeReordering.append_right secondOrder tail)
  have arranged : Stokes.EdgeReordering (firstWord ++ secondWord ++ tail)
      (((owner.faces first.face).map Insertion.oldVertex).boundary ++
        ((owner.faces second.face).map Insertion.oldVertex).boundary ++ tail) :=
    (EdgeCancellation.EdgeReordering.append_right firstOrder (secondWord ++ tail)).trans
      (by simpa only [Append.append_assoc] using moved)
  have reordered := arranged.trans old
  have firstEdge : first.edge = owner.internalEdges[selected.val]'selected.isLt := by
    have same := checked.slot_edge first
    rewrite [checked.slot_corner] at same
    exact same.symm
  have secondEdge : second.edge = first.edge.reverse :=
    checked.mate_edge first second (checked.mate_internal_corner selected false)
  let edge := first.edge.map Insertion.oldVertex
  let before := Stokes.pairedEdgeOccurrences ((owner.internalEdges.take selected.val).map
    (Stokes.OrientedEdge.map Insertion.oldVertex))
  let after := Stokes.pairedEdgeOccurrences ((owner.internalEdges.drop (selected.val + 1)).map
    (Stokes.OrientedEdge.map Insertion.oldVertex))
  let boundary := owner.boundary.map (Stokes.OrientedEdge.map Insertion.oldVertex)
  have pairedSplit := congrArg (List.map (Stokes.OrientedEdge.map Insertion.oldVertex))
    (Stokes.pairedEdgeOccurrences_split owner.internalEdges selected)
  rewrite [Map.map_append, Map.map_append,
    List.map_cons, List.map_cons, List.map_nil, ← Stokes.pairedEdgeOccurrences_map,
    ← Stokes.pairedEdgeOccurrences_map, ← Stokes.pairedEdgeOccurrences_map,
    ← firstEdge, Stokes.OrientedEdge.map_reverse] at pairedSplit
  have all : Stokes.EdgeReordering
      (edge :: first.next.edge.map Insertion.oldVertex :: first.previous.edge.map Insertion.oldVertex ::
        edge.reverse :: second.next.edge.map Insertion.oldVertex ::
        second.previous.edge.map Insertion.oldVertex :: tail)
      ((boundary ++ before) ++ edge :: edge.reverse :: after) := by
    dsimp only [Stokes.Triangulation.mapVertices] at reordered
    rewrite [pairedSplit] at reordered
    dsimp only [firstWord, secondWord] at reordered
    rewrite [secondEdge, Stokes.OrientedEdge.map_reverse] at reordered
    exact (by simpa only [List.cons_append, List.nil_append, Append.append_assoc] using reordered)
  have firstRemoved := Stokes.EdgeReordering.remove_same (beforeLeft := []) (beforeRight := boundary ++ before)
    (afterLeft := [first.next.edge.map Insertion.oldVertex, first.previous.edge.map Insertion.oldVertex] ++
      edge.reverse :: second.next.edge.map Insertion.oldVertex :: second.previous.edge.map Insertion.oldVertex :: tail)
    (afterRight := edge.reverse :: after) all
  have secondRemoval : Stokes.EdgeReordering
      ([first.next.edge.map Insertion.oldVertex, first.previous.edge.map Insertion.oldVertex] ++
        edge.reverse :: second.next.edge.map Insertion.oldVertex ::
        second.previous.edge.map Insertion.oldVertex :: tail)
      ((boundary ++ before) ++ edge.reverse :: after) := by
    exact (by simpa only [List.nil_append] using firstRemoved)
  have remaining := Stokes.EdgeReordering.remove_same
    (beforeLeft := [first.next.edge.map Insertion.oldVertex, first.previous.edge.map Insertion.oldVertex])
    (beforeRight := boundary ++ before)
    (afterLeft := [second.next.edge.map Insertion.oldVertex, second.previous.edge.map Insertion.oldVertex] ++ tail)
    (afterRight := after) secondRemoval
  exact remaining

/-- The two half cells and two radial cells retain the same selected original cell and both original face parents. -/
@[expose] def newEdges (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length) :
    List (Stokes.OrientedEdge (vertexCount + 1)) :=
  EdgeSplit.boundaryHalves (checked.corner (.interior selected false)) ++
    [EdgeSplit.radialEdge (checked.corner (.interior selected false)),
      EdgeSplit.radialEdge (checked.corner (.interior selected true))]

/-- The actual twelve child occurrences regroup into the four original unsplit edges and four new paired cells. -/
private theorem child_word (halfFirst halfSecond oldFirst oldSecond radialFirst oldThird oldFourth radialSecond :
    Stokes.OrientedEdge (vertexCount + 1)) :
    Stokes.EdgeReordering
      [halfFirst, halfSecond, oldFirst, oldSecond, radialFirst, radialFirst.reverse,
        halfSecond.reverse, halfFirst.reverse, oldThird, oldFourth, radialSecond, radialSecond.reverse]
      [oldFirst, oldSecond, oldThird, oldFourth, halfFirst, halfFirst.reverse,
        halfSecond, halfSecond.reverse, radialFirst, radialFirst.reverse, radialSecond, radialSecond.reverse] := by
  apply Stokes.EdgeReordering.trans (Stokes.EdgeReordering.symm
    (EdgeCancellation.EdgeReordering.move_head oldFirst [halfFirst, halfSecond]
      [oldSecond, radialFirst, radialFirst.reverse, halfSecond.reverse, halfFirst.reverse,
        oldThird, oldFourth, radialSecond, radialSecond.reverse]))
  apply Stokes.EdgeReordering.cons oldFirst
  apply Stokes.EdgeReordering.trans (Stokes.EdgeReordering.symm
    (EdgeCancellation.EdgeReordering.move_head oldSecond [halfFirst, halfSecond]
      [radialFirst, radialFirst.reverse, halfSecond.reverse, halfFirst.reverse,
        oldThird, oldFourth, radialSecond, radialSecond.reverse]))
  apply Stokes.EdgeReordering.cons oldSecond
  apply Stokes.EdgeReordering.trans (Stokes.EdgeReordering.symm
    (EdgeCancellation.EdgeReordering.move_head oldThird
      [halfFirst, halfSecond, radialFirst, radialFirst.reverse, halfSecond.reverse, halfFirst.reverse]
      [oldFourth, radialSecond, radialSecond.reverse]))
  apply Stokes.EdgeReordering.cons oldThird
  apply Stokes.EdgeReordering.trans (Stokes.EdgeReordering.symm
    (EdgeCancellation.EdgeReordering.move_head oldFourth
      [halfFirst, halfSecond, radialFirst, radialFirst.reverse, halfSecond.reverse, halfFirst.reverse]
      [radialSecond, radialSecond.reverse]))
  apply Stokes.EdgeReordering.cons oldFourth
  apply Stokes.EdgeReordering.cons halfFirst
  apply Stokes.EdgeReordering.trans (Stokes.EdgeReordering.symm
    (EdgeCancellation.EdgeReordering.move_head halfFirst.reverse
      [halfSecond, radialFirst, radialFirst.reverse, halfSecond.reverse] [radialSecond, radialSecond.reverse]))
  apply Stokes.EdgeReordering.cons halfFirst.reverse
  apply Stokes.EdgeReordering.cons halfSecond
  apply Stokes.EdgeReordering.trans (Stokes.EdgeReordering.symm
    (EdgeCancellation.EdgeReordering.move_head halfSecond.reverse
      [radialFirst, radialFirst.reverse] [radialSecond, radialSecond.reverse]))
  exact EdgeCancellation.EdgeReordering.refl _

/-- The actual child boundaries retain both original unsplit edge pairs and the complete new paired-cell bank. -/
theorem children_reordering (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length) :
    let first := checked.corner (.interior selected false)
    let second := checked.corner (.interior selected true)
    Stokes.EdgeReordering (Stokes.triangleEdgeOccurrences (children checked selected))
      ([first.next.edge.map Insertion.oldVertex, first.previous.edge.map Insertion.oldVertex,
        second.next.edge.map Insertion.oldVertex, second.previous.edge.map Insertion.oldVertex] ++
          Stokes.pairedEdgeOccurrences (newEdges checked selected)) := by
  let first := checked.corner (.interior selected false)
  let second := checked.corner (.interior selected true)
  have split : Stokes.triangleEdgeOccurrences (children checked selected) =
      Stokes.triangleEdgeOccurrences (EdgeSplit.children first) ++
        Stokes.triangleEdgeOccurrences (EdgeSplit.children second) := rfl
  have firstOrdering := EdgeSplit.children_reordering first
  have secondOrdering := EdgeSplit.children_reordering second
  have both := (EdgeCancellation.EdgeReordering.append_right firstOrdering
    (Stokes.triangleEdgeOccurrences (EdgeSplit.children second))).trans
    (EdgeCancellation.EdgeReordering.append_left
      (EdgeSplit.boundaryHalves first ++ [first.next.edge.map Insertion.oldVertex,
        first.previous.edge.map Insertion.oldVertex] ++ Stokes.pairedEdgeOccurrences [EdgeSplit.radialEdge first])
      secondOrdering)
  have reversed := checked.mate_edge first second (checked.mate_internal_corner selected false)
  have start := congrArg Stokes.OrientedEdge.start reversed
  have finish := congrArg Stokes.OrientedEdge.finish reversed
  change second.vertex = first.next.vertex at start
  change second.next.vertex = first.vertex at finish
  rewrite [← split] at both
  apply both.trans
  dsimp only [EdgeSplit.boundaryHalves, newEdges, Stokes.pairedEdgeOccurrences]
  rewrite [start, finish]
  exact child_word _ _ _ _ _ _ _ _

/-- Split the original requested internal cell into two halves and two radial cells at its two original faces. -/
@[expose] def ofEdge (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length) :
    Stokes.Triangulation (vertexCount + 1) (faceCount + 3) :=
  let before := (owner.internalEdges.take selected.val).map (Stokes.OrientedEdge.map Insertion.oldVertex)
  let after := (owner.internalEdges.drop (selected.val + 1)).map (Stokes.OrientedEdge.map Insertion.oldVertex)
  let boundary := owner.boundary.map (Stokes.OrientedEdge.map Insertion.oldVertex)
  let appended := newEdges checked selected
  let forward := (faceOrder checked selected).forward
  let first := checked.corner (.interior selected false)
  let last := checked.corner (.interior selected true)
  let newChildren := childrenOfPair (owner.faces first.face) (owner.faces last.face) first.position last.position
  { faces := facesInOrder (owner := owner) newChildren forward
    boundary
    internalEdges := appended ++ before ++ after
    incidence := by
      let first := checked.corner (.interior selected false)
      let second := checked.corner (.interior selected true)
      let oldWord := [first.next.edge.map Insertion.oldVertex, first.previous.edge.map Insertion.oldVertex,
        second.next.edge.map Insertion.oldVertex, second.previous.edge.map Insertion.oldVertex]
      let tail := Stokes.triangleEdgeOccurrences (fun index : Fin (faceCount - 1) =>
        (owner.faces ((faceOrder checked selected).forward (sourceTailIndex checked selected index))).map
          Insertion.oldVertex)
      let newPairs := Stokes.pairedEdgeOccurrences appended
      let beforePairs := Stokes.pairedEdgeOccurrences before
      let afterPairs := Stokes.pairedEdgeOccurrences after
      have children := EdgeCancellation.EdgeReordering.append_right (children_reordering checked selected) tail
      have moved := EdgeCancellation.EdgeReordering.append_left oldWord
        (EdgeCancellation.EdgeReordering.append_swap newPairs tail [])
      have source : Stokes.EdgeReordering (Stokes.triangleEdgeOccurrences (faces checked selected))
          ((oldWord ++ tail) ++ newPairs) := by
        rewrite [occurrences]
        exact children.trans (by simpa only [Append.append_assoc, Append.append_nil] using moved)
      have remaining := EdgeCancellation.EdgeReordering.append_right (remaining_incidence checked selected) newPairs
      have target : Stokes.EdgeReordering
          (((boundary ++ beforePairs) ++ afterPairs) ++ newPairs)
          (boundary ++ newPairs ++ beforePairs ++ afterPairs) := by
        have ordered := EdgeCancellation.EdgeReordering.append_left boundary
          (EdgeCancellation.EdgeReordering.append_swap (beforePairs ++ afterPairs) newPairs [])
        exact (by simpa only [Append.append_assoc, Append.append_nil] using ordered)
      rewrite [Stokes.pairedEdgeOccurrences_append, Stokes.pairedEdgeOccurrences_append]
      exact (source.trans remaining).trans (by simpa only [Append.append_assoc] using target) }

/-- Interior subdivision preserves every actual original boundary cell and its ordered vertex injection. -/
theorem boundary_count (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length) :
    (ofEdge checked selected).boundary.length = owner.boundary.length := Map.length_map _ _

/-- The actual interior move replaces one original cell with two halves and two radial cells. -/
theorem internal_count (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length) :
    (ofEdge checked selected).internalEdges.length = owner.internalEdges.length + 3 := by
  change (newEdges checked selected ++
    (owner.internalEdges.take selected.val).map (Stokes.OrientedEdge.map Insertion.oldVertex) ++
    (owner.internalEdges.drop (selected.val + 1)).map (Stokes.OrientedEdge.map Insertion.oldVertex)).length = _
  rewrite [Append.length_append, Append.length_append, Map.length_map, Map.length_map,
    Prefix.Take.length_take_of_le (Nat.le_of_lt selected.isLt), Prefix.Take.length_drop]
  change 4 + selected.val + (owner.internalEdges.length - (selected.val + 1)) = _
  have bound := selected.isLt
  omega0

/-- The actual new vertex, two added faces and three added edge cells independently preserve Euler. -/
theorem euler_preserved (checked : Incidence sourceGluing) (selected : Fin owner.internalEdges.length) :
    (ofEdge checked selected).eulerCharacteristic = owner.eulerCharacteristic := by
  unfold Stokes.Triangulation.eulerCharacteristic
  rewrite [boundary_count, internal_count]
  omega0

end Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior
