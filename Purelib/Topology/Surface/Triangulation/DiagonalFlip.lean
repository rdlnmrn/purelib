module

public import Purelib.Topology.Polygon.Stokes
public import Purelib.Topology.Surface.Triangulation.Euler
public import Purelib.Topology.Surface.Triangulation.Incidence
import Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior
import Purelib.Data.Fin
import Purelib.Data.List.Append
import Purelib.Data.List.Flatten
import Purelib.Data.List.GetD
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Prefix.Take
import Purelib.Topology.Mesh.EdgeCancellation
import Purelib.Topology.Polygon.Stokes.Relabeling
import Purelib.Tactic.QuotientFreeOmega

/-! # An indexed interior diagonal exchange

The two retained opposite occurrences determine the four sides of the
quadrilateral. The replacement uses their other diagonal while keeping the
original face indices, vertex labels and positions of the retained edge cells.
-/

namespace Purelib.Topology.Surface.Triangulation.DiagonalFlip

open Purelib.Data.List
open Purelib.Topology.Mesh (EdgeCancellation)
open Purelib.Topology.Polygon Stokes
open EdgeSplit

variable {vertices faces : Nat} {owner : Triangulation vertices (faces + 1)} {gluing : Gluing owner}

/-- The new oriented diagonal joins the old opposite vertices in the retained edge position. -/
@[expose] public def diagonal (checked : Incidence gluing) (edge : Fin owner.internalEdges.length) :
    OrientedEdge vertices :=
  ⟨(checked.corner (.interior edge true)).previous.vertex,
    (checked.corner (.interior edge false)).previous.vertex⟩

/-- The replacement of the selected face on the given side of the old internal occurrence. -/
@[expose] public def face (checked : Incidence gluing) (edge : Fin owner.internalEdges.length)
    (reversed : Bool) : OrientedTriangle vertices :=
  let old := checked.corner (.interior edge reversed)
  let other := checked.corner (.interior edge (!reversed))
  ⟨other.previous.vertex, old.previous.vertex, old.vertex⟩

/-- Keep the original bounded face positions and replace precisely the two selected parents. -/
private def faceBank (checked : Incidence gluing) (edge : Fin owner.internalEdges.length)
    (index : Fin (faces + 1)) : OrientedTriangle vertices :=
  if index = (checked.corner (.interior edge false)).face then face checked edge false
  else if index = (checked.corner (.interior edge true)).face then face checked edge true
  else owner.faces index

/-- The two replaced faces keep their actual original parent indices. -/
private theorem faceBank_selected (checked : Incidence gluing) (edge : Fin owner.internalEdges.length)
    (reversed : Bool) : faceBank checked edge (checked.corner (.interior edge reversed)).face =
      face checked edge reversed := by
  cases reversed
  · rw [faceBank, ite_eq_left rfl]
  · rw [faceBank, ite_eq_right (Interior.original_faces_ne checked edge), ite_eq_left rfl]

/-- Undo the old-vertex injection using an original vertex for the unused appended position. -/
private def restore (fallback : Fin vertices) : Fin (vertices + 1) → Fin vertices :=
  Purelib.Data.Fin.lastCases fallback id

/-- Undo the old-vertex injection on both endpoints of every retained original edge occurrence. -/
private theorem restore_edges (fallback : Fin vertices) : ∀ (edges : List (OrientedEdge vertices)),
    (edges.map (OrientedEdge.map Insertion.oldVertex)).map (OrientedEdge.map (restore fallback)) = edges
  | [] => rfl
  | edge :: remaining => by
      change ((edge.map Insertion.oldVertex).map (restore fallback)) :: _ = edge :: remaining
      have endpoint (vertex : Fin vertices) : restore fallback (Insertion.oldVertex vertex) = vertex :=
        Purelib.Data.Fin.lastCases_castSucc fallback id vertex
      have same : (edge.map Insertion.oldVertex).map (restore fallback) = edge := by
        cases edge with
        | mk first last =>
          change OrientedEdge.mk (restore fallback (Insertion.oldVertex first))
            (restore fallback (Insertion.oldVertex last)) = OrientedEdge.mk first last
          rw [endpoint, endpoint]
      exact congrArg₂ List.cons same (restore_edges fallback remaining)

/-- Enumerate the untouched original face occurrences despite the two removed diagonal occurrences. -/
private def untouched (checked : Incidence gluing) (edge : Fin owner.internalEdges.length) :
    List (OrientedEdge vertices) :=
  triangleEdgeOccurrences (fun index : Fin (faces - 1) =>
    owner.faces ((Interior.faceOrder checked edge).forward (Interior.sourceTailIndex checked edge index)))

/-- The four oriented outside occurrences are inherited from the two actual adjacent faces. -/
private def rim (checked : Incidence gluing) (edge : Fin owner.internalEdges.length) : List (OrientedEdge vertices) :=
  let first := checked.corner (.interior edge false)
  let last := checked.corner (.interior edge true)
  [first.next.edge, first.previous.edge, last.next.edge, last.previous.edge]

/-- Removing the selected diagonal leaves its original rim, boundary and every other paired original cell. -/
private theorem remaining_incidence (checked : Incidence gluing) (edge : Fin owner.internalEdges.length) :
    EdgeReordering (rim checked edge ++ untouched checked edge)
      (owner.boundary ++ pairedEdgeOccurrences (owner.internalEdges.take edge.val) ++
        pairedEdgeOccurrences (owner.internalEdges.drop (edge.val + 1))) := by
  let old := OrientedEdge.map (Insertion.oldVertex (vertexCount := vertices))
  have enlarged : EdgeReordering ((rim checked edge ++ untouched checked edge).map old)
      ((owner.boundary ++ pairedEdgeOccurrences (owner.internalEdges.take edge.val) ++
        pairedEdgeOccurrences (owner.internalEdges.drop (edge.val + 1))).map old) := by
    unfold rim untouched
    rw [Map.map_append, Map.map_append, Map.map_append, ← triangleEdgeOccurrences_map,
      ← pairedEdgeOccurrences_map, ← pairedEdgeOccurrences_map]
    exact Interior.remaining_incidence checked edge
  have original := enlarged.map (restore (checked.corner (.interior edge false)).vertex)
  rw [restore_edges, restore_edges] at original
  exact original

/-- The unchanged original face enumeration is still exhaustive outside the two replaced rows. -/
private theorem faceBank_tail (checked : Incidence gluing) (edge : Fin owner.internalEdges.length)
    (index : Fin (faces - 1)) :
    let original := (Interior.faceOrder checked edge).forward (Interior.sourceTailIndex checked edge index)
    faceBank checked edge original = owner.faces original := by
  let order := Interior.faceOrder checked edge
  let coordinate := Interior.sourceTailIndex checked edge index
  have differentFirst : order.forward coordinate ≠ (checked.corner (.interior edge false)).face := by
    rw [← Interior.faceOrder_first checked edge]
    intro same
    have sameIndex := congrArg Fin.val (order.forward_injective same)
    change index.val + 2 = 0 at sameIndex
    omega0
  have differentLast : order.forward coordinate ≠ (checked.corner (.interior edge true)).face := by
    rw [← Interior.faceOrder_second checked edge]
    intro same
    have sameIndex := congrArg Fin.val (order.forward_injective same)
    change index.val + 2 = 1 at sameIndex
    omega0
  change faceBank checked edge (order.forward coordinate) = _
  rw [faceBank, ite_eq_right differentFirst, ite_eq_right differentLast]

/-- The reordered updated occurrence bank consists of both replacement rows and the original untouched ones. -/
private theorem faceBank_occurrences (checked : Incidence gluing) (edge : Fin owner.internalEdges.length) :
    triangleEdgeOccurrences (fun index => faceBank checked edge ((Interior.faceOrder checked edge).forward index)) =
      (face checked edge false).boundary ++ (face checked edge true).boundary ++ untouched checked edge := by
  cases faces with
  | zero => exact False.elim ((Nat.lt_irrefl 1) (Interior.face_count checked edge))
  | succ remaining =>
      have second : Interior.secondIndex checked edge = (0 : Fin (remaining + 1)).succ := Fin.ext rfl
      have tail : (List.ofFn fun index : Fin remaining =>
          faceBank checked edge ((Interior.faceOrder checked edge).forward index.succ.succ)) =
          List.ofFn (fun index : Fin remaining =>
            owner.faces ((Interior.faceOrder checked edge).forward (Interior.sourceTailIndex checked edge index))) :=
        OfFn.Basic.ofFn_congr (fun index => by
          have coordinate : index.succ.succ = Interior.sourceTailIndex checked edge index := by
            apply Fin.ext
            change index.val + 1 + 1 = index.val + 2
            omega0
          rw [coordinate]
          exact faceBank_tail checked edge index)
      unfold triangleEdgeOccurrences untouched
      rw [OfFn.Basic.ofFn_succ, OfFn.Basic.ofFn_succ, Flatten.flatMap_cons, Flatten.flatMap_cons,
        Interior.faceOrder_first, ← second, Interior.faceOrder_second, faceBank_selected, faceBank_selected, tail]
      rfl

/-- Group the two oppositely oriented new diagonal occurrences after their four inherited rim occurrences. -/
private theorem move_occurrences (new first second third last : OrientedEdge vertices) :
    EdgeReordering [new, second, third, new.reverse, last, first]
      [first, second, third, last, new, new.reverse] := by
  let move := EdgeCancellation.EdgeReordering.move_head (vertexCount := vertices)
  have front : EdgeReordering [first, new, second, third, new.reverse, last]
      [new, second, third, new.reverse, last, first] := move first [new, second, third, new.reverse, last] []
  apply front.symm.trans
  apply EdgeReordering.cons first
  apply EdgeReordering.trans (.swap new second _)
  apply EdgeReordering.cons second
  apply EdgeReordering.trans (.swap new third _)
  apply EdgeReordering.cons third
  exact (move last [new, new.reverse] []).symm

/-- The replacement words combine the actual inherited rim with both orientations of the new diagonal. -/
private theorem patch_occurrences (checked : Incidence gluing) (edge : Fin owner.internalEdges.length) :
    EdgeReordering ((face checked edge false).boundary ++ (face checked edge true).boundary)
      (rim checked edge ++ pairedEdgeOccurrences [diagonal checked edge]) := by
  let first := checked.corner (.interior edge false)
  let last := checked.corner (.interior edge true)
  have reverse := checked.mate_edge first last (checked.mate_internal_corner edge false)
  have start : last.vertex = first.next.vertex := congrArg OrientedEdge.start reverse
  have finish : last.next.vertex = first.vertex := congrArg OrientedEdge.finish reverse
  dsimp only [face, Bool.not_false, Bool.not_true, rim, diagonal, OrientedTriangle.boundary,
    pairedEdgeOccurrences, Corner.edge]
  rw [Corner.next_next, Corner.next_next, Corner.next_previous, Corner.next_previous, start, finish]
  exact move_occurrences _ _ _ _ _

/-- The updated edge bank replaces the selected original list item at its same natural index. -/
private def edgeBank (checked : Incidence gluing) (edge : Fin owner.internalEdges.length) :
    List (OrientedEdge vertices) :=
  owner.internalEdges.take edge.val ++ diagonal checked edge :: owner.internalEdges.drop (edge.val + 1)

/-- The replacement occurrence bank sews with the original outside bank and new paired diagonal. -/
private theorem incidence (checked : Incidence gluing) (edge : Fin owner.internalEdges.length) :
    EdgeReordering (triangleEdgeOccurrences (faceBank checked edge))
      (owner.boundary ++ pairedEdgeOccurrences (edgeBank checked edge)) := by
  let tail := untouched checked edge
  let new := pairedEdgeOccurrences [diagonal checked edge]
  let prior := pairedEdgeOccurrences (owner.internalEdges.take edge.val)
  let later := pairedEdgeOccurrences (owner.internalEdges.drop (edge.val + 1))
  let order := Interior.faceOrder checked edge
  have reordered := (triangleEdgeOccurrences_reindex (faceBank checked edge) order).symm
  have movedPatch := EdgeCancellation.EdgeReordering.append_right (patch_occurrences checked edge) tail
  have swap := EdgeCancellation.EdgeReordering.append_left (rim checked edge)
    (EdgeCancellation.EdgeReordering.append_swap new tail [])
  have remaining := EdgeCancellation.EdgeReordering.append_right (remaining_incidence checked edge) new
  have appendNew := EdgeCancellation.EdgeReordering.append_left (owner.boundary ++ prior)
    (EdgeCancellation.EdgeReordering.append_swap later new [])
  refine reordered.trans ?_
  rw [faceBank_occurrences]
  unfold edgeBank
  rw [show diagonal checked edge :: owner.internalEdges.drop (edge.val + 1) =
    [diagonal checked edge] ++ owner.internalEdges.drop (edge.val + 1) from rfl,
    pairedEdgeOccurrences_append, pairedEdgeOccurrences_append]
  have patchWord : EdgeReordering
      ((face checked edge false).boundary ++ (face checked edge true).boundary ++ tail)
      (rim checked edge ++ new ++ tail) := by
    simpa only [Append.append_assoc] using movedPatch
  have reorderedPatch : EdgeReordering (rim checked edge ++ new ++ tail) ((rim checked edge ++ tail) ++ new) := by
    simpa only [Append.append_assoc, Append.append_nil] using swap
  have target : EdgeReordering ((owner.boundary ++ prior ++ later) ++ new)
      (owner.boundary ++ prior ++ new ++ later) := by
    simpa only [Append.append_assoc, Append.append_nil] using appendNew
  refine ((patchWord.trans reorderedPatch).trans remaining).trans ?_
  simpa only [Append.append_assoc] using target

/-- Exchange one selected interior diagonal while retaining the same original vertex and face indices.

The result keeps the full boundary bank and replaces just the selected paired
edge position. The two new triangles occupy the two original face positions.
A geometric chart check may impose further conditions on the quadrilateral.
-/
public def triangulation (checked : Incidence gluing) (edge : Fin owner.internalEdges.length) :
    Triangulation vertices (faces + 1) where
  faces := faceBank checked edge
  boundary := owner.boundary
  internalEdges := edgeBank checked edge
  incidence := incidence checked edge

/-- Each new triangle can be read at its original selected face index. -/
public theorem triangulation_selected (checked : Incidence gluing) (edge : Fin owner.internalEdges.length)
    (reversed : Bool) : (triangulation checked edge).faces (checked.corner (.interior edge reversed)).face =
      face checked edge reversed := faceBank_selected checked edge reversed

/-- Each untouched original face is read unchanged at its same bounded face index. -/
public theorem triangulation_face (checked : Incidence gluing) (edge : Fin owner.internalEdges.length)
    (index : Fin (faces + 1)) (first : index ≠ (checked.corner (.interior edge false)).face)
    (last : index ≠ (checked.corner (.interior edge true)).face) :
    (triangulation checked edge).faces index = owner.faces index := by
  change faceBank checked edge index = owner.faces index
  rw [faceBank, ite_eq_right first, ite_eq_right last]

/-- The replacement keeps the original number of separate internal edge cells. -/
public theorem internalEdges_length (checked : Incidence gluing) (edge : Fin owner.internalEdges.length) :
    (triangulation checked edge).internalEdges.length = owner.internalEdges.length := by
  change (edgeBank checked edge).length = _
  rw [edgeBank, Append.length_append, List.length_cons,
    Prefix.Take.length_take_of_le (Nat.le_of_lt edge.isLt), Prefix.Take.length_drop]
  have bound := edge.isLt
  omega0

/-- The complete ordered boundary bank is retained literally. -/
public theorem boundary_eq (checked : Incidence gluing) (edge : Fin owner.internalEdges.length) :
    (triangulation checked edge).boundary = owner.boundary := by
  unfold triangulation
  rfl

/-- The same natural coordinate indexes its updated internal cell in the new bank. -/
@[expose] public def edgeIndex (checked : Incidence gluing) (edge index : Fin owner.internalEdges.length) :
    Fin (triangulation checked edge).internalEdges.length :=
  Fin.cast (internalEdges_length checked edge).symm index

/-- Reading the updated bank at the selected original index gives the new diagonal. -/
public theorem edgeIndex_selected (checked : Incidence gluing) (edge : Fin owner.internalEdges.length) :
    (triangulation checked edge).internalEdges.get (edgeIndex checked edge edge) = diagonal checked edge := by
  let priorCells := owner.internalEdges.take edge.val
  let suffix := diagonal checked edge :: owner.internalEdges.drop (edge.val + 1)
  have prefixSize : priorCells.length = edge.val := Prefix.Take.length_take_of_le (Nat.le_of_lt edge.isLt)
  have shifted : edge.val = priorCells.length + 0 := prefixSize.symm.trans (Nat.add_zero _).symm
  change (priorCells ++ suffix)[edge.val]'(edgeIndex checked edge edge).isLt = diagonal checked edge
  refine (getElem_congr rfl shifted _).trans ?_
  exact Append.getElem_append_right priorCells suffix 0 (Nat.zero_lt_succ _) _

/-- Every other internal cell is read unchanged at its same original bounded position. -/
public theorem edgeIndex_other (checked : Incidence gluing) (edge index : Fin owner.internalEdges.length)
    (different : index ≠ edge) :
    (triangulation checked edge).internalEdges.get (edgeIndex checked edge index) = owner.internalEdges.get index := by
  let priorCells := owner.internalEdges.take edge.val
  let oldTail := owner.internalEdges.drop (edge.val + 1)
  let suffix := diagonal checked edge :: oldTail
  have prefixSize : priorCells.length = edge.val := Prefix.Take.length_take_of_le (Nat.le_of_lt edge.isLt)
  have readBound : index.val < (priorCells ++ suffix).length := (edgeIndex checked edge index).isLt
  change (priorCells ++ suffix)[index.val]'readBound = owner.internalEdges[index.val]'index.isLt
  by_cases before : index.val < edge.val
  · have inPrefix : index.val < priorCells.length := prefixSize.symm ▸ before
    exact (Append.getElem_append_left priorCells suffix index.val inPrefix readBound).trans
      (getElem_take owner.internalEdges edge.val index.val inPrefix index.isLt)
  · have unequal : index.val ≠ edge.val := fun same => different (Fin.ext same)
    let offset := index.val - (edge.val + 1)
    have shifted : (edge.val + 1) + offset = index.val := by
      dsimp only [offset]
      omega0
    have shiftedPrefix : index.val = priorCells.length + (offset + 1) := by
      rw [prefixSize, ← shifted]
      omega0
    have inTail : offset < oldTail.length := by
      change offset < (owner.internalEdges.drop (edge.val + 1)).length
      rw [Prefix.Take.length_drop]
      have bounded := index.isLt
      omega0
    have within : offset + 1 < suffix.length := Nat.succ_lt_succ inTail
    refine (getElem_congr rfl shiftedPrefix readBound).trans ?_
    refine (Append.getElem_append_right priorCells suffix (offset + 1) within _).trans ?_
    change oldTail[offset]'inTail = _
    have oldWithin : edge.val + 1 + offset < owner.internalEdges.length := shifted.symm ▸ index.isLt
    exact (getElem_drop owner.internalEdges (edge.val + 1) offset inTail oldWithin).trans
      (getElem_congr rfl shifted oldWithin)

/-- The actual diagonal exchange preserves the independent Euler count of the original mesh. -/
public theorem euler_eq (checked : Incidence gluing) (edge : Fin owner.internalEdges.length) :
    (triangulation checked edge).eulerCharacteristic = owner.eulerCharacteristic := by
  unfold Triangulation.eulerCharacteristic
  rw [internalEdges_length]
  rfl

end Purelib.Topology.Surface.Triangulation.DiagonalFlip
