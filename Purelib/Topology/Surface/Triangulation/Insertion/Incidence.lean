module

public import Purelib.Topology.Surface.Triangulation.Insertion
public import Purelib.Topology.Surface.Triangulation.Incidence
import Purelib.Topology.Surface.Triangulation.Corner
import Purelib.Topology.Surface.Triangulation.Edge
import Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces
import Purelib.Topology.Polygon.Stokes.Relabeling
import Purelib.Data.Fin.Cases
import Purelib.Data.List.Append
import Purelib.Data.List.Map
import Purelib.Tactic.QuotientFreeOmega

/-!
# Original corner and cell injections for face insertion

Unchanged faces and old cell positions have explicit target indices. Their
readbacks retain the original vertices, edge occurrences and bank entries;
different cells are preserved independently of endpoint equality.
-/

public section

namespace Purelib.Topology.Surface.Triangulation.Insertion

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open Purelib.Data.List
open Purelib.Data.Fin

variable {vertexCount faceCount : Nat}
  {owner : Stokes.Triangulation vertexCount (faceCount + 1)}

/-- The target position of an original face follows its exact retained inverse enumeration coordinate. -/
@[expose] def oldFace (selected index : Fin (faceCount + 1)) : Fin (faceCount + 3) :=
  ⟨((faceOrder selected).backward index).val + 2, by
    have bound := ((faceOrder selected).backward index).isLt
    omega0⟩

/-- An original face distinct from the selected face retains its exact relabeled vertices and original index. -/
theorem oldFace_readback (owner : Stokes.Triangulation vertexCount (faceCount + 1))
    (selected index : Fin (faceCount + 1)) (different : index ≠ selected) :
    (ofFace owner selected).faces (oldFace selected index) = (owner.faces index).map oldVertex := by
  let frame := (faceOrder selected).backward index
  have frameDifferent : frame ≠ 0 := by
    intro zero
    have restored := (faceOrder selected).forward_backward index
    change (faceOrder selected).forward frame = index at restored
    rewrite [zero, faceOrder_first] at restored
    exact different restored.symm
  have positive : 0 < frame.val := by
    have nonzero : frame.val ≠ 0 := fun zero => frameDifferent (Fin.ext zero)
    omega0
  have notZero : (oldFace selected index).val ≠ 0 := by change frame.val + 2 ≠ 0; omega0
  have notOne : (oldFace selected index).val ≠ 1 := by change frame.val + 2 ≠ 1; omega0
  have notTwo : (oldFace selected index).val ≠ 2 := by change frame.val + 2 ≠ 2; omega0
  change faces owner selected (oldFace selected index) = _
  dsimp only [faces]
  rewrite [ite_eq_right notZero, ite_eq_right notOne, ite_eq_right notTwo]
  apply congrArg (Stokes.OrientedTriangle.map oldVertex)
  apply congrArg owner.faces
  have coordinate : (⟨(oldFace selected index).val - 2, by
      have bound := (oldFace selected index).isLt
      omega0⟩ : Fin (faceCount + 1)) = frame := by
    apply Fin.ext
    change frame.val + 2 - 2 = frame.val
    omega0
  exact (congrArg (faceOrder selected).forward coordinate).trans ((faceOrder selected).forward_backward index)

/-- An untouched corner retains its original face and cyclic position in the enlarged owner. -/
@[expose] def oldCorner (selected : Fin (faceCount + 1)) (original : Corner owner)
    (_different : original.face ≠ selected) : Corner (ofFace owner selected) :=
  ⟨oldFace selected original.face, original.position⟩

/-- Every untouched corner retains its original vertex through the explicit old-vertex injection. -/
theorem oldCorner_vertex (selected : Fin (faceCount + 1)) (original : Corner owner)
    (different : original.face ≠ selected) :
    (oldCorner selected original different).vertex = oldVertex original.vertex := by
  change SewnPrimitiveFaces.corner ((ofFace owner selected).faces (oldFace selected original.face)) original.position =
    oldVertex (SewnPrimitiveFaces.corner (owner.faces original.face) original.position)
  rewrite [oldFace_readback owner selected original.face different]
  rcases Cases.three original.position with position | position | position <;>
    rewrite [position] <;> rfl

/-- An original boundary position keeps its same natural position in the retained target boundary bank. -/
@[expose] def oldBoundaryIndex (owner : Stokes.Triangulation vertexCount (faceCount + 1))
    (selected : Fin (faceCount + 1))
    (index : Fin owner.boundary.length) : Fin (ofFace owner selected).boundary.length :=
  ⟨index.val, by rewrite [boundary_count]; exact index.isLt⟩

/-- An original internal cell keeps its same natural position before the appended new radial cells. -/
@[expose] def oldInternalIndex (owner : Stokes.Triangulation vertexCount (faceCount + 1))
    (selected : Fin (faceCount + 1))
    (index : Fin owner.internalEdges.length) : Fin (ofFace owner selected).internalEdges.length :=
  ⟨index.val, by rewrite [internal_count]; have bound := index.isLt; omega0⟩

/-- A new radial cell occupies its exact appended position after the complete original internal-cell bank. -/
@[expose] def radialIndex (owner : Stokes.Triangulation vertexCount (faceCount + 1))
    (selected : Fin (faceCount + 1))
    (index : Fin 3) : Fin (ofFace owner selected).internalEdges.length :=
  ⟨owner.internalEdges.length + index.val, by rewrite [internal_count]; have bound := index.isLt; omega0⟩

/-- The retained target boundary position reads exactly its original mapped edge occurrence. -/
theorem oldBoundary_readback (owner : Stokes.Triangulation vertexCount (faceCount + 1))
    (selected : Fin (faceCount + 1))
    (index : Fin owner.boundary.length) :
    (ofFace owner selected).boundary[(oldBoundaryIndex owner selected index).val]'
      (oldBoundaryIndex owner selected index).isLt =
      (owner.boundary[index.val]'index.isLt).map oldVertex :=
  Map.getElem_map (Stokes.OrientedEdge.map oldVertex) owner.boundary index.val index.isLt
    (oldBoundaryIndex owner selected index).isLt

/-- The retained old internal position reads its original mapped cell without searching for equal endpoints. -/
theorem oldInternal_readback (owner : Stokes.Triangulation vertexCount (faceCount + 1))
    (selected : Fin (faceCount + 1))
    (index : Fin owner.internalEdges.length) :
    (ofFace owner selected).internalEdges[(oldInternalIndex owner selected index).val]'
      (oldInternalIndex owner selected index).isLt =
      (owner.internalEdges[index.val]'index.isLt).map oldVertex := by
  have mappedBound : index.val < (owner.internalEdges.map (Stokes.OrientedEdge.map oldVertex)).length := by
    rewrite [Map.length_map]
    exact index.isLt
  have retained := Append.getElem_append_left (owner.internalEdges.map (Stokes.OrientedEdge.map oldVertex))
    (radialEdges (owner.faces selected)) index.val mappedBound (oldInternalIndex owner selected index).isLt
  exact retained.trans (Map.getElem_map (Stokes.OrientedEdge.map oldVertex) owner.internalEdges index.val index.isLt
    mappedBound)

/-- Inject each original oriented cell slot, retaining its bank position and original orientation. -/
@[expose] def oldSlot (selected : Fin (faceCount + 1)) (original : Slot owner) : Slot (ofFace owner selected) :=
  match original with
  | .boundary index => .boundary (oldBoundaryIndex owner selected index)
  | .interior index reversed => .interior (oldInternalIndex owner selected index) reversed

/-- The injected old slot reads the same original oriented edge along the vertex injection. -/
theorem oldSlot_edge (selected : Fin (faceCount + 1)) (original : Slot owner) :
    (oldSlot selected original).edge = original.edge.map oldVertex := by
  cases original with
  | boundary index => exact oldBoundary_readback owner selected index
  | interior index reversed =>
      cases reversed
      · exact oldInternal_readback owner selected index
      · exact (congrArg Stokes.OrientedEdge.reverse (oldInternal_readback owner selected index)).trans
          (Stokes.OrientedEdge.map_reverse oldVertex _).symm

/-- Different original slots remain distinct even when their endpoint labels coincide. -/
theorem oldSlot_injective (selected : Fin (faceCount + 1)) (first second : Slot owner)
    (same : oldSlot selected first = oldSlot selected second) : first = second := by
  cases first with
  | boundary first =>
      cases second with
      | boundary second =>
          have positions := Slot.boundary.inj same
          have values := congrArg Fin.val positions
          change first.val = second.val at values
          exact congrArg Slot.boundary (Fin.ext values)
      | interior => nomatch same
  | interior first reversed =>
      cases second with
      | boundary => nomatch same
      | interior second secondReversed =>
          have positions := Slot.interior.inj same
          have values := congrArg Fin.val positions.1
          change first.val = second.val at values
          exact congrArg₂ Slot.interior (Fin.ext values) positions.2

end Purelib.Topology.Surface.Triangulation.Insertion
