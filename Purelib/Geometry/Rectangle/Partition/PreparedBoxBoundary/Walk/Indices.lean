module

public import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk
public import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Data.List.Map
import Purelib.Polynomial.Geometry.Grid.CellBoundary.Sides

import Purelib.Geometry.Rational.Box.Gaussian.Corners

/-! # The original perimeter word read from bounded dyadic leaf indices -/

namespace Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary

open Purelib.Data
open Purelib.Data.Fin (block)
open Purelib.Data.List
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Curves.Hyperelliptic.Meshes.GridLiftedDualSteps (GridSide)
open PreparedBoxPartitions

/-- The original counterclockwise index of a directed rectangle side. -/
private def sideSlot : GridSide → Fin 4
  | .bottom => 0
  | .right => 1
  | .top => 2
  | .left => 3

/-- Four child code blocks have the size of the original next-depth word. -/
private theorem child_extent (depth : Nat) : 4 * 4 ^ depth = 4 ^ (depth + 1) := by
  rewrite [pow_succ]
  exact Nat.mul_comm 4 (4 ^ depth)

/-- Read the ordered corner pair of the original leaf at its exact bounded code. -/
private def codeEdge (depth : Nat) (box : Box) (side : Fin 4) (code : Fin (4 ^ depth)) : Edge :=
  let leaf := (cells depth box)[code.val]'(Nat.lt_of_lt_of_eq code.isLt (cells_length depth box).symm)
  (Corners.sideStart leaf side, Corners.sideFinish leaf side)

/-- The same parent block reads the child word at each original code. -/
private theorem child_codes_edges (depth : Nat) (box : Box) (side : Fin 4) (following : Bool) :
    ((boundaryCodes depth side).map (block (boundaryQuadrant side following))).map
      (fun code => codeEdge (depth + 1) box side (Fin.cast (child_extent depth) code)) =
    (boundaryCodes depth side).map (codeEdge depth (boundaryChild box side following) side) := by
  rewrite [Map.map_map]
  apply Map.map_congr_left
  intro index _
  let key (leaf : Box) := (Corners.sideStart leaf side, Corners.sideFinish leaf side)
  exact congrArg key (boundaryChild_readback depth box side following index)

/-- The directed exterior side word splits at its original two child words in traversal order. -/
private theorem side_edges_children (side : GridSide) (depth : Nat) (box : Box) :
    side.edges (depth + 1) box =
      side.edges depth (boundaryChild box (sideSlot side) false) ++
        side.edges depth (boundaryChild box (sideSlot side) true) := by
  cases side with
  | bottom => rfl
  | right => rfl
  | top =>
    change reverseEdges (horizontalEdges (depth + 1) box.xLower box.xUpper box.yUpper) = _
    rewrite [horizontalEdges, reverseEdges_append]
    rfl
  | left =>
    change reverseEdges (verticalEdges (depth + 1) box.xLower box.yLower box.yUpper) = _
    rewrite [verticalEdges, reverseEdges_append]
    rfl

/-- The uncast original leaf codes read the complete same original side word. -/
private theorem codes_read_side (side : GridSide) (depth : Nat) (box : Box) :
    (boundaryCodes depth (sideSlot side)).map (codeEdge depth box (sideSlot side)) = side.edges depth box := by
  induction depth generalizing box with
  | zero => cases side <;> rfl
  | succ depth smaller =>
    dsimp only [boundaryCodes]
    rewrite [codeCast_map]
    dsimp only [joinBoundaryCodes]
    rewrite [Map.map_append, child_codes_edges, child_codes_edges, smaller, smaller]
    exact (side_edges_children side depth box).symm

/-- Reading both original corner coordinates along a bounded side word recovers the original directed side edges. -/
private theorem indices_read_side (side : GridSide) (depth : Nat) (box : Box) :
    ((boundaryIndices depth box (sideSlot side)).map fun index =>
      let leaf := (cells depth box)[index.val]'index.isLt
      (Corners.sideStart leaf (sideSlot side), Corners.sideFinish leaf (sideSlot side))) =
      side.edges depth box := by
  dsimp only [boundaryIndices]
  rewrite [codeCast_map]
  exact codes_read_side side depth box

/-- An actual boundary leaf index reads a member of the enclosing rectangle's original signed perimeter.

The original ordered child blocks give the same directed perimeter
word, retaining the leaf and side encoded by the supplied index.
-/
public theorem boundaryIndex_mem (depth : Nat) (box : Box) (side : Fin 4)
    (index : Fin (boundaryIndices depth box side).length) :
    let code := (boundaryIndices depth box side)[index.val]'index.isLt
    let leaf := (cells depth box)[code.val]'code.isLt
    (Corners.sideStart leaf side, Corners.sideFinish leaf side) ∈ boundaryEdges depth box := by
  have read (side : GridSide) (index : Fin (boundaryIndices depth box (sideSlot side)).length) :
      let code := (boundaryIndices depth box (sideSlot side))[index.val]'index.isLt
      let leaf := (cells depth box)[code.val]'code.isLt
      (Corners.sideStart leaf (sideSlot side), Corners.sideFinish leaf (sideSlot side)) ∈
        boundaryEdges depth box := by
    let word := boundaryIndices depth box (sideSlot side)
    let code := word[index.val]'index.isLt
    let key (index : Fin (cells depth box).length) :=
      let leaf := (cells depth box)[index.val]'index.isLt
      (Corners.sideStart leaf (sideSlot side), Corners.sideFinish leaf (sideSlot side))
    have member : key code ∈ word.map key := Map.mem_map.mpr ⟨code, List.getElem_mem index.isLt, rfl⟩
    exact side.edges_mem_boundary depth box (indices_read_side side depth box ▸ member)
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun impossible => nomatch impossible)))) side index
  · exact read .bottom
  · exact read .right
  · exact read .top
  · exact read .left

end Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary
