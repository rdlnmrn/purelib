module

public import Purelib.Geometry.Triangles.BoxRefinement.Halfspaces
import Purelib.Data.List.Sort.Basic

/-! # Compact polygon proposals from exact closed triangle clips -/

namespace Purelib.Geometry.Triangles.BoxRefinement.HalfspaceClip

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

variable {lines : List (Canonical × Canonical)} {original : CoordinateTriangle}
  {clip : HalfspaceClip lines original}

set_option genInjectivity false in
/-- An admitted original leaf corner in the planar chart of the clipped triangle.

Both the original leaf and its cyclic corner slot survive coordinate
deduplication and polygon selection.
-/
public structure Vertex (clip : HalfspaceClip lines original) where
  /-- The exact original leaf occurrence. -/
  leaf : Fin clip.work.leaves.length
  /-- The exact original cyclic corner slot. -/
  slot : Fin 3
  /-- The actual cached planar coordinate of the occurrence. -/
  position : Canonical
  /-- The coordinate is read from the retained original leaf and slot. -/
  position_eq : position = coordinateCorner (clip.work.leaves.get leaf) slot
  /-- The actual selector accepts this original corner. -/
  admitted : (clip.cells.get leaf).selected slot = true

/-- An accepted exact leaf corner is in every original inward halfspace. -/
public theorem Vertex.inward (vertex : Vertex clip) (edge : Canonical × Canonical) (member : edge ∈ lines) :
    0 ≤ edgeSide edge (point vertex.position) := by
  rw [vertex.position_eq]
  exact ((clip.cells.get vertex.leaf).selected_spec vertex.slot).mp vertex.admitted edge member

/-- Enumerate accepted corners in original leaf order, then cyclic corner order. -/
private def admittedVertices (clip : HalfspaceClip lines original) : List (Vertex clip) :=
  let leaves := clip.work.leaves
  (List.ofFn fun leaf : Fin leaves.length =>
    let cell := clip.cells.get leaf
    let face := leaves.get leaf
    (List.ofFn fun slot : Fin 3 => slot).filterMap fun slot =>
      if accepted : cell.selected slot = true then
        some ⟨leaf, slot, coordinateCorner face slot, rfl, accepted⟩
      else none).flatten

/-- Lexicographic coordinate order with ties sent to the first argument. -/
private def precedes (first last : Vertex clip) : Bool :=
  if first.position.re = last.position.re then
    decide (first.position.im ≤ last.position.im)
  else
    decide (first.position.re < last.position.re)

/-- Drop adjacent coordinate duplicates, visiting the next entry in the original sorted list. -/
private def distinctTail (current : Vertex clip) : List (Vertex clip) → List (Vertex clip)
  | [] => []
  | next :: rest =>
      if current.position = next.position then distinctTail current rest
      else next :: distinctTail next rest

/-- Keep the first occurrence of each identical coordinate in the sorted input. -/
private def distinctSorted : List (Vertex clip) → List (Vertex clip)
  | [] => []
  | first :: rest => first :: distinctTail first rest

/-- Push a vertex onto a reversed monotone chain, dropping non-left turns. -/
private def extendChain (next : Vertex clip) : List (Vertex clip) → List (Vertex clip)
  | last :: prior :: rest =>
      if 0 < edgeSide (prior.position, last.position) (point next.position) then
        next :: last :: prior :: rest
      else
        extendChain next (prior :: rest)
  | short => next :: short

/-- Compute the next boundary proposal from the exact set of retained inward leaf corners.

The two monotone chains use rational directed determinants and discard
collinear intermediate vertices. Equal coordinates retain the first original
occurrence. The resulting ordered points serve as a convex polygon proposal
for subsequent coverage and seam checks.
-/
public def boundary (clip : HalfspaceClip lines original) : List (Vertex clip) :=
  let sorted := distinctSorted (List.Sort.mergeSort (admittedVertices clip) precedes)
  match sorted with
  | [] => []
  | [first] => [first]
  | first :: second :: rest =>
    let vertices := first :: second :: rest
    let lower := vertices.foldl (fun chain next => extendChain next chain) []
    let upper := vertices.reverse.foldl (fun chain next => extendChain next chain) []
    lower.reverse.dropLast ++ upper.reverse.dropLast

set_option genInjectivity false in
/-- An ordered triangle proposed from actual accepted local chart corner occurrences. -/
public structure FanTriangle (clip : HalfspaceClip lines original) where
  /-- The common first vertex of the fan. -/
  first : Vertex clip
  /-- The current boundary vertex. -/
  second : Vertex clip
  /-- The next boundary vertex in the same order. -/
  third : Vertex clip

/-- Read the proposed triangle at its exact original chart coordinates. -/
public def FanTriangle.chart (triangle : FanTriangle clip) : CoordinateTriangle :=
  ⟨triangle.first.position, triangle.second.position, triangle.third.position⟩

/-- Each successive pair of remaining vertices produces one ordered triangle with the fixed start. -/
private def fanTail (start current : Vertex clip) : List (Vertex clip) → List (FanTriangle clip)
  | [] => []
  | next :: rest => ⟨start, current, next⟩ :: fanTail start next rest

/-- Form the ordered fan proposal from the first boundary vertex and remaining consecutive pairs.

Empty, point, and segment boundaries produce no triangles. Each emitted
triangle retains the original leaf and slot of every chart vertex.
-/
public def fan : List (Vertex clip) → List (FanTriangle clip)
  | first :: next :: rest => fanTail first next rest
  | _ => []

end Purelib.Geometry.Triangles.BoxRefinement.HalfspaceClip
