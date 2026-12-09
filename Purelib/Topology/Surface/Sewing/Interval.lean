module

public import Purelib.Topology.Surface.Triangulation.Euler
public import Purelib.Topology.Polygon.Stokes.Relabeling
import Purelib.Data.Fin
import Purelib.Data.List.Append
import Purelib.Data.List.Flatten
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Permutation
import Purelib.Tactic.QuotientFreeOmega

/-! # Sew actual triangulated incidence along one connected interval -/

namespace Purelib.Topology.Polygon.Stokes.Triangulation

open Purelib.Data.Fin (addCases addCases_left addCases_right)
open Purelib.Data.List

/-- The exact directed interval bank joins successive distinct original vertices. -/
@[expose] public def intervalEdges (segments : Nat) : List (OrientedEdge (segments + 1)) :=
  List.ofFn fun index : Fin segments => ⟨index.castSucc, index.succ⟩

/-- The interval contains exactly one retained edge for each bounded segment position. -/
private theorem intervalEdges_length (segments : Nat) : (intervalEdges segments).length = segments :=
  OfFn.Basic.length_ofFn

set_option genInjectivity false in
/-- Two triangulations retain one connected common edge interval in opposite orientations.

In both original vertex banks, the common interval occupies the initial
distinct positions. All other vertices belong to their own original
triangulation. The two boundary reordering proofs keep every original
edge occurrence and distinguish both retained exterior words.
-/
public structure IntervalSewing {segments firstVertices lastVertices firstFaces lastFaces : Nat}
    (first : Triangulation (segments + 1 + firstVertices) firstFaces)
    (last : Triangulation (segments + 1 + lastVertices) lastFaces) where
  /-- The original first exterior edge cells. -/ firstExterior : List (OrientedEdge (segments + 1 + firstVertices))
  /-- The original second exterior edge cells. -/ lastExterior : List (OrientedEdge (segments + 1 + lastVertices))
  /-- The first original edge cells reorder into exterior and the forward common interval. -/ firstBoundary :
    List.Perm first.boundary
      (firstExterior ++ (intervalEdges segments).map (OrientedEdge.map (Fin.castAdd firstVertices)))
  /-- The second original edge cells reorder into exterior and the opposite common interval. -/ lastBoundary :
    List.Perm last.boundary
      (lastExterior ++ (intervalEdges segments).map (fun edge => edge.reverse.map (Fin.castAdd lastVertices)))

namespace IntervalSewing

variable {segments firstVertices lastVertices firstFaces lastFaces : Nat}
  {first : Triangulation (segments + 1 + firstVertices) firstFaces}
  {last : Triangulation (segments + 1 + lastVertices) lastFaces}

/-- The first original vertex keeps its common coordinate or its first distinct vertex position. -/
@[expose] public def firstVertex :
    Fin (segments + 1 + firstVertices) → Fin (segments + 1 + (firstVertices + lastVertices)) :=
  addCases (Fin.castAdd (firstVertices + lastVertices))
    (fun index => Fin.natAdd (segments + 1) (Fin.castAdd lastVertices index))

/-- The second original vertex keeps its common coordinate or its second distinct vertex position. -/
@[expose] public def lastVertex :
    Fin (segments + 1 + lastVertices) → Fin (segments + 1 + (firstVertices + lastVertices)) :=
  addCases (Fin.castAdd (firstVertices + lastVertices))
    (fun index => Fin.natAdd (segments + 1) (Fin.natAdd firstVertices index))

/-- The two embeddings identify each actual same bounded interval vertex. -/
public theorem common_vertex (index : Fin (segments + 1)) :
    firstVertex (firstVertices := firstVertices) (lastVertices := lastVertices) (Fin.castAdd firstVertices index) =
      lastVertex (firstVertices := firstVertices) (lastVertices := lastVertices) (Fin.castAdd lastVertices index) :=
  (addCases_left _ _ index).trans (addCases_left _ _ index).symm

/-- The final shared edge word keeps the actual directed interval in its global vertex positions. -/
private def interval (segments firstVertices lastVertices : Nat) :
    List (OrientedEdge (segments + 1 + (firstVertices + lastVertices))) :=
  (intervalEdges segments).map (OrientedEdge.map (Fin.castAdd (firstVertices + lastVertices)))

/-- Mapping the first original seam gives the same global directed interval. -/
private theorem interval_first :
    ((intervalEdges segments).map (OrientedEdge.map (Fin.castAdd firstVertices))).map
        (OrientedEdge.map (firstVertex (lastVertices := lastVertices))) =
      interval segments firstVertices lastVertices := by
  rw [Map.map_map]
  apply Map.map_congr_left
  intro edge _
  exact congrArg₂ OrientedEdge.mk (addCases_left _ _ edge.start) (addCases_left _ _ edge.finish)

/-- Mapping the second original seam gives the oppositely oriented global interval edges. -/
private theorem interval_last :
    ((intervalEdges segments).map (fun edge => edge.reverse.map (Fin.castAdd lastVertices))).map
        (OrientedEdge.map (lastVertex (firstVertices := firstVertices))) =
      (interval segments firstVertices lastVertices).map OrientedEdge.reverse := by
  rw [interval, Map.map_map, Map.map_map]
  apply Map.map_congr_left
  intro edge _
  exact congrArg₂ OrientedEdge.mk (addCases_left _ _ edge.finish) (addCases_left _ _ edge.start)

/-- Concatenating exact face banks concatenates the two original edge occurrence words. -/
private theorem edges_add {vertices l r : Nat}
    (first : Fin l → OrientedTriangle vertices) (last : Fin r → OrientedTriangle vertices) :
    triangleEdgeOccurrences (addCases first last) =
      triangleEdgeOccurrences first ++ triangleEdgeOccurrences last := by
  unfold triangleEdgeOccurrences
  rw [OfFn.Basic.ofFn_add, Flatten.flatMap_append]
  exact congrArg₂ List.append
    (congrArg (fun rows => rows.flatMap OrientedTriangle.boundary)
      (OfFn.Basic.ofFn_congr (fun index => addCases_left first last index)))
    (congrArg (fun rows => rows.flatMap OrientedTriangle.boundary)
      (OfFn.Basic.ofFn_congr (fun index => addCases_right first last index)))

/-- The shared forward and reverse words pair each actual edge with its own opposite occurrence. -/
private theorem interval_pairing {vertices : Nat} (edges : List (OrientedEdge vertices)) :
    List.Perm (edges ++ edges.map OrientedEdge.reverse) (pairedEdgeOccurrences edges) := by
  have paired : edges.flatMap (fun edge => [edge, edge.reverse]) = pairedEdgeOccurrences edges := by
    induction edges with
    | nil => rfl
    | cons edge rest ih => exact congrArg (fun tail => edge :: edge.reverse :: tail) ih
  rw [← paired]
  have reordered := Permutation.interleave_maps id OrientedEdge.reverse edges
  rw [Map.map_id] at reordered
  exact reordered

/-- Form the sewn incidence from both actual original face banks and their common connected interval.

The original exterior words remain separate until concatenation. Each shared
edge becomes one interior cell, and both original internal edge words are
retained after the actual shared interval in their original order.
-/
public def triangulation (saved : IntervalSewing first last) :
    Triangulation (segments + 1 + (firstVertices + lastVertices)) (firstFaces + lastFaces) :=
  let embedFirst := firstVertex (segments := segments) (firstVertices := firstVertices) (lastVertices := lastVertices)
  let embedLast := lastVertex (segments := segments) (firstVertices := firstVertices) (lastVertices := lastVertices)
  let a := first.mapVertices embedFirst
  let b := last.mapVertices embedLast
  let left := saved.firstExterior.map (OrientedEdge.map embedFirst)
  let right := saved.lastExterior.map (OrientedEdge.map embedLast)
  let shared := interval segments firstVertices lastVertices
  { faces := addCases a.faces b.faces
    boundary := left ++ right
    internalEdges := shared ++ a.internalEdges ++ b.internalEdges
    incidence := by
      let p := pairedEdgeOccurrences a.internalEdges
      let q := pairedEdgeOccurrences b.internalEdges
      let reverse := shared.map OrientedEdge.reverse
      have aBoundary : List.Perm a.boundary (left ++ shared) := by
        have original := Permutation.map (OrientedEdge.map embedFirst) saved.firstBoundary
        rw [Map.map_append, interval_first] at original
        exact original
      have bBoundary : List.Perm b.boundary (right ++ reverse) := by
        have original := Permutation.map (OrientedEdge.map embedLast) saved.lastBoundary
        rw [Map.map_append, interval_last] at original
        exact original
      have aBank := a.incidence.toPerm.trans (Permutation.append_right p aBoundary)
      have bBank := b.incidence.toPerm.trans (Permutation.append_right q bBoundary)
      have original : List.Perm (triangleEdgeOccurrences (addCases a.faces b.faces))
          ((left ++ shared ++ p) ++ (right ++ reverse ++ q)) := by
        rw [edges_add]
        exact (Permutation.append_right _ aBank).trans (Permutation.append_left _ bBank)
      have firstMove : List.Perm ((left ++ shared ++ p) ++ (right ++ reverse ++ q))
          (left ++ right ++ shared ++ p ++ reverse ++ q) := by
        have swapped := Permutation.append_left left
          (Permutation.append_swap (shared ++ p) right (reverse ++ q))
        simpa only [Append.append_assoc] using swapped
      have secondMove : List.Perm (left ++ right ++ shared ++ p ++ reverse ++ q)
          ((left ++ right) ++ (shared ++ reverse) ++ (p ++ q)) := by
        have swapped := Permutation.append_left (left ++ right ++ shared) (Permutation.append_swap p reverse q)
        simpa only [Append.append_assoc] using swapped
      have paired := Permutation.append_left (left ++ right)
        (Permutation.append_right (p ++ q) (interval_pairing shared))
      apply EdgeReordering.ofPerm
      rw [pairedEdgeOccurrences_append, pairedEdgeOccurrences_append]
      exact original.trans (firstMove.trans (secondMove.trans (by
        simpa only [Append.append_assoc] using paired))) }

/-- The sewn exterior retains precisely the directed first and second exterior words. -/
public theorem triangulation_boundary (saved : IntervalSewing first last) :
    saved.triangulation.boundary =
      saved.firstExterior.map (OrientedEdge.map firstVertex) ++
        saved.lastExterior.map (OrientedEdge.map lastVertex) := by
  unfold triangulation
  rfl

/-- A connected common interval contributes exactly one to the relative Euler count.

The shared vertex bank has one more vertex than its actual edge list.
Both displayed boundary occurrence relations and the actual constructed
interior list derive the integer formula without an assumed count
equation or a disk classification premise.
-/
public theorem euler (saved : IntervalSewing first last) :
    saved.triangulation.eulerCharacteristic = first.eulerCharacteristic + last.eulerCharacteristic - 1 := by
  have a := Permutation.length_eq saved.firstBoundary
  have b := Permutation.length_eq saved.lastBoundary
  rw [Append.length_append, Map.length_map, intervalEdges_length] at a b
  unfold Stokes.Triangulation.eulerCharacteristic triangulation
  dsimp only [Stokes.Triangulation.mapVertices]
  rw [Append.length_append, Append.length_append, Append.length_append,
    Map.length_map, Map.length_map, Map.length_map, Map.length_map]
  unfold interval
  rw [Map.length_map, intervalEdges_length]
  omega0

end IntervalSewing
end Purelib.Topology.Polygon.Stokes.Triangulation
