module

public import Purelib.Topology.Polygon.Stokes
public import Purelib.Data.Fin.Bijection.Basic
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.List.Permutation
import Purelib.Data.List.Flatten
import Purelib.Data.List.Prefix.Take
import Purelib.Data.List.Append

/-!
# Relabeling original oriented incidence banks

An explicit map of original vertex indices transports every edge and triangle
occurrence in order. The original incidence proof follows those exact mapped
banks, retaining parallel occurrences without an endpoint-based search.
-/

public section

namespace Purelib.Topology.Polygon.Stokes

open Purelib.Data.List
open Purelib.Data.Fin (Bijection)

variable {sourceCount targetCount faceCount : Nat}

namespace OrientedEdge

/-- Transport both original endpoint indices along the supplied explicit vertex map. -/
@[expose] def map (vertices : Fin sourceCount → Fin targetCount) (edge : OrientedEdge sourceCount) :
    OrientedEdge targetCount := ⟨vertices edge.start, vertices edge.finish⟩

/-- Relabeling and reversal preserve the same original endpoint order. -/
theorem map_reverse (vertices : Fin sourceCount → Fin targetCount) (edge : OrientedEdge sourceCount) :
    edge.reverse.map vertices = (edge.map vertices).reverse := rfl

end OrientedEdge

namespace OrientedTriangle

/-- Transport all three original triangle indices without changing their cyclic order. -/
@[expose] def map (vertices : Fin sourceCount → Fin targetCount) (face : OrientedTriangle sourceCount) :
    OrientedTriangle targetCount := ⟨vertices face.first, vertices face.second, vertices face.third⟩

/-- The transported triangle has precisely its original three mapped boundary occurrences. -/
theorem map_boundary (vertices : Fin sourceCount → Fin targetCount) (face : OrientedTriangle sourceCount) :
    (face.map vertices).boundary = face.boundary.map (OrientedEdge.map vertices) := rfl

end OrientedTriangle

namespace EdgeReordering

/-- Reverse an original incidence reordering while retaining both complete occurrence banks. -/
theorem symm {edges left : List (OrientedEdge sourceCount)} (ordering : EdgeReordering edges left) :
    EdgeReordering left edges := by
  induction ordering with
  | nil => exact .nil
  | cons edge remaining retained => exact .cons edge retained
  | swap first second remaining => exact .swap second first remaining
  | trans first second retainedFirst retainedSecond => exact .trans retainedSecond retainedFirst

/-- An occurrence permutation supplies the original minimal incidence reordering directly. -/
theorem ofPermutation {left right : List (OrientedEdge sourceCount)} (ordering : List.Perm left right) :
    EdgeReordering left right := by
  induction ordering with
  | nil => exact .nil
  | cons edge remaining retained => exact .cons edge retained
  | swap first second remaining => exact .swap second first remaining
  | trans first second retainedFirst retainedSecond => exact .trans retainedFirst retainedSecond

/-- Read the same finite occurrence reordering as the original list permutation relation. -/
theorem permutation {left right : List (OrientedEdge sourceCount)} (ordering : EdgeReordering left right) :
    List.Perm left right := by
  induction ordering with
  | nil => exact .nil
  | cons edge remaining retained => exact .cons edge retained
  | swap first second remaining => exact .swap second first remaining
  | trans first second retainedFirst retainedSecond => exact .trans retainedFirst retainedSecond

/-- Remove the two explicitly displayed copies of one occurrence from the same original incidence relation. -/
theorem remove_same {edge : OrientedEdge sourceCount} {beforeLeft beforeRight afterLeft afterRight}
    (ordering : EdgeReordering (beforeLeft ++ edge :: afterLeft) (beforeRight ++ edge :: afterRight)) :
    EdgeReordering (beforeLeft ++ afterLeft) (beforeRight ++ afterRight) :=
  ofPermutation (Permutation.remove_same ordering.permutation)

/-- Transport an original incidence reordering to its same mapped occurrence banks. -/
theorem map (vertices : Fin sourceCount → Fin targetCount)
    {left right : List (OrientedEdge sourceCount)} (ordering : EdgeReordering left right) :
    EdgeReordering (left.map (OrientedEdge.map vertices)) (right.map (OrientedEdge.map vertices)) := by
  induction ordering with
  | nil => exact .nil
  | cons edge remaining retained => exact .cons (edge.map vertices) retained
  | swap first second remaining => exact .swap (first.map vertices) (second.map vertices) _
  | trans first second retainedFirst retainedSecond => exact .trans retainedFirst retainedSecond

end EdgeReordering

/-- Mapping the retained paired-cell bank maps both original oriented occurrences of each cell. -/
theorem pairedEdgeOccurrences_map (vertices : Fin sourceCount → Fin targetCount)
    (edges : List (OrientedEdge sourceCount)) :
    pairedEdgeOccurrences (edges.map (OrientedEdge.map vertices)) =
      (pairedEdgeOccurrences edges).map (OrientedEdge.map vertices) := by
  induction edges with
  | nil => rfl
  | cons edge remaining retained =>
      exact congrArg (List.cons (edge.map vertices)) (congrArg (List.cons (edge.reverse.map vertices)) retained)

/-- Pairing a concatenated original cell bank concatenates its complete oriented occurrence banks. -/
theorem pairedEdgeOccurrences_append (left right : List (OrientedEdge sourceCount)) :
    pairedEdgeOccurrences (left ++ right) = pairedEdgeOccurrences left ++ pairedEdgeOccurrences right := by
  induction left with
  | nil => rfl
  | cons edge remaining retained =>
      exact congrArg (List.cons edge) (congrArg (List.cons edge.reverse) retained)

/-- Display the selected original internal cell's two ordered occurrences at its exact original bank position. -/
theorem pairedEdgeOccurrences_split (edges : List (OrientedEdge sourceCount)) (index : Fin edges.length) :
    pairedEdgeOccurrences edges =
      pairedEdgeOccurrences (edges.take index.val) ++ [edges[index.val]'index.isLt,
        (edges[index.val]'index.isLt).reverse] ++ pairedEdgeOccurrences (edges.drop (index.val + 1)) := by
  have split := congrArg pairedEdgeOccurrences
    (Prefix.Take.take_getElem_drop edges index.val index.isLt).symm
  rewrite [pairedEdgeOccurrences_append] at split
  apply split.trans
  change pairedEdgeOccurrences (edges.take index.val) ++
      ([edges[index.val]'index.isLt, (edges[index.val]'index.isLt).reverse] ++
        pairedEdgeOccurrences (edges.drop (index.val + 1))) = _
  exact (Append.append_assoc _ _ _).symm

/-- Mapping the original finite triangle bank maps its complete ordered face-edge occurrence list. -/
theorem triangleEdgeOccurrences_map (vertices : Fin sourceCount → Fin targetCount)
    (faces : Fin faceCount → OrientedTriangle sourceCount) :
    triangleEdgeOccurrences (fun index => (faces index).map vertices) =
      (triangleEdgeOccurrences faces).map (OrientedEdge.map vertices) := by
  induction faceCount with
  | zero => rfl
  | succ faceCount retained =>
      unfold triangleEdgeOccurrences
      rewrite [OfFn.Basic.ofFn_succ, OfFn.Basic.ofFn_succ]
      change ((faces 0).map vertices).boundary ++
        triangleEdgeOccurrences (fun index : Fin faceCount => (faces index.succ).map vertices) =
          ((faces 0).boundary ++ triangleEdgeOccurrences (fun index : Fin faceCount => faces index.succ)).map
            (OrientedEdge.map vertices)
      rewrite [Map.map_append, OrientedTriangle.map_boundary, retained]
      rfl

/-- An explicit finite face-index bijection reorders the same original owner's complete occurrence bank.

Every read remains a route into the original face function. The proof only
changes its finite enumeration, retaining parallel oriented occurrences.
-/
theorem triangleEdgeOccurrences_reindex (faces : Fin faceCount → OrientedTriangle sourceCount)
    (indices : Bijection faceCount faceCount) :
    EdgeReordering (triangleEdgeOccurrences (fun index => faces (indices.forward index)))
      (triangleEdgeOccurrences faces) := by
  have ordering : List.Perm (List.ofFn indices.forward) (List.ofFn (fun index : Fin faceCount => index)) :=
    Permutation.of_nodup_mem_iff (OfFn.Nodup.nodup_ofFn_of_injective indices.forward_injective)
      (OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ same => same))
      (fun index => ⟨fun _ => OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩,
        fun _ => OfFn.Basic.mem_ofFn.mpr ⟨indices.backward index, indices.forward_backward index⟩⟩)
  have occurrences := Permutation.flatMap (fun index => (faces index).boundary) ordering
  have indexed : (List.ofFn indices.forward).flatMap (fun index => (faces index).boundary) =
      triangleEdgeOccurrences (fun index => faces (indices.forward index)) := by
    rewrite [← Flatten.flatMap_map OrientedTriangle.boundary faces, OfFn.Basic.map_ofFn]
    rfl
  have original : (List.ofFn (fun index : Fin faceCount => index)).flatMap (fun index => (faces index).boundary) =
      triangleEdgeOccurrences faces := by
    rewrite [← Flatten.flatMap_map OrientedTriangle.boundary faces, OfFn.Basic.map_ofFn]
    rfl
  rewrite [indexed, original] at occurrences
  exact EdgeReordering.ofPermutation occurrences

namespace Triangulation

/-- Transport the complete original triangulation banks and their retained incidence along an explicit vertex map. -/
@[expose] def map (vertices : Fin sourceCount → Fin targetCount) (owner : Triangulation sourceCount faceCount) :
    Triangulation targetCount faceCount where
  faces := fun index => (owner.faces index).map vertices
  boundary := owner.boundary.map (OrientedEdge.map vertices)
  internalEdges := owner.internalEdges.map (OrientedEdge.map vertices)
  incidence := by
    have ordering := owner.incidence.map vertices
    rewrite [Map.map_append, ← pairedEdgeOccurrences_map vertices, ← triangleEdgeOccurrences_map vertices] at ordering
    exact ordering

end Triangulation

end Purelib.Topology.Polygon.Stokes
