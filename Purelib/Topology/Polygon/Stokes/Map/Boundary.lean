module

public import Purelib.Topology.Polygon.Stokes.Map
import Purelib.Topology.Polygon.Stokes.Relabeling
import Purelib.Topology.Polygon.Stokes.EdgeReordering
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Data.List.Append
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Permutation

/-! # Boundary occurrence comparison for two saved mapped triangulations -/

namespace Purelib.Topology.Polygon.Stokes.Triangulation

open Purelib.Data.List
open Purelib.Topology.Surface.Sewing

/-- Remove a common retained suffix from an exact finite occurrence permutation. -/
private theorem drop_same_suffix {α : Type} {left right : List α} :
    ∀ suffix, List.Perm (left ++ suffix) (right ++ suffix) → List.Perm left right
  | [], matching => Eq.mp
      (congrArg₂ List.Perm (Append.append_nil left) (Append.append_nil right)) matching
  | _ :: tail, matching => drop_same_suffix tail (Permutation.remove_same matching)

/-- Equal mapped face and internal pair readings identify the same boundary occurrences.

Both triangulations stay supplied. The face count only transports the
original finite indices. Equal mapped internal-pair words cancel in the
two original incidence reorderings without any injectivity assumption.
-/
public theorem mapped_boundary_reordering {source target nativeCount mappedCount : Nat}
    (native : Triangulation source nativeCount) (mapped : Triangulation target mappedCount)
    (size : nativeCount = mappedCount) (labels : Fin source → Fin target)
    (faces : ∀ first : Fin nativeCount, mapped.faces (Fin.cast size first) =
      VertexSewing.OrientedTriangle.map labels (native.faces first))
    (internal : mapped.internalEdges = native.internalEdges.map (VertexSewing.OrientedEdge.map labels)) :
    EdgeReordering mapped.boundary (native.boundary.map (VertexSewing.OrientedEdge.map labels)) := by
  let lift := VertexSewing.OrientedEdge.map labels
  let read := fun index => VertexSewing.OrientedTriangle.map labels (native.faces index)
  have table : List.ofFn mapped.faces = List.ofFn read :=
    OfFn.Basic.ofFn_congr_size size.symm _ _ (fun first last scalar =>
      (congrArg mapped.faces (show first = Fin.cast size last from Fin.ext scalar)).trans (faces last))
  have sourceRead : triangleEdgeOccurrences mapped.faces = (triangleEdgeOccurrences native.faces).map lift :=
    (congrArg (fun triangles : List (Stokes.OrientedTriangle target) =>
      triangles.flatMap OrientedTriangle.boundary) table).trans (triangleEdgeOccurrences_map labels native.faces)
  have targetRead : (native.boundary ++ pairedEdgeOccurrences native.internalEdges).map lift =
      native.boundary.map lift ++ pairedEdgeOccurrences mapped.internalEdges := by
    rewrite [Map.map_append, VertexSewing.pairedEdgeOccurrences_map, ← internal]
    rfl
  let pairWord := pairedEdgeOccurrences mapped.internalEdges
  have both : List.Perm (mapped.boundary ++ pairWord) (native.boundary.map lift ++ pairWord) :=
    (Permutation.symm mapped.incidence.toPerm).trans
      ((List.Perm.of_eq sourceRead).trans
        ((VertexSewing.EdgeReordering.map labels native.incidence).toPerm.trans (List.Perm.of_eq targetRead)))
  exact EdgeReordering.ofPerm (drop_same_suffix pairWord both)

end Purelib.Topology.Polygon.Stokes.Triangulation
