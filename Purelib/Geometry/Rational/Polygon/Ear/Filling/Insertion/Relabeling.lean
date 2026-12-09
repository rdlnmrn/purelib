module

public import Purelib.Geometry.Rational.Polygon.Ear.Filling.Insertion
public import Purelib.Topology.Polygon.Stokes.Map
import Purelib.Data.List.Map

/-! # Retaining old vertex labels when mapping an inserted ear filling -/

namespace Purelib.Geometry.Rational.Polygon.Ear.Filling.Certificate

open Purelib.Data.List
open Purelib.Topology.Polygon
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Surface
open Purelib.Topology.Surface.Sewing

/-- Extend the original label map by sending the inserted point to the new final label. -/
@[expose] public def insertionLabels {source target : Nat} (labels : Fin source → Fin target)
    (index : Fin (source + 1)) : Fin (target + 1) :=
  if old : index.val < source then Triangulation.Insertion.oldVertex (labels ⟨index.val, old⟩)
  else Triangulation.Insertion.newVertex target

/-- Each old label follows its original map and then the retained inclusion. -/
public theorem insertionLabels_old {source target : Nat} (labels : Fin source → Fin target) (vertex : Fin source) :
    insertionLabels labels (Triangulation.Insertion.oldVertex vertex) =
      Triangulation.Insertion.oldVertex (labels vertex) :=
  dite_eq_left vertex.isLt

/-- The new source label maps to the new final label. -/
public theorem insertionLabels_new {source target : Nat} (labels : Fin source → Fin target) :
    insertionLabels labels (Triangulation.Insertion.newVertex source) = Triangulation.Insertion.newVertex target :=
  dite_eq_right (Nat.lt_irrefl source)

/-- Mapped old edge occurrences retain their complete ordered word after insertion. -/
public theorem mapInsertionEdges_old {source target : Nat}
    (labels : Fin source → Fin target) (word : List (OrientedEdge source)) :
    (word.map (VertexSewing.OrientedEdge.map Triangulation.Insertion.oldVertex)).map
        (VertexSewing.OrientedEdge.map (insertionLabels labels)) =
      (word.map (VertexSewing.OrientedEdge.map labels)).map
        (VertexSewing.OrientedEdge.map Triangulation.Insertion.oldVertex) := by
  let extend := VertexSewing.OrientedEdge.map (insertionLabels labels)
  let old := VertexSewing.OrientedEdge.map (Triangulation.Insertion.oldVertex (vertexCount := source))
  let retained := VertexSewing.OrientedEdge.map labels
  let installed := VertexSewing.OrientedEdge.map (Triangulation.Insertion.oldVertex (vertexCount := target))
  have pointwise (edge : OrientedEdge source) : extend (old edge) = installed (retained edge) :=
    congrArg₂ OrientedEdge.mk (insertionLabels_old labels edge.start) (insertionLabels_old labels edge.finish)
  exact (Map.map_map extend old word).trans
    ((Map.map_congr_left (fun edge _ => pointwise edge)).trans (Map.map_map installed retained word).symm)

/-- An original triangle keeps all three previously installed labels under the same inclusion. -/
public theorem mapInsertionTriangle_old {source target : Nat} (labels : Fin source → Fin target)
    (face : OrientedTriangle source) :
    VertexSewing.OrientedTriangle.map (insertionLabels labels)
        (VertexSewing.OrientedTriangle.map Triangulation.Insertion.oldVertex face) =
      VertexSewing.OrientedTriangle.map Triangulation.Insertion.oldVertex
        (VertexSewing.OrientedTriangle.map labels face) := by
  unfold VertexSewing.OrientedTriangle.map
  rw [insertionLabels_old, insertionLabels_old, insertionLabels_old]

/-- Mapping the refined ear retains the old mapped boundary in the larger target bank.

The pointwise old label readback gives equality of the complete ordered
words, including the direction of each original occurrence.
-/
public theorem mapInsertion_boundary {source target remaining : Nat}
    (mesh : Stokes.Triangulation source (remaining + 1)) (inserted : InsertionResult mesh)
    (labels : Fin source → Fin target) :
    (inserted.val.1.map (insertionLabels labels)).boundary =
      ((mesh.map labels).boundary).map (VertexSewing.OrientedEdge.map Triangulation.Insertion.oldVertex) := by
  let extend := VertexSewing.OrientedEdge.map (insertionLabels labels)
  let installed := VertexSewing.OrientedEdge.map (Triangulation.Insertion.oldVertex (vertexCount := target))
  exact (Stokes.Triangulation.map_boundary inserted.val.1 (insertionLabels labels)).trans
    ((congrArg (List.map extend) inserted.property.1).trans
      ((mapInsertionEdges_old labels mesh.boundary).trans
        (congrArg (List.map installed) (Stokes.Triangulation.map_boundary mesh labels).symm)))

end Purelib.Geometry.Rational.Polygon.Ear.Filling.Certificate
