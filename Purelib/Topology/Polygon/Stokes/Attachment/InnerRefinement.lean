module

import Purelib.Topology.Polygon.Stokes.Attachment
public import Purelib.Topology.Surface.Triangulation.Insertion
import Purelib.Topology.Polygon.Stokes.Append
import Purelib.Topology.Polygon.Stokes.Map
import Purelib.Topology.Mesh.EdgeCancellation
import Purelib.Data.List.Append
import Purelib.Data.List.Map
import Purelib.Data.List.Pairwise
import Purelib.Data.List.Reverse

/-! # Reattaching a refined inner disk to the same saved annular rows -/

namespace Purelib.Topology.Polygon.Stokes.Triangulation

open Purelib.Data.List
open Purelib.Topology.Mesh (EdgeCancellation)
open Purelib.Topology.Surface
open Purelib.Topology.Surface.Sewing

/-- The reattached disk retains its declared exterior and both original face sources. -/
@[expose] public def AttachedInnerRefinement {vertices rows inside : Nat}
    (annulus : Triangulation vertices rows) (inward : Triangulation (vertices + 1) inside)
    (outer : List (OrientedEdge vertices)) : Type :=
  {mesh : Triangulation (vertices + 1) (rows + inside) //
    mesh.boundary = outer.map (VertexSewing.OrientedEdge.map Triangulation.Insertion.oldVertex) ∧
    (∀ index : Fin rows, mesh.faces (Fin.castAdd inside index) =
      VertexSewing.OrientedTriangle.map Triangulation.Insertion.oldVertex (annulus.faces index)) ∧
    (∀ index : Fin inside, mesh.faces (Fin.natAdd rows index) = inward.faces index)}

/-- Attach the refined inner mesh on the declared old word and retain the exact two face blocks.

All annular faces and boundary labels use the old vertex inclusion.
The supplied inner mesh already occupies that enlarged bank and has
the opposite inner boundary in its exact old signed order.
-/
public def attachInnerRefinement {vertices rows inside : Nat}
    (annulus : Triangulation vertices rows) (inward : Triangulation (vertices + 1) inside)
    (outer inner : List (OrientedEdge vertices))
    (order : EdgeReordering annulus.boundary (outer ++ inner))
    (opposite : inward.boundary = (inner.reverse.map OrientedEdge.reverse).map
      (VertexSewing.OrientedEdge.map Triangulation.Insertion.oldVertex))
    (reduced : outer.Pairwise (fun first last => first ≠ last.reverse)) :
    AttachedInnerRefinement annulus inward outer := by
  let old := Triangulation.Insertion.oldVertex (vertexCount := vertices)
  let edgeMap := VertexSewing.OrientedEdge.map old
  let lifted := annulus.map old
  let outside := outer.map edgeMap
  let rim := inner.map edgeMap
  have rowsOrder : EdgeReordering lifted.boundary (outside ++ rim) :=
    Eq.mp (congrArg (EdgeReordering lifted.boundary) (Map.map_append edgeMap outer inner))
      (EdgeReordering.map old order)
  have reversed : (inner.reverse.map OrientedEdge.reverse).map edgeMap =
      rim.reverse.map OrientedEdge.reverse :=
    (Map.map_map edgeMap OrientedEdge.reverse inner.reverse).trans
      ((Map.map_congr_left (fun edge _ => VertexSewing.OrientedEdge.map_reverse old edge)).trans
        ((Map.map_map OrientedEdge.reverse edgeMap inner.reverse).symm.trans
          (congrArg (List.map OrientedEdge.reverse) (Reverse.map_reverse edgeMap inner))))
  let prepared := prepareAppend rows inside lifted inward
  let joined := prepared.2.val
  have joinedRead := prepareAppend_mesh rows inside lifted inward
  have joinedWord : joined.boundary = lifted.boundary ++ inward.boundary :=
    (congrArg Triangulation.boundary joinedRead).trans (append_boundary rows inside lifted inward)
  have replacement : (outside ++ rim) ++ inward.boundary = outside ++ rim ++ rim.reverse.map OrientedEdge.reverse := by
    rw [opposite.trans reversed, Append.append_assoc]
  have ordering : EdgeReordering joined.boundary (outside ++ rim ++ rim.reverse.map OrientedEdge.reverse) :=
    Eq.mpr (congrArg (fun boundary => EdgeReordering boundary _) joinedWord)
      (Eq.mp (congrArg (EdgeReordering (lifted.boundary ++ inward.boundary)) replacement)
        (EdgeCancellation.EdgeReordering.append_right rowsOrder inward.boundary))
  have injective : Function.Injective old :=
    fun _ _ equal => Fin.ext (congrArg (fun index : Fin (vertices + 1) => index.val) equal)
  have reducedLifted : outside.Pairwise (fun first last => first ≠ last.reverse) :=
    Pairwise.pairwise_map.mpr (reduced.imp fun different equal =>
      different (VertexSewing.OrientedEdge.map_injective old injective equal))
  let closed := attach joined outside rim ordering reducedLifted
  have retained (index : Fin (rows + inside)) : closed.faces index = (append rows inside lifted inward).faces index :=
    (attach_faces joined outside rim ordering reducedLifted index).trans
      (congrArg (fun mesh => mesh.faces index) joinedRead)
  exact ⟨closed, attach_boundary joined outside rim ordering reducedLifted,
    fun index => (retained _).trans ((append_left rows inside lifted inward index).trans (map_faces annulus old index)),
    fun index => (retained _).trans (append_right rows inside lifted inward index)⟩

end Purelib.Topology.Polygon.Stokes.Triangulation
