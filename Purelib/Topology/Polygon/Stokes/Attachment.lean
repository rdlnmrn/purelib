module

public import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Polygon.Stokes.Family
import Purelib.Topology.Mesh.EdgeCancellation.PairedBoundary

/-! A declared opposite boundary word closes the same retained joined mesh.
Its complete bounded faces and signed internal representatives remain saved;
closing the supplied word performs no new assembly or cancellation search. -/

public section

namespace Purelib.Topology.Polygon.Stokes.Triangulation

open Purelib.Topology.Mesh (EdgeCancellation)

/-- Close the supplied opposite inner word on the same actual joined triangulation.

The exact occurrence order declares the common word and its reverse.
The supplied joined mesh retains every original face and internal edge;
this operation only adds the declared inner representatives and keeps
the supplied reduced outer word.
-/
def attach {vertexCount faceCount : Nat} (joined : Triangulation vertexCount faceCount)
    (outer inner : List (OrientedEdge vertexCount))
    (ordering : EdgeReordering joined.boundary
      (outer ++ inner ++ inner.reverse.map OrientedEdge.reverse))
    (reduced : outer.Pairwise (fun left right => left ≠ right.reverse)) :
    Triangulation vertexCount faceCount :=
  let paired := EdgeCancellation.pairedBoundary outer inner reduced
  let cancellation := EdgeCancellation.reorderInput paired ordering
  joined.withBoundaryCancellation cancellation

/-- Closing the declared word retains the same supplied complete face table literally. -/
theorem attach_faces {vertexCount faceCount : Nat} (joined : Triangulation vertexCount faceCount)
    (outer inner : List (OrientedEdge vertexCount))
    (ordering : EdgeReordering joined.boundary
      (outer ++ inner ++ inner.reverse.map OrientedEdge.reverse))
    (reduced : outer.Pairwise (fun left right => left ≠ right.reverse)) (face : Fin faceCount) :
    (attach joined outer inner ordering reduced).faces face = joined.faces face :=
  withBoundaryCancellation_faces _ _ face

/-- Closing the declared word stores precisely the supplied outer occurrence word. -/
theorem attach_boundary {vertexCount faceCount : Nat} (joined : Triangulation vertexCount faceCount)
    (outer inner : List (OrientedEdge vertexCount))
    (ordering : EdgeReordering joined.boundary
      (outer ++ inner ++ inner.reverse.map OrientedEdge.reverse))
    (reduced : outer.Pairwise (fun left right => left ≠ right.reverse)) :
    (attach joined outer inner ordering reduced).boundary = outer :=
  (EdgeCancellation.reorderInput_boundary (EdgeCancellation.pairedBoundary outer inner reduced) ordering).trans
    (EdgeCancellation.pairedBoundary_boundary outer inner reduced)

/-- Closing prepends the same declared inner representatives to the complete saved internal bank. -/
theorem attach_internalEdges {vertexCount faceCount : Nat} (joined : Triangulation vertexCount faceCount)
    (outer inner : List (OrientedEdge vertexCount))
    (ordering : EdgeReordering joined.boundary
      (outer ++ inner ++ inner.reverse.map OrientedEdge.reverse))
    (reduced : outer.Pairwise (fun left right => left ≠ right.reverse)) :
    (attach joined outer inner ordering reduced).internalEdges = inner ++ joined.internalEdges :=
  congrArg (fun edges => edges ++ joined.internalEdges)
    ((EdgeCancellation.reorderInput_internalEdges (EdgeCancellation.pairedBoundary outer inner reduced) ordering).trans
      (EdgeCancellation.pairedBoundary_internalEdges outer inner reduced))

/-- Equal actual joined meshes give the same closure for either proof of their common occurrence order. -/
theorem attach_congr {vertexCount faceCount : Nat}
    {first last : Triangulation vertexCount faceCount} (same : first = last)
    (outer inner : List (OrientedEdge vertexCount))
    (firstOrder : EdgeReordering first.boundary
      (outer ++ inner ++ inner.reverse.map OrientedEdge.reverse))
    (lastOrder : EdgeReordering last.boundary
      (outer ++ inner ++ inner.reverse.map OrientedEdge.reverse))
    (reduced : outer.Pairwise (fun left right => left ≠ right.reverse)) :
    attach first outer inner firstOrder reduced = attach last outer inner lastOrder reduced := by
  cases same
  rfl

end Purelib.Topology.Polygon.Stokes.Triangulation

end
