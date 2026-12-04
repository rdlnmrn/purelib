module

public import Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior
public import Purelib.Topology.Polygon.Stokes.OrientedTriangle

/-! # The four children of an original quadrilateral diagonal exchange -/

public section

namespace Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior

open Purelib.Topology.Polygon
open Purelib.Data.Fin (Bijection)

variable {vertexCount sourceCount targetCount : Nat}
  {source : Stokes.Triangulation vertexCount (sourceCount + 1)}
  {target : Stokes.Triangulation vertexCount (targetCount + 1)}
  {sourceGluing : Gluing source} {targetGluing : Gluing target}

/-- Match the four children created by splitting the other diagonal of the same oriented quadrilateral. -/
@[expose] def diagonalChildOrder : Bijection 4 4 where
  forward position := ⟨(position.val + 1) % 4, Nat.mod_lt _ (by decide)⟩
  backward position := ⟨(position.val + 3) % 4, Nat.mod_lt _ (by decide)⟩
  forward_backward := by decide
  backward_forward := by decide

/-- Opposite diagonal choices have the same four oriented children after subdivision.

The selected source corner joins the third to the first vertex of the
quadrilateral. The selected target corner joins the fourth to the second.
The two opposite vertices on each side agree with that same boundary cycle.
Each child retains its original index, with a cyclic change of its local
starting vertex on the target side.
-/
theorem diagonal_children (left : Incidence sourceGluing) (right : Incidence targetGluing)
    (leftEdge : Fin source.internalEdges.length) (rightEdge : Fin target.internalEdges.length)
    (first : (right.corner (.interior rightEdge true)).previous.vertex =
      (left.corner (.interior leftEdge false)).next.vertex)
    (second : (right.corner (.interior rightEdge false)).next.vertex =
      (left.corner (.interior leftEdge false)).previous.vertex)
    (third : (right.corner (.interior rightEdge false)).previous.vertex =
      (left.corner (.interior leftEdge false)).vertex)
    (fourth : (right.corner (.interior rightEdge false)).vertex =
      (left.corner (.interior leftEdge true)).previous.vertex)
    (position : Fin 4) :
    let sourceChild := children left leftEdge position
    let targetChild := children right rightEdge (diagonalChildOrder.forward position)
    sourceChild = if position.val % 2 = 0 then targetChild.cycle.cycle else targetChild.cycle := by
  let leftFirst := left.corner (.interior leftEdge false)
  let leftSecond := left.corner (.interior leftEdge true)
  let rightFirst := right.corner (.interior rightEdge false)
  let rightSecond := right.corner (.interior rightEdge true)
  have leftReverse : leftSecond.edge = leftFirst.edge.reverse :=
    left.mate_edge _ _ (left.mate_internal_corner leftEdge false)
  have rightReverse : rightSecond.edge = rightFirst.edge.reverse :=
    right.mate_edge _ _ (right.mate_internal_corner rightEdge false)
  have leftStart : leftSecond.vertex = leftFirst.next.vertex := congrArg Stokes.OrientedEdge.start leftReverse
  have leftFinish : leftSecond.next.vertex = leftFirst.vertex := congrArg Stokes.OrientedEdge.finish leftReverse
  have rightStart : rightSecond.vertex = rightFirst.next.vertex := congrArg Stokes.OrientedEdge.start rightReverse
  have rightFinish : rightSecond.next.vertex = rightFirst.vertex := congrArg Stokes.OrientedEdge.finish rightReverse
  change rightSecond.previous.vertex = leftFirst.next.vertex at first
  change rightFirst.next.vertex = leftFirst.previous.vertex at second
  change rightFirst.previous.vertex = leftFirst.vertex at third
  change rightFirst.vertex = leftSecond.previous.vertex at fourth
  have choices : ∀ index : Fin 4, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 := by decide
  rcases choices position with equal | equal | equal | equal <;> cases equal
  · change (⟨Insertion.oldVertex leftFirst.vertex, Insertion.newVertex vertexCount,
      Insertion.oldVertex leftFirst.previous.vertex⟩ : Stokes.OrientedTriangle (vertexCount + 1)) =
      ⟨Insertion.oldVertex rightFirst.previous.vertex, Insertion.newVertex vertexCount,
        Insertion.oldVertex rightFirst.next.vertex⟩
    rewrite [second, third]
    rfl
  · change (⟨Insertion.newVertex vertexCount, Insertion.oldVertex leftFirst.next.vertex,
      Insertion.oldVertex leftFirst.previous.vertex⟩ : Stokes.OrientedTriangle (vertexCount + 1)) =
      ⟨Insertion.newVertex vertexCount, Insertion.oldVertex rightSecond.previous.vertex,
        Insertion.oldVertex rightSecond.vertex⟩
    rewrite [first, rightStart, second]
    rfl
  · change (⟨Insertion.oldVertex leftSecond.vertex, Insertion.newVertex vertexCount,
      Insertion.oldVertex leftSecond.previous.vertex⟩ : Stokes.OrientedTriangle (vertexCount + 1)) =
      ⟨Insertion.oldVertex rightSecond.previous.vertex, Insertion.newVertex vertexCount,
        Insertion.oldVertex rightSecond.next.vertex⟩
    rewrite [first, leftStart, rightFinish, fourth]
    rfl
  · change (⟨Insertion.newVertex vertexCount, Insertion.oldVertex leftSecond.next.vertex,
      Insertion.oldVertex leftSecond.previous.vertex⟩ : Stokes.OrientedTriangle (vertexCount + 1)) =
      ⟨Insertion.newVertex vertexCount, Insertion.oldVertex rightFirst.previous.vertex,
        Insertion.oldVertex rightFirst.vertex⟩
    rewrite [leftFinish, third, fourth]
    rfl

end Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior
