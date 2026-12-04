module

public import Purelib.Topology.Surface.Triangulation.Link.Endpoints
public import Purelib.Data.Fin.Cyclic.Predecessor
import Purelib.Tactic.QuotientFreeOmega

/-! # The checked predecessor of each position in a closed vertex link -/

public section

namespace Purelib.Topology.Surface.Triangulation.VertexLink

open Purelib.Topology.Polygon
open Purelib.Data.List
open Purelib.Data.Fin.Cyclic.Predecessor (cyclicPredecessor cyclicPredecessor_zero cyclicPredecessor_of_ne_zero)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {checked : Incidence gluing} {vertex : Fin vertexCount} {order : LinkOrder owner}

/-- Cyclic decrement reads the actual gluing predecessor of a retained closed link.

Both occurrence indices refer to the original submitted order. The first
index wraps to the checked closing edge. Every other index inverts the
preceding stored successor step.
-/
theorem predecessor_at (link : VertexLink checked vertex order) (closed : order.closed = true)
    (index : Fin order.corners.length) :
    let previous := cyclicPredecessor link.length_pos index
    checked.predecessor (order.corners[index.val]'index.isLt) =
      some (order.corners[previous.val]'previous.isLt) := by
  dsimp only
  by_cases atStart : index.val = 0
  · have firstIndex : index = ⟨0, link.length_pos⟩ := Fin.ext atStart
    rw [firstIndex, cyclicPredecessor_zero]
    exact checked.predecessor_successor link.last link.first (link.successor_last_of_closed closed)
  · let previous := cyclicPredecessor link.length_pos index
    have previousVal : previous.val = index.val - 1 :=
      congrArg Fin.val (cyclicPredecessor_of_ne_zero link.length_pos index atStart)
    have adjacent : previous.val + 1 = index.val := by omega0
    have following : previous.val + 1 < order.corners.length := adjacent.symm ▸ index.isLt
    have step := link.successor_at previous following
    have corner : order.corners[previous.val + 1]'following = order.corners[index.val]'index.isLt :=
      getElem_congr rfl adjacent following
    exact checked.predecessor_successor _ _ (step.trans (congrArg some corner))

end Purelib.Topology.Surface.Triangulation.VertexLink
