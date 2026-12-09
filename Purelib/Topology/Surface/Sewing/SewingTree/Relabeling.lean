module

public import Purelib.Topology.Surface.Sewing.SewingTree
import Purelib.Topology.Surface.Sewing.SewingProjection
import Purelib.Data.List.Map

/-! # Preserve the original sewing schedule under a map of surface labels -/

public section

namespace Purelib.Topology.Surface.Sewing.SewingTree.SewingHistory

open Purelib.Data.List
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Surface.Sewing
open SewingProjection
open VertexSewing

variable {source target count : Nat}
  {faces : Fin count → OrientedTriangle source}

/-- The original join schedule and the same selected seam positions survive relabeling.

Each original split is mapped with its exact prefix and suffix. Their
unchanged lengths retain both of the original requested positions.
-/
theorem relabel (vertex : Fin source → Fin target) (surface : Fin count → OrientedTriangle target)
    (reading : ∀ index, surface index = VertexSewing.OrientedTriangle.map vertex (faces index))
    {tree : SewingTree count} {boundary seams : List (OrientedEdge source)}
    (history : SewingHistory faces tree boundary seams) :
    SewingHistory surface tree (boundary.map (VertexSewing.OrientedEdge.map vertex))
      (seams.map (VertexSewing.OrientedEdge.map vertex)) := by
  let edge := VertexSewing.OrientedEdge.map vertex
  induction history with
  | leaf index =>
    have read : (surface index).boundary = ((faces index).boundary.map edge) :=
      (congrArg OrientedTriangle.boundary (reading index)).trans
        (VertexSewing.OrientedTriangle.boundary_map vertex (faces index))
    exact Eq.mp (congrArg (fun value => SewingHistory surface (.leaf index) value []) read) (.leaf index)
  | @join firstTree secondTree firstBoundary secondBoundary firstSeams secondSeams
      first second firstSplit secondSplit opposite ihFirst ihSecond =>
    let left := BoundarySplit.map vertex firstSplit
    let right := BoundarySplit.map vertex secondSplit
    have turned : right.edge = left.edge.reverse :=
      (congrArg edge opposite).trans (VertexSewing.OrientedEdge.map_reverse vertex firstSplit.edge)
    have joined := SewingHistory.join ihFirst ihSecond left right turned
    have positions : SewingTree.join firstTree secondTree left.before.length right.before.length =
        SewingTree.join firstTree secondTree firstSplit.before.length secondSplit.before.length :=
      congrArg₂ (SewingTree.join firstTree secondTree)
        (Map.length_map edge firstSplit.before) (Map.length_map edge secondSplit.before)
    have rim : left.rest ++ right.rest = (firstSplit.rest ++ secondSplit.rest).map edge :=
      (congrArg₂ List.append (BoundarySplit.map_rest vertex firstSplit)
        (BoundarySplit.map_rest vertex secondSplit)).trans (Map.map_append edge _ _).symm
    have selected : left.edge :: (firstSeams.map edge ++ secondSeams.map edge) =
        (firstSplit.edge :: (firstSeams ++ secondSeams)).map edge :=
      congrArg (List.cons left.edge) (Map.map_append edge _ _).symm
    have schedule := Eq.mp (congrArg (fun schedule => SewingHistory surface schedule
      (left.rest ++ right.rest) (left.edge :: (firstSeams.map edge ++ secondSeams.map edge))) positions) joined
    exact Eq.mp (congrArg₂ (SewingHistory surface _) rim selected) schedule

end Purelib.Topology.Surface.Sewing.SewingTree.SewingHistory

end
