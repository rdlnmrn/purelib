module

public import Purelib.Topology.Surface.Cut.Patch.Relabeling

/-! # Retain the exact selected cut seam occurrences under a surface label map -/

public section

open Purelib.Data.List
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open PolygonSewing
open VertexSewing
open SewingProjection

namespace Purelib.Topology.Surface.Sewing.SewingProjection.BoundarySplit.Lift

/-- A mapped projection keeps the same selected bounded source split. -/
@[expose] def relabel {localCount source target : Nat}
    {labels : Fin localCount → Fin source} {original : List (Stokes.OrientedEdge source)}
    {base : PolygonStokes.BoundarySplit original} {boundary : List (Stokes.OrientedEdge localCount)}
    (lift : BoundarySplit.Lift labels base boundary) (vertex : Fin source → Fin target)
    (targetLabels : Fin localCount → Fin target) (read : ∀ index, targetLabels index = vertex (labels index)) :
    BoundarySplit.Lift targetLabels (BoundarySplit.map vertex base) boundary :=
  { split := lift.split
    before_eq := (edgeList_map_comp labels vertex targetLabels (fun index => (read index).symm)
      lift.split.before).symm.trans (congrArg (List.map (OrientedEdge.map vertex)) lift.before_eq)
    edge_eq := (OrientedEdge.map_comp labels vertex lift.split.edge).symm.trans
      (congrArg (OrientedEdge.map vertex) lift.edge_eq) |> fun original =>
        (congrArg₂ (fun start finish => (⟨start, finish⟩ : Stokes.OrientedEdge target))
          (read lift.split.edge.start) (read lift.split.edge.finish)).trans original
    after_eq := (edgeList_map_comp labels vertex targetLabels (fun index => (read index).symm)
      lift.split.after).symm.trans (congrArg (List.map (OrientedEdge.map vertex)) lift.after_eq) }

end Purelib.Topology.Surface.Sewing.SewingProjection.BoundarySplit.Lift

namespace Purelib.Topology.Surface.Cut.Patch.CutPatch

/-- Relabel the original surface split while retaining both selected cut-slot occurrences.

The exact existing prefix, selected edge, and suffix of each cut lift
carry into the new projection. No boundary occurrence is searched again.
-/
@[expose] def Seam.relabel {source target count : Nat}
    {faces : Fin count → Stokes.OrientedTriangle source}
    {firstIndices lastIndices : List (Fin count)}
    {firstBoundary lastBoundary : List (Stokes.OrientedEdge source)}
    {first : CutPatch faces firstIndices firstBoundary} {last : CutPatch faces lastIndices lastBoundary}
    {firstBase : PolygonStokes.BoundarySplit firstBoundary} {lastBase : PolygonStokes.BoundarySplit lastBoundary}
    (seam : Seam first last firstBase lastBase) (vertex : Fin source → Fin target)
    (surface : Fin count → Stokes.OrientedTriangle target)
    (reading : ∀ index, surface index = OrientedTriangle.map vertex (faces index)) :
    Seam (first.relabel vertex surface reading) (last.relabel vertex surface reading)
      (BoundarySplit.map vertex firstBase) (BoundarySplit.map vertex lastBase) :=
  ⟨seam.firstLift.relabel vertex (first.relabel vertex surface reading).vertexLabels
      (first.relabel_vertex vertex surface reading),
    seam.secondLift.relabel vertex (last.relabel vertex surface reading).vertexLabels
      (last.relabel_vertex vertex surface reading)⟩

end Purelib.Topology.Surface.Cut.Patch.CutPatch

end
