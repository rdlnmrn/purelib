module

public import Purelib.Topology.Surface.Cut.Patch
public import Purelib.Topology.Surface.Sewing.SewingProjection
import Purelib.Data.Vector.Basic
public import Purelib.Data.List.Map

/-! # Relabeling the original surface projection of the retained cut vertices -/

public section

namespace Purelib.Topology.Surface.Cut.Patch.CutPatch

open Purelib.Data
open Purelib.Data.List
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open VertexSewing
open SewingProjection

variable {original target count : Nat}
  {faces : Fin count → Stokes.OrientedTriangle original}
  {indices : List (Fin count)} {boundary : List (Stokes.OrientedEdge original)}

/-- Relabel only the original-surface projection of the same retained cut.

The cut slots, their triangles, cyclic boundary, seam occurrences and
anchor are the unchanged original materialized data. Their projection
uses the supplied original-label map and pointwise target face reading.
-/
@[expose] def relabel (patch : CutPatch faces indices boundary)
    (vertex : Fin original → Fin target) (surface : Fin count → Stokes.OrientedTriangle target)
    (reading : ∀ index, surface index = OrientedTriangle.map vertex (faces index)) :
    CutPatch surface indices (boundary.map (OrientedEdge.map vertex)) := by
  let labels := patch.vertexLabels.map vertex
  have atLabel := fun index => (Vector.Basic.map_apply vertex patch.vertexLabels index).symm
  exact
    { count := patch.count
      vertexLabels := labels
      triangles := patch.triangles
      boundary := patch.boundary
      seams := patch.seams
      anchor := patch.anchor
      laws := by
        exact
          { triangles_eq := (triangleList_map_comp patch.vertexLabels vertex labels atLabel patch.triangles).symm.trans
              ((congrArg (List.map (OrientedTriangle.map vertex)) patch.triangles_eq).trans
                ((Map.map_map (OrientedTriangle.map vertex) faces indices).trans
                  (Map.map_congr_left (fun index _ => (reading index).symm))))
            boundary_eq := (edgeList_map_comp patch.vertexLabels vertex labels atLabel patch.boundary).symm.trans
              (congrArg (List.map (OrientedEdge.map vertex)) patch.boundary_eq)
            incidence := patch.incidence
            closed := patch.closed
            nonloop := patch.nonloop
            simple := patch.simple } }

/-- The relabeled projection reads the original label of the same bounded cut slot. -/
theorem relabel_vertex (patch : CutPatch faces indices boundary)
    (vertex : Fin original → Fin target) (surface : Fin count → Stokes.OrientedTriangle target)
    (reading : ∀ index, surface index = OrientedTriangle.map vertex (faces index)) (index : Fin patch.count) :
    (patch.relabel vertex surface reading).vertexLabels index = vertex (patch.vertexLabels index) :=
  Vector.Basic.map_apply vertex patch.vertexLabels index

end Purelib.Topology.Surface.Cut.Patch.CutPatch

end
