module

public import Purelib.Geometry.Space.Polytope.Boundary
public import Purelib.Geometry.Surfaces.Triangulation.Spatial
public import Purelib.Topology.Surface.Triangulation.Incidence.Endpoints
import Purelib.Topology.Surface.Triangulation.Boundary

/-! # The checked spatial triangulation of an original facet fan -/

namespace Purelib.Geometry.Space.Polytope

open Purelib.Geometry.Surfaces.Triangulation
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Topology.Surface.Triangulation
open Purelib.Data renaming Vector → VectorData

variable {vertexCount facetCount : Nat} {body : Description vertexCount facetCount}

set_option genInjectivity false in
/-- The actual closed spatial triangulation of the supplied original facet fan.

The successively retained state is indexed by the original facet table
and positions. Coverage and physical orientation can be supplied by an
independent boundary description.
-/
public structure TriangulatedBoundary (body : Description vertexCount facetCount) where
  /-- There is at least one original generated triangle. -/
  nonempty : 0 < body.entries.length
  /-- The actual original edge cancellations leave no boundary edges. -/
  closed : body.triangulation.boundary.length = 0
  /-- The gluing of the actual original oriented triangle occurrences. -/
  gluing : Gluing body.triangulation
  /-- The original global vertex successor orders. -/
  orders : VectorData (LinkOrder body.triangulation) vertexCount
  /-- The checked original incidence and vertex link conditions. -/
  surface : Manifold gluing orders
  /-- The original spatial Gram charts. -/
  charts : Spatial.Charts body.triangulation body.positions
  /-- The realization derived from the same incidence and original spatial charts. -/
  realization : Realization surface (Spatial.inputs charts)
  /-- The retained realization is exactly the original endpoint-derived realization. -/
  realization_eq : realization = Realization.ofSpatial surface body.positions charts

namespace TriangulatedBoundary

set_option genInjectivity false in
/-- The checked closed spatial facet fan or the exact original reason it was rejected. -/
public inductive Preparation (body : Description vertexCount facetCount) where
  /-- The original input has no generated triangles. -/
  | empty (violation : body.entries.length = 0)
  /-- The original directed edge cancellation retained unmatched edges. -/
  | openEdges (violation : 0 < body.triangulation.boundary.length)
  /-- The original fan triangle repeats a vertex label. -/
  | repeatedFace (face : Fin body.entries.length) (violation : ¬ Gluing.DistinctFace body.triangulation face)
  /-- The original incidence or link check did not produce a manifold. -/
  | invalidTopology (gluing : Gluing body.triangulation)
      (orders : VectorData (LinkOrder body.triangulation) vertexCount)
      (result : Manifold.Preparation gluing orders) (violation : ¬ result.Accepted)
  /-- The actual spatial edges of the indexed original fan triangle are collinear. -/
  | degenerateFace (face : Fin body.entries.length)
      (violation : Vector3.cross (Spatial.firstEdge body.triangulation body.positions face)
        (Spatial.secondEdge body.triangulation body.positions face) = ⟨0, 0, 0⟩)
  /-- The original incidence and spatial metric passed. -/
  | ready (saved : TriangulatedBoundary body)

/-- The exact original triangulation inspection produced a closed metric boundary. -/
@[expose] public def Preparation.Accepted : Preparation body → Prop
  | .ready _ => True
  | _ => False

/-- Inspect the incidence, vertex links and spatial metrics of the original oriented facet fan. -/
@[expose] public def prepare (body : Description vertexCount facetCount) : Preparation body :=
  if nonempty : 0 < body.entries.length then
    let owner := body.triangulation
    if closed : owner.boundary.length = 0 then
      match Manifold.prepareTriangulation owner with
      | .repeatedFace face violation => .repeatedFace face violation
      | .links gluing _ orders _ (.surface surface) =>
        match Spatial.prepare owner body.positions with
        | .degenerate face violation => .degenerateFace face violation
        | .charts charts =>
          .ready ⟨nonempty, closed, gluing, orders, surface, charts,
            Realization.ofSpatial surface body.positions charts, rfl⟩
      | .links gluing _ orders _ (.incidence result rejected) =>
        .invalidTopology gluing orders (.incidence result rejected)
          (fun accepted => accepted)
      | .links gluing _ orders _ (.link incidence vertex result rejected) =>
        .invalidTopology gluing orders
          (.link incidence vertex result rejected) (fun accepted => accepted)
    else .openEdges (Nat.pos_of_ne_zero closed)
  else .empty (Nat.eq_zero_of_not_pos nonempty)

/-- Every original vertex successor order is a cycle in the closed fan triangulation. -/
public theorem link_closed (saved : TriangulatedBoundary body) (vertex : Fin vertexCount) :
    (saved.orders vertex).closed = true := by
  cases cycle : (saved.orders vertex).closed with
  | true => rfl
  | false =>
    have member := (saved.surface.mem_boundaryVertices vertex).mpr cycle
    have count := saved.surface.boundary_count.trans saved.closed
    cases vertices : saved.surface.boundaryVertices with
    | nil => rw [vertices] at member; exact nomatch member
    | cons first rest => rw [vertices] at count; exact nomatch count

end TriangulatedBoundary

end Purelib.Geometry.Space.Polytope
