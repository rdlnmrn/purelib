module

import Purelib.Topology.Surface.Triangulation.Occurrence.Refinement.BoundaryMidpointLink
import TestPurelib.Topology.Surface.ReflexDisk

/-! # Boundary midpoint in the original reflex disk refinement -/

namespace TestPurelib.Topology.Surface.RefinementBoundaryMidpointLink

open Purelib.Topology.Surface.Triangulation
open Purelib.Topology.Surface.Triangulation.OccurrenceRefinement
open TestPurelib.Topology.Surface.ReflexDisk

/-- The original checked disk incidence, retaining its original gluing tables. -/
private theorem checked : OccurrenceIncidence gluing := .ofIncidence surface.incidence

/-- The first actual boundary cell of the original disk. -/
private def boundary : Fin owner.boundary.length := ⟨0, by decide⟩

/-- Both actual child corners read the same retained boundary-cell midpoint. -/
private theorem vertex_readbacks :
    (boundaryMidpointFirst checked boundary).vertex = midpoint (.boundary boundary) ∧
    (boundaryMidpointSecond checked boundary).vertex = midpoint (.boundary boundary) :=
  ⟨boundaryMidpointFirst_vertex checked boundary, boundaryMidpointSecond_vertex checked boundary⟩

/-- The two actual child-corner occurrences remain distinct. -/
private theorem distinct : boundaryMidpointFirst checked boundary ≠ boundaryMidpointSecond checked boundary :=
  boundaryMidpointFirst_ne_second checked boundary

/-- The actual target gluing crosses the midpoint spoke in the submitted order. -/
private theorem successor :
    (targetIncidence checked).successor (boundaryMidpointFirst checked boundary) =
      some (boundaryMidpointSecond checked boundary) :=
  boundaryMidpoint_successor checked boundary

/-- The original boundary halves leave the two endpoint steps absent. -/
private theorem endpoints :
    (targetIncidence checked).predecessor (boundaryMidpointFirst checked boundary) = none ∧
      (targetIncidence checked).successor (boundaryMidpointSecond checked boundary) = none :=
  boundaryMidpoint_endpoints checked boundary

/-- The original disk boundary cell has its actual exhaustive refined midpoint path. -/
private theorem link :
    (targetIncidence checked).VertexLink (midpoint (.boundary boundary)) (boundaryMidpointOrder checked boundary) :=
  boundaryMidpointLink checked boundary

end TestPurelib.Topology.Surface.RefinementBoundaryMidpointLink
