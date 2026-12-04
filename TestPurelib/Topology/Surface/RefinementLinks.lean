module

import Purelib.Topology.Surface.Triangulation.Occurrence.Refinement.Links
import TestPurelib.Topology.Surface.LoopTorus
import TestPurelib.Topology.Surface.Annulus

/-! # Whole refined link families on a loop torus and an annulus -/

namespace TestPurelib.Topology.Surface.RefinementLinks

open Purelib.Topology.Surface.Triangulation
open Purelib.Topology.Surface.Triangulation.OccurrenceRefinement

namespace Torus

open TestPurelib.Topology.Surface.LoopTorus

/-- The original one-vertex order, indexed by its original bounded vertex. -/
private def original (_ : Fin 1) : LinkOrder owner := order

/-- The supplied original family has the actual checked occurrence link. -/
private theorem originalLinks (index : Fin 1) : incidence.VertexLink index (original index) := by
  have eq : index = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ index.isLt))
  subst index
  exact link

/-- Every target vertex has a link for this repeated-vertex triangulation. -/
private theorem allLinks (index : Fin (vertexCount' owner)) :
    (targetIncidence incidence).VertexLink index (orders incidence original index) :=
  links incidence original originalLinks index

/-- The old vertex keeps the original cyclic order's flag. -/
private theorem oldCycle : (orders incidence original (vertex owner 0)).closed = true := by
  rw [orders_vertex]
  rfl

/-- The first retained torus interior cell. -/
private def interior : Fin owner.internalEdges.length := ⟨0, by decide⟩

/-- A real interior midpoint and original face center select their own orders. -/
private theorem midpointAndCenter :
    orders incidence original (midpoint (.interior interior)) = interiorMidpointOrder incidence interior ∧
    orders incidence original (center 0) = centerOrder incidence 0 :=
  ⟨orders_interior incidence original interior, orders_center incidence original 0⟩

/-- The empty boundary bank has no boundary midpoint index. -/
private theorem noBoundary (index : Fin owner.boundary.length) : False := by
  exact Fin.elim0 index

end Torus

namespace AnnulusConsumer

open TestPurelib.Topology.Surface
open TestPurelib.Topology.Surface.Annulus

/-- The original annulus incidence retains the checked original gluing. -/
private theorem checked : OccurrenceIncidence gluing := .ofIncidence surface.incidence

/-- Each supplied original annulus order is checked against that incidence. -/
private theorem originalLinks (index : Fin 6) : checked.VertexLink index (Annulus.orders index) := by
  have cases : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨ index = 4 ∨ index = 5 := by
    exact (by decide : ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) index
  rcases cases with eq | eq | eq | eq | eq | eq <;> subst index <;>
    exact (checked.prepareLink _ (Annulus.orders _)).value (by change True; exact True.intro)

/-- Every target annulus vertex has a link from the supplied original family. -/
private theorem allLinks (index : Fin (vertexCount' owner)) :
    (targetIncidence checked).VertexLink index
      (OccurrenceRefinement.orders checked Annulus.orders index) :=
  links checked Annulus.orders originalLinks index

/-- The old boundary vertex keeps its original path flag. -/
private theorem oldPath :
    (OccurrenceRefinement.orders checked Annulus.orders (vertex owner 0)).closed = false := by
  rw [orders_vertex]
  rfl

/-- The first retained annulus boundary cell. -/
private def boundary : Fin owner.boundary.length := ⟨0, by decide⟩

/-- The first retained annulus interior cell. -/
private def interior : Fin owner.internalEdges.length := ⟨0, by decide⟩

/-- Actual boundary and interior cell indices and a face index select their own orders. -/
private theorem cellAndCenter :
    OccurrenceRefinement.orders checked Annulus.orders (midpoint (.boundary boundary)) =
      boundaryMidpointOrder checked boundary ∧
    OccurrenceRefinement.orders checked Annulus.orders (midpoint (.interior interior)) =
      interiorMidpointOrder checked interior ∧
    OccurrenceRefinement.orders checked Annulus.orders (center 0) = centerOrder checked 0 :=
  ⟨orders_boundary checked Annulus.orders boundary, orders_interior checked Annulus.orders interior,
    orders_center checked Annulus.orders 0⟩

end AnnulusConsumer

end TestPurelib.Topology.Surface.RefinementLinks
