module

import Purelib.Topology.Surface.Triangulation.Occurrence.Refinement.Manifold
import TestPurelib.Topology.Surface.LoopTorus
import TestPurelib.Topology.Surface.Annulus

/-! # Ordinary manifolds of occurrence refinements -/

namespace TestPurelib.Topology.Surface.RefinementManifold

open Purelib.Topology.Surface.Triangulation
open Purelib.Topology.Surface.Triangulation.OccurrenceRefinement

namespace Torus

open TestPurelib.Topology.Surface.LoopTorus

/-- The original repeated-vertex torus supplies its single retained order. -/
private def original (_ : Fin 1) : LinkOrder owner := order

/-- The original family is checked against its original occurrence gluing. -/
private theorem originalLinks (index : Fin 1) : incidence.VertexLink index (original index) := by
  have eq : index = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ index.isLt))
  subst index
  exact link

/-- Refinement gives an ordinary manifold of the actual target gluing. -/
private theorem surface : Manifold (targetGluing incidence) (orderVector incidence original) :=
  manifold incidence original originalLinks

/-- The stored old-vertex order expands the original cycle. -/
private theorem oldOrder :
    orderVector incidence original (vertex owner 0) = oldVertexOrder incidence order := by
  rw [orderVector_apply, orders_vertex]
  rfl

/-- The same original input really has repeated face vertices. -/
private theorem repeatedOriginal : (owner.faces 0).first = (owner.faces 0).second := rfl

/-- The target's ordinary incidence uses its actual checked gluing. -/
private theorem targetIncidence : Incidence (targetGluing incidence) := surface.incidence

end Torus

namespace AnnulusConsumer

open TestPurelib.Topology.Surface
open TestPurelib.Topology.Surface.Annulus

/-- Forget only the simplicial face condition on the original annulus. -/
private theorem checked : OccurrenceIncidence gluing := .ofIncidence surface.incidence

/-- Every retained annulus order passes the occurrence link check. -/
private theorem originalLinks (index : Fin 6) : checked.VertexLink index (Annulus.orders index) := by
  have cases : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨ index = 4 ∨ index = 5 := by
    exact (by decide : ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) index
  rcases cases with eq | eq | eq | eq | eq | eq <;> subst index <;>
    exact (checked.prepareLink _ (Annulus.orders _)).value (by change True; exact True.intro)

/-- The actual refined annulus gluing has an ordinary manifold. -/
private theorem refinedSurface :
    Manifold (targetGluing checked) (orderVector checked Annulus.orders) :=
  manifold checked Annulus.orders originalLinks

/-- The original boundary vertex retains its path link in the stored vector. -/
private theorem boundaryPath :
    (orderVector checked Annulus.orders (vertex owner 0)).closed = false := by
  rw [orderVector_apply, orders_vertex]
  rfl

/-- A retained original boundary cell indexes its actual midpoint path. -/
private def boundary : Fin owner.boundary.length := ⟨0, by decide⟩

/-- The stored boundary midpoint order comes from that same cell. -/
private theorem midpointOrder :
    orderVector checked Annulus.orders (midpoint (.boundary boundary)) =
      boundaryMidpointOrder checked boundary := by
  rw [orderVector_apply, orders_boundary]

end AnnulusConsumer

end TestPurelib.Topology.Surface.RefinementManifold
