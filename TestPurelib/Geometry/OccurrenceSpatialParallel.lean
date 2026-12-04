module

import Purelib.Examples.Geometry.ParallelEdgeSurface

/-! # Preparation of the parallel-cell surface

This client reads the original preparation's charts, matching and refinement
caches while retaining the two distinct cells with shared spatial endpoints.
-/

namespace TestPurelib.Geometry.OccurrenceSpatialParallel

open Purelib.Examples.Geometry.ParallelEdgeSurface
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.Topology.Surface.Triangulation

/-- The preparation succeeds on the original gluing, link orders and positions. -/
theorem accepted : (Occurrence.prepareSpatial gluing orders positions).Accepted :=
  spatialAccepted

/-- Both original cells have the same spatial endpoints but distinct cell identities. -/
theorem distinctSpatialCells :
    positions ((Slot.interior (owner := owner) ⟨0, by decide⟩ false).edge.start) =
      positions ((Slot.interior (owner := owner) ⟨1, by decide⟩ false).edge.start) ∧
    positions ((Slot.interior (owner := owner) ⟨0, by decide⟩ false).edge.finish) =
      positions ((Slot.interior (owner := owner) ⟨1, by decide⟩ false).edge.finish) ∧
    (Slot.interior (owner := owner) ⟨0, by decide⟩ false).cell ≠
      (Slot.interior (owner := owner) ⟨1, by decide⟩ false).cell := by
  exact ⟨congrArg positions distinctCells.1, congrArg positions distinctCells.2.1, distinctCells.2.2⟩

/-- The returned matching and bank are built from the returned charts. -/
theorem returnedBank :
    let result := Occurrence.prepareSpatial gluing orders positions
    (result.value accepted).matching.bank = Spatial.faceBank (result.charts accepted) := by
  let result := Occurrence.prepareSpatial gluing orders positions
  exact congrArg (fun matching => matching.bank) (result.matching_eq accepted) |>.trans
    (Occurrence.ofSpatial_bank (result.value accepted).incidence (result.charts accepted))

/-- Every returned face quadrance reads the corresponding original spatial edge. -/
theorem returnedQuadrance (index : Fin 4) (position : Fin 3) :
    let result := Occurrence.prepareSpatial gluing orders positions
    ((result.value accepted).matching.bank.get index).quadrances position =
      (Spatial.edge positions (⟨index, position⟩ : Corner owner)).quadrance := by
  dsimp only
  rewrite [returnedBank]
  exact Spatial.faceBank_quadrance _ index position

/-- Both parallel occurrences retain their unit spatial quadrance. -/
theorem parallelQuadrances :
    let surface := (Occurrence.prepareSpatial gluing orders positions).value accepted
    (surface.matching.bank.get 0).quadrances 0 = 1 ∧
    (surface.matching.bank.get 2).quadrances 0 = 1 := by
  exact ⟨(returnedQuadrance 0 0).trans (by decide), (returnedQuadrance 2 0).trans (by decide)⟩

/-- The returned incidence retains the four original slots of the two parallel cells. -/
theorem returnedCells :
    let surface := (Occurrence.prepareSpatial gluing orders positions).value accepted
    surface.incidence.slot (Corner.ofCode owner 0) = Slot.interior ⟨0, by decide⟩ false ∧
    surface.incidence.slot (Corner.ofCode owner 9) = Slot.interior ⟨0, by decide⟩ true ∧
    surface.incidence.slot (Corner.ofCode owner 6) = Slot.interior ⟨1, by decide⟩ false ∧
    surface.incidence.slot (Corner.ofCode owner 3) = Slot.interior ⟨1, by decide⟩ true := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The returned local subdivisions are constructed from the returned face bank. -/
theorem returnedLocals :
    let surface := (Occurrence.prepareSpatial gluing orders positions).value accepted
    surface.locals = Occurrence.Refinement.locals surface.matching.bank := by
  exact Occurrence.prepareSpatial_locals gluing orders positions accepted

/-- Refinement uses the actual returned bank and its retained local subdivisions. -/
theorem returnedRefinement :
    let surface := (Occurrence.prepareSpatial gluing orders positions).value accepted
    surface.realization.bank =
      Occurrence.Refinement.bank surface.incidence surface.matching.bank surface.locals := by
  exact Occurrence.Refinement.realization_bank_eq _ _ _ _ _

/-- Each refined child reads the original face of its parent occurrence. -/
theorem returnedParent (corner : Corner owner) (side : Fin 2) :
    let surface := (Occurrence.prepareSpatial gluing orders positions).value accepted
    surface.parentFace (OccurrenceRefinement.child corner side) = corner.face :=
  OccurrenceRefinement.parentFace_child corner side

end TestPurelib.Geometry.OccurrenceSpatialParallel
