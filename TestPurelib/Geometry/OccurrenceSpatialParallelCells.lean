module

import Purelib.Examples.Geometry.ParallelEdgeSurface

/-! # Spatial surface with parallel internal cells

The original incidence, matching and refinement banks remain attached to the
same four-face surface during spatial preparation.
-/

namespace TestPurelib.Geometry.OccurrenceSpatialParallelCells

open Purelib.Examples.Geometry.ParallelEdgeSurface
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.Topology.Surface.Triangulation

/-- The original spatial preparation succeeds with the original matching and refinement bank. -/
theorem prepared :
    (match Occurrence.prepareSpatial gluing orders positions with
    | .surface charts surface _ =>
      (∀ vertex, surface.incidence.VertexLink vertex (orders vertex)) ∧
      surface.matching = Occurrence.ofSpatial surface.incidence charts ∧
      (∀ index position, (surface.matching.bank.get index).quadrances position =
        (Spatial.edge positions (⟨index, position⟩ : Corner owner)).quadrance) ∧
      surface.realization.bank =
        Occurrence.Refinement.bank surface.incidence surface.matching.bank surface.locals ∧
      surface.incidence.slot (Corner.ofCode owner 0) = Slot.interior ⟨0, by decide⟩ false ∧
      surface.incidence.slot (Corner.ofCode owner 9) = Slot.interior ⟨0, by decide⟩ true ∧
      surface.incidence.slot (Corner.ofCode owner 6) = Slot.interior ⟨1, by decide⟩ false ∧
      surface.incidence.slot (Corner.ofCode owner 3) = Slot.interior ⟨1, by decide⟩ true ∧
      (surface.matching.bank.get 0).quadrances 0 = 1 ∧
      (surface.matching.bank.get 2).quadrances 0 = 1 ∧
      (∀ corner side, surface.parentFace (OccurrenceRefinement.child corner side) = corner.face)
    | _ => False) := by
  refine ⟨?_, rfl, ?_, Occurrence.Refinement.realization_bank_eq _ _ _ _ _, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro vertex
    exact (Occurrence.prepareSpatial gluing orders positions).value (by trivial) |>.links vertex
  · intro index position
    exact Spatial.faceBank_quadrance _ index position
  · exact (Spatial.faceBank_quadrance _ 0 0).trans (by decide)
  · exact (Spatial.faceBank_quadrance _ 2 0).trans (by decide)
  · intro corner side
    exact OccurrenceRefinement.parentFace_child corner side

end TestPurelib.Geometry.OccurrenceSpatialParallelCells
