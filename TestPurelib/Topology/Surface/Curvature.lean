module

import Purelib.Topology.Surface.Triangulation.Curvature
import Purelib.Topology.Surface.Triangulation.Corners
import Purelib.Topology.Surface.Triangulation.Euler
import TestPurelib.Topology.Surface.Tetrahedron
import TestPurelib.Topology.Surface.Annulus

/-!
# Original tetrahedron and annulus incidence-curvature regressions

The same original checked face, cell and vertex-link banks supply the exact
scalar weights. Closed tetrahedron vertices have degree three and weight one
half. The annulus boundary paths have degree four and weight zero. Their
retained original corner caches give total scalar weights two and zero.
-/

namespace TestPurelib.Topology.Surface.Curvature

open Purelib.Topology.Surface.Triangulation
open Purelib.Data.Rat.Fraction (Rational)

/-- The same retained original tetrahedron links are closed at all original vertices. -/
private theorem tetrahedron_closed : ∀ vertex : Fin 4, (Tetrahedron.orders vertex).closed = true := by decide

/-- Each original tetrahedron vertex retains exactly three original incident corner occurrences. -/
private theorem tetrahedron_corners : ∀ vertex : Fin 4, (Tetrahedron.orders vertex).corners.length = 3 := by decide

/-- Every original tetrahedron vertex has exactly three distinct actual original incident cells. -/
theorem tetrahedron_degree (vertex : Fin 4) : Tetrahedron.surface.degree vertex = 3 :=
  (Tetrahedron.surface.degree_closed vertex (tetrahedron_closed vertex)).trans (tetrahedron_corners vertex)

/-- Every original tetrahedron vertex has rational incidence weight one half. -/
theorem tetrahedron_curvature (vertex : Fin 4) : Tetrahedron.surface.incidenceCurvature vertex = 1 / 2 := by
  rewrite [Tetrahedron.surface.incidenceCurvature_of_no_boundary (by decide), tetrahedron_degree]
  change (1 : Rational) - 3 / 6 = 1 / 2
  decide

/-- The total rational tetrahedron incidence weight is two from its original Euler count. -/
theorem tetrahedron_total : Tetrahedron.surface.totalIncidenceCurvature = 2 := by
  have result := Tetrahedron.surface.incidenceCurvature_euler
  have count : Tetrahedron.owner.eulerCharacteristic = 2 := by decide
  rewrite [count] at result
  exact result

/-- The same retained original annulus links are boundary paths at all original vertices. -/
private theorem annulus_boundary : ∀ vertex : Fin 6, (Annulus.orders vertex).closed = false := by decide

/-- Each original annulus boundary vertex retains exactly three original incident corners. -/
private theorem annulus_corners : ∀ vertex : Fin 6, (Annulus.orders vertex).corners.length = 3 := by decide

/-- Every original annulus vertex has its three outgoing cells and actual incoming boundary cell. -/
theorem annulus_degree (vertex : Fin 6) : Annulus.surface.degree vertex = 4 :=
  (Annulus.surface.degree_boundary vertex (annulus_boundary vertex)).trans
    (congrArg (· + 1) (annulus_corners vertex))

/-- Every original annulus boundary vertex has exact zero rational incidence curvature. -/
theorem annulus_curvature (vertex : Fin 6) : Annulus.surface.incidenceCurvature vertex = 0 := by
  rewrite [Annulus.surface.incidenceCurvature_boundary vertex (annulus_boundary vertex), annulus_corners]
  change (1 : Rational) / 2 - 3 / 6 = 0
  decide

/-- The total rational annulus incidence weight is zero from its original Euler count. -/
theorem annulus_total : Annulus.surface.totalIncidenceCurvature = 0 := by
  have result := Annulus.surface.incidenceCurvature_euler
  have count : Annulus.owner.eulerCharacteristic = 0 := by decide
  rewrite [count] at result
  exact result

/-- Each original annulus vertex degree counts actual original cells without repetition. -/
example (vertex : Fin 6) : ((Annulus.surface.vertexEdges vertex).map Slot.cell).Nodup :=
  Annulus.surface.vertexEdges_cells_unique vertex

/-- Every original annulus internal orientation occurs in its own original vertex degree list. -/
example (index : Fin Annulus.owner.internalEdges.length) (reversed : Bool) :
    EdgeCell.interior index ∈
      (Annulus.surface.vertexEdges
        (Annulus.surface.incidence.corner (.interior index reversed)).vertex).map Slot.cell :=
  Annulus.surface.vertexEdges_internal index reversed

/-- Every original annulus boundary cell is counted at its actual original finish vertex. -/
example (index : Fin Annulus.owner.boundary.length) :
    EdgeCell.boundary index ∈ (Annulus.surface.vertexEdges (Annulus.surface.boundaryFinish index).val).map Slot.cell :=
  Annulus.surface.vertexEdges_boundaryFinish index

end TestPurelib.Topology.Surface.Curvature
