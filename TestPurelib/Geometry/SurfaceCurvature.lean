module

import TestPurelib.Geometry.Annulus
import Purelib.Geometry.Surfaces.Triangulation.Realization
import Purelib.Topology.Surface.Triangulation.Curvature
import Purelib.Topology.Surface.Triangulation.Corners
import Purelib.Topology.Surface.Triangulation.Euler

/-!
# Rational incidence curvature on an original metric annulus owner

The actual metric realization retains its original topological surface and
corner orders. Its scalar incidence-curvature companion uses those same
original owners, independently of the metric corners and their lifted defects.
-/

namespace TestPurelib.Geometry.SurfaceCurvature

open Purelib.Topology.Surface.Triangulation
open Purelib.Geometry.Surfaces.Triangulation (Realization)
open Purelib.Data.Rat.Fraction (Rational)
open TestPurelib.Topology

/-- The same original metric owner has exact rational incidence total equal to its original Euler count. -/
example : Surface.Annulus.surface.totalIncidenceCurvature = (Surface.Annulus.owner.eulerCharacteristic : Rational) :=
  Surface.Annulus.surface.incidenceCurvature_euler

/-- The same original metric annulus retains exact original incident cells with no repeated cell at a vertex. -/
example (vertex : Fin 6) : ((Surface.Annulus.surface.vertexEdges vertex).map Slot.cell).Nodup :=
  Surface.Annulus.surface.vertexEdges_cells_unique vertex

/-- The actual metric seam cache and independent scalar Euler count retain the same original annulus owner. -/
example (index : Fin Surface.Annulus.owner.internalEdges.length) :
    Realization.MatchedEdge Surface.Annulus.surface
        Annulus.realization.bank index ∧
      Surface.Annulus.surface.totalIncidenceCurvature = (Surface.Annulus.owner.eulerCharacteristic : Rational) :=
  ⟨Annulus.realization.matched index, Surface.Annulus.surface.incidenceCurvature_euler⟩

end TestPurelib.Geometry.SurfaceCurvature
