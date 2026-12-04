module

public import Purelib.Geometry.Space.Polytope.Preparation
public import Purelib.Geometry.Surfaces.Triangulation.Realization.Period

/-! # Intrinsic vertex defects of checked closed polyhedral facets -/

namespace Purelib.Geometry.Space.Polytope

open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Geometry.Surfaces.Triangulation (Realization)
open Purelib.Geometry.Surfaces.Triangulation.Turning (Expression)
open Purelib.Integration

variable {vertexCount facetCount : Nat} {body : Description vertexCount facetCount}

/-- Each original closed vertex contributes the defect from its ordered incident spatial angles. -/
public theorem TriangulatedBoundary.vertex_defect (saved : TriangulatedBoundary body)
    (value : saved.realization.Readings) (vertex : Fin vertexCount) :
    value.vertex vertex = Expression.sourceReading (realization := saved.realization.bank)
      Realization.halfUnit value.corners.head (Expression.interiorDefect (orders := saved.orders) vertex) := by
  have original := value.vertex_eq vertex
  unfold Expression.vertexContribution at original
  rw [saved.link_closed vertex] at original
  exact original

/-- Prepare the original normalized defect sources of a closed surface with exact physical facet coverage. -/
public def PreparedFacets.readings {regions} (saved : PreparedFacets body regions)
    (request : CertifiedProgram.Request) : saved.mesh.realization.Readings :=
  saved.mesh.realization.readings request

namespace Prepared

/-- Prepare the original normalized turning sources of the checked closed polytope.

Each original triangle supplies its own rational period. The retained
incidence assembles the same original corners into closed vertex defects.
-/
@[expose] public def readings (saved : Prepared body) (request : CertifiedProgram.Request) :
    saved.realization.Readings :=
  saved.realization.readings request

/-- For a closed polytope the original contribution is the interior angular defect at every vertex. -/
public theorem vertex_defect (saved : Prepared body) (value : saved.realization.Readings)
    (vertex : Fin vertexCount) :
    value.vertex vertex = Expression.sourceReading (realization := saved.realization.bank)
      Realization.halfUnit value.corners.head (Expression.interiorDefect (orders := saved.orders) vertex) :=
  saved.triangulated.vertex_defect value vertex

end Prepared

end Purelib.Geometry.Space.Polytope
