module

public import Purelib.Examples.Geometry.Sphere.StellarMesh.Period.Charts
public import Purelib.Examples.Geometry.Sphere.StellarMesh.Period.Faces
public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Period.Request

/-! # Automatic period requests on the actual generated unit sphere -/

namespace Purelib.Examples.Geometry.Sphere.StellarMesh

open Purelib.Approximation.Gaussian.Observation (Request)
open Purelib.Geometry.Surfaces.Triangulation.Atlas
open Purelib.Topology.Surface.Triangulation

/-- Read the actual sampled curve and vertex terms of a supplied generated unit sphere mesh.

The existing directed sphere chart maps and common vertex germs supply
one original automatic atlas request. The result retains whichever
geometric or metric row stopped the finite attempt, or its paid reading.
-/
@[noinline] public def readRequested {vertices faces : Nat}
    (supplied : Stellar.Mesh Octahedron.owner charts vertices faces) (metricDepth : Nat) (request : Request) :
    (supplied.prepareAtlasPeriodWithSeamChecks (prepareFaces supplied metricDepth)
      (seamChanges supplied false) (checkedSeamMetric supplied)).RequestedOutcome
        (seamChanges supplied true) request :=
  (supplied.prepareAtlasPeriodWithSeamChecks (prepareFaces supplied metricDepth)
    (seamChanges supplied false) (checkedSeamMetric supplied)).readRequested
      (seamChanges supplied true) (some (vertexProgram supplied)) request

end Purelib.Examples.Geometry.Sphere.StellarMesh
