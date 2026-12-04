module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Curvature.Reading.Closed
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Graph.Cover

/-! # Read the original closed polynomial and check its covering graph atlas -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput

open Purelib.Approximation.Gaussian.Observation (Request)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {equation : Sparse Rational 3} {request : Request} {budget : CurvatureBudget}
  {geometry : GeometryOutcome box equation budget.geometryDepth}

/-- The covering graph attempt belongs to the original prepared sections of a successful mesh reading. -/
@[expose] public def GraphProgress (progress : CurvatureProgress budget request geometry) : Type _ :=
  match progress with
  | .geometryStopped _ => PUnit
  | .meshStopped .. => PUnit
  | .reading chosen _ _ _ _ _ _ => chosen.2.GraphCoverage

/-- Check graph coverage using the same original prepared geometry retained by the closed-mesh reading. -/
public def CurvatureProgress.inspectGraphs (progress : CurvatureProgress budget request geometry) :
    GraphProgress progress :=
  match progress with
  | .geometryStopped _ => PUnit.unit
  | .meshStopped .. => PUnit.unit
  | .reading chosen _ _ _ _ _ _ => chosen.2.inspectGraphCover

/-- Run the original bounded curvature reader and check graph coverage on that same prepared section.

The reading keeps the original mesh Euler count and signed curvature
comparison. The graph attempt uses margins computed from the retained
boundary and volume certificates and identifies any unmet original
graph width.
-/
public def readGraphRequested (box : Box) (equation : Sparse Rational 3) (request : Request)
    (budget : CurvatureBudget := CurvatureBudget.default) :
    (saved : CurvatureAttempt box equation budget request) × GraphProgress saved.progress :=
  let saved := readRequested box equation request budget
  ⟨saved, saved.progress.inspectGraphs⟩

end Purelib.Geometry.Surfaces.Implicit.SectionInput
