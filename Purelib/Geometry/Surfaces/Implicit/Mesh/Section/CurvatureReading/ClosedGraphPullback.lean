module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureReading.ClosedGraph
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureReading.GraphCover

/-! # Compare the original requested curvature reading through its retained graph cover -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput

open Purelib.Approximation.Gaussian.Observation (Request)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {equation : Sparse Rational 3} {request : Request} {budget : CurvatureBudget}
  {geometry : GeometryOutcome box equation budget.geometryDepth}

/-- The signed comparison exists at the stage with a native reading and a checked whole graph cover.

Earlier geometry, mesh and graph obstructions are kept by the original
progress and coverage indices. The successful case uses the same cover,
native tags, original signed reading and selected scheduler.
-/
@[expose] public def GraphPullback (progress : CurvatureProgress budget request geometry)
    (cover : GraphProgress progress) (parallel : Bool) : Type _ :=
  match progress with
  | .geometryStopped _ => PUnit
  | .meshStopped .. => PUnit
  | .reading _ _ observed _ _ _ _ =>
    match cover with
    | .unresolved .. => PUnit
    | .tooWide .. => PUnit
    | .covered _ charts => observed.GraphComparison (observed.graphCoverAttempts charts parallel)

/-- Extend the same retained graph attempt with its signed native-to-graph comparison when covered. -/
public def CurvatureProgress.pullbackGraphs (progress : CurvatureProgress budget request geometry)
    (cover : GraphProgress progress) (parallel : Bool := false) : GraphPullback progress cover parallel :=
  match progress with
  | .geometryStopped _ => PUnit.unit
  | .meshStopped .. => PUnit.unit
  | .reading _ _ observed _ _ _ _ =>
    match cover with
    | .unresolved .. => PUnit.unit
    | .tooWide .. => PUnit.unit
    | .covered _ charts => observed.compareGraphCover charts parallel

/-- Run the existing requested reader and graph check once, then read the signed comparison from that exact cover. -/
public def readGraphPullbackRequested (box : Box) (equation : Sparse Rational 3) (request : Request)
    (budget : CurvatureBudget := CurvatureBudget.default) (parallel : Bool := false) :
    (saved : CurvatureAttempt box equation budget request) ×
      (cover : GraphProgress saved.progress) × GraphPullback saved.progress cover parallel :=
  let original := readGraphRequested box equation request budget
  ⟨original.1, original.2, original.1.progress.pullbackGraphs original.2 parallel⟩

/-- The extended reader keeps the complete original attempt and graph outcome unchanged. -/
public theorem readGraphPullbackRequested_original (box : Box) (equation : Sparse Rational 3)
    (request : Request) (budget : CurvatureBudget) (parallel : Bool) :
    let extended := readGraphPullbackRequested box equation request budget parallel
    (⟨extended.1, extended.2.1⟩ :
      (saved : CurvatureAttempt box equation budget request) × GraphProgress saved.progress) =
      readGraphRequested box equation request budget :=
  (rfl)

end Purelib.Geometry.Surfaces.Implicit.SectionInput
