module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Curvature.Reading.Closed
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureReading.TargetMidpoint

/-! # Prepare a finite signed atlas directly from an original polynomial level set -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput

open Purelib.Approximation.Gaussian.Observation (Request)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)

set_option genInjectivity false in
/-- Finite capacities for the original geometry, curvature, and signed atlas. -/
public structure AtlasBudget where
  /-- The original closed polynomial curvature capacities. -/
  curvature : CurvatureBudget
  /-- Extra clock rounds beyond the two required per source spatial round. -/
  cornerExtra : Nat
  /-- Further clock rounds for the original mesh vertex crossings. -/
  vertexDepth : Nat
  /-- Nominal depth of the target rectangle grid on each original chart. -/
  targetDepth : Nat
  /-- Rational tolerance for the original inverse anchor checks. -/
  inverseTolerance : Rational
  /-- Permit an original mesh vertex with a certified matching local height index. -/
  matchHeightIndex : Bool := true

namespace AtlasBudget

/-- Make one coarse finite attempt with the original default geometry and an inverse tolerance of one sixty-fourth. -/
public def default : AtlasBudget := ⟨CurvatureBudget.default, 0, 0, 0, 1 / 64, true⟩

/-- The original curvature budget with enough clock rounds for transport of its own spatial grid. -/
public def observation (budget : AtlasBudget) : CurvatureBudget :=
  let needed := budget.curvature.spatialDepth + budget.curvature.spatialDepth
  { budget.curvature with extraDepth :=
    if needed ≤ budget.curvature.extraDepth then budget.curvature.extraDepth else needed }

/-- The same original curvature grid has enough extra clock rounds for transport. -/
public theorem early (budget : AtlasBudget) :
    budget.observation.spatialDepth + budget.observation.spatialDepth ≤ budget.observation.extraDepth := by
  let needed := budget.curvature.spatialDepth + budget.curvature.spatialDepth
  change needed ≤ (if needed ≤ budget.curvature.extraDepth then budget.curvature.extraDepth else needed)
  refine if enough : needed ≤ budget.curvature.extraDepth then ?_ else ?_
  · rw [ite_eq_left enough]
    exact enough
  · rw [ite_eq_right enough]

/-- The original corner clock depth used by the finite atlas attempt. -/
public def cornerDepth (budget : AtlasBudget) : Nat :=
  budget.observation.spatialDepth + budget.observation.spatialDepth + budget.cornerExtra

/-- The actual chosen corner clock depth meets the original spatial grid requirement. -/
public theorem late (budget : AtlasBudget) :
    budget.observation.spatialDepth + budget.observation.spatialDepth ≤ budget.cornerDepth :=
  Nat.le_add_right _ _

end AtlasBudget

variable {box : Box} {equation : Sparse Rational 3} {request : Request}

/-- An atlas comparison is present exactly when the original computation reaches a signed reading.

Earlier branches keep their typed geometry or mesh outcome in the
original attempt. In the reading branch the atlas certificate refers
to the very same original signed observation and its Euler owner.
-/
@[expose] public def AtlasProgress (budget : AtlasBudget) {request : Request}
    {geometry : GeometryOutcome box equation budget.observation.geometryDepth}
    (progress : CurvatureProgress budget.observation request geometry) : Type 4 :=
  match progress with
  | .geometryStopped _ => PUnit.{5}
  | .meshStopped .. => PUnit.{5}
  | .reading _ _ observed _ _ _ _ =>
    let preparedType : Type 4 := Prepared.CurvatureReading.MidpointTransport observed
      budget.cornerDepth budget.vertexDepth budget.targetDepth budget.inverseTolerance budget.matchHeightIndex
    Sigma (fun saved : preparedType => saved.transport.RequestInspection request)

/-- Inspect the atlas using the original generated geometry, mesh, and retained signed observation. -/
public def CurvatureProgress.readAtlas (budget : AtlasBudget)
    {geometry : GeometryOutcome box equation budget.observation.geometryDepth}
    (progress : CurvatureProgress budget.observation request geometry) : AtlasProgress budget progress :=
  match progress with
  | .geometryStopped _ => PUnit.unit
  | .meshStopped .. => PUnit.unit
  | .reading _ _ observed _ _ _ _ =>
    let saved := observed.prepareMidpointTransport budget.cornerDepth budget.vertexDepth budget.targetDepth
      budget.inverseTolerance budget.early budget.late budget.matchHeightIndex
    ⟨saved, saved.check request⟩

/-- Prepare the original closed polynomial level set and check its signed atlas against the squared request.

The finite budget describes this attempt. The original stage and the
checked atlas keep the actual equation, mesh, contributing clips,
inverse proposals, and any unresolved conditions.
-/
public def readAtlasRequested (box : Box) (equation : Sparse Rational 3) (request : Request)
    (budget : AtlasBudget := AtlasBudget.default) :
    (attempt : CurvatureAttempt box equation budget.observation request) × AtlasProgress budget attempt.progress :=
  let attempt := readRequested box equation request budget.observation
  ⟨attempt, CurvatureProgress.readAtlas budget attempt.progress⟩

end Purelib.Geometry.Surfaces.Implicit.SectionInput
