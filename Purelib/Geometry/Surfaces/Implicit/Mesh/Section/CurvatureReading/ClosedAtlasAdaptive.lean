module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureReading.ClosedAtlas
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureReading.TargetAdaptive

/-! # Read the bounded adaptive signed atlas directly from the original polynomial level set -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput

open Purelib.Approximation.Gaussian.Observation (Request)
open Purelib.Geometry.Space (Box)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {equation : Sparse Rational 3} {request : Request}

/-- The adaptive certificate refers to the same original reading reached by the closed computation.

Before a reading exists the outer closed attempt already retains the
actual geometry or topology outcome. The reading branch keeps the
complete bounded midpoint scans and their exact signed request result.
-/
@[expose] public def AdaptiveAtlasProgress (budget : AtlasBudget) (targetWork : Nat)
    (checkIndependentCount : Bool) {request : Request}
    {geometry : GeometryOutcome box equation budget.observation.geometryDepth}
    (progress : CurvatureProgress budget.observation request geometry) : Type 4 :=
  match progress with
  | .geometryStopped _ => PUnit.{5}
  | .meshStopped .. => PUnit.{5}
  | .reading _ _ observed _ _ _ _ =>
    let preparedType : Type 4 := Prepared.CurvatureReading.AdaptiveMidpointTransport observed
      budget.cornerDepth budget.vertexDepth (budget.targetDepth + 1) targetWork budget.inverseTolerance
      budget.matchHeightIndex checkIndependentCount
    Sigma (fun saved : preparedType => saved.transport.RequestInspection request)

/-- Check each adaptive chart using the original generated geometry and retained vertex samples. -/
public def CurvatureProgress.readAdaptiveAtlas (budget : AtlasBudget) (targetWork : Nat)
    (checkIndependentCount : Bool) {geometry : GeometryOutcome box equation budget.observation.geometryDepth}
    (progress : CurvatureProgress budget.observation request geometry) :
    AdaptiveAtlasProgress budget targetWork checkIndependentCount progress :=
  match progress with
  | .geometryStopped _ => PUnit.unit
  | .meshStopped .. => PUnit.unit
  | .reading _ _ observed _ _ _ _ =>
    let saved := observed.prepareAdaptiveMidpointTransport budget.cornerDepth budget.vertexDepth
      (budget.targetDepth + 1) targetWork budget.inverseTolerance budget.early budget.late
      budget.matchHeightIndex checkIndependentCount
    ⟨saved, saved.check request⟩

/-- Prepare the closed polynomial level set and check its bounded adaptive signed atlas.

The original atlas budget provides geometry, source sampling, and the
maximum target subdivision depth, one beyond its nominal target depth.
The separate work limit counts attempted rectangles per chart. Original
midpoints and checked same-cell retries determine the inverse rays.
-/
public def readAdaptiveAtlasRequested (box : Box) (equation : Sparse Rational 3) (request : Request)
    (targetWork : Nat) (budget : AtlasBudget := AtlasBudget.default) (checkIndependentCount : Bool := false) :
    (attempt : CurvatureAttempt box equation budget.observation request) ×
      AdaptiveAtlasProgress budget targetWork checkIndependentCount attempt.progress :=
  let attempt := readRequested box equation request budget.observation
  ⟨attempt, CurvatureProgress.readAdaptiveAtlas budget targetWork checkIndependentCount attempt.progress⟩

end Purelib.Geometry.Surfaces.Implicit.SectionInput
