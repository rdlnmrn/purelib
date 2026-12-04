module

public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Area.Grid.Centered
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureReading.TargetTransport

/-! # Compare a prepared original implicit surface with its automatically proposed inverse atlas -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading

open GaussMap.Census.Named (AtlasGrid)
open AtlasClipping (projectiveSquare projectiveSquare_endpoints)
open Purelib.Approximation.Gaussian.Observation (Request)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {ambient : Space.Box} {input : SectionInput ambient} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {spatialDepth extraDepth : Nat} {quarter : QuarterPeriod.Quadrature}

set_option genInjectivity false in
/-- Both finite atlases and the results of their signed comparison on one original surface.

Inverse proposals use the actual original box and target midpoints. The
forward atlas keeps all original radial observations and pays their
omissions. Both use the actual original mesh and the same square.
-/
public structure MidpointTransport (original : CurvatureReading prepared spatialDepth extraDepth quarter)
    (cornerDepth vertexDepth targetDepth : Nat) (inverseTolerance : Rational)
    (matchHeightIndex : Bool := false) where
  /-- One actual refined rational crossing observation per original vertex. -/
  samples : AtlasVertices original vertexDepth
  /-- All original midpoint contraction proposals and inverse census outcomes. -/
  inverse : AtlasGrid.MidpointInspection equation input.partition original.mesh.orders
    (fun vertex => samples.val vertex) targetDepth projectiveSquare inverseTolerance matchHeightIndex
  /-- All original forward radial projection outcomes. -/
  source : ProjectionAttempts original cornerDepth
  /-- The signed comparison of these exact two retained atlases. -/
  transport : source.Transport inverse.inspected.grid
  /-- The original observation clock suffices for the spatial grid. -/
  early : spatialDepth + spatialDepth ≤ extraDepth
  /-- The original corner clock suffices for the spatial grid. -/
  late : spatialDepth + spatialDepth ≤ cornerDepth

/-- Run both finite atlas preparations on the retained original geometry.

The requested depths and inverse tolerance describe a finite attempt.
The actual inverse proposals, source omissions, and leaf comparison
evidence remain available even when its final allowance is too large.
-/
public def prepareMidpointTransport (original : CurvatureReading prepared spatialDepth extraDepth quarter)
    (cornerDepth vertexDepth targetDepth : Nat) (inverseTolerance : Rational)
    (early : spatialDepth + spatialDepth ≤ extraDepth) (late : spatialDepth + spatialDepth ≤ cornerDepth)
    (matchHeightIndex : Bool := false) :
    MidpointTransport original cornerDepth vertexDepth targetDepth inverseTolerance matchHeightIndex :=
  let samples := AtlasVertices.build original vertexDepth
  let inverse := AtlasGrid.inspectMidpoint equation input.partition original.mesh.orders
    (fun vertex => samples.val vertex) targetDepth projectiveSquare inverseTolerance matchHeightIndex
  let source := ProjectionAttempts.inspect original cornerDepth ((Nat.le_add_right _ _).trans early)
  ⟨samples, inverse, source, ProjectionAttempts.Transport.build source samples inverse.inspected.grid, early, late⟩

/-- Check the actual original squared-error request against the complete finite atlas allowance. -/
public def MidpointTransport.check {original : CurvatureReading prepared spatialDepth extraDepth quarter}
    {cornerDepth vertexDepth targetDepth : Nat} {inverseTolerance : Rational} {matchHeightIndex : Bool}
    (saved : MidpointTransport original cornerDepth vertexDepth targetDepth inverseTolerance matchHeightIndex)
    (request : Request) : saved.transport.RequestInspection request :=
  saved.transport.inspect saved.early saved.late projectiveSquare_endpoints.1 projectiveSquare_endpoints.2.1
    projectiveSquare_endpoints.2.2.1 projectiveSquare_endpoints.2.2.2 request

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading
