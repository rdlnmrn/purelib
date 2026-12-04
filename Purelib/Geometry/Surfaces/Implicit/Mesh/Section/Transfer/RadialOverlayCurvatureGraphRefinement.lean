module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RadialOverlayCurvatureRefinement
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RadialOverlayCurvatureGraph

/-! # Independent graph grids reached from one geometric whole-mesh stage -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.Overlay

open CurvatureReading (GraphCheck)
open Purelib.Approximation.Gaussian.Observation (Request)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction renaming abs → ratAbs
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {box : Box} {firstInput lastInput : SectionInput box} {equation : Sparse Rational 3}
  {first : Prepared firstInput equation} {last : Prepared lastInput equation} {center : Vector3 Rational}
  {firstSpatial firstExtra lastSpatial lastExtra : Nat} {quarter : QuarterPeriod.Quadrature}
  {firstReading : CurvatureReading first firstSpatial firstExtra quarter}
  {lastReading : CurvatureReading last lastSpatial lastExtra quarter}
  {original : Outcome firstReading.mesh lastReading.mesh center .coverage}
  {stage : Nat} {stageRequest : Request}
  {firstDepth firstClock lastDepth lastClock : Nat}

/-- Recover a bound for both independent native grids from the actual accepted geometric stage.

Each native reading pays its own original spatial and period refinement
from the retained stage. The common cell transport of the two distinct
meshes is used at that stage. The executable part reads this bridge and
adds the two original later-grid allowances.
-/
public def GeometricStageComparison.resampleAllowance
    (saved : GeometricStageComparison firstReading lastReading original stage stageRequest)
    (firstGrid lastGrid : QuarterPeriod.Quadrature)
    (firstSpace : firstSpatial + stage ≤ firstDepth) (lastSpace : lastSpatial + stage ≤ lastDepth)
    (firstTime : max 1 (firstSpatial + stage) ≤ firstClock)
    (lastTime : max 1 (lastSpatial + stage) ≤ lastClock)
    (firstPeriod : quarter.depth + stage ≤ firstGrid.depth)
    (lastPeriod : quarter.depth + stage ≤ lastGrid.depth) :
    Option {fee : Rational // ratAbs ((lastReading.resample lastDepth lastClock lastGrid).value -
      (firstReading.resample firstDepth firstClock firstGrid).value) ≤ fee} := do
  let bridge ← saved.paidBridge firstReading lastReading
  pure ⟨bridge.val + geometricTailAllowance firstReading lastReading stage,
    resampleGap_le_of_geometricStage firstReading lastReading stage bridge firstGrid lastGrid
      firstSpace lastSpace firstTime lastTime firstPeriod lastPeriod⟩

/-- Pay two actual later graph readings using the same checked geometric stage.

The two later radial grids, crossing depths and auxiliary grids may all
be different. Every graph check retains its own signed observations and
typed unresolved tags. The stage receipt retains the original common
overlay and its coverage or payment outcomes.
-/
public def GeometricStageComparison.payGraphResamples
    (saved : GeometricStageComparison firstReading lastReading original stage stageRequest)
    {firstGrid lastGrid : QuarterPeriod.Quadrature}
    (before : (firstReading.resample firstDepth firstClock firstGrid).GraphCheck)
    (after : (lastReading.resample lastDepth lastClock lastGrid).GraphCheck)
    (firstSpace : firstSpatial + stage ≤ firstDepth) (lastSpace : lastSpatial + stage ≤ lastDepth)
    (firstTime : max 1 (firstSpatial + stage) ≤ firstClock)
    (lastTime : max 1 (lastSpatial + stage) ≤ lastClock)
    (firstPeriod : quarter.depth + stage ≤ firstGrid.depth)
    (lastPeriod : quarter.depth + stage ≤ lastGrid.depth) (request : Request) :
    GraphCheck.PairPayment before after
      (saved.resampleAllowance firstGrid lastGrid firstSpace lastSpace firstTime lastTime firstPeriod lastPeriod)
      request :=
  before.payPair after
    (saved.resampleAllowance firstGrid lastGrid firstSpace lastSpace firstTime lastTime firstPeriod lastPeriod) request

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.Overlay
