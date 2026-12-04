module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RadialOverlayCurvatureOutcome
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Curvature.Reading.Geometric
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Refine the two original signed readings after one common-overlay comparison -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.Overlay

open Purelib.Approximation.Gaussian.Equivalence (Comparison)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Observation (Request)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius_eq_mul_pow)
open Purelib.Approximation.Rational.Geometric.Search (firstQuarterBelow firstQuarterBelow_accurate)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.RationalEmbedding (realPoint realPoint_sub normSq_realPoint)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_add_le_direct abs_sq_direct abs_sub_comm_direct)
open Bounds.Square (lt_of_sq_lt_sq_of_nonneg)
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {box : Box} {firstInput lastInput : SectionInput box} {equation : Sparse Rational 3}
  {first : Prepared firstInput equation} {last : Prepared lastInput equation} {center : Vector3 Rational}
  {firstSpatial firstExtra lastSpatial lastExtra : Nat} {quarter : QuarterPeriod.Quadrature}
  (firstReading : CurvatureReading first firstSpatial firstExtra quarter)
  (lastReading : CurvatureReading last lastSpatial lastExtra quarter)

/-- Transport a coverage outcome across mesh equalities, retaining the actual original cone and cover banks. -/
public def Outcome.castMeshes {firstMesh replacementFirst : SectionMesh (MeshProposal.ofSource first.flat.source)}
    {lastMesh replacementLast : SectionMesh (MeshProposal.ofSource last.flat.source)}
    (saved : Outcome firstMesh lastMesh center .coverage)
    (sameFirst : replacementFirst = firstMesh) (sameLast : replacementLast = lastMesh) :
    Outcome replacementFirst replacementLast center .coverage :=
  cast (congrArg₂ (fun before after => Outcome before after center .coverage) sameFirst.symm sameLast.symm) saved

/-- The cast leaves all runtime observations and typed refusal data of the original coverage outcome in place. -/
public theorem Outcome.castMeshes_heq
    {firstMesh replacementFirst : SectionMesh (MeshProposal.ofSource first.flat.source)}
    {lastMesh replacementLast : SectionMesh (MeshProposal.ofSource last.flat.source)}
    (saved : Outcome firstMesh lastMesh center .coverage)
    (sameFirst : replacementFirst = firstMesh) (sameLast : replacementLast = lastMesh) :
    HEq (saved.castMeshes sameFirst sameLast) saved :=
  cast_heq _ _

set_option genInjectivity false in
/-- A geometric comparison at one sampled stage of the two original prepared meshes.

The actual stage readings retain the separate original indexed charts
and polynomial derivative caches. The checked result belongs to the
already retained coverage outcome, transported by their mesh identities.
-/
public structure GeometricStageComparison
    (original : Outcome firstReading.mesh lastReading.mesh center .coverage) (stage : Nat) (request : Request) where
  /-- The actual first synchronized-stage observation on this original mesh. -/
  firstSample : CurvatureReading first (firstSpatial + stage) (max firstExtra (max 1 (firstSpatial + stage)))
    (QuarterPeriod.Quadrature.build (quarter.depth + stage))
  /-- The first retained reading uses the original geometric stage. -/
  firstSample_eq : firstSample = firstReading.geometricStage stage
  /-- The actual second synchronized-stage observation on its own original mesh. -/
  lastSample : CurvatureReading last (lastSpatial + stage) (max lastExtra (max 1 (lastSpatial + stage)))
    (QuarterPeriod.Quadrature.build (quarter.depth + stage))
  /-- The second retained reading uses the original geometric stage. -/
  lastSample_eq : lastSample = lastReading.geometricStage stage
  /-- The typed result of checking those same readings on the retained common overlay. -/
  result : (original.castMeshes
    ((congrArg CurvatureReading.mesh firstSample_eq).trans (firstReading.geometricStage_mesh stage))
    ((congrArg CurvatureReading.mesh lastSample_eq).trans (lastReading.geometricStage_mesh stage))).CurvatureResult
      firstSample lastSample request

/-- Check one geometric stage using the original overlay and retain both executed readings and its actual result. -/
public def Outcome.checkGeometricStage (saved : Outcome firstReading.mesh lastReading.mesh center .coverage)
    (stage : Nat) (request : Request) : GeometricStageComparison firstReading lastReading saved stage request :=
  let firstSample := firstReading.geometricStage stage
  let lastSample := lastReading.geometricStage stage
  let overlay := saved.castMeshes (firstReading.geometricStage_mesh stage) (lastReading.geometricStage_mesh stage)
  ⟨firstSample, rfl, lastSample, rfl, overlay.checkCurvature firstSample lastSample request .geometric⟩

/-- Recover the paid bridge from the actual retained check, using the original readings without replaying them. -/
public def GeometricStageComparison.paidBridge
    {saved : Outcome firstReading.mesh lastReading.mesh center .coverage} {stage : Nat} {request : Request}
    (observed : GeometricStageComparison firstReading lastReading saved stage request) :
    Option (ReadingBound (firstReading.geometricStage stage) (lastReading.geometricStage stage)) := do
  let overlay := saved.castMeshes
    ((congrArg CurvatureReading.mesh observed.firstSample_eq).trans (firstReading.geometricStage_mesh stage))
    ((congrArg CurvatureReading.mesh observed.lastSample_eq).trans (lastReading.geometricStage_mesh stage))
  let paid ← overlay.paidCurvature observed.firstSample observed.lastSample observed.result
  pure ⟨paid.val.val, by
    rw [← observed.firstSample_eq, ← observed.lastSample_eq]
    exact paid.val.property⟩

/-- Bound the two independent tails after a same-stage cross-mesh comparison. -/
public def geometricTailAllowance (stage : Nat) : Rational :=
  (firstReading.geometricRate + lastReading.geometricRate) * (1 / 2 : Rational) ^ stage

/-- Select a finite stage with the two geometric tails below the supplied absolute tolerance. -/
public def geometricTailStage (tolerance : Rational) : Nat :=
  firstQuarterBelow ((firstReading.geometricRate + lastReading.geometricRate) ^ 2) 0 (tolerance ^ 2)

/-- The selected stage pays the two same-mesh tail allowances, uniformly in their later grids. -/
public theorem geometricTailStage_adequate {tolerance : Rational} (positive : 0 < tolerance) :
    geometricTailAllowance firstReading lastReading (geometricTailStage firstReading lastReading tolerance) <
      tolerance := by
  let rate := firstReading.geometricRate + lastReading.geometricRate
  let stage := geometricTailStage firstReading lastReading tolerance
  have paid := firstQuarterBelow_accurate (rate ^ 2) (Arithmetic.sq_nonneg_direct _) 0 (tolerance ^ 2)
    (Arithmetic.exact_rational_sq_pos positive.ne')
  change _ < tolerance ^ 2 at paid
  apply lt_of_sq_lt_sq_of_nonneg positive.le
  change (rate * (1 / 2 : Rational) ^ stage) ^ 2 < tolerance ^ 2
  rw [quarterRadius_eq_mul_pow, show (1 / 4 : Rational) = (1 / 2) * (1 / 2) by decide +kernel,
    Fraction.Field.mul_pow_direct] at paid
  rw [Fraction.Field.mul_pow_direct]
  exact (show rate ^ 2 * ((1 / 2 : Rational) ^ stage) ^ 2 =
    rate ^ 2 * ((1 / 2 : Rational) ^ stage * (1 / 2 : Rational) ^ stage) by ring1).trans_lt paid

/-- Add both original tail allowances to the same finite cross-mesh bridge. -/
private theorem gap_le_of_stageBounds (stage : Nat)
    (bridge : ReadingBound (firstReading.geometricStage stage) (lastReading.geometricStage stage))
    {before after : Rational}
    (firstGap : Fraction.abs ((firstReading.geometricStage stage).value - before) ≤
      firstReading.geometricRate * (1 / 2 : Rational) ^ stage)
    (lastGap : Fraction.abs ((lastReading.geometricStage stage).value - after) ≤
      lastReading.geometricRate * (1 / 2 : Rational) ^ stage) :
    Fraction.abs (after - before) ≤ bridge.val + geometricTailAllowance firstReading lastReading stage := by
  let firstAnchor := (firstReading.geometricStage stage).value
  let lastAnchor := (lastReading.geometricStage stage).value
  let half : Rational := 1 / 2
  have signedLast : Fraction.abs (after - lastAnchor) ≤ lastReading.geometricRate * half ^ stage :=
    (abs_sub_comm_direct _ _).le.trans lastGap
  rw [show after - before = ((after - lastAnchor) + (lastAnchor - firstAnchor)) + (firstAnchor - before) by ring1]
  refine (abs_add_le_direct _ _).trans ((Arithmetic.add_le_add_direct
    ((abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct signedLast bridge.property)) firstGap).trans_eq ?_)
  unfold geometricTailAllowance half
  ring1

/-- A geometric anchor and two uniform tail allowances bound all sufficiently refined original pairs.

The anchor compares actual signed readings on the original common
stage. The two later spatial grids, crossing clocks and quarter grids
can then advance independently on their own indexed charts. Their
comparison uses the original actual finite bridge and both original
spatial and auxiliary moduli.
-/
public theorem resampleGap_le_of_geometricStage (stage : Nat)
    (bridge : ReadingBound (firstReading.geometricStage stage) (lastReading.geometricStage stage))
    {firstDepth firstClock lastDepth lastClock : Nat}
    (firstGrid lastGrid : QuarterPeriod.Quadrature)
    (firstSpace : firstSpatial + stage ≤ firstDepth) (lastSpace : lastSpatial + stage ≤ lastDepth)
    (firstClockBound : max 1 (firstSpatial + stage) ≤ firstClock)
    (lastClockBound : max 1 (lastSpatial + stage) ≤ lastClock)
    (firstPeriod : quarter.depth + stage ≤ firstGrid.depth)
    (lastPeriod : quarter.depth + stage ≤ lastGrid.depth) :
    Fraction.abs ((lastReading.resample lastDepth lastClock lastGrid).value -
      (firstReading.resample firstDepth firstClock firstGrid).value) ≤
        bridge.val + geometricTailAllowance firstReading lastReading stage :=
  gap_le_of_stageBounds firstReading lastReading stage bridge
    (firstReading.geometricStage_resample_le stage firstGrid firstSpace firstClockBound firstPeriod)
    (lastReading.geometricStage_resample_le stage lastGrid lastSpace lastClockBound lastPeriod)

/-- A paid bridge with enough headroom certifies the caller's squared request at all permitted later grids. -/
public theorem resampleGap_sq_paid_of_geometricStage (stage : Nat)
    (bridge : ReadingBound (firstReading.geometricStage stage) (lastReading.geometricStage stage))
    (request : Request) (paid : (bridge.val + geometricTailAllowance firstReading lastReading stage) ^ 2 <
      request.targetSq)
    {firstDepth firstClock lastDepth lastClock : Nat}
    (firstGrid lastGrid : QuarterPeriod.Quadrature)
    (firstSpace : firstSpatial + stage ≤ firstDepth) (lastSpace : lastSpatial + stage ≤ lastDepth)
    (firstClockBound : max 1 (firstSpatial + stage) ≤ firstClock)
    (lastClockBound : max 1 (lastSpatial + stage) ≤ lastClock)
    (firstPeriod : quarter.depth + stage ≤ firstGrid.depth)
    (lastPeriod : quarter.depth + stage ≤ lastGrid.depth) :
    ((lastReading.resample lastDepth lastClock lastGrid).value -
      (firstReading.resample firstDepth firstClock firstGrid).value) ^ 2 < request.targetSq := by
  have bound := resampleGap_le_of_geometricStage firstReading lastReading stage bridge firstGrid lastGrid
    firstSpace lastSpace firstClockBound lastClockBound firstPeriod lastPeriod
  have squared := Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _) bound 2
  rw [abs_sq_direct] at squared
  exact squared.trans_lt paid

/-- A paid common-stage bridge compares the original two geometric names at every permitted later sample.

The selected starting indices respect both callers' independent
floors. The retained comparison still refers to the original sample
producers and uses the same finite overlaid curvature bound.
-/
public def compareGeometricTails (stage : Nat)
    (bridge : ReadingBound (firstReading.geometricStage stage) (lastReading.geometricStage stage))
    (request : Request) (paid : (bridge.val + geometricTailAllowance firstReading lastReading stage) ^ 2 <
      request.targetSq) (firstStart lastStart : Nat) :
    Comparison firstReading.geometricApproximation.toApproximation lastReading.geometricApproximation.toApproximation
      firstStart lastStart request.targetSq := by
  refine ⟨max firstStart stage, max lastStart stage, Data.Nat.Order.le_max_left _ _,
    Data.Nat.Order.le_max_left _ _, ?_⟩
  intro firstLater lastLater firstBound lastBound
  have firstLate : stage ≤ firstLater := (Data.Nat.Order.le_max_right _ _).trans firstBound
  have lastLate : stage ≤ lastLater := (Data.Nat.Order.le_max_right _ _).trans lastBound
  have readings := gap_le_of_stageBounds firstReading lastReading stage bridge
    (firstReading.geometricStage_later_le firstLate) (lastReading.geometricStage_later_le lastLate)
  have squared := Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _) readings 2
  rw [abs_sq_direct] at squared
  rw [GeometricApproximation.toApproximation_sample, GeometricApproximation.toApproximation_sample,
    firstReading.geometricApproximation_sample, lastReading.geometricApproximation_sample]
  let before := (firstReading.geometricStage firstLater).value
  let after := (lastReading.geometricStage lastLater).value
  change normSq (realPoint before - realPoint after) < request.targetSq
  rw [realPoint_sub, normSq_realPoint, show (before - after) ^ 2 = (after - before) ^ 2 by ring1]
  exact squared.trans_lt paid

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.Overlay
