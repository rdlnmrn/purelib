module

public import Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Transport.Spatial.Factors.Segment.Reading
public import Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Transport.Spatial.Factors.Values.Sampling
import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Geometry.Rational.Box.Square.Centered
import Purelib.Geometry.Rational.Box.Square.Centered.Separation
import Purelib.Curves.Legendre.Degeneration.UnitRoot.Transport

open Purelib.Roots.Continuation

/-! # Paid movement of actual retained physical factor products

Two actual spatial-factor queries, including queries from separate physical
preparations at a shared corner, retain separate paid observations on their
original normalized and cofactor certificates. Their unchanged signed source
squares pay the two sum denominators. Both original residuals and physical
spatial displacement bound movement of every independently possible product
at those exact paired states; no full-cubic endpoint agreement is assumed.
-/

public section

namespace Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Transport.Spatial.Factors.Segment.Reading

open Purelib.Data.Rat.Fraction.Order

open Purelib
open Purelib.Approximation.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Geometry.Gaussian.UnitCircle.Quarter (UnitCircuitQuarter)
open Purelib.Geometry.Rational
open Purelib.Polynomial.Geometry.ClearPath (ClearSegment)
open Purelib.Roots.SquareRoot.Continuation.CertifiedSquareRoot.Sampling

variable {site : Fin 2} {parameter : Canonical} {quarter : UnitCircuitQuarter}
variable {positive : (0 : Fraction.Rational) < 2}
variable {actual : Transport.Quarter site parameter 2 quarter positive}
variable {first : Fraction.Rational} {firstInside : FixedRootBoxPath.Inside first}
variable {source : Transport.Reading actual first firstInside} {anchor : Parameter.Anchor source.lift}
variable {budgets : Budgets anchor} {start finish : Canonical}
variable {segment : ClearSegment (Paths.polynomial parameter) (sourceBox anchor) start finish}
variable {within : segment.WithinAmbient} {completed : Segment budgets segment within}
variable {time : Fraction.Rational} {inside : FixedRootBoxPath.Inside time}

/-- Original paid factor observations and the one retained full-product Reading on their identical paired states. -/
@[expose] def Samples (reading : Reading completed time inside)
    (unitAccuracy normalAccuracy : Data.Rat.AccuracyRequest) :=
  Values.Samples reading.values unitAccuracy normalAccuracy

namespace Samples

variable {reading : Reading completed time inside}
variable {unitAccuracy normalAccuracy : Data.Rat.AccuracyRequest}

/-- Request each supplied original factor once and retain its actual paired-product state, witness and radius. -/
def build (reading : Reading completed time inside)
    (unitAccuracy normalAccuracy : Data.Rat.AccuracyRequest) : Samples reading unitAccuracy normalAccuracy :=
  Values.Samples.build reading.values unitAccuracy normalAccuracy

/-- Read the identical original cofactor residual observation and its complete comparison/state cache. -/
@[expose] def unit (samples : Samples reading unitAccuracy normalAccuracy) := Values.Samples.cofactor samples

/-- Read the separately retained original normalized residual observation with its own actual process state. -/
@[expose] def normal (samples : Samples reading unitAccuracy normalAccuracy) := Values.Samples.ordinate samples

/-- Read the one stored full-product observation on those same two actual factor states. -/
@[expose] def product (samples : Samples reading unitAccuracy normalAccuracy) := Values.Samples.product samples

/-- The entire original product-reading cache is the factory on the identical supplied factor observations. -/
theorem product_eq (samples : Samples reading unitAccuracy normalAccuracy) :
    samples.product = samples.unit.productReading samples.normal reading.values.value reading.values.value_eq :=
  Values.Samples.product_eq samples

/-- The original cofactor refinement remains in the original signed site square. -/
private theorem unit_refines_box (reading : Reading completed time inside) :
    reading.unit.track.initial.box.Refines (UnitRoot.box site) := by
  have original := reading.unit_refines
  rw [actual.data.source_eq, UnitRoot.Transport.source_box] at original
  exact original

/-- Every actual cofactor candidate remains in the unchanged original signed reference-root square. -/
theorem unit_inside (samples : Samples reading unitAccuracy normalAccuracy)
    {state : optParam reading.values.unitRoot.value.name.process.State samples.unit.state} {candidate : Canonical}
    (possible : reading.values.unitRoot.value.name.process.Possible state candidate) :
    (UnitRoot.box site).Contains candidate :=
  Values.Samples.cofactor_inside samples (unit_refines_box reading) possible

/-- Every actual normalized candidate retains the exact original seed's signed-square containment. -/
theorem normal_inside (samples : Samples reading unitAccuracy normalAccuracy)
    {state : optParam reading.values.normalRoot.value.name.process.State samples.normal.state} {candidate : Canonical}
    (possible : reading.values.normalRoot.value.name.process.Possible state candidate) :
    (Box.Square.Centered.Affine.centeredSquare
      (Parameter.sourcePoint site parameter (Waist.direction quarter first)).ordinate
      anchor.seed.separation.radius anchor.seed.separation.positive.le).Contains candidate :=
  Values.Samples.ordinate_inside samples anchor.seed reading.normal_refines possible

/-- The same actual normalized candidate has a twenty-radius-squared norm ceiling from the retained source square. -/
theorem normal_normSq_le (samples : Samples reading unitAccuracy normalAccuracy) {candidate : Canonical}
    (possible : reading.values.normalRoot.value.name.process.Possible samples.normal.state candidate) :
    Norm.Basic.normSq candidate ≤ 20 * anchor.seed.separation.radius ^ 2 :=
  Values.Samples.ordinate_normSq_le samples anchor.seed reading.normal_refines possible

/-- The actual cofactor candidate obeys the original signed square's endpoint-based norm ceiling. -/
theorem unit_normSq_le (samples : Samples reading unitAccuracy normalAccuracy) {candidate : Canonical}
    (possible : reading.values.unitRoot.value.name.process.Possible samples.unit.state candidate) :
    Norm.Basic.normSq candidate ≤ (UnitRoot.box site).normSqBound :=
  Box.normSq_le_normSqBound (samples.unit_inside possible)

/-- Every actual candidate in the stored paired-product state has the same positive full-ordinate norm floor. -/
theorem candidate_normSq_lower (samples : Samples reading unitAccuracy normalAccuracy) {candidate : Canonical}
    (possible : reading.values.value.name.process.Possible samples.product.state candidate) :
    anchor.seed.separation.radius ^ 2 / 4 ≤ Norm.Basic.normSq candidate :=
  Values.Samples.candidate_normSq_lower samples anchor.seed (unit_refines_box reading)
    reading.normal_refines possible

end Samples

variable {lastTime : Fraction.Rational} {lastInside : FixedRootBoxPath.Inside lastTime}
variable {firstReading : Reading completed time inside} {lastReading : Reading completed lastTime lastInside}
variable {firstUnit firstNormal lastUnit lastNormal : Data.Rat.AccuracyRequest}

/-- The paid cofactor movement includes both original residual tolerances and the actual spatial displacement. -/
@[expose] def unitMovement : Fraction.Rational :=
  Values.unitMovement (segment.pointAt time) (segment.pointAt lastTime) firstUnit lastUnit

/-- The normalized movement retains both paid residuals, the actual spatial sensitivity and the original sum floor. -/
@[expose] def normalMovement : Fraction.Rational :=
  Values.normalMovement site parameter (anchor.seed.separation.radius ^ 2)
    (segment.pointAt time) (segment.pointAt lastTime) firstNormal lastNormal

/-- The full-product movement budget uses the same original two factor movements and signed-square magnitude bounds. -/
@[expose] def productMovement : Fraction.Rational :=
  Values.productMovement site parameter (anchor.seed.separation.radius ^ 2)
    (segment.pointAt time) (segment.pointAt lastTime) firstUnit firstNormal lastUnit lastNormal

namespace Samples

section PreviousSegment

variable {previousBudgets : Budgets anchor} {previousStart previousFinish : Canonical}
variable {previousSegment : ClearSegment (Paths.polynomial parameter) (sourceBox anchor)
  previousStart previousFinish}
variable {previousWithin : previousSegment.WithinAmbient}
variable {previousCompleted : Segment previousBudgets previousSegment previousWithin}
variable {previousTime : Fraction.Rational} {previousInside : FixedRootBoxPath.Inside previousTime}
variable {previousReading : Reading previousCompleted previousTime previousInside}

/-- Original cofactor readings from distinct physical preparations pay movement on the retained target segment.

The first observation remains indexed by its separate original Reading. Only
its exact spatial coordinate is identified with the target segment parameter;
its process state, certificate and residual payment are never retagged.
-/
theorem unit_distance_le_from (leftSamples : Samples previousReading firstUnit firstNormal)
    (rightSamples : Samples lastReading lastUnit lastNormal)
    (point_eq : previousSegment.pointAt previousTime = segment.pointAt time)
    {firstCandidate lastCandidate : Canonical}
    (firstPossible : previousReading.values.unitRoot.value.name.process.Possible leftSamples.unit.state firstCandidate)
    (lastPossible : lastReading.values.unitRoot.value.name.process.Possible rightSamples.unit.state lastCandidate) :
    Norm.Basic.normSq (firstCandidate - lastCandidate) ≤
      unitMovement (time := time) (lastTime := lastTime) (segment := segment)
        (firstUnit := firstUnit) (lastUnit := lastUnit) := by
  have moved := Values.Samples.cofactor_distance_le leftSamples rightSamples
    (unit_refines_box previousReading) (unit_refines_box lastReading) firstPossible lastPossible
  unfold unitMovement
  rw [point_eq] at moved
  exact moved

/-- Distinct physical preparations retain the same normalized signed Seed floor and paid spatial movement. -/
theorem normal_distance_le_from (leftSamples : Samples previousReading firstUnit firstNormal)
    (rightSamples : Samples lastReading lastUnit lastNormal)
    (point_eq : previousSegment.pointAt previousTime = segment.pointAt time)
    {firstCandidate lastCandidate : Canonical}
    (firstPossible : previousReading.values.normalRoot.value.name.process.Possible
      leftSamples.normal.state firstCandidate)
    (lastPossible : lastReading.values.normalRoot.value.name.process.Possible rightSamples.normal.state lastCandidate) :
    Norm.Basic.normSq (firstCandidate - lastCandidate) ≤
      normalMovement (time := time) (lastTime := lastTime) (anchor := anchor) (segment := segment)
        (firstNormal := firstNormal) (lastNormal := lastNormal) := by
  have moved := Values.Samples.ordinate_distance_le leftSamples rightSamples anchor.seed
    (Waist.direction quarter first) anchor.regular
    (previousSegment.pointAt_contains previousWithin previousTime previousInside)
    (segment.pointAt_contains within lastTime lastInside)
    previousReading.normal_refines lastReading.normal_refines firstPossible lastPossible
  unfold normalMovement
  rw [point_eq] at moved
  exact moved

/-- Actual products from distinct physical preparations obey the retained target segment movement.

The original multiplication possibility witnesses supply both actual factor
readings. Both unchanged cached residual observations and their shared
original signed-square bounds pay the estimate. No independently acquired
root owner or final comparison certificate appears among the inputs.
-/
theorem candidates_distance_le_from (leftSamples : Samples previousReading firstUnit firstNormal)
    (rightSamples : Samples lastReading lastUnit lastNormal)
    (point_eq : previousSegment.pointAt previousTime = segment.pointAt time)
    {firstCandidate lastCandidate : Canonical}
    (firstPossible : previousReading.values.value.name.process.Possible leftSamples.product.state firstCandidate)
    (lastPossible : lastReading.values.value.name.process.Possible rightSamples.product.state lastCandidate) :
    Norm.Basic.normSq (firstCandidate - lastCandidate) ≤
      productMovement (time := time) (lastTime := lastTime) (anchor := anchor) (segment := segment)
        (firstUnit := firstUnit) (firstNormal := firstNormal) (lastUnit := lastUnit) (lastNormal := lastNormal) := by
  have moved := Values.Samples.candidates_distance_le leftSamples rightSamples anchor.seed
    (Waist.direction quarter first) anchor.regular
    (previousSegment.pointAt_contains previousWithin previousTime previousInside)
    (segment.pointAt_contains within lastTime lastInside)
    (unit_refines_box previousReading) (unit_refines_box lastReading)
    previousReading.normal_refines lastReading.normal_refines firstPossible lastPossible
  unfold productMovement
  rw [point_eq] at moved
  exact moved

end PreviousSegment

/-- Independently possible original cofactor readings obey the movement budget paid on their identical observations. -/
theorem unit_distance_le (leftSamples : Samples firstReading firstUnit firstNormal)
    (rightSamples : Samples lastReading lastUnit lastNormal) {firstCandidate lastCandidate : Canonical}
    (firstPossible : firstReading.values.unitRoot.value.name.process.Possible leftSamples.unit.state firstCandidate)
    (lastPossible : lastReading.values.unitRoot.value.name.process.Possible rightSamples.unit.state lastCandidate) :
    Norm.Basic.normSq (firstCandidate - lastCandidate) ≤
      unitMovement (time := time) (lastTime := lastTime) (segment := segment)
        (firstUnit := firstUnit) (lastUnit := lastUnit) :=
  unit_distance_le_from (previousSegment := segment) (previousCompleted := completed)
    (previousTime := time) leftSamples rightSamples rfl firstPossible lastPossible

/-- Independently possible normalized readings obey their paid movement with the original signed-seed sum floor. -/
theorem normal_distance_le (leftSamples : Samples firstReading firstUnit firstNormal)
    (rightSamples : Samples lastReading lastUnit lastNormal) {firstCandidate lastCandidate : Canonical}
    (firstPossible : firstReading.values.normalRoot.value.name.process.Possible leftSamples.normal.state firstCandidate)
    (lastPossible : lastReading.values.normalRoot.value.name.process.Possible rightSamples.normal.state lastCandidate) :
    Norm.Basic.normSq (firstCandidate - lastCandidate) ≤
      normalMovement (time := time) (lastTime := lastTime) (anchor := anchor) (segment := segment)
        (firstNormal := firstNormal) (lastNormal := lastNormal) :=
  normal_distance_le_from (previousSegment := segment) (previousCompleted := completed)
    (previousTime := time) leftSamples rightSamples rfl firstPossible lastPossible

/-- Every independently possible pair of actual full products obeys the computed physical product movement.

The original multiplication possibility witnesses supply both actual factor
readings. Their same cached residual observations and signed-square bounds
pay the estimate. No independently acquired root owner or final comparison
certificate appears among the inputs.
-/
theorem candidates_distance_le (leftSamples : Samples firstReading firstUnit firstNormal)
    (rightSamples : Samples lastReading lastUnit lastNormal) {firstCandidate lastCandidate : Canonical}
    (firstPossible : firstReading.values.value.name.process.Possible leftSamples.product.state firstCandidate)
    (lastPossible : lastReading.values.value.name.process.Possible rightSamples.product.state lastCandidate) :
    Norm.Basic.normSq (firstCandidate - lastCandidate) ≤
      productMovement (time := time) (lastTime := lastTime) (anchor := anchor) (segment := segment)
        (firstUnit := firstUnit) (firstNormal := firstNormal) (lastUnit := lastUnit) (lastNormal := lastNormal) :=
  candidates_distance_le_from (previousSegment := segment) (previousCompleted := completed)
    (previousTime := time) leftSamples rightSamples rfl firstPossible lastPossible

section IndependentSources

variable {otherQuarter : UnitCircuitQuarter} {otherPositive : (0 : Fraction.Rational) < 2}
variable {otherActual : Transport.Quarter site parameter 2 otherQuarter otherPositive}
variable {otherReference : Fraction.Rational} {otherReferenceInside : FixedRootBoxPath.Inside otherReference}
variable {otherSource : Transport.Reading otherActual otherReference otherReferenceInside}
variable {otherAnchor : Parameter.Anchor otherSource.lift} {otherBudgets : Budgets otherAnchor}
variable {otherStart otherFinish : Canonical}
variable {otherSegment : ClearSegment (Paths.polynomial parameter) (sourceBox otherAnchor) otherStart otherFinish}
variable {otherWithin : otherSegment.WithinAmbient} {otherCompleted : Segment otherBudgets otherSegment otherWithin}
variable {otherTime : Fraction.Rational} {otherInside : FixedRootBoxPath.Inside otherTime}
variable {otherReading : Reading otherCompleted otherTime otherInside}

/-- Independent original signed normalized states have a positive sum floor at the same physical point.

Each possible reading stays in its own original source seed's signed square.
The common physical point lies in both retained clear regions, so the
normalized projection bound applies without identifying either root Owner,
process state, anchor or independently prepared factor certificate.
-/
theorem normal_sum_lower (firstSamples : Samples firstReading firstUnit firstNormal)
    (otherSamples : Samples otherReading lastUnit lastNormal)
    (point_eq : segment.pointAt time = otherSegment.pointAt otherTime)
    {firstState : firstReading.values.normalRoot.value.name.process.State}
    {otherState : otherReading.values.normalRoot.value.name.process.State}
    {firstCandidate otherCandidate : Canonical}
    (firstPossible : firstReading.values.normalRoot.value.name.process.Possible firstState firstCandidate)
    (otherPossible : otherReading.values.normalRoot.value.name.process.Possible otherState otherCandidate) :
    (1 / 4096 : Fraction.Rational) * Norm.Basic.normSq (halfGap site parameter) ≤
      Norm.Basic.normSq (firstCandidate + otherCandidate) := by
  have firstRegion := segment.pointAt_contains within time inside
  have otherRegion := otherSegment.pointAt_contains otherWithin otherTime otherInside
  have sharedRegion : (sourceBox otherAnchor).Contains (segment.pointAt time) := point_eq.symm ▸ otherRegion
  exact Clearance.normalized_sum_lower site parameter (Waist.direction quarter first)
    (Waist.direction otherQuarter otherReference) anchor.regular anchor.seed.separation otherAnchor.seed.separation
    (firstSamples.normal_inside firstPossible) (otherSamples.normal_inside otherPossible) firstRegion sharedRegion

end IndependentSources

end Samples

end Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Transport.Spatial.Factors.Segment.Reading
