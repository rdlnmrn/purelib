module
import Purelib.Integration.Cell.Numerical.Continuous.Comparison
import Purelib.Integration.Cell.Numerical.Common.Split
import Purelib.Integration.Cell.Numerical.Continuous.Producer
import Purelib.Integration.Cell.Numerical.Continuous.Operational
import Purelib.Integration.Cell.Numerical.Common.Operational.Observation
import Purelib.Integration.Cell.Numerical.Common.Observation.Independent
import Purelib.Integration.Cell.Numerical.Common.Observation.Independent.History
import Purelib.Integration.Cell.Numerical.Common.Observation.Independent.Cache
import Purelib.Integration.Cell.Numerical.Continuous.Observation
import Purelib.Integration.Cell.Numerical.Continuous.Observation.Continuation
import Purelib.Data.Rat.Bounds.Quarter
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.System.IO

/-! Numerical point states with nonzero uncertainty and independent common partitions. -/

namespace TestPurelib.Integration.Cell.Numerical.Refinement

open Purelib.Approximation
open Purelib.Computation.Query
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Integration
open Purelib.Integration.NumericalFrontier
open Purelib.Integration.NumericalFrontier.Common
open Purelib.Integration.NumericalFrontier.Continuous.Observation
open Purelib.Integration.NumericalFrontier.Common.Observation

/-- A nonnegative point radius bounded by its original initial radius. -/
private abbrev Radius := {radius : Fraction.Rational // 0 ≤ radius ∧ radius ≤ 1}

/-- The rational interval around a point with its retained state radius. -/
private def radiusRange (point : Fraction.Rational) (radius : Radius) : Purelib.Data.Rat.Interval :=
  ⟨point - radius.val, point + radius.val, by
    have signed := Arithmetic.neg_le_self_of_nonnegative radius.property.1
    have shifted := Arithmetic.add_le_add_right_direct signed point
    have first : -radius.val + point = point - radius.val := by ring1
    have second : radius.val + point = point + radius.val := by ring1
    rw [first, second] at shifted
    exact shifted⟩

/-- A retained radius interval contains its original rational center. -/
private theorem radiusRange_contains (point : Fraction.Rational) (radius : Radius) :
    (radiusRange point radius).Contains point := by
  have negative := Arithmetic.neg_le_neg_direct radius.property.1
  rw [neg_zero] at negative
  have lower := Arithmetic.add_le_add_right_direct negative point
  have upper := Arithmetic.add_le_add_right_direct radius.property.1 point
  have first : -radius.val + point = point - radius.val := by ring1
  have second : radius.val + point = point + radius.val := by ring1
  rw [first, Fraction.Field.zero_add] at lower
  rw [Fraction.Field.zero_add, second] at upper
  exact ⟨lower, upper⟩

/-- The actual radius interval has twice the retained radius as its width. -/
private theorem radiusRange_width (point : Fraction.Rational) (radius : Radius) :
    (radiusRange point radius).width = radius.val + radius.val := by
  change (point + radius.val) - (point - radius.val) = radius.val + radius.val
  ring1

/-- A smaller retained radius refines the original point interval. -/
private theorem radiusRange_refines (point : Fraction.Rational) (inner outer : Radius)
    (ordered : inner.val ≤ outer.val) : (radiusRange point inner).Refines (radiusRange point outer) := by
  constructor
  · exact Arithmetic.sub_le_sub_left_direct ordered point
  · exact Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl point) ordered

/-- A point process that retains a nonzero rational radius and narrows it on each request. -/
private def noisy (point : Fraction.Rational) : BoundProcess where
  State := Radius
  bound := radiusRange point
  initial := ⟨1, by decide, by decide⟩
  request := fun state tolerance positive =>
    ⟨min state.val (tolerance / 4),
      Fraction.Order.Basic.le_min state.property.1 (Bounds.Quarter.quarter_pos positive).le,
      (Fraction.Order.Basic.min_le_left _ _).trans state.property.2⟩
  request_refines := by
    intro state tolerance positive
    apply radiusRange_refines
    exact Fraction.Order.Basic.min_le_left _ _
  accurate := by
    intro state tolerance positive
    rw [radiusRange_width]
    have each := Fraction.Order.Basic.min_le_right state.val (tolerance / 4)
    have sum := Arithmetic.add_le_add_direct each each
    rw [Bounds.Quarter.two_quarters] at sum
    exact sum.trans_lt (Fraction.Order.Field.half_lt_self positive)
  refinesInitial := by
    intro state
    apply radiusRange_refines
    exact state.property.2

/-- Each retained numerical point state contains its original rational center. -/
private theorem noisy_contains (point : Fraction.Rational) (state : (noisy point).State) :
    ((noisy point).bound state).Contains point := radiusRange_contains point state

/-- The point family has the original identity function's effective variation. -/
private def modulus : Rational.Uniform.Numerical noisy where
  radius := fun variation => variation
  radius_pos := fun _ positive => positive
  variation := by
    intro variation positive first second _ ordered _ small firstState secondState
    have firstInside := noisy_contains first firstState
    have secondInside := noisy_contains second secondState
    have negative := Arithmetic.neg_le_neg_direct positive.le
    rw [neg_zero] at negative
    have shifted := Arithmetic.add_le_add_right_direct negative first
    have firstLe : first - variation ≤ first := by
      have identity : -variation + first = first - variation := by ring1
      rw [identity, Fraction.Field.zero_add] at shifted
      exact shifted
    have lower := Arithmetic.sub_le_sub_right_direct firstInside.1 variation
    have upper := Arithmetic.add_le_add_right_direct firstInside.2 variation
    have pointBound := Arithmetic.sub_le_iff_le_add_direct.mp small.le
    have identity : variation + first = first + variation := by ring1
    rw [identity] at pointBound
    exact ⟨lower.trans (firstLe.trans (ordered.trans secondInside.2)),
      secondInside.1.trans (pointBound.trans upper)⟩

/-- The finite exact identity source. -/
private def identity (point : Fraction.Rational) : Fraction.Rational := point

/-- The original exact identity source has its direct effective variation. -/
private def identityModulus : Rational.Uniform.Modulus identity where
  radius := fun variation => variation
  radius_pos := fun _ positive => positive
  variation := by
    intro variation positive first second _ ordered _ small
    have negative := Arithmetic.neg_le_neg_direct positive.le
    rw [neg_zero] at negative
    have shifted := Arithmetic.add_le_add_right_direct negative first
    have lower : first - variation ≤ first := by
      have identity : -variation + first = first - variation := by ring1
      rw [identity, Fraction.Field.zero_add] at shifted
      exact shifted
    have upper := Arithmetic.sub_le_iff_le_add_direct.mp small.le
    have identity : variation + first = first + variation := by ring1
    rw [identity] at upper
    exact ⟨lower.trans ordered, upper⟩

/-- The exact identity source represented by the original rational bound processes. -/
private def exactModulus := Rational.Uniform.Numerical.ofExact identityModulus

/-- The two original positive integration requests. -/
private def requestFour : AccuracyRequest := ⟨4, by decide⟩
private def requestTwo : AccuracyRequest := ⟨2, by decide⟩

/-- The two independently computed numerical source frontiers. -/
private def firstResult : NumericalFrontier.Continuous.Result modulus :=
  NumericalFrontier.Continuous.build modulus requestFour
private def secondResult : NumericalFrontier.Continuous.Result modulus :=
  NumericalFrontier.Continuous.build modulus requestTwo

/-- An independent exact point-process construction of the same identity source. -/
private def exactResult : NumericalFrontier.Continuous.Result exactModulus :=
  NumericalFrontier.Continuous.build exactModulus requestTwo

/-- The actual noisy-point bank retained by the first numerical preparation. -/
private def firstBank := firstResult.frontier.cells.map (fun cell => cell.item)

/-- A cache-aware observation of that same numerical preparation. -/
private def samePrepared := firstResult.preparation
private def sameObservation := Continuous.Observation.cachedResultProtocol samePrepared firstBank
private def sameOracle := Continuous.Observation.originalCachedReply samePrepared firstBank

/-- A tighter preparation reads the same point bank and continues matching old states when needed. -/
private def tighterPrepared := secondResult.preparation
private def tighterObservation :=
  Continuous.Observation.cachedResultProtocol tighterPrepared firstBank
private def tighterOracle := Continuous.Observation.originalCachedReply tighterPrepared firstBank

/-- Return the second original interval's point when the first occurrence is requested. -/
private def wrongNumericalReply (entry : Continuous.Observation.Entry tighterPrepared) :
    Continuous.Observation.CachedReply tighterPrepared firstBank :=
  match tighterPrepared.partition.intervals.attach with
  | _ :: second :: _ => Continuous.Observation.originalCachedReply tighterPrepared firstBank second
  | _ => Continuous.Observation.originalCachedReply tighterPrepared firstBank entry

/-- The common point request retains nonzero observation uncertainty. -/
private def pointRequest : AccuracyRequest := ⟨1, by decide⟩

/-- The actual common refinement and its two original point histories. -/
private def common := NumericalFrontier.commonReadings firstResult.frontier secondResult.frontier pointRequest

/-- The actual numerical producer as the original persistent integration process. -/
private def process : IntegrationProcess (NumericalPoint noisy) :=
  (NumericalFrontier.Continuous.producer modulus).integrationProcess

/-- A saved nonempty numerical request history. -/
private def saved : process.State := process.request process.initial requestFour.tolerance requestFour.positive

/-- Continue the saved numerical frontier with a different request. -/
private def later : process.State := process.request saved requestTwo.tolerance requestTwo.positive

/-- A second nonempty request history in the opposite order. -/
private def divergent : process.State :=
  process.request (process.request process.initial requestTwo.tolerance requestTwo.positive)
    requestFour.tolerance requestFour.positive

/-- Exact rational point processes support the same public numerical-history observer. -/
private def exactProcess := (NumericalFrontier.Continuous.producer exactModulus).integrationProcess
private def exactSaved := exactProcess.request exactProcess.initial requestFour.tolerance requestFour.positive

example := Continuation.historyComputation_original
  exactModulus exactSaved requestTwo

example := Continuation.historyComputation_replay
  exactModulus exactSaved requestTwo

/-- The actual common point requests for both saved histories. -/
private def historyCommon := NumericalFrontier.commonReadings later.1 divergent.1 pointRequest

/-- Point states of the original noisy process have executable rational equality. -/
private instance noisyStateDecidableEq (point : Fraction.Rational) : DecidableEq (noisy point).State :=
  inferInstanceAs (DecidableEq Radius)

/-- The complete observed continuation from the original retained noisy frontier and bank. -/
private def observedContinuation :=
  Continuation.computation modulus firstResult.frontier firstBank requestTwo
private def continuationBank := NumericalFrontier.Producer.effectiveBank firstResult.frontier firstBank
private def continuationOracle :=
  Continuation.originalReplyAll tighterPrepared continuationBank requestTwo

example : (observedContinuation.run continuationOracle).value =
    .ok ((NumericalFrontier.Continuous.producer modulus).advanceCached firstBank firstResult.frontier requestTwo) := by
  dsimp only [observedContinuation, continuationOracle, continuationBank, tighterPrepared, secondResult,
    NumericalFrontier.Continuous.build]
  exact Continuation.computation_original modulus firstResult.frontier firstBank
    requestTwo

example : observedContinuation.replayExact (observedContinuation.run continuationOracle).trace =
    .ok (.ok ((NumericalFrontier.Continuous.producer modulus).advanceCached firstBank firstResult.frontier
      requestTwo)) := by
  dsimp only [observedContinuation, continuationOracle, continuationBank, tighterPrepared, secondResult,
    NumericalFrontier.Continuous.build]
  exact Continuation.computation_replay modulus firstResult.frontier firstBank
    requestTwo

/-- Fresh points are requested once and the subsequent common construction reuses those exact states. -/
example : (observedContinuation.run continuationOracle).trace.length = 3 := by decide +kernel

/-- A looser request accepts the saved frontier without any numerical point call. -/
example : let request : AccuracyRequest := ⟨8, by decide⟩
    let prepared := NumericalFrontier.Continuous.Preparation.prepare modulus request
    ((Continuation.computation
      modulus firstResult.frontier firstBank request).run
      (Continuation.originalReplyAll
        prepared continuationBank request)).trace.length = 0 := by
  decide +kernel

/-- A common response carrying a different point bank is rejected at the actual request. -/
private def wrongBankOracle (_ : Continuation.Query tighterPrepared) :
    Continuation.Reply tighterPrepared firstBank requestTwo :=
  .inr ⟨[], Common.Observation.originalReply [] requestTwo
    ⟨⟨0, 1⟩, by exact ⟨by decide, by decide, by decide⟩⟩⟩

example : let query : Common.Observation.Query := ⟨⟨0, 1⟩, by exact ⟨by decide, by decide, by decide⟩⟩
    let handler := Continuation.commonHandler tighterPrepared firstBank
      requestTwo firstBank query
    (match (handler.run wrongBankOracle).value with
    | .error (.bank _ _ _) => true
    | _ => false) = true ∧ (handler.run wrongBankOracle).trace.length = 1 := by
  decide +kernel

/-- The public persistent request observes the actual nonempty numerical history. -/
example : let prepared := NumericalFrontier.Continuous.Preparation.prepare modulus requestTwo
    let bank := NumericalFrontier.Producer.effectiveBank saved.1
      ((NumericalFrontier.Continuous.producer modulus).retainedReadings saved.2)
    ((Continuation.historyComputation modulus saved requestTwo).run
      (Continuation.originalReplyAll prepared bank requestTwo)).value =
        .ok (process.request saved requestTwo.tolerance requestTwo.positive) :=
  Continuation.historyComputation_original modulus saved requestTwo

/-- Direct continuation carries the saved start state into the fresh tighter point request. -/
example : (match (NumericalFrontier.Continuous.producer modulus).advanceCached [] firstResult.frontier requestTwo with
    | .reused _ _ => false
    | .refined _ cached fresh _ _ _ =>
        cached.isEmpty && match fresh.frontier.cells with
        | [] => false
        | cell :: _ => decide (cell.item.previous.val = (1 / 4 : Fraction.Rational))) = true := by
  decide +kernel

/-- A direct satisfied request makes no point calls, including with an empty supplied bank. -/
example : let request : AccuracyRequest := ⟨8, by decide⟩
    let prepared := NumericalFrontier.Continuous.Preparation.prepare modulus request
    let bank := NumericalFrontier.Producer.effectiveBank firstResult.frontier []
    ((Continuation.computation modulus firstResult.frontier [] request).run
      (Continuation.originalReplyAll prepared bank request)).trace.length = 0 := by
  decide +kernel

/-- A point reading continued from its original width-two initial state. -/
private def observed : NumericalPoint noisy :=
  NumericalPoint.observe noisy ⟨0, 1⟩ (1 / 2) (by decide) (by decide) (noisy (1 / 2)).initial pointRequest

/-- The next point request narrows the actual retained nonzero observation. -/
private def tighterRequest : AccuracyRequest := ⟨1 / 2, by decide⟩

/-- A saved point interval narrow enough for an intermediate request. -/
private def narrowObserved : NumericalPoint noisy := observed.refine tighterRequest

/-- A different cell whose start is the original saved point. -/
private def revisitedInterval : Partition.Interval := ⟨1 / 2, 1⟩

/-- The revisited interval is a valid positive-length unit cell. -/
private theorem revisitedValid : revisitedInterval.Valid := ⟨by decide, by decide, by decide⟩

/-- An intermediate request that the later saved point already satisfies. -/
private def intermediateRequest : AccuracyRequest := ⟨1 / 3, by decide⟩

/-- A stricter point request that requires continuing the original saved state. -/
private def veryTightRequest : AccuracyRequest := ⟨1 / 8, by decide⟩

/-- The common refinement of the original noisy and exact point-process families. -/
private def crossCommon := NumericalFrontier.commonReadings firstResult.frontier exactResult.frontier pointRequest

/-- The independent-source observer retains the original two frontiers and ordered common occurrences. -/
private def independentProgram := Independent.computation firstResult.frontier exactResult.frontier pointRequest
private def independentOracle := Independent.originalReply firstResult.frontier exactResult.frontier pointRequest

example : (independentProgram.run independentOracle).value = .ok crossCommon := by
  unfold independentProgram independentOracle crossCommon
  exact Independent.computation_original firstResult.frontier exactResult.frontier pointRequest

example : independentProgram.replayExact (independentProgram.run independentOracle).trace =
    .ok (.ok crossCommon) := by
  unfold independentProgram independentOracle crossCommon
  exact Independent.computation_replay firstResult.frontier exactResult.frontier pointRequest

/-- The first common occurrence reuses the original left parent point. -/
private def firstIndependentIndex : Independent.Index firstResult.frontier exactResult.frontier :=
  ⟨0, by decide +kernel⟩

/-- The second common occurrence requires a point from the original left source. -/
private def secondIndependentIndex : Independent.Index firstResult.frontier exactResult.frontier :=
  ⟨1, by decide +kernel⟩

example : ((Independent.leftRequest firstResult.frontier exactResult.frontier pointRequest
    firstIndependentIndex).run independentOracle).trace.length = 0 := by decide +kernel

example : ((Independent.leftRequest firstResult.frontier exactResult.frontier pointRequest
    secondIndependentIndex).run independentOracle).trace.length = 1 := by decide +kernel

example : (Independent.leftPoint firstResult.frontier exactResult.frontier pointRequest
    secondIndependentIndex).previous.val = (1 : Fraction.Rational) := by decide +kernel

/-- A reply from the other original owner is rejected at the first actual point request. -/
private def wrongIndependentOwner : Independent.Query firstResult.frontier exactResult.frontier →
    Independent.Reply firstResult.frontier exactResult.frontier pointRequest
  | .inl index =>
      .inr ⟨index, ⟨Independent.rightPoint firstResult.frontier exactResult.frontier pointRequest index, rfl⟩⟩
  | .inr index =>
      .inl ⟨index, ⟨Independent.leftPoint firstResult.frontier exactResult.frontier pointRequest index, rfl⟩⟩

example : (match (independentProgram.run wrongIndependentOwner).value with
    | .error (.owner _) => true
    | _ => false) = true ∧ (independentProgram.run wrongIndependentOwner).trace.length = 1 := by decide +kernel

/-- A reply for the first occurrence is invalid at the later requested occurrence. -/
private def wrongIndependentIndex : Independent.Query firstResult.frontier exactResult.frontier →
    Independent.Reply firstResult.frontier exactResult.frontier pointRequest
  | .inl _ => .inl ⟨firstIndependentIndex,
      ⟨Independent.leftPoint firstResult.frontier exactResult.frontier pointRequest firstIndependentIndex, rfl⟩⟩
  | .inr _ => .inr ⟨firstIndependentIndex,
      ⟨Independent.rightPoint firstResult.frontier exactResult.frontier pointRequest firstIndependentIndex, rfl⟩⟩

example : (match (independentProgram.run wrongIndependentIndex).value with
    | .error (.index _ _ _) => true
    | _ => false) = true ∧ (independentProgram.run wrongIndependentIndex).trace.length = 1 := by decide +kernel

/-- Both original noisy frontiers share each cache-selected common point observation. -/
private def sharedCommon :=
  NumericalFrontier.commonReadingsCached firstResult.frontier secondResult.frontier [observed, narrowObserved]
    pointRequest

/-- The original point-equivalence scheduler and coherence contracts for both source families. -/
private def jointEquivalent (point : Fraction.Rational) (_lower : 0 ≤ point) (_upper : point ≤ 1) :
    OperationalEquivalence (noisy point) (BoundProcess.exact point) :=
  OperationalEquivalence.ofAnchoredAt (noisy point) point (noisy_contains point)
private theorem jointLeftCoherent (point : Fraction.Rational) (lower : 0 ≤ point) (upper : point ≤ 1) :
    (noisy point).Coherent := modulus.coherent point lower upper
private theorem jointRightCoherent (point : Fraction.Rational) (_lower : 0 ≤ point) (_upper : point ≤ 1) :
    (BoundProcess.exact point).Coherent := BoundProcess.exact_coherent point

/-- The actual joint point requests produced by the original anchored equivalence. -/
private def crossJoint := NumericalFrontier.requestJointReadings crossCommon tighterRequest
  jointEquivalent jointLeftCoherent jointRightCoherent

/-- Both original point sources are observed before their actual returned common readings are jointly compared. -/
private def combinedProgram := Independent.Joint.computation firstResult.frontier exactResult.frontier
  pointRequest tighterRequest jointEquivalent jointLeftCoherent jointRightCoherent
private def combinedOracle := Independent.Joint.originalReply firstResult.frontier exactResult.frontier
  pointRequest tighterRequest jointEquivalent jointLeftCoherent jointRightCoherent

example : (combinedProgram.run combinedOracle).value = .ok ⟨crossCommon, crossJoint⟩ := by
  unfold combinedProgram combinedOracle crossJoint crossCommon
  exact Independent.Joint.computation_original firstResult.frontier exactResult.frontier pointRequest tighterRequest
    jointEquivalent jointLeftCoherent jointRightCoherent

example : combinedProgram.replayExact (combinedProgram.run combinedOracle).trace =
    .ok (.ok ⟨crossCommon, crossJoint⟩) := by
  unfold combinedProgram combinedOracle crossJoint crossCommon
  exact Independent.Joint.computation_replay firstResult.frontier exactResult.frontier pointRequest tighterRequest
    jointEquivalent jointLeftCoherent jointRightCoherent

/-- Each original common reading receives exactly one joint scheduler request after point acquisition. -/
example : (combinedProgram.run combinedOracle).trace.length =
    (independentProgram.run independentOracle).trace.length + crossCommon.readings.length := by decide +kernel

/-- The returned joint readings pay for the actual two retained numerical answers. -/
example (result : Independent.Joint.Result firstResult.frontier exactResult.frontier pointRequest tighterRequest) :
    Fraction.abs (firstResult.answer - exactResult.answer) ≤
      (integralBound firstResult.frontier.cells).width + (integralBound exactResult.frontier.cells).width +
        (pointRequest.tolerance + pointRequest.tolerance + tighterRequest.tolerance) :=
  result.2.answers_difference_le firstResult.answer exactResult.answer firstResult.answer_contains
    exactResult.answer_contains

/-- A wrong owner in the independent phase stops before any later point or joint request. -/
private def combinedWrongOwner : Independent.Joint.Query firstResult.frontier exactResult.frontier pointRequest →
    Independent.Joint.Reply firstResult.frontier exactResult.frontier pointRequest tighterRequest
      jointEquivalent jointLeftCoherent jointRightCoherent
  | .inl question => .inl (wrongIndependentOwner question)
  | .inr child => combinedOracle (.inr child)

example : (match (combinedProgram.run combinedWrongOwner).value with
    | .error (.point (.owner _)) => true
    | _ => false) = true ∧ (combinedProgram.run combinedWrongOwner).trace.length = 1 := by decide +kernel

/-- An original point reply at a joint request is rejected after all preceding point requests. -/
private def combinedWrongJoint : Independent.Joint.Query firstResult.frontier exactResult.frontier pointRequest →
    Independent.Joint.Reply firstResult.frontier exactResult.frontier pointRequest tighterRequest
      jointEquivalent jointLeftCoherent jointRightCoherent
  | .inl question => .inl (independentOracle question)
  | .inr _ => .inl (independentOracle (.inl firstIndependentIndex))

example : (match (combinedProgram.run combinedWrongJoint).value with
    | .error (.operation (.inr _)) => true
    | _ => false) = true ∧
      (combinedProgram.run combinedWrongJoint).trace.length =
        (independentProgram.run independentOracle).trace.length + 1 := by decide +kernel

/-- Both saved histories are advanced before comparing their actual returned frontiers. -/
private def historyJointProgram := Independent.History.computation modulus exactModulus saved exactSaved
  tighterRequest tighterRequest pointRequest tighterRequest jointEquivalent jointLeftCoherent jointRightCoherent
private def historyJointOracle := Independent.History.originalReply modulus exactModulus saved exactSaved
  tighterRequest tighterRequest pointRequest tighterRequest jointEquivalent jointLeftCoherent jointRightCoherent

example := Independent.History.computation_original modulus exactModulus saved exactSaved
  tighterRequest tighterRequest pointRequest tighterRequest jointEquivalent jointLeftCoherent jointRightCoherent

example := Independent.History.computation_replay modulus exactModulus saved exactSaved
  tighterRequest tighterRequest pointRequest tighterRequest jointEquivalent jointLeftCoherent jointRightCoherent

/-- The complete trace keeps left history, right history, and joint requests in that order. -/
private def historyStages : List Nat := (historyJointProgram.run historyJointOracle).trace.map fun exchange =>
  match exchange.query with
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

example : historyStages.filter (· == 0) ++ historyStages.filter (· == 1) ++ historyStages.filter (· == 2) =
    historyStages ∧ historyStages.contains 0 = true ∧ historyStages.contains 1 = true ∧
      historyStages.contains 2 = true := by decide +kernel

/-- A reply for the right history cannot be substituted for the first left-history request. -/
private def wrongHistoryReply : Continuation.Reply
    (NumericalFrontier.Continuous.Preparation.prepare exactModulus tighterRequest)
    (NumericalFrontier.Producer.effectiveBank exactSaved.1
      ((NumericalFrontier.Continuous.producer exactModulus).retainedReadings exactSaved.2)) tighterRequest :=
  .inr ⟨[], Common.Observation.originalReply [] tighterRequest
    ⟨⟨0, 1⟩, by exact ⟨by decide, by decide, by decide⟩⟩⟩

private def wrongHistoryOracle : Independent.History.Query modulus exactModulus saved exactSaved
    tighterRequest tighterRequest pointRequest → Independent.History.Reply modulus exactModulus saved exactSaved
      tighterRequest tighterRequest pointRequest tighterRequest jointEquivalent jointLeftCoherent jointRightCoherent
  | .inl _ => .inr (.inl wrongHistoryReply)
  | query => historyJointOracle query

example : (match (historyJointProgram.run wrongHistoryOracle).value with
    | .error (.operation _) => true
    | _ => false) = true ∧ (historyJointProgram.run wrongHistoryOracle).trace.length = 1 := by decide +kernel

/-- The numerical comparison observes those exact joint states and interval readbacks. -/
private def jointProgram := Operational.Observation.computation crossCommon tighterRequest
  jointEquivalent jointLeftCoherent jointRightCoherent
private def jointOracle := Operational.Observation.originalReply crossCommon tighterRequest
  jointEquivalent jointLeftCoherent jointRightCoherent

example := Operational.Observation.computation_original crossCommon tighterRequest
  jointEquivalent jointLeftCoherent jointRightCoherent

example := Operational.Observation.computation_replay crossCommon tighterRequest
  jointEquivalent jointLeftCoherent jointRightCoherent

/-- The second original common occurrence supplies a deliberate wrong-index reply. -/
private def wrongJointIndex : Operational.Observation.Query crossCommon :=
  ⟨1, by decide +kernel⟩

private def wrongJointReply (_ : Operational.Observation.Query crossCommon) :=
  jointOracle wrongJointIndex

example : (match (jointProgram.run wrongJointReply).value with
    | .error _ => true
    | .ok _ => false) = true ∧ (jointProgram.run wrongJointReply).trace.length = 1 := by decide +kernel

/-- The actual joint scheduler is requested once for each original common-point occurrence. -/
example : (jointProgram.run jointOracle).trace.length = crossCommon.readings.length := by decide +kernel

example : ((noisy (1 / 2)).bound observed.previous).width = 2 ∧ observed.reading.width = 1 / 2 ∧
    (observed.refine tighterRequest).reading.width = 1 / 4 := by decide +kernel

/-- A repeated preparation reuses its actual point states without issuing point requests. -/
example : (sameObservation.run sameOracle).trace.length = 0 := by decide +kernel

/-- The tighter preparation makes the actual three requests needed on its new mesh. -/
example : (tighterObservation.run tighterOracle).trace.length = 3 := by decide +kernel

example : (tighterObservation.run tighterOracle).value =
    .ok (NumericalFrontier.Continuous.CachedResult.build modulus firstBank requestTwo) := by
  dsimp only [tighterObservation, tighterOracle, tighterPrepared, secondResult, NumericalFrontier.Continuous.build]
  exact Continuous.Observation.cachedResultProtocol_original modulus firstBank requestTwo

example : tighterObservation.replayExact (tighterObservation.run tighterOracle).trace =
    .ok (.ok (NumericalFrontier.Continuous.CachedResult.build modulus firstBank requestTwo)) := by
  dsimp only [tighterObservation, tighterOracle, tighterPrepared, secondResult, NumericalFrontier.Continuous.build]
  exact Continuous.Observation.cachedResultProtocol_replay modulus firstBank requestTwo

/-- A wrong numerical occurrence is reported and stops before any later point request. -/
example : (match (tighterObservation.run wrongNumericalReply).value with
    | .error invalid => decide (invalid.reported.val.start = 1 / 3)
    | .ok _ => false) = true := by decide +kernel

example : (tighterObservation.run wrongNumericalReply).trace.length = 1 := by decide +kernel

example : Purelib.Data.Rat.Interval.Refines (observed.refine tighterRequest).reading observed.reading :=
  observed.refine_reading tighterRequest

example : observed.retag ⟨0, 1⟩ observed.point (by decide) (by decide) pointRequest =
    observed.move ⟨0, 1⟩ observed.point (by decide) (by decide) rfl :=
  observed.retag_reused_at_point ⟨0, 1⟩ (by decide) (by decide) pointRequest (by decide +kernel)

example : observed.retag ⟨0, 1⟩ observed.point (by decide) (by decide) tighterRequest =
    NumericalPoint.observe noisy ⟨0, 1⟩ observed.point (by decide) (by decide) observed.state tighterRequest :=
  observed.retag_refines_at_point_of_not_accurate ⟨0, 1⟩ (by decide) (by decide) tighterRequest (by decide +kernel)

/-- A later sufficient point is selected before refining an earlier wider point at the same tag. -/
example : (NumericalPoint.atStartCached noisy [observed, narrowObserved] revisitedInterval revisitedValid
    intermediateRequest).val.reading.width = 1 / 4 := by decide +kernel

/-- A stricter request supplies the exact saved radius as the new point request's predecessor. -/
example : (NumericalPoint.atStartCached noisy [observed] revisitedInterval revisitedValid
    veryTightRequest).val.previous.val = 1 / 4 := by decide +kernel

/-- Each common child uses one actual point observation for both same-source parents. -/
example (reading : NumericalFrontier.CommonReading firstResult.frontier secondResult.frontier pointRequest)
    (member : reading ∈ sharedCommon.readings) : reading.leftPoint = reading.rightPoint :=
  NumericalFrontier.commonReadingsCached_points_eq firstResult.frontier secondResult.frontier
    [observed, narrowObserved] pointRequest reading member

example : common.refinement.partition.intervals.length = 4 ∧ common.pointBudget = 5 / 48 := by decide +kernel

example : common.pointBudget ≤ pointRequest.tolerance + pointRequest.tolerance :=
  common.pointBudget_le (fun point lower upper => modulus.coherent point lower upper)

example : crossJoint.readings.length = 4 := by decide +kernel

example : crossCommon.pointBudget ≤ pointRequest.tolerance + pointRequest.tolerance + tighterRequest.tolerance :=
  crossJoint.pointBudget_le

example : Fraction.abs (firstResult.answer - exactResult.answer) ≤
    (integralBound firstResult.frontier.cells).width + (integralBound exactResult.frontier.cells).width +
      (pointRequest.tolerance + pointRequest.tolerance + tighterRequest.tolerance) :=
  crossJoint.answers_difference_le firstResult.answer exactResult.answer firstResult.answer_contains
    exactResult.answer_contains

example : Fraction.abs (firstResult.answer - exactResult.answer) ≤
    requestFour.tolerance + requestTwo.tolerance +
      (pointRequest.tolerance + pointRequest.tolerance + tighterRequest.tolerance) :=
  firstResult.answer_difference_le_of_operational exactResult pointRequest tighterRequest
    (fun point _ _ => OperationalEquivalence.ofAnchoredAt (noisy point) point (noisy_contains point))

example : common.intersection.cells.length = 4 := by decide +kernel

example : Purelib.Data.Rat.Interval.Refines (integralBound common.intersection.cells)
    (integralBound firstResult.frontier.cells) := common.intersection_refines_left

example : Purelib.Data.Rat.Interval.Refines (integralBound common.intersection.cells)
    (integralBound secondResult.frontier.cells) := common.intersection_refines_right

example : IntegrationFrontierRefines common.intersection.cells firstResult.frontier.cells :=
  NumericalFrontier.CommonReadings.commonReadings_intersection_refines firstResult.frontier secondResult.frontier
    pointRequest

/-- A satisfied numerical request takes the saved branch and retains the original point states. -/
example : NumericalFrontier.Producer.advance (NumericalFrontier.Continuous.producer modulus)
    firstResult.frontier requestFour = .reused requestFour firstResult.accurate :=
  NumericalFrontier.Producer.advance_reused (NumericalFrontier.Continuous.producer modulus)
    firstResult.frontier requestFour firstResult.accurate

/-- A satisfied numerical request selects reuse for any deferred observation bank. -/
example (readBank : Unit → List (NumericalPoint noisy)) :
    (NumericalFrontier.Continuous.producer modulus).advanceWithBank readBank firstResult.frontier requestFour =
      .reused requestFour firstResult.accurate :=
  (NumericalFrontier.Continuous.producer modulus).advanceWithBank_reused readBank
    firstResult.frontier requestFour firstResult.accurate

/-- The initial numerical history reads the carried frontier's actual point states. -/
example (actual : NumericalFrontier noisy)
    (same : actual = (NumericalFrontier.Continuous.producer modulus).frontier
      (NumericalFrontier.Continuous.producer modulus).controller.origin) :
    (NumericalFrontier.Continuous.producer modulus).retainedReadingsAt actual .initial same =
      actual.cells.map (fun cell => cell.item) := by
  rfl

example : IntegrationFrontierRefines (process.frontier later) (process.frontier saved) :=
  process.request_refines saved requestTwo.tolerance requestTwo.positive

example : (integralBound (process.frontier later)).width < requestTwo.tolerance :=
  process.request_width_lt saved requestTwo.tolerance requestTwo.positive

example : Fraction.abs ((integralBound later.1.cells).midpoint - (integralBound divergent.1.cells).midpoint) ≤
    (integralBound later.1.cells).width + (integralBound divergent.1.cells).width + historyCommon.pointBudget :=
  historyCommon.answers_difference_le _ _ (integralBound later.1.cells).midpoint_contains
    (integralBound divergent.1.cells).midpoint_contains

example : Fraction.abs (firstResult.answer - secondResult.answer) ≤
    (integralBound firstResult.frontier.cells).width + (integralBound secondResult.frontier.cells).width +
      common.pointBudget :=
  common.answers_difference_le firstResult.answer secondResult.answer firstResult.answer_contains
    secondResult.answer_contains

example : Fraction.abs (firstResult.answer - secondResult.answer) ≤
    requestFour.tolerance + requestTwo.tolerance + (pointRequest.tolerance + pointRequest.tolerance) :=
  firstResult.answer_difference_le secondResult pointRequest

/-- Compare every non-proof common-reading field in small groups with the original owners and point caches. -/
private def sameCommon {firstLeft secondLeft : NumericalFrontier noisy}
    {firstRight secondRight : NumericalFrontier (fun point => BoundProcess.exact (identity point))}
    {firstRequest secondRequest : AccuracyRequest}
    (first : List (NumericalFrontier.CommonReading firstLeft firstRight firstRequest))
    (second : List (NumericalFrontier.CommonReading secondLeft secondRight secondRequest)) : Bool :=
  decide (first.map (fun reading => (reading.entry.child, reading.entry.leftOwner.index,
    reading.entry.leftOwner.parent, reading.entry.rightOwner.index, reading.entry.rightOwner.parent, reading.tag)) =
    second.map (fun reading => (reading.entry.child, reading.entry.leftOwner.index,
      reading.entry.leftOwner.parent, reading.entry.rightOwner.index, reading.entry.rightOwner.parent, reading.tag))) &&
  decide (first.map (fun reading => (reading.leftCell.val.item, reading.leftCell.val.weight,
    reading.leftCell.val.lower, reading.leftCell.val.upper)) = second.map (fun reading =>
      (reading.leftCell.val.item, reading.leftCell.val.weight,
        reading.leftCell.val.lower, reading.leftCell.val.upper))) &&
  decide (first.map (fun reading => (reading.rightCell.val.item, reading.rightCell.val.weight,
    reading.rightCell.val.lower, reading.rightCell.val.upper)) = second.map (fun reading =>
      (reading.rightCell.val.item, reading.rightCell.val.weight,
        reading.rightCell.val.lower, reading.rightCell.val.upper))) &&
  decide (first.map (fun reading => (reading.leftPoint, reading.leftOrigin)) =
    second.map (fun reading => (reading.leftPoint, reading.leftOrigin))) &&
  decide (first.map (fun reading => (reading.rightPoint, reading.rightOrigin)) =
    second.map (fun reading => (reading.rightPoint, reading.rightOrigin)))

/-- Compare complete common data, actual source states and both joint interval readbacks. -/
private def sameJoint {firstLeft secondLeft : NumericalFrontier noisy}
    {firstRight secondRight : NumericalFrontier (fun point => BoundProcess.exact (identity point))}
    {firstRequest secondRequest firstBudget secondBudget : AccuracyRequest}
    (first : List (NumericalFrontier.JointReading firstLeft firstRight firstRequest firstBudget))
    (second : List (NumericalFrontier.JointReading secondLeft secondRight secondRequest secondBudget)) : Bool :=
  sameCommon (first.map (fun joint => joint.reading)) (second.map (fun joint => joint.reading)) &&
  decide (first.map (fun joint => ((show Radius from joint.equivalent.leftState joint.state),
      (show Unit from joint.equivalent.rightState joint.state),
      joint.leftBound.lower, joint.leftBound.upper, joint.rightBound.lower, joint.rightBound.upper)) =
    second.map (fun joint => ((show Radius from joint.equivalent.leftState joint.state),
      (show Unit from joint.equivalent.rightState joint.state),
      joint.leftBound.lower, joint.leftBound.upper, joint.rightBound.lower, joint.rightBound.upper)))

/-- Read the actual returned scheduler state through its checked original-state-type equality.

The cast transports the supplied cached state; it does not rerun the scheduler
or reconstruct its expected state from the equality certificate. -/
private def selectedState {left : NumericalFrontier noisy}
    {right : NumericalFrontier (fun point => BoundProcess.exact (identity point))}
    {request budget : AccuracyRequest} (child : Independent.Tagged left right request)
    (selected : Independent.Joint.Selected left right request budget
      jointEquivalent jointLeftCoherent jointRightCoherent child) : Radius :=
  cast (congrArg (fun result : NumericalFrontier.JointReading left right request budget =>
    result.equivalent.State) selected.property) selected.val.state

/-- Transport the actual returned indexed scheduler state to its original concrete state type. -/
private def indexedState (index : Operational.Observation.Query crossCommon)
    (selected : Operational.Observation.Selected crossCommon tighterRequest
      jointEquivalent jointLeftCoherent jointRightCoherent index) : Radius :=
  cast (congrArg (fun result : NumericalFrontier.JointReading firstResult.frontier exactResult.frontier
    pointRequest tighterRequest => result.equivalent.State) selected.property) selected.val.state

/-- Exercise indexed joint execution with complete returned states, occurrence order, replay and typed stopping. -/
private def checkIndexedJoint : IO Unit := do
  let indices := Purelib.Data.List.indices crossCommon.readings
  let direct := jointProgram.run jointOracle
  unless decide (direct.trace.map (fun exchange => exchange.query) = indices) &&
      direct.trace.length == crossCommon.readings.length do
    throw (IO.userError "indexed joint execution changed its original occurrence order or request count")
  match direct.value, jointProgram.replayExact direct.trace with
  | .ok actual, .ok (.ok replayed) =>
      unless sameJoint actual.readings crossJoint.readings && sameJoint replayed.readings actual.readings do
        throw (IO.userError "indexed joint execution or replay changed complete returned common and joint data")
  | _, _ => throw (IO.userError "indexed joint execution or replay failed on original replies")
  for exchange in direct.trace do
    let expected := Operational.Observation.joint crossCommon tighterRequest
      jointEquivalent jointLeftCoherent jointRightCoherent exchange.reply.index
    let expectedState : Radius := expected.state
    unless decide (exchange.query = exchange.reply.index) &&
        decide (indexedState exchange.reply.index exchange.reply.result = expectedState) &&
        sameJoint [exchange.reply.result.val] [expected] do
      throw (IO.userError "indexed joint trace lost its original occurrence, actual scheduler state or readbacks")
  let empty := (Operational.Observation.batch crossCommon tighterRequest
    jointEquivalent jointLeftCoherent jointRightCoherent []).run wrongJointReply
  match empty.value with
  | .ok actual =>
      unless actual.val.isEmpty && empty.trace.isEmpty do
        throw (IO.userError "an empty indexed joint batch retained a result or issued a request")
  | .error _ => throw (IO.userError "an empty indexed joint batch evaluated an invalid reply")
  match indices with
  | first :: second :: _ =>
      unless decide (first ≠ second) do
        throw (IO.userError "indexed joint fixture lacks distinct original occurrences")
      let repeated := [second, first, second]
      let repeatedExecution := (Operational.Observation.batch crossCommon tighterRequest
        jointEquivalent jointLeftCoherent jointRightCoherent repeated).run jointOracle
      match repeatedExecution.value with
      | .ok actual =>
          unless decide (repeatedExecution.trace.map (fun exchange => exchange.query) = repeated) &&
              sameJoint actual.val (repeated.map (Operational.Observation.joint crossCommon tighterRequest
                jointEquivalent jointLeftCoherent jointRightCoherent)) do
            throw (IO.userError "indexed joint batch changed repeated occurrence order or actual returned results")
      | .error _ => throw (IO.userError "indexed joint batch rejected repeated original occurrences")
      let firstFailure := jointProgram.run wrongJointReply
      match firstFailure.value, firstFailure.trace with
      | .error invalid, [exchange] =>
          unless decide (invalid.requested = first) && decide (invalid.reported = wrongJointIndex) &&
              decide (exchange.query = first) && decide (exchange.reply.index = wrongJointIndex) do
            throw (IO.userError "first wrong-index failure lost its original requested or reported occurrence")
      | _, _ => throw (IO.userError "indexed joint execution did not stop on the first wrong occurrence")
      let lateFailure := jointProgram.run (fun index => if index = second then jointOracle first else jointOracle index)
      match lateFailure.value, jointProgram.replayExact lateFailure.trace with
      | .error invalid, .ok (.error replayed) =>
          unless decide (invalid.requested = second) && decide (invalid.reported = first) &&
              decide (replayed.requested = invalid.requested) && decide (replayed.reported = invalid.reported) &&
              decide (lateFailure.trace.map (fun exchange => exchange.query) = [first, second]) &&
              decide (lateFailure.trace.map (fun exchange => exchange.reply.index) = [first, first]) do
            throw (IO.userError "later wrong-index stopping or replay changed the completed prefix or actual replies")
      | _, _ => throw (IO.userError "later wrong occurrence did not retain its typed failure and replay")
  | _ => throw (IO.userError "indexed joint fixture lacks two original occurrences")

/-- Exercise finite independent, joint and bank-cached execution with retained complete data and both traces. -/
private def checkIndependent : IO Unit := do
  let acquired := independentProgram.run independentOracle
  match acquired.value, independentProgram.replayExact acquired.trace with
  | .ok actual, .ok (.ok replayed) =>
      unless sameCommon actual.readings crossCommon.readings &&
          sameCommon replayed.readings actual.readings do
        throw (IO.userError "independent point acquisition or replay changed its complete returned common data")
  | _, _ => throw (IO.userError "finite independent point acquisition failed")
  let reused := (Independent.leftRequest firstResult.frontier exactResult.frontier pointRequest
    firstIndependentIndex).run wrongIndependentOwner
  match reused.value with
  | .ok point =>
      unless reused.trace.isEmpty && decide (point.val = Independent.leftPoint firstResult.frontier
          exactResult.frontier pointRequest firstIndependentIndex) do
        throw (IO.userError "adequate independent parent point changed state or issued a request")
  | .error _ => throw (IO.userError "adequate independent parent point consumed an invalid reply")
  let direct := combinedProgram.run combinedOracle
  let checkResult := fun actual : Independent.Joint.Result firstResult.frontier exactResult.frontier
      pointRequest tighterRequest =>
    sameCommon actual.1.readings crossCommon.readings &&
    sameJoint actual.2.readings crossJoint.readings
  match direct.value, combinedProgram.replayExact direct.trace with
  | .ok actual, .ok (.ok replayed) =>
      unless checkResult actual && checkResult replayed &&
          direct.trace.length == acquired.trace.length + crossCommon.readings.length do
        throw (IO.userError "joint comparison changed complete results, selected states, readbacks or request budget")
  | _, _ => throw (IO.userError "finite joint comparison or replay failed")
  for exchange in direct.trace do
    match exchange.query, exchange.reply with
    | .inl (.inl index), .inl (.inl reply) =>
        unless decide (reply.index = index) && decide (reply.point.val =
            Independent.leftPoint firstResult.frontier exactResult.frontier pointRequest index) do
          throw (IO.userError "joint trace lost its actual left point reply or original occurrence")
    | .inl (.inr index), .inl (.inr reply) =>
        unless decide (reply.index = index) && decide (reply.point.val =
            Independent.rightPoint firstResult.frontier exactResult.frontier pointRequest index) do
          throw (IO.userError "joint trace lost its actual right point reply or original occurrence")
    | .inr child, .inr reply =>
        let expected := NumericalFrontier.jointForReading tighterRequest
          jointEquivalent jointLeftCoherent jointRightCoherent reply.child.2.val
        let expectedState : Radius := expected.state
        unless decide (reply.child = child) && decide (selectedState reply.child reply.result = expectedState) &&
            sameJoint [reply.result.val] [expected] do
          throw (IO.userError "joint trace lost its original child, actual cached scheduler state or readbacks")
    | _, _ => throw (IO.userError "joint trace changed the displayed operation or original source owner")
  let forward := fun question : Independent.Joint.Query firstResult.frontier exactResult.frontier pointRequest =>
    (Protocol.query question : Protocol
      (Independent.Joint.Query firstResult.frontier exactResult.frontier pointRequest)
      (Sum Nat (Independent.Joint.Reply firstResult.frontier exactResult.frontier pointRequest tighterRequest
        jointEquivalent jointLeftCoherent jointRightCoherent)) _).map fun reply => match reply with
      | .inl error => Except.error error
      | .inr value => .ok value
  let recorded := Independent.Joint.computationWith firstResult.frontier exactResult.frontier pointRequest
    tighterRequest jointEquivalent jointLeftCoherent jointRightCoherent forward
  let observed := recorded.run (fun question => .inr (combinedOracle question))
  match observed.value with
  | .ok inner =>
      match inner.value with
      | .ok result =>
          unless checkResult result &&
              decide (inner.trace.map (fun exchange => exchange.query) =
                direct.trace.map (fun exchange => exchange.query)) &&
              decide (observed.trace.map (fun exchange => exchange.query) =
                direct.trace.map (fun exchange => exchange.query)) do
            throw (IO.userError "recorded joint comparison changed its complete result or either ordered trace")
      | .error _ => throw (IO.userError "recorded joint comparison rejected the original replies")
  | .error _ => throw (IO.userError "recorded joint comparison failed forwarding original replies")
  let invalidOwner := combinedProgram.run combinedWrongOwner
  match invalidOwner.value, invalidOwner.trace with
  | .error (.point (.owner _)), [_] => pure ()
  | _, _ => throw (IO.userError "independent joint comparison did not stop at the first wrong source owner")
  let invalidJoint := recorded.run (fun question => .inr (combinedWrongJoint question))
  let pointPrefix := direct.trace.take (acquired.trace.length + 1) |>.map (fun exchange => exchange.query)
  match invalidJoint.value with
  | .ok inner =>
      match inner.value with
      | .error (.operation (.inr _)) =>
          unless decide (inner.trace.map (fun exchange => exchange.query) = pointPrefix) &&
              decide (invalidJoint.trace.map (fun exchange => exchange.query) = pointPrefix) do
            throw (IO.userError "a joint-stage domain failure lost its completed point-acquisition prefix")
      | _ => throw (IO.userError "wrong joint operation did not retain its typed domain failure")
  | .error _ => throw (IO.userError "wrong joint operation became a forwarding failure")
  let schedulerQueries := direct.trace.filterMap fun exchange => match exchange.query with
    | .inl _ => none
    | .inr child => some child
  match schedulerQueries with
  | first :: second :: _ =>
      unless decide (first ≠ second) do
        throw (IO.userError "joint fixture lacks distinct original scheduler occurrences")
      let wrongChild := recorded.run (fun question => .inr (match question with
        | .inl _ => combinedOracle question
        | .inr _ => combinedOracle (.inr second)))
      match wrongChild.value with
      | .ok inner =>
          match inner.value with
          | .error (.joint requested reported _) =>
              unless decide (requested = first) && decide (reported = second) &&
                  decide (inner.trace.map (fun exchange => exchange.query) = pointPrefix) &&
                  decide (wrongChild.trace.map (fun exchange => exchange.query) = pointPrefix) do
                throw (IO.userError "wrong scheduler child lost its actual owners or preceding point exchanges")
          | _ => throw (IO.userError "wrong scheduler occurrence did not return its typed joint failure")
      | .error _ => throw (IO.userError "wrong scheduler occurrence became a transport failure")
  | _ => throw (IO.userError "joint fixture lacks two actual scheduler requests")
  let overlaid := combinedProgram.run (Boundary.Trace.overlay direct.trace combinedWrongOwner)
  match overlaid.value with
  | .ok result =>
      unless checkResult result && decide (overlaid.trace.map (fun exchange => exchange.query) =
          direct.trace.map (fun exchange => exchange.query)) do
        throw (IO.userError "off-trace replies changed the retained joint comparison or its ordered requests")
  | .error _ => throw (IO.userError "joint overlay rejected its actual original replies")
  let transport := recorded.run (fun question => match question with
    | .inl _ => .inr (combinedOracle question)
    | .inr _ => .inl 17)
  match transport.value with
  | .error 17 =>
      unless decide (transport.trace.map (fun exchange => exchange.query) = pointPrefix) do
        throw (IO.userError "joint forwarding failure lost its completed physical point-query prefix")
  | _ => throw (IO.userError "joint forwarding failure did not stop at the original requested scheduler")
  let left := firstResult.frontier
  let right := exactResult.frontier
  let rightBank := right.cells.map (fun cell => cell.item)
  let actualLeft := Independent.Cache.leftAvailable left firstBank
  let actualRight := Independent.Cache.rightAvailable right rightBank
  let cacheOracle := Independent.Cache.originalReply left right actualLeft actualRight pointRequest
  let cached := Independent.Cache.computation left right firstBank rightBank pointRequest
  let cacheExecution := cached.run cacheOracle
  let expectedCached := Common.Cache.commonReadings left right actualLeft actualRight pointRequest
  match cacheExecution.value, cached.replayExact cacheExecution.trace with
  | .ok common, .ok (.ok replayed) =>
      unless sameCommon common.readings expectedCached.readings &&
          sameCommon replayed.readings common.readings do
        throw (IO.userError "finite two-bank execution or replay changed complete selected point data")
      let savedLeft := common.readings.map (fun reading => reading.leftPoint) ++ firstBank
      let savedRight := common.readings.map (fun reading => reading.rightPoint) ++ rightBank
      let reused := Independent.Cache.computation left right savedLeft savedRight pointRequest
      let reuseOracle := Independent.Cache.originalReply left right
        (Independent.Cache.leftAvailable left savedLeft) (Independent.Cache.rightAvailable right savedRight)
          pointRequest
      let reuseExecution := reused.run reuseOracle
      match reuseExecution.value with
      | .ok actual =>
          unless reuseExecution.trace.isEmpty && sameCommon actual.readings
              (Common.Cache.commonReadings left right
                (Independent.Cache.leftAvailable left savedLeft) (Independent.Cache.rightAvailable right savedRight)
                  pointRequest).readings do
            throw (IO.userError "returned common points were not reused through their actual retained banks")
      | .error _ => throw (IO.userError "returned common point banks failed during no-call reuse")
  | _, _ => throw (IO.userError "finite two-bank common acquisition or replay failed")
  let wrongCache := fun question : Independent.Query left right =>
    cacheOracle (match question with | .inl index => .inr index | .inr index => .inl index)
  let invalidCache := cached.run wrongCache
  match invalidCache.value with
  | .error invalid =>
      unless decide (invalid.leftBank = invalid.leftAdded ++ firstBank) &&
          decide (invalid.rightBank = invalid.rightAdded ++ rightBank) &&
          sameCommon invalid.completed (expectedCached.readings.take invalid.failed.val) do
        throw (IO.userError "failed cached acquisition lost the original banks or completed original children")
  | .ok _ => throw (IO.userError "cached owner-failure fixture made no invalid request")
  let progress := Independent.Cache.computationWithPairProgress left right actualLeft actualRight pointRequest
    firstBank rightBank (Independent.Cache.pair left right actualLeft actualRight pointRequest firstBank rightBank)
  match (progress.run wrongCache).value with
  | .error stopped =>
      unless decide (stopped.before ++ stopped.failed :: stopped.after =
          Purelib.Data.List.indices (Independent.occurrences left right)) &&
          sameCommon stopped.completed.val (expectedCached.readings.take stopped.failed.val) &&
          decide (stopped.reason.leftBank = stopped.reason.leftAdded ++ firstBank) &&
          decide (stopped.reason.rightBank = stopped.reason.rightAdded ++ rightBank) do
        throw (IO.userError "cached progress did not preserve its certified prefix, failed index, suffix and banks")
  | .ok _ => throw (IO.userError "cached progress owner-failure fixture unexpectedly completed")

/-- Check actual finite cache hits, complete selected cells, replay and wrong-entry stopping. -/
public def run : IO Unit := do
  checkIndexedJoint
  checkIndependent
  let cellData := fun cell : IntegrationCell (NumericalPoint noisy) =>
    (cell.item, cell.weight, cell.lower, cell.upper)
  let checkResult := fun (actual expected : Continuous.CachedResult modulus) =>
    decide (actual.cached = expected.cached) &&
    decide (actual.preparation.request = expected.preparation.request) &&
    decide (actual.preparation.pointRequest = expected.preparation.pointRequest) &&
    actual.preparation.variation == expected.preparation.variation &&
    actual.preparation.mesh == expected.preparation.mesh &&
    decide (actual.preparation.partition.intervals = expected.preparation.partition.intervals) &&
    decide (actual.frontier.cells.map cellData = expected.frontier.cells.map cellData)
  let reused := sameObservation.run sameOracle
  unless reused.trace.isEmpty do
    throw (IO.userError "adequate numerical cache repeated a point request")
  match reused.value with
  | .ok result =>
      unless checkResult result (Continuous.CachedResult.build modulus firstBank requestFour) do
        throw (IO.userError "numerical cache hit changed its complete returned result")
  | .error _ => throw (IO.userError "numerical cache hit failed")
  let execution := tighterObservation.run tighterOracle
  let entries : List (Continuous.Observation.Entry tighterPrepared) := tighterPrepared.partition.intervals.attach
  let TraceData := List (Continuous.Observation.Entry tighterPrepared ×
    Continuous.Observation.Entry tighterPrepared × NumericalPoint noisy)
  let traceData (trace : Basic.Trace
      (Continuous.Observation.Entry tighterPrepared) (Continuous.Observation.CachedReply tighterPrepared firstBank)) :
      TraceData := trace.map (fun exchange => (exchange.query, exchange.reply.entry, exchange.reply.point.val))
  let expectedTrace : TraceData := entries.map (fun entry => (entry, entry, (tighterOracle entry).point.val))
  unless execution.trace.length == 3 && decide (traceData execution.trace = expectedTrace) do
    throw (IO.userError "numerical cache miss changed ordered occurrences or complete point replies")
  let expected := Continuous.CachedResult.build modulus firstBank requestTwo
  match execution.value, tighterObservation.replayExact execution.trace with
  | .ok actual, .ok (.ok replayed) =>
      unless checkResult actual expected && checkResult replayed actual do
        throw (IO.userError "numerical cache execution or replay changed its complete returned result")
  | _, _ => throw (IO.userError "numerical cache execution or replay failed")
  let overlaid := tighterObservation.run
    (Boundary.Trace.overlay execution.trace wrongNumericalReply)
  match overlaid.value, execution.value with
  | .ok actual, .ok original =>
      unless checkResult actual original && decide (traceData overlaid.trace = traceData execution.trace) do
        throw (IO.userError "numerical cache overlay changed its complete execution")
  | _, _ => throw (IO.userError "numerical cache overlay rejected original replies")
  let invalid := tighterObservation.run wrongNumericalReply
  match invalid.value, invalid.trace, entries with
  | .error reason, [exchange], first :: second :: _ =>
      unless decide (reason.requested = first) && decide (reason.reported = second) &&
          decide (exchange.query = first) && decide (exchange.reply.entry = second) &&
          decide (exchange.reply.point.val = (wrongNumericalReply first).point.val) do
        throw (IO.userError "wrong numerical entry lost its original owners or complete reply")
  | _, _, _ => throw (IO.userError "wrong numerical entry did not stop after its first exchange")

  let continuation := observedContinuation.run continuationOracle
  unless continuation.trace.length == 3 do
    throw (IO.userError "finite continuation changed its ordered fresh-point requests")
  let checkState := fun (actual expected : process.State) =>
    decide (actual.1.cells.map cellData = expected.1.cells.map cellData) &&
    decide ((Continuous.producer modulus).retainedReadings actual.2 =
      (Continuous.producer modulus).retainedReadings expected.2)
  let historyPrepared := Continuous.Preparation.prepare modulus tighterRequest
  let history := Continuation.certifiedHistoryComputation modulus saved tighterRequest
  let bank := NumericalFrontier.Producer.effectiveBank saved.1
    ((Continuous.producer modulus).retainedReadings saved.2)
  let innerOracle := Continuation.originalReplyAll historyPrepared bank tighterRequest
  let forward := fun question : Continuation.Query historyPrepared =>
    (Protocol.query question :
      Protocol (Continuation.Query historyPrepared)
        (Sum Nat (Continuation.Reply historyPrepared bank tighterRequest))
        (Sum Nat (Continuation.Reply historyPrepared bank tighterRequest))).map fun reply => match reply with
      | .inl error => Except.error error
      | .inr value => .ok value
  let recording := Continuation.certifiedHistoryComputationWith modulus saved tighterRequest forward
  let direct := history.run innerOracle
  let observed := recording.run (fun question => .inr (innerOracle question))
  match direct.value, observed.value with
  | .ok expected, .ok inner =>
      match inner.value with
      | .ok actual =>
          unless checkState actual.val expected.val &&
              decide (inner.trace.map (fun exchange => exchange.query) =
                direct.trace.map (fun exchange => exchange.query)) &&
              decide (observed.trace.map (fun exchange => exchange.query) =
                direct.trace.map (fun exchange => exchange.query)) do
            throw (IO.userError "recorded numerical history changed actual states or either ordered trace")
      | .error _ => throw (IO.userError "recorded numerical history rejected original replies")
  | _, _ => throw (IO.userError "finite numerical history forwarding failed")
  match history.replayExact direct.trace with
  | .ok (.ok replayed) =>
      unless checkState replayed.val (process.request saved tighterRequest.tolerance tighterRequest.positive) do
        throw (IO.userError "finite numerical history replay changed the retained state or bank")
  | _ => throw (IO.userError "finite numerical history replay failed")
  let wrongOperation := fun question : Continuation.Query historyPrepared =>
    match question with
    | .inl _ => (Sum.inr ⟨[], Common.Observation.originalReply [] tighterRequest
        ⟨⟨0, 1⟩, by exact ⟨by decide, by decide, by decide⟩⟩⟩ :
          Continuation.Reply historyPrepared bank tighterRequest)
    | .inr _ => match historyPrepared.partition.intervals.attach with
        | entry :: _ => .inl (Continuous.Observation.originalCachedReply historyPrepared bank entry)
        | [] => .inr ⟨[], Common.Observation.originalReply [] tighterRequest
            ⟨⟨0, 1⟩, by exact ⟨by decide, by decide, by decide⟩⟩⟩
  let rejected := recording.run (fun question => .inr (wrongOperation question))
  match rejected.value with
  | .ok inner =>
      match inner.value, inner.trace, rejected.trace with
      | .error (.operation requested), [inside], [outside] =>
          unless decide (requested = inside.query) && decide (inside.query = outside.query) do
            throw (IO.userError "wrong-operation failure lost its original requested occurrence")
      | _, _, _ => throw (IO.userError "domain failure lost its inner trace or continued requesting points")
  | .error _ => throw (IO.userError "domain failure became a forwarding error")
  match direct.trace with
  | first :: second :: _ =>
      unless decide (first.query ≠ second.query) do
        throw (IO.userError "numerical history fixture lacks two distinct initial requests")
      let stopped := recording.run (fun question => .inr
        (if question = second.query then wrongOperation question else innerOracle question))
      match stopped.value with
      | .ok inner =>
          match inner.value with
          | .error (.operation requested) =>
              unless decide (requested = second.query) &&
                  decide (inner.trace.map (fun exchange => exchange.query) = [first.query, second.query]) &&
                  decide (stopped.trace.map (fun exchange => exchange.query) = [first.query, second.query]) do
                throw (IO.userError "a later domain failure lost the earlier inner or outer exchange")
          | _ => throw (IO.userError "the second numerical query did not return its typed domain failure")
      | .error _ => throw (IO.userError "a later domain failure became a forwarding error")
  | _ => throw (IO.userError "numerical history fixture lacks a nonempty refinement prefix")
  let transport := recording.run (fun _ => .inl 17)
  match transport.value, transport.trace with
  | .error 17, [_] => pure ()
  | _, _ => throw (IO.userError "forwarding failure did not stop at its actual first exchange")
  let loose : AccuracyRequest := ⟨8, by decide⟩
  let reusedHistory := Continuation.certifiedHistoryComputationWith modulus saved loose
    (fun question => (Protocol.query question).map
      (fun (_ : Unit) => (Except.error 17 : Except Nat
        (Continuation.Reply (Continuous.Preparation.prepare modulus loose)
          (NumericalFrontier.Producer.effectiveBank saved.1
            ((Continuous.producer modulus).retainedReadings saved.2)) loose))))
  let noCalls := reusedHistory.run (fun _ => ())
  match noCalls.value with
  | .ok inner =>
      match inner.value with
      | .ok actual =>
          unless inner.trace.isEmpty && noCalls.trace.isEmpty &&
              checkState actual.val (process.request saved loose.tolerance loose.positive) do
            throw (IO.userError "satisfied numerical history changed its retained state or evaluated forwarding")
      | .error _ => throw (IO.userError "satisfied numerical history returned a domain failure")
  | .error _ => throw (IO.userError "satisfied numerical history forwarded a point request")
  let query : Common.Observation.Query :=
    ⟨⟨0, 1⟩, by exact ⟨by decide, by decide, by decide⟩⟩
  let wrongBank := (Continuation.commonHandler tighterPrepared firstBank requestTwo firstBank query).run
    wrongBankOracle
  match wrongBank.value, wrongBank.trace with
  | .error (.bank requested reported _), [_] =>
      unless decide (requested = firstBank) && reported.isEmpty do
        throw (IO.userError "common-point bank failure lost the original banks")
  | _, _ => throw (IO.userError "wrong common-point bank did not produce a typed one-exchange failure")

  let joined := historyJointProgram.run historyJointOracle
  let stages : List Nat := joined.trace.map fun exchange => match exchange.query with
    | .inl _ => 0
    | .inr (.inl _) => 1
    | .inr (.inr _) => 2
  unless decide (stages.filter (· == 0) ++ stages.filter (· == 1) ++ stages.filter (· == 2) = stages) &&
      stages.contains 0 && stages.contains 1 && stages.contains 2 do
    throw (IO.userError "history comparison interleaved or omitted left, right or joint requests")
  match joined.value, historyJointProgram.replayExact joined.trace with
  | .ok actual, .ok (.ok replayed) =>
      let expectedLeft := process.request saved tighterRequest.tolerance tighterRequest.positive
      let expectedRight := exactProcess.request exactSaved tighterRequest.tolerance tighterRequest.positive
      let exactCellData := fun cell : IntegrationCell (NumericalPoint
          (fun point => BoundProcess.exact (identity point))) =>
        (cell.item, cell.weight, cell.lower, cell.upper)
      let checkRight := fun (state : exactProcess.State) =>
        decide (state.1.cells.map exactCellData = expectedRight.1.cells.map exactCellData) &&
        decide ((Continuous.producer exactModulus).retainedReadings state.2 =
          (Continuous.producer exactModulus).retainedReadings expectedRight.2)
      let expectedCommon := NumericalFrontier.commonReadings expectedLeft.1 expectedRight.1 pointRequest
      let expectedJoint := NumericalFrontier.requestJointReadings expectedCommon tighterRequest
        jointEquivalent jointLeftCoherent jointRightCoherent
      unless checkState actual.left.val expectedLeft && checkState replayed.left.val expectedLeft &&
          checkRight actual.right.val && checkRight replayed.right.val &&
          sameCommon actual.result.1.readings expectedCommon.readings &&
          sameJoint actual.result.2.readings expectedJoint.readings &&
          sameCommon replayed.result.1.readings expectedCommon.readings &&
          sameJoint replayed.result.2.readings expectedJoint.readings do
        throw (IO.userError "history comparison changed a returned history, bank, common point or joint result")
  | _, _ => throw (IO.userError "history comparison failed on its actual retained owners")
  let wrongHistory := historyJointProgram.run wrongHistoryOracle
  match wrongHistory.value, wrongHistory.trace with
  | .error (.operation _), [_] => pure ()
  | _, _ => throw (IO.userError "history comparison accepted a reply for the other saved history")

end TestPurelib.Integration.Cell.Numerical.Refinement
