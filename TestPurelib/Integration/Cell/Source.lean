module
import Purelib.Integration.Cell.Source
import Purelib.Integration.Cell.CCL
import Purelib.Approximation.Gaussian.Name.Coherent.CCL.Cursor.Request
import Purelib.Integration.Cell.Source.Refinement
import Purelib.Integration.Cell.Source.Comparison
import Purelib.Integration.Cell.Source.Comparison.Weights
import Purelib.Integration.Cell.Source.Comparison.Observation
import Purelib.Integration.Cell.Source.Comparison.Observation.Cache
import Purelib.Integration.Cell.Source.Comparison.Intersection
import Purelib.Integration.Cell.Source.Continuous
import Purelib.Integration.Cell.Source.Continuous.Comparison
import Purelib.Integration.Cell.Source.Continuous.Producer
import Purelib.Integration.Cell.Source.Continuous.Observation
import Purelib.Integration.Cell.Source.Continuous.Observation.Continuation
import Purelib.Integration.Partition.Uniform.Grid
import Purelib.Data.List.Membership
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
import Init.System.IO
import Init.System.IOError

/-! Exact rational readings over independently partitioned unit intervals. -/

namespace TestPurelib.Integration.Cell.Source

open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Computation.Query
open Purelib.Integration
open Purelib.Integration.SourceFrontier
open Purelib.Integration.Partition
open Purelib.Approximation
open Purelib.Integration.SourceFrontier.Continuous.Observation
open Purelib.Integration.SourceFrontier.Comparison.Observation

/-- The exact rational identity source. -/
private def source (point : Fraction.Rational) : Fraction.Rational := point

/-- The identity source computes its own distance for each requested variation. -/
private def identityModulus : Rational.Uniform.Modulus source where
  radius := id
  radius_pos := fun _ positive => positive
  variation := by
    intro variation positive first second _ ordered _ small
    have negative := Fraction.Order.Arithmetic.neg_le_neg_direct positive.le
    rw [neg_zero] at negative
    have shifted := Fraction.Order.Arithmetic.add_le_add_right_direct negative first
    have lower : first - variation ≤ first := by
      have identity : -variation + first = first - variation := by ring1
      rw [identity, Fraction.Field.zero_add] at shifted
      exact shifted
    change second - first < variation at small
    have upper := Fraction.Order.Arithmetic.sub_le_iff_le_add_direct.mp small.le
    have swapped : variation + first = first + variation := by ring1
    rw [swapped] at upper
    exact ⟨lower.trans ordered, upper⟩

/-- The shared persistent producer retains the original identity modulus and its results. -/
private def identityProducer : SourceFrontier.Producer source := SourceFrontier.Continuous.producer identityModulus

/-- The computed frontier for a unit-width request to the identity source. -/
private def identityResult : SourceFrontier.Continuous.Result identityModulus :=
  SourceFrontier.Continuous.build identityModulus ⟨1, by decide⟩

/-- An independent coarser request to the same exact nonconstant source. -/
private def coarseIdentityResult : SourceFrontier.Continuous.Result identityModulus :=
  SourceFrontier.Continuous.build identityModulus ⟨2, by decide⟩

/-- Continue the saved identity frontier with a separate coarser request. -/
private def firstContinuation : SourceFrontier.Producer.Continuation identityProducer identityResult.frontier :=
  SourceFrontier.Producer.advance identityProducer identityResult.frontier ⟨2, by decide⟩

/-- Continue the actual nonempty saved frontier with another positive request. -/
private def secondContinuation :
    SourceFrontier.Producer.Continuation identityProducer firstContinuation.frontier :=
  SourceFrontier.Producer.advance identityProducer firstContinuation.frontier ⟨1, by decide⟩

/-- The existing bound-process interface built from the identity source. -/
private def identityProcess : BoundProcess := identityProducer.boundProcess

/-- The original cell-splitting integration process for the same exact source. -/
private def identityIntegration : IntegrationProcess (SourcePoint source) :=
  identityProducer.integrationProcess

/-- One saved frontier from the original cell-splitting process. -/
private def integrationState : identityIntegration.State :=
  identityIntegration.request identityIntegration.initial 2 (by decide)

/-- An actual saved state after requesting a second, independently computed partition. -/
private def firstState : identityProcess.State := identityProcess.request identityProcess.initial 2 (by decide)

/-- Continue from the nonempty saved state with another request. -/
private def secondState : identityProcess.State := identityProcess.request firstState 1 (by decide)

/-- A tighter request changes the retained mesh after a nonempty history. -/
private def finerState : identityProcess.State := identityProcess.request firstState (1 / 2) (by decide)

/-- An independently ordered request history from the same original source. -/
private def divergentState : identityProcess.State :=
  identityProcess.request identityProcess.initial (1 / 2) (by decide)

/-- Common readings retain the actual frontiers from both independent histories. -/
private def divergentCommon : SourceFrontier.CommonReadings secondState.1 divergentState.1 :=
  SourceFrontier.commonReadings secondState.1 divergentState.1

/-- A second exact source with the same unit restriction and a different exterior. -/
private def alternateSource (point : Fraction.Rational) : Fraction.Rational :=
  if 0 ≤ point ∧ point ≤ 1 then point else 0

/-- The unsplit unit interval. -/
private def unitInterval : Partition.Interval := ⟨0, 1⟩

/-- The left half of the unit interval. -/
private def leftInterval : Partition.Interval := ⟨0, 1 / 2⟩

/-- The right half of the unit interval. -/
private def rightInterval : Partition.Interval := ⟨1 / 2, 1⟩

/-- A distinct partition into four original quarter intervals. -/
private def quarters : Unit.Normalized := Unit.Normalized.ofRequest [1 / 4, 1 / 2, 3 / 4]

/-- The original midpoint reading of the unsplit interval. -/
private def wholePoint : SourcePoint source :=
  SourcePoint.observe source unitInterval (1 / 2) (by decide) (by decide)

/-- The original quarter-point reading of the left half. -/
private def leftPoint : SourcePoint alternateSource :=
  SourcePoint.observe alternateSource leftInterval (1 / 4) (by decide) (by decide)

/-- The original three-quarter-point reading of the right half. -/
private def rightPoint : SourcePoint alternateSource :=
  SourcePoint.observe alternateSource rightInterval (3 / 4) (by decide) (by decide)

/-- The actual saved observations from a separate coarse identity-source request. -/
private def coarseBank := coarseIdentityResult.frontier.cells.map (fun cell => cell.item)

/-- Observe a tighter request from the retained coarse identity frontier and its actual source bank. -/
private def observedRequest : AccuracyRequest := ⟨1, by decide⟩
private def observedPreparation := SourceFrontier.Continuous.Preparation.prepare identityModulus observedRequest
private def observedContinuation :=
  Continuation.computation identityModulus coarseIdentityResult.frontier coarseBank observedRequest
private def observedOracle := Continuation.originalReplyAll observedPreparation

/-- The direct observation protocol for the original prepared source partition. -/
private def observedSource := Continuous.Observation.computation observedPreparation

/-- Read the retained interval, point and exact reading of one source reply. -/
private def sourcePointData (point : SourcePoint source) :=
  (point.interval.start, point.interval.finish, point.point, point.reading)

/-- Check ordered source replies and all three replay boundaries for the direct traversal. -/
private def checkOriginalSourceTraversal : IO Unit := do
  let oracle := originalReply observedPreparation
  let entries := observedPreparation.partition.intervals.attach
  let (first, second) ← match entries with
    | first :: second :: _ => pure (first, second)
    | _ => throw (IO.userError "direct source fixture has fewer than two occurrences")
  let exchangeData := fun (entry : Entry observedPreparation) (reply : SourcePoint source) =>
    (entry.val.start, entry.val.finish, sourcePointData reply)
  let expected := entries.map (fun entry => exchangeData entry (oracle entry))
  let observed := observedSource.run oracle
  let returnedData := fun (entries : List (Entry observedPreparation × SourcePoint source)) =>
    entries.map (fun entry => exchangeData entry.1 entry.2)
  unless returnedData observed.value == expected &&
      observed.trace.map (fun entry => exchangeData entry.query entry.reply) == expected do
    throw (IO.userError "direct source traversal changed its ordered queries or complete replies")
  match observedSource.replayExact observed.trace with
  | .ok replayed =>
      unless returnedData replayed == expected do
        throw (IO.userError "direct source replay changed its ordered replies")
  | .error _ => throw (IO.userError "direct source replay rejected its recorded trace")
  match observedSource.replayExact [] with
  | .error (.missing entry) =>
      unless decide (entry = first) do
        throw (IO.userError "direct source replay changed the missing query")
  | _ => throw (IO.userError "direct source replay failed to report a missing query")
  let wrongFirst := Basic.Exchange.mk second (oracle second)
  match observedSource.replayExact [wrongFirst] with
  | .error (.mismatch expected actual _) =>
      unless decide (expected = first ∧ actual = second) do
        throw (IO.userError "direct source replay changed the mismatched queries")
  | _ => throw (IO.userError "direct source replay failed to report a mismatched query")
  match observedSource.replayExact (observed.trace ++ [wrongFirst]) with
  | .error (.trailing entry) =>
      unless decide (entry = second) do
        throw (IO.userError "direct source replay changed the trailing query")
  | _ => throw (IO.userError "direct source replay failed to report a trailing query")

/-- A finite source reply with the wrong tag at any displayed request. -/
private def wrongObservedReply (_ : Continuation.Query observedPreparation) : SourcePoint source :=
  SourcePoint.observe source unitInterval 1 (by decide) (by decide)

/-- Forward an original prepared occurrence as one checked source request. -/
private def finiteSourceForward (entry : Entry observedPreparation) :
    Protocol (Entry observedPreparation) (SourcePoint source) (Except Bool (SourcePoint source)) :=
  (Protocol.query entry).map Except.ok

/-- A rejected forwarding operation stops before any later source request. -/
private def rejectedSourceForward (_ : Entry observedPreparation) :
    Protocol (Entry observedPreparation) (SourcePoint source) (Except Bool (SourcePoint source)) :=
  Protocol.pure (.error true)

/-- Record the original source reply at both the enclosing and source-stage boundaries. -/
private def recordedSourceForward (entry : Entry observedPreparation) :=
  CheckedRecording.map (fun reply =>
    (.ok ⟨.ok reply, [⟨entry, reply⟩]⟩ : Except Bool
      (Basic.Execution (Entry observedPreparation) (SourcePoint source)
        (Except (InvalidTag observedPreparation) (SourcePoint source)))))
    (CheckedRecording.query finiteSourceForward entry)

/-- Check cached and repeated occurrences through the actual recorded cell traversal. -/
private def checkRecordedSourceOccurrences : IO Unit := do
  let entries := observedPreparation.partition.intervals.attach
  let (first, second, third) ← match entries with
    | first :: second :: third :: _ => pure (first, second, third)
    | _ => throw (IO.userError "source fixture has fewer than three occurrences")
  let bank := [originalReply observedPreparation first]
  let occurrences := [second, first, third, first, second, third, third]
  let result := (certifiedCellsRecordedUsing observedPreparation bank id recordedSourceForward occurrences).run
    (originalReply observedPreparation)
  let exchangeData := fun exchange : Basic.Exchange (Entry observedPreparation) (SourcePoint source) =>
    (exchange.query.val.start, exchange.query.val.finish, sourcePointData exchange.reply)
  let expectedTrace := [⟨second, originalReply observedPreparation second⟩,
    ⟨third, originalReply observedPreparation third⟩, ⟨second, originalReply observedPreparation second⟩,
    ⟨third, originalReply observedPreparation third⟩, ⟨third, originalReply observedPreparation third⟩]
  unless first.val.start != second.val.start && first.val.start != third.val.start &&
      second.val.start != third.val.start && result.trace.map exchangeData == expectedTrace.map exchangeData do
    throw (IO.userError "recorded source lost a mixed-cache outer exchange")
  match result.value with
  | .ok inner =>
      match inner.value with
      | .ok stage =>
          match stage.value with
          | .ok cells =>
              let expectedCells := occurrences.map (SourceFrontier.rangeCellCached source bank
                observedPreparation.partition (SourceFrontier.Continuous.readingRange
                  observedPreparation.variation observedPreparation.variationPositive.le))
              let cellData := fun cell : IntegrationCell (SourcePoint source) =>
                (sourcePointData cell.item, cell.weight, cell.lower, cell.upper)
              unless inner.trace.map exchangeData == expectedTrace.map exchangeData &&
                  stage.trace.map exchangeData == expectedTrace.map exchangeData &&
                  cells.val.map cellData == expectedCells.map cellData do
                throw (IO.userError "recorded source changed its cells or ordered nested exchanges")
          | .error _ => throw (IO.userError "recorded source rejected an original tag")
      | .error _ => throw (IO.userError "recorded source reported a source failure")
  | .error _ => throw (IO.userError "recorded source reported a transport failure")

  let direct := (certifiedCells observedPreparation bank occurrences).run (originalReply observedPreparation)
  let recorded := (certifiedCellsRecordedWith observedPreparation bank finiteSourceForward occurrences).run
    (originalReply observedPreparation)
  let cellData := fun cell : IntegrationCell (SourcePoint source) =>
    (sourcePointData cell.item, cell.weight, cell.lower, cell.upper)
  unless direct.trace.map exchangeData == expectedTrace.map exchangeData &&
      recorded.trace.map exchangeData == direct.trace.map exchangeData do
    throw (IO.userError "direct source traversal changed mixed-cache occurrence order or reply data")
  match recorded.value, direct.value with
  | .ok execution, .ok cells =>
      match execution.value with
      | .ok returned =>
          unless execution.trace.map exchangeData == direct.trace.map exchangeData &&
              returned.val.map cellData == cells.val.map cellData do
            throw (IO.userError "direct and recorded source executions disagree on returned cells or replies")
      | .error _ => throw (IO.userError "recorded source rejected a successful direct execution")
  | _, _ => throw (IO.userError "direct source traversal rejected original replies")
  let hit := (cachedPoint observedPreparation bank first).run
    (fun _ => SourcePoint.observe source unitInterval 1 (by decide) (by decide))
  unless hit.trace.isEmpty do
    throw (IO.userError "direct source cache hit requested a reply")
  match hit.value with
  | .ok returned =>
      unless sourcePointData returned.val == sourcePointData (originalReply observedPreparation first) do
        throw (IO.userError "direct source cache hit changed the retained point")
  | .error _ => throw (IO.userError "direct source cache hit used the unrequested wrong reply")
  let checkRejected := fun (rejected : Entry observedPreparation)
      (requestsBeforeStop : List (Entry observedPreparation)) => do
    let wrong := SourcePoint.observe source unitInterval 1 (by decide) (by decide)
    let oracle := fun (entry : Entry observedPreparation) =>
      if entry.val.start == rejected.val.start then wrong else originalReply observedPreparation entry
    let direct := (certifiedCells observedPreparation bank occurrences).run oracle
    let recorded := (certifiedCellsRecordedWith observedPreparation bank finiteSourceForward occurrences).run oracle
    let actualPrefix := requestsBeforeStop.map fun entry => exchangeData ⟨entry, oracle entry⟩
    unless direct.trace.map exchangeData == actualPrefix && recorded.trace.map exchangeData == actualPrefix do
      throw (IO.userError "rejected source tag lost its actual prefix or requested a later occurrence")
    match direct.value, recorded.value with
    | .error invalid, .ok execution =>
        unless execution.trace.map exchangeData == actualPrefix do
          throw (IO.userError "recorded source tag rejection changed the direct inner prefix")
        match execution.value with
        | .error retained =>
            unless decide (invalid.entry = rejected ∧ retained.entry = invalid.entry ∧
                invalid.reported = wrong.point ∧ retained.reported = invalid.reported) do
              throw (IO.userError "source tag rejection changed the original occurrence or reported point")
        | .ok _ => throw (IO.userError "recorded source accepted a rejected direct tag")
    | _, _ => throw (IO.userError "source tag rejection changed its failure layer")
    match (certifiedCells observedPreparation bank occurrences).replayExact direct.trace with
    | .ok (.error invalid) =>
        unless decide (invalid.entry = rejected ∧ invalid.reported = wrong.point) do
          throw (IO.userError "source tag rejection replay changed the original invalidity")
    | _ => throw (IO.userError "source tag rejection did not replay its actual stopping prefix")
  checkRejected second [second]
  checkRejected third [second, third]

/-- Matching raw replies preserve the entire direct source execution for every retained occurrence list. -/
example (bank : List (SourcePoint source)) (entries : List (Entry observedPreparation))
    (oracle : Entry observedPreparation → SourcePoint source) :
    ((certifiedCellsRecordedWith observedPreparation bank finiteSourceForward entries).run oracle).value =
      .ok ((certifiedCells observedPreparation bank entries).run oracle) :=
  certifiedCellsRecordedWith_run observedPreparation bank finiteSourceForward oracle oracle (fun _ => rfl) entries

/-- The original retained preparation also preserves every field of the complete result execution. -/
example (bank : List (SourcePoint source)) (oracle : Entry observedPreparation → SourcePoint source) :
    ((certifiedResultRecordedPreparedWith identityModulus bank observedRequest observedPreparation rfl
      finiteSourceForward).run oracle).value =
      .ok ((certifiedResultPrepared identityModulus bank observedRequest observedPreparation rfl).run oracle) :=
  certifiedResultRecordedPreparedWith_run identityModulus bank observedRequest observedPreparation rfl
    finiteSourceForward oracle oracle (fun _ => rfl)

example :
    (match ((certifiedResultRecordedWith identityModulus [] observedRequest finiteSourceForward).run
      (originalReply observedPreparation)).value with
    | .ok execution => execution.value.isOk
    | .error _ => false) = true := by decide +kernel

example :
    ((certifiedResultRecordedWith identityModulus (identityResult.frontier.cells.map (fun cell => cell.item))
      observedRequest finiteSourceForward).run (originalReply observedPreparation)).trace.length = 0 := by
  decide +kernel

example :
    (match ((certifiedResultRecordedWith identityModulus [] observedRequest finiteSourceForward).run
      (fun _ => SourcePoint.observe source unitInterval 1 (by decide) (by decide))).value with
    | .ok execution => match execution.value with
      | .error _ => true
      | .ok _ => false
    | .error _ => false) = true := by decide +kernel

example :
    (match ((certifiedResultRecordedWith identityModulus [] observedRequest rejectedSourceForward).run
      (originalReply observedPreparation)).value with
    | .error true => true
    | _ => false) = true := by decide +kernel

example : (observedContinuation.run observedOracle).value =
    .ok (identityProducer.advanceCached coarseBank coarseIdentityResult.frontier observedRequest) :=
  Continuation.computation_original identityModulus coarseIdentityResult.frontier coarseBank observedRequest

example : observedContinuation.replayExact (observedContinuation.run observedOracle).trace =
    .ok (.ok (identityProducer.advanceCached coarseBank coarseIdentityResult.frontier observedRequest)) :=
  Continuation.computation_replay identityModulus coarseIdentityResult.frontier coarseBank observedRequest

/-- The one shared start is reused; the four new mesh starts are the only source requests. -/
example : (observedContinuation.run observedOracle).trace.length = 4 := by decide +kernel

/-- A direct continuation with no extra bank still reuses the saved frontier's start reading. -/
example : ((Continuation.computation identityModulus coarseIdentityResult.frontier [] observedRequest).run
    observedOracle).trace.length = 4 := by decide +kernel

example : (match (observedContinuation.run wrongObservedReply).value with
    | .error (.source invalid) => decide (invalid.reported = 1)
    | _ => false) = true := by decide +kernel

example : (observedContinuation.run wrongObservedReply).trace.length = 1 := by decide +kernel

/-- A nonempty saved process history supplies its actual bank to a further observed continuation. -/
example : let request : AccuracyRequest := ⟨1 / 2, by decide⟩
    let cached := identityProducer.retainedReadings firstState.2
    let prepared := SourceFrontier.Continuous.Preparation.prepare identityModulus request
    ((Continuation.computation identityModulus firstState.1 cached request).run
      (Continuation.originalReplyAll prepared)).value =
        .ok (identityProducer.advanceCached cached firstState.1 request) :=
  Continuation.computation_original identityModulus firstState.1 _ ⟨1 / 2, by decide⟩

/-- The public persistent request and exact replay retain the same nonempty history state. -/
example : let request : AccuracyRequest := ⟨1 / 2, by decide⟩
    let prepared := SourceFrontier.Continuous.Preparation.prepare identityModulus request
    ((Continuation.historyComputation identityModulus integrationState request).run
      (Continuation.originalReplyAll prepared)).value =
        .ok (identityIntegration.request integrationState request.tolerance request.positive) :=
  Continuation.historyComputation_original identityModulus integrationState ⟨1 / 2, by decide⟩

/-- The unsplit cell with the exact unit range. -/
private def wholeCell : IntegrationCell (SourcePoint source) :=
  ⟨wholePoint, 1, by decide, 0, 1, by decide⟩

/-- The left half with its exact identity-source range. -/
private def leftCell : IntegrationCell (SourcePoint alternateSource) :=
  ⟨leftPoint, 1 / 2, by decide, 0, 1 / 2, by decide⟩

/-- The right half with its exact identity-source range. -/
private def rightCell : IntegrationCell (SourcePoint alternateSource) :=
  ⟨rightPoint, 1 / 2, by decide, 1 / 2, 1, by decide⟩

/-- The source-admitted unsplit partition with its retained midpoint reading. -/
private def whole : SourceFrontier source where
  partition := Unit.Normalized.ofRequest []
  cells := [wholeCell]
  domains_eq := rfl
  weight_eq := by
    intro cell member
    have equal := Membership.mem_singleton.mp member
    cases equal
    decide
  source_range := by
    intro cell member point lower upper
    have equal := Membership.mem_singleton.mp member
    cases equal
    exact ⟨lower, upper⟩

/-- The independently constructed halves with distinct retained tags and ranges. -/
private def halves : SourceFrontier alternateSource where
  partition := Unit.Normalized.ofRequest [1 / 2]
  cells := [leftCell, rightCell]
  domains_eq := by decide +kernel
  weight_eq := by
    intro cell member
    rcases Membership.mem_cons.mp member with equal | remaining
    · cases equal
      decide
    · have equal := Membership.mem_singleton.mp remaining
      cases equal
      decide
  source_range := by
    intro cell member point lower upper
    rcases Membership.mem_cons.mp member with equal | remaining
    · cases equal
      have unitBounds : 0 ≤ point ∧ point ≤ 1 := ⟨lower, upper.trans (by decide)⟩
      change 0 ≤ alternateSource point ∧ alternateSource point ≤ 1 / 2
      rw [alternateSource, ite_eq_left unitBounds]
      exact ⟨lower, upper⟩
    · have equal := Membership.mem_singleton.mp remaining
      cases equal
      have unitBounds : 0 ≤ point ∧ point ≤ 1 := ⟨(by decide : (0 : Fraction.Rational) ≤ 1 / 2).trans lower, upper⟩
      change 1 / 2 ≤ alternateSource point ∧ alternateSource point ≤ 1
      rw [alternateSource, ite_eq_left unitBounds]
      exact ⟨lower, upper⟩

/-- The actual common refinement and its separately retained source readings. -/
private def common : SourceFrontier.CommonReadings whole halves :=
  SourceFrontier.commonReadings whole halves

/-- The original comparison exposes the distinct owners' needed common-point reads. -/
private def observedComparison := Comparison.Observation.computation whole halves
private def comparisonOracle := Comparison.Observation.originalReply source alternateSource

example : (observedComparison.run comparisonOracle).value = .ok common :=
  Comparison.Observation.computation_original whole halves

example : observedComparison.replayExact (observedComparison.run comparisonOracle).trace =
    .ok (.ok common) := Comparison.Observation.computation_replay whole halves

/-- The midpoint parent is reused once; the other three owner-specific readings are requested. -/
example : (observedComparison.run comparisonOracle).trace.length = 3 := by decide +kernel

/-- Retain the actual left and right common readings under their separate original owners. -/
private def commonLeftBank := common.readings.map SourceFrontier.CommonReading.leftPoint
private def commonRightBank := common.readings.map SourceFrontier.CommonReading.rightPoint

/-- Repeat the exact comparison with its actual previously returned common points. -/
private def cachedComparison :=
  Cache.protocol commonLeftBank commonRightBank whole halves

example : (cachedComparison.run comparisonOracle).value = .ok ⟨common, rfl⟩ :=
  Cache.protocol_original commonLeftBank commonRightBank whole halves

example : cachedComparison.replayExact (cachedComparison.run comparisonOracle).trace =
    .ok (.ok ⟨common, rfl⟩) :=
  Cache.protocol_replay commonLeftBank commonRightBank whole halves

/-- Both original owners reuse the returned common readings without a source query. -/
example : (cachedComparison.run comparisonOracle).trace = [] := by decide +kernel

/-- A left-only bank leaves the two original right-owner reads as the only cache misses. -/
private def leftCachedComparison := Cache.protocol commonLeftBank [] whole halves

example : (leftCachedComparison.run comparisonOracle).value = .ok ⟨common, rfl⟩ :=
  Cache.protocol_original commonLeftBank [] whole halves

example : ((leftCachedComparison.run comparisonOracle).trace.map fun exchange => exchange.query) =
    [.inr 0, .inr (1 / 2)] := by decide +kernel

example : (leftCachedComparison.run comparisonOracle).trace.length = 2 := by decide +kernel

/-- A wrong owner at the first right-source miss stops the cached comparison. -/
private def wrongCachedOwner (_ : Comparison.Observation.Query) :
    Comparison.Observation.Reply source alternateSource := .inl wholePoint

example : (match (leftCachedComparison.run wrongCachedOwner).value with
    | .error (.owner (.inr _)) => true
    | _ => false) = true ∧ (leftCachedComparison.run wrongCachedOwner).trace.length = 1 := by decide +kernel

/-- A same-owner reply at the wrong tag stops the cached comparison at that miss. -/
private def wrongCachedTag (_ : Comparison.Observation.Query) :
    Comparison.Observation.Reply source alternateSource := .inr rightPoint

example : (match (leftCachedComparison.run wrongCachedTag).value with
    | .error (.tag (.inr _) _ _) => true
    | _ => false) = true ∧ (leftCachedComparison.run wrongCachedTag).trace.length = 1 := by decide +kernel

/-- A reply from the other source owner stops the original comparison immediately. -/
private def wrongComparisonOwner (_ : Comparison.Observation.Query) :
    Comparison.Observation.Reply source alternateSource := .inr leftPoint

example : (match (observedComparison.run wrongComparisonOwner).value with
    | .error (.owner _) => true
    | _ => false) = true := by decide +kernel

example : (observedComparison.run wrongComparisonOwner).trace.length = 1 := by decide +kernel

/-- A same-owner reply at the wrong rational point also stops the comparison. -/
private def wrongComparisonTag (_ : Comparison.Observation.Query) :
    Comparison.Observation.Reply source alternateSource := .inl wholePoint

example : (match (observedComparison.run wrongComparisonTag).value with
    | .error (.tag _ _ _) => true
    | _ => false) = true := by decide +kernel

example : (observedComparison.run wrongComparisonTag).trace.length = 1 := by decide +kernel

/-- Cache hits remain in the original comparison trace without becoming outer requests. -/
private def finiteCachedTraced := Comparison.Observation.certifiedWith
  (Cache.protocolHandler commonLeftBank commonRightBank) id whole halves

example : (finiteCachedTraced.run comparisonOracle).trace = [] := by decide +kernel

example : (match (finiteCachedTraced.run comparisonOracle).value with
    | .ok execution => execution.trace.map fun exchange => exchange.query
    | .error _ => []) = [.inl 0, .inr 0, .inr (1 / 2)] := by decide +kernel

/-- Forward each original common-source question through one finite request. -/
private def finiteCommonHandler (question : Comparison.Observation.Query) :
    Protocol Comparison.Observation.Query (Comparison.Observation.Reply source alternateSource)
      (Except Bool (Comparison.Observation.Reply source alternateSource)) :=
  (Protocol.query question).map Except.ok

/-- The finite cache handler retains a hit without displaying a cache-miss exchange. -/
private def finiteCacheHit := Cache.handlerWith commonLeftBank commonRightBank finiteCommonHandler (.inl 0)

example : (finiteCacheHit.run comparisonOracle).trace = [] := by decide +kernel

example : (match (finiteCacheHit.run comparisonOracle).value with
    | .ok execution => execution.trace.isEmpty | .error _ => false) = true := by decide +kernel

example : (match (finiteCacheHit.run comparisonOracle).value with
    | .ok execution => some execution.value | .error _ => none) =
      Cache.cachedReply commonLeftBank commonRightBank (.inl 0) := by rfl

/-- A forwarded miss retains the same complete exchange at both boundaries. -/
private def finiteCacheMiss := Cache.handlerWith [] [] finiteCommonHandler (.inl 0)

example : (match (finiteCacheMiss.run comparisonOracle).value with
    | .ok execution => some execution.trace | .error _ => none) =
      some ((finiteCacheMiss.run comparisonOracle).trace) := by rfl

/-- The same original comparison driven by its finite checked request handler. -/
private def finiteCommon := Comparison.Observation.certifiedWith finiteCommonHandler id whole halves

/-- The complete returned comparison agrees with the original on its original source replies. -/
example : (match (finiteCommon.run comparisonOracle).value with
    | .ok execution => .ok (execution.value.map Subtype.val)
    | .error invalid => .error invalid : Except Bool (Except Comparison.Observation.Failure
        (SourceFrontier.CommonReadings whole halves))) =
      .ok ((observedComparison.run comparisonOracle).value) := by rfl

/-- Every actual reply as well as every original question agrees with the original trace. -/
example : (match (finiteCommon.run comparisonOracle).value with
    | .ok execution => some execution.trace
    | .error _ => none) = some ((observedComparison.run comparisonOracle).trace) := by rfl

/-- Both original inner requests and displayed outer requests retain their exact order. -/
example : ((finiteCommon.run comparisonOracle).trace.map fun exchange => exchange.query) =
    [.inl 0, .inr 0, .inr (1 / 2)] := by decide +kernel

example : (match (finiteCommon.run comparisonOracle).value with
    | .ok execution => execution.trace.map fun exchange => exchange.query
    | .error _ => []) = [.inl 0, .inr 0, .inr (1 / 2)] := by decide +kernel

example : (match (finiteCommon.run comparisonOracle).value with
    | .ok execution => match execution.value with | .ok _ => true | .error _ => false
    | .error _ => false) = true := by decide +kernel

/-- A rejected source owner stops after the first original request. -/
example : (match (finiteCommon.run wrongComparisonOwner).value with
    | .ok execution => match execution.value with | .error (.owner (.inl _)) => true | _ => false
    | .error _ => false) = true ∧ (finiteCommon.run wrongComparisonOwner).trace.length = 1 := by decide +kernel

/-- A wrong source tag remains distinct from an owner failure. -/
example : (match (finiteCommon.run wrongComparisonTag).value with
    | .ok execution => match execution.value with | .error (.tag (.inl _) _ _) => true | _ => false
    | .error _ => false) = true ∧ (finiteCommon.run wrongComparisonTag).trace.length = 1 := by decide +kernel

/-- Fail the first right-hand request after retaining its displayed outer exchange. -/
private def finiteCommonStop (question : Comparison.Observation.Query) :
    Protocol Comparison.Observation.Query (Comparison.Observation.Reply source alternateSource)
      (Except Bool (Comparison.Observation.Reply source alternateSource)) :=
  (Protocol.query question).map fun reply => match question with
    | .inl _ => .ok reply
    | .inr _ => .error true

/-- A failing forwarded miss retains the failure and the actual attempted outer request. -/
example : (match ((Cache.handlerWith [] [] finiteCommonStop (.inr 0)).run comparisonOracle).value with
    | .error true => true | _ => false) = true ∧
    (((Cache.handlerWith [] [] finiteCommonStop (.inr 0)).run comparisonOracle).trace.map
      fun exchange => exchange.query) = [.inr 0] := by decide +kernel

example : (match ((Comparison.Observation.certifiedWith finiteCommonStop id whole halves).run
    comparisonOracle).value with
    | .error true => true | _ => false) = true ∧
    (((Comparison.Observation.certifiedWith finiteCommonStop id whole halves).run comparisonOracle).trace.map
      fun exchange => exchange.query) = [.inl 0, .inr 0] := by decide +kernel

/-- Compare the original frontiers while retaining the actual cache-miss executions. -/
private def finitePayloadCached := Cache.executionWith commonLeftBank [] finiteCommonHandler whole halves

/-- Each forwarded miss issues an additional request before its original question. -/
private def finiteDoubleHandler (question : Comparison.Observation.Query) :
    Protocol Comparison.Observation.Query (Comparison.Observation.Reply source alternateSource)
      (Except Bool (Comparison.Observation.Reply source alternateSource)) :=
  (Protocol.query (.inl 0)).bind fun _ => (Protocol.query question).map Except.ok

/-- The first right-source miss succeeds and a later right-source miss fails. -/
private def finiteLateStop (question : Comparison.Observation.Query) :
    Protocol Comparison.Observation.Query (Comparison.Observation.Reply source alternateSource)
      (Except Bool (Comparison.Observation.Reply source alternateSource)) :=
  (Protocol.query question).map fun reply => match question with
    | .inl _ => .ok reply
    | .inr point => if point == 0 then .ok reply else .error true

/-- Forwarded cache misses retain the same ordered original exchanges. -/
example : (match (finitePayloadCached.run comparisonOracle).value with
    | .ok execution => some execution.trace | .error _ => none) =
      some (finitePayloadCached.run comparisonOracle).trace := by rfl

/-- Record a repeated request and one source reply, optionally failing at the later right-source occurrence. -/
private def recordedSource {OuterQuestion OuterReply Error : Type} (failLater : Bool)
    (forward : Comparison.Observation.Query → Protocol OuterQuestion OuterReply
      (Except Error (Comparison.Observation.Reply source alternateSource)))
    (question : Comparison.Observation.Query) :
    CheckedRecording OuterQuestion OuterReply Comparison.Observation.Query
      (Comparison.Observation.Reply source alternateSource) Error
      (Except Nat (Comparison.Observation.Reply source alternateSource)) :=
  CheckedRecording.bind (CheckedRecording.query forward (.inl 0)) fun _ =>
    CheckedRecording.map (fun reply => match question with
      | .inl _ => .ok reply
      | .inr point => if failLater && point == 0 then .error 7 else .ok reply)
      (CheckedRecording.query forward question)

/-- Forward each source request after one repeated request, optionally rejecting the later reply. -/
private def recordedTransport (failLater : Bool) (question : Comparison.Observation.Query) :
    Protocol Comparison.Observation.Query (Comparison.Observation.Reply source alternateSource)
      (Except Bool (Comparison.Observation.Reply source alternateSource)) :=
  (Protocol.query (.inl 0)).bind fun _ => (Protocol.query question).map fun reply => match question with
    | .inl _ => .ok reply
    | .inr point => if failLater && point == 0 then .error true else .ok reply

/-- Retain every data field of an original query and its actual source-point reply. -/
private def exchangeData (exchange : Basic.Exchange Comparison.Observation.Query
    (Comparison.Observation.Reply source alternateSource)) :=
  match exchange.reply with
  | .inl point => (exchange.query, false, point.interval, point.point, point.reading)
  | .inr point => (exchange.query, true, point.interval, point.point, point.reading)

/-- Check the canonical plain and certified comparisons on actual source replies and rejection prefixes. -/
private def checkUncachedComparison : IO Unit := do
  let expected : List Comparison.Observation.Query := [.inl 0, .inr 0, .inr (1 / 2)]
  let expectedData := expected.map fun question => exchangeData ⟨question, comparisonOracle question⟩
  let readings := fun (value : SourceFrontier.CommonReadings whole halves) =>
    value.readings.map fun reading =>
      (reading.entry.child.start, reading.entry.child.finish, reading.entry.leftOwner.index,
        reading.entry.rightOwner.index, reading.tag, reading.leftReading, reading.rightReading)
  let certified := Comparison.Observation.certifiedComputation whole halves
  let plainRun := observedComparison.run comparisonOracle
  let certifiedRun := certified.run comparisonOracle
  unless decide (plainRun.trace.map exchangeData = expectedData ∧
      certifiedRun.trace.map exchangeData = expectedData) do
    throw (IO.userError "canonical comparison changed its ordered source requests or reply payloads")
  match plainRun.value, certifiedRun.value with
  | .ok plain, .ok checked =>
      unless readings plain == readings common && readings checked.val == readings common do
        throw (IO.userError "canonical comparison changed its original common children or readings")
  | _, _ => throw (IO.userError "canonical comparison rejected its original source replies")
  match observedComparison.replayExact plainRun.trace, certified.replayExact certifiedRun.trace with
  | .ok (.ok plain), .ok (.ok checked) =>
      unless readings plain == readings common && readings checked.val == readings common do
        throw (IO.userError "canonical comparison replay changed its retained common readings")
  | _, _ => throw (IO.userError "canonical comparison rejected its successful recorded trace")
  let checkRejected := fun (oracle : Comparison.Observation.Query →
      Comparison.Observation.Reply source alternateSource) (expectOwner : Bool) => do
    let plain := observedComparison.run oracle
    let checked := certified.run oracle
    let expectedPrefix : List Comparison.Observation.Query := [.inl 0]
    let prefixData := expectedPrefix.map fun question => exchangeData ⟨question, oracle question⟩
    unless decide (plain.trace.map exchangeData = prefixData ∧ checked.trace.map exchangeData = prefixData) do
      throw (IO.userError "canonical comparison changed its rejected payload or continued after rejection")
    let expectedFailure := fun {A : Type} (result : Except Comparison.Observation.Failure A) =>
      match result with
      | .error (.owner (.inl point)) => expectOwner && point == 0
      | .error (.tag (.inl point) reported _) => !expectOwner && point == 0 && reported == 1 / 2
      | _ => false
    unless expectedFailure plain.value && expectedFailure checked.value do
      throw (IO.userError "canonical comparison changed its owner or tag failure")
    match observedComparison.replayExact plain.trace, certified.replayExact checked.trace with
    | .ok plainResult, .ok checkedResult =>
        unless expectedFailure plainResult && expectedFailure checkedResult do
          throw (IO.userError "canonical comparison replay changed its original failure")
    | _, _ => throw (IO.userError "canonical comparison rejected its failed recorded trace")
  checkRejected wrongComparisonOwner true
  checkRejected wrongComparisonTag false

/-- Check actual recorded cache replies, ordered traces, common readings and distinct failure layers. -/
private def checkRecordedCache : IO Unit := do
  let expectedMisses : List Comparison.Observation.Query := [.inl 0, .inr 0, .inr (1 / 2)]
  let failedMisses : List Comparison.Observation.Query := [.inl 0, .inr 0]
  let sourceRequests := fun (questions : List Comparison.Observation.Query) =>
    questions.flatMap fun question => [.inl 0, question]
  let expectedSource := sourceRequests expectedMisses
  let failedSourceRequests := sourceRequests failedMisses
  let expectedOuter := sourceRequests expectedSource
  let failedOuter := sourceRequests failedSourceRequests
  let readings := fun (value : Comparison.Observation.Certified whole halves) =>
    value.val.readings.map fun reading =>
      (reading.entry.child.start, reading.entry.child.finish, reading.entry.leftOwner.index,
        reading.entry.rightOwner.index, reading.tag, reading.leftReading, reading.rightReading)
  let expectedData := fun questions => questions.map fun question =>
    exchangeData ⟨question, comparisonOracle question⟩
  let recording := fun sourceFailure transportFailure =>
    Cache.executionRecordedWith [] []
      (recordedSource sourceFailure (recordedTransport transportFailure))
      whole halves
  let runRecorded := fun sourceFailure transportFailure =>
    (recording sourceFailure transportFailure).run comparisonOracle
  let successful := runRecorded false false
  unless decide (successful.trace.map exchangeData = expectedData expectedOuter) do
    throw (IO.userError "recorded cache changed the complete forwarded reply payloads")
  match successful.value with
  | .ok returned =>
      unless decide (returned.trace.map exchangeData = expectedData expectedSource) do
        throw (IO.userError "recorded cache changed the source execution or its reply payloads")
      match returned.value with
      | .ok cached =>
          unless decide (cached.trace.map exchangeData = expectedData expectedMisses) do
            throw (IO.userError "recorded cache changed the retained ordered miss replies")
          match cached.value with
          | .ok current =>
              unless readings current == readings ⟨common, rfl⟩ do
                throw (IO.userError "recorded cache changed the original common children or readings")
          | .error _ => throw (IO.userError "recorded cache changed a successful comparison")
      | .error _ => throw (IO.userError "recorded cache changed a successful source execution")
  | .error _ => throw (IO.userError "recorded cache rejected a successful transport")
  match (recording false false).replayExact successful.trace with
  | .ok (.ok replayed) =>
      unless decide (replayed.trace.map exchangeData = expectedData expectedSource) do
        throw (IO.userError "recorded cache replay changed the successful source replies")
      match replayed.value with
      | .ok execution =>
          unless decide (execution.trace.map exchangeData = expectedData expectedMisses) do
            throw (IO.userError "recorded cache replay changed the successful miss replies")
          match execution.value with
          | .ok commonResult =>
              unless readings commonResult == readings ⟨common, rfl⟩ do
                throw (IO.userError "recorded cache replay changed the returned common readings")
          | .error _ => throw (IO.userError "recorded cache replay changed a successful comparison")
      | .error _ => throw (IO.userError "recorded cache replay changed a successful source result")
  | _ => throw (IO.userError "recorded cache rejected its successful forwarding trace")
  let hitMisses : List Comparison.Observation.Query := [.inr 0, .inr (1 / 2)]
  let hitSource := sourceRequests hitMisses
  let hitOuter := sourceRequests hitSource
  let hitRecorded := (Cache.executionRecordedWith commonLeftBank []
    (recordedSource false (recordedTransport false))
    whole halves).run comparisonOracle
  unless decide (hitRecorded.trace.map exchangeData = expectedData hitOuter) do
    throw (IO.userError "recorded cache forwarded a saved left-source point")
  match hitRecorded.value with
  | .ok returned =>
      unless decide (returned.trace.map exchangeData = expectedData hitSource) do
        throw (IO.userError "recorded cache changed the source trace after a saved hit")
      match returned.value with
      | .ok cached =>
          unless decide (cached.trace.map exchangeData = expectedData hitMisses) do
            throw (IO.userError "recorded cache retained a saved point as a miss")
          match cached.value with
          | .ok current =>
              unless readings current == readings ⟨common, rfl⟩ do
                throw (IO.userError "recorded cache changed common readings after a saved hit")
          | .error _ => throw (IO.userError "recorded cache changed the comparison after a saved hit")
      | .error _ => throw (IO.userError "recorded cache changed the source result after a saved hit")
  | .error _ => throw (IO.userError "recorded cache rejected transport after a saved hit")
  let failedSource := runRecorded true false
  unless decide (failedSource.trace.map exchangeData = expectedData failedOuter) do
    throw (IO.userError "recorded cache lost the later source failure's forwarded replies")
  match failedSource.value with
  | .ok returned =>
      unless decide (returned.trace.map exchangeData = expectedData failedSourceRequests) do
        throw (IO.userError "recorded cache lost the failing source occurrence or reply")
      match returned.value with
      | .error 7 => pure ()
      | _ => throw (IO.userError "recorded cache changed the later source failure")
  | .error _ => throw (IO.userError "recorded cache moved a source failure to the transport layer")
  match (recording true false).replayExact failedSource.trace with
  | .ok (.ok replayed) =>
      unless decide (replayed.trace.map exchangeData = expectedData failedSourceRequests) do
        throw (IO.userError "recorded cache replay lost the failed source reply")
      match replayed.value with
      | .error 7 => pure ()
      | _ => throw (IO.userError "recorded cache replay changed the source failure")
  | _ => throw (IO.userError "recorded cache rejected its failed source trace")
  let failedTransport := runRecorded false true
  unless decide (failedTransport.trace.map exchangeData = expectedData failedOuter) do
    throw (IO.userError "recorded cache lost the failed transport occurrence or reply")
  match failedTransport.value with
  | .error true => pure ()
  | _ => throw (IO.userError "recorded cache changed the later transport failure")
  match (recording false true).replayExact failedTransport.trace with
  | .ok (.error true) => pure ()
  | _ => throw (IO.userError "recorded cache replay changed the transport failure")
  let checkRejected := fun (oracle : Comparison.Observation.Query →
      Comparison.Observation.Reply source alternateSource) (expectOwner : Bool) => do
    let rejected := (recording false false).run oracle
    let originalMiss : List Comparison.Observation.Query := [.inl 0]
    let originalSource := sourceRequests originalMiss
    let originalOuter := sourceRequests originalSource
    let actualData := fun questions => questions.map fun question => exchangeData ⟨question, oracle question⟩
    unless decide (rejected.trace.map exchangeData = actualData originalOuter) do
      throw (IO.userError "recorded cache changed rejected forwarding replies or continued afterward")
    match rejected.value with
    | .ok returned =>
        unless decide (returned.trace.map exchangeData = actualData originalSource) do
          throw (IO.userError "recorded cache changed the rejected source replies")
        match returned.value with
        | .ok cached =>
            unless decide (cached.trace.map exchangeData = actualData originalMiss) do
              throw (IO.userError "recorded cache changed the rejected miss reply")
            match cached.value with
            | .error (.owner (.inl first)) =>
                unless expectOwner && first == 0 do
                  throw (IO.userError "recorded cache changed the rejected owner request")
            | .error (.tag (.inl first) firstTag _) =>
                unless !expectOwner && first == 0 && firstTag == 1 / 2 do
                  throw (IO.userError "recorded cache changed the rejected tag or request")
            | _ => throw (IO.userError "recorded cache changed the owner or tag failure")
        | .error _ => throw (IO.userError "recorded cache moved an owner or tag failure into the source layer")
    | .error _ => throw (IO.userError "recorded cache moved an owner or tag failure into the transport layer")
  checkRejected wrongComparisonOwner true
  checkRejected wrongComparisonTag false

/-- Execute source comparisons with actual common readings, saved points, misses and rejected replies. -/
public def runFiniteCache : IO Unit := do
  checkOriginalSourceTraversal
  checkUncachedComparison
  checkRecordedCache
  checkRecordedSourceOccurrences
  let hit := finiteCacheHit.run comparisonOracle
  unless hit.trace.isEmpty do
    throw (IO.userError "finite cache hit displayed an outer request")
  match hit.value, Cache.cachedReply commonLeftBank commonRightBank (.inl 0) with
  | .ok execution, some (.inl saved) =>
      unless execution.trace.isEmpty do
        throw (IO.userError "finite cache hit retained a miss")
      match execution.value with
      | .inl returned =>
          unless returned.interval.start == saved.interval.start && returned.interval.finish == saved.interval.finish &&
              returned.point == saved.point && returned.reading == saved.reading do
            throw (IO.userError "finite cache hit changed its saved point")
      | .inr _ => throw (IO.userError "finite cache hit changed its source owner")
  | _, _ => throw (IO.userError "finite cache hit lost its saved point")
  let miss := finiteCacheMiss.run comparisonOracle
  match miss.value with
  | .error _ => throw (IO.userError "finite cache miss rejected its actual reply")
  | .ok execution =>
      match execution.trace, miss.trace with
      | [inner], [outer] =>
          match inner.query, outer.query, inner.reply, outer.reply, execution.value with
          | .inl first, .inl second, .inl firstReply, .inl secondReply, .inl returned =>
              unless first == 0 && second == 0 && firstReply.point == secondReply.point &&
                  firstReply.interval.start == secondReply.interval.start &&
                  firstReply.interval.finish == secondReply.interval.finish &&
                  firstReply.reading == secondReply.reading && returned.point == firstReply.point &&
                  returned.interval.start == firstReply.interval.start &&
                  returned.interval.finish == firstReply.interval.finish && returned.reading == firstReply.reading do
                throw (IO.userError "finite cache miss changed its original exchange")
          | _, _, _, _, _ => throw (IO.userError "finite cache miss changed its owner or request")
      | _, _ => throw (IO.userError "finite cache miss changed its nested request traces")
  let completed := leftCachedComparison.run comparisonOracle
  unless decide (completed.trace.map (fun exchange => exchange.query) = [.inr 0, .inr (1 / 2)]) do
    throw (IO.userError "finite comparison changed its retained cache misses")
  match completed.value with
  | .error _ => throw (IO.userError "finite comparison rejected its original replies")
  | .ok _ => pure ()
  let retained := finitePayloadCached.run comparisonOracle
  match retained.value with
  | .error _ => throw (IO.userError "cache execution rejected its original replies")
  | .ok execution =>
      unless decide (execution.trace.map (fun exchange => exchange.query) = [.inr 0, .inr (1 / 2)]) do
        throw (IO.userError "cache execution changed its ordered misses")
      match execution.value with
      | .error _ => throw (IO.userError "cache execution rejected its original comparison")
      | .ok _ => pure ()
  let retainedOwner := finitePayloadCached.run wrongCachedOwner
  match retainedOwner.value with
  | .ok execution => match execution.value with
    | .error (.owner (.inr _)) =>
        unless execution.trace.length == 1 do
          throw (IO.userError "cache execution lost the rejected owner exchange")
    | _ => throw (IO.userError "cache execution failed to report a wrong owner")
  | .error _ => throw (IO.userError "cache execution changed an owner failure layer")
  let retainedTag := finitePayloadCached.run wrongCachedTag
  match retainedTag.value with
  | .ok execution => match execution.value with
    | .error (.tag (.inr _) _ _) =>
        unless execution.trace.length == 1 do
          throw (IO.userError "cache execution lost the rejected tag exchange")
    | _ => throw (IO.userError "cache execution failed to report a wrong tag")
  | .error _ => throw (IO.userError "cache execution changed a tag failure layer")
  let doubled := (Cache.executionWith commonLeftBank [] finiteDoubleHandler whole halves).run comparisonOracle
  unless decide (doubled.trace.map (fun exchange => exchange.query) =
      [.inl 0, .inr 0, .inl 0, .inr (1 / 2)]) do
    throw (IO.userError "cache execution changed the multi-request outer trace")
  match doubled.value with
  | .ok execution =>
      unless decide (execution.trace.map (fun exchange => exchange.query) = [.inr 0, .inr (1 / 2)]) do
        throw (IO.userError "cache execution confused outer requests with cache misses")
      match execution.trace with
      | [first, second] => match first.reply, second.reply with
        | .inr firstReply, .inr secondReply =>
            unless firstReply.point == 0 && firstReply.reading == alternateSource 0 &&
                secondReply.point == 1 / 2 && secondReply.reading == alternateSource (1 / 2) do
              throw (IO.userError "cache execution changed a forwarded miss reply")
        | _, _ => throw (IO.userError "cache execution changed a forwarded miss owner")
      | _ => throw (IO.userError "cache execution changed the number of forwarded misses")
      match execution.value with
      | .ok _ => pure ()
      | .error _ => throw (IO.userError "multi-request cache execution rejected the original comparison")
  | .error _ => throw (IO.userError "multi-request cache execution rejected an original reply")
  let laterFailure := (Cache.executionWith commonLeftBank [] finiteLateStop whole halves).run comparisonOracle
  match laterFailure.value with
  | .error true =>
      unless decide (laterFailure.trace.map (fun exchange => exchange.query) = [.inr 0, .inr (1 / 2)]) do
        throw (IO.userError "cache execution lost an earlier request before a later failure")
  | _ => throw (IO.userError "cache execution suppressed a later handler failure")
  let retainedFailure := (Cache.executionWith commonLeftBank [] finiteCommonStop whole halves).run comparisonOracle
  match retainedFailure.value with
  | .error true =>
      unless decide (retainedFailure.trace.map (fun exchange => exchange.query) = [.inr 0]) do
        throw (IO.userError "cache execution changed the failed outer request")
  | _ => throw (IO.userError "cache execution suppressed a checked handler failure")
  match leftCachedComparison.replayExact completed.trace with
  | .ok (.ok _) => pure ()
  | _ => throw (IO.userError "finite cached comparison rejected its recorded trace")
  let wrongOwner := leftCachedComparison.run wrongCachedOwner
  match wrongOwner.value with
  | .error (.owner (.inr _)) =>
      unless wrongOwner.trace.length == 1 do
        throw (IO.userError "finite comparison continued after a wrong owner")
  | _ => throw (IO.userError "finite comparison failed to report a wrong owner")
  let wrongTag := leftCachedComparison.run wrongCachedTag
  match wrongTag.value with
  | .error (.tag (.inr _) _ _) =>
      unless wrongTag.trace.length == 1 do
        throw (IO.userError "finite comparison continued after a wrong tag")
  | _ => throw (IO.userError "finite comparison failed to report a wrong tag")
  let outerFailure := (Cache.handlerWith [] [] finiteCommonStop (.inr 0)).run comparisonOracle
  match outerFailure.value with
  | .error true =>
      unless decide (outerFailure.trace.map (fun exchange => exchange.query) = [.inr 0]) do
        throw (IO.userError "finite cache handler changed the failed outer request")
  | _ => throw (IO.userError "finite cache handler suppressed a checked failure")

/-- The rational midpoint of a retained child interval. -/
private def midpointTag (interval : Partition.Interval) : Fraction.Rational := (interval.start + interval.finish) / 2

/-- A valid child contains its midpoint tag. -/
private theorem midpointTag_inside (interval : Partition.Interval) (valid : interval.Valid) :
    interval.start ≤ midpointTag interval ∧ midpointTag interval ≤ interval.finish :=
  ⟨Interval.Bisection.lower_le_midpoint ⟨interval.start, interval.finish, valid.2.1.le⟩,
    Interval.Bisection.midpoint_le_upper ⟨interval.start, interval.finish, valid.2.1.le⟩⟩

/-- The same original frontiers with independently selected midpoint tags on their common children. -/
private def midpointCommon : SourceFrontier.CommonReadings whole halves :=
  SourceFrontier.commonReadingsWithTags whole halves midpointTag midpointTag_inside

/-- The independently supplied quarter partition keeps both original parent owners. -/
private def quarterRefinement : Unit.Common.CommonRefinement whole.partition halves.partition :=
  Unit.Common.CommonRefinement.ofPartition whole.partition halves.partition quarters (by
    intro cut member
    change cut ∈ [] at member
    nomatch member) (by
    intro cut member
    change cut ∈ [1 / 2] at member
    have equal := Membership.mem_singleton.mp member
    rw [equal]
    change (1 / 2 : Fraction.Rational) ∈ [1 / 4, 1 / 2, 3 / 4]
    exact List.Mem.tail _ (List.Mem.head _))

/-- Read the separately supplied quarter refinement at all of its midpoint tags. -/
private def quarterCommon : SourceFrontier.CommonReadings whole halves :=
  SourceFrontier.readRefinement whole halves quarterRefinement midpointTag midpointTag_inside

/-- Split the original cell at one half using independent quarter and midpoint tags. -/
private def split : IntegrationSplit wholeCell :=
  IntegrationCell.Source.splitAt wholeCell (whole.admitted wholeCell List.mem_cons_self) (1 / 2) (1 / 4) (1 / 2)
    (by decide) (by decide) (by decide)

/-- Split at the endpoint while retaining the zero-length left child. -/
private def endpointSplit : IntegrationSplit wholeCell :=
  IntegrationCell.Source.splitAt wholeCell (whole.admitted wholeCell List.mem_cons_self) 0 0 (1 / 2)
    (by decide) (by decide) (by decide)

/-- The retained left child from the first split. -/
private def firstChild : IntegrationCell (SourcePoint source) :=
  IntegrationCell.Source.leftChild wholeCell (1 / 2) (1 / 4) (by decide) (by decide)

/-- The first child's pointwise source admission follows from the actual parent split. -/
private theorem firstChild_admitted : IntegrationCell.Source.Admitted firstChild :=
  IntegrationCell.Source.splitAt_child_admitted wholeCell (whole.admitted wholeCell List.mem_cons_self)
    (1 / 2) (1 / 4) (1 / 2) (by decide) (by decide) (by decide) firstChild List.mem_cons_self

/-- Split the retained child again without rebuilding or replacing its parent. -/
private def finerSplit : IntegrationSplit firstChild :=
  IntegrationCell.Source.splitAt firstChild firstChild_admitted (1 / 4) 0 (1 / 4)
    (by decide) (by decide) (by decide)

/-- Build the same two-interval partition directly from its exact source and unit range. -/
private def constructed : SourceFrontier source := by
  let partition := Unit.Normalized.ofRequest [1 / 2]
  exact SourceFrontier.ofRanges source partition (fun _ => ⟨0, 1, by decide⟩) (by
    intro interval member point lower upper
    have valid := partition.valid interval member
    exact ⟨valid.1.trans lower, upper.trans valid.2.2⟩)

/-- The identity source on the retained halves with each exact child interval as its value range. -/
private def identityHalves : SourceFrontier source :=
  SourceFrontier.ofRanges source (Unit.Normalized.ofRequest [1 / 2])
    (fun tag => ⟨tag.interval.start, tag.interval.finish, tag.start_le.trans tag.point_le_finish⟩)
    (fun _ _ _ lower upper => ⟨lower, upper⟩)

/-- Common readings preserve the original unsplit frontier and the exact half-interval ranges. -/
private def intersectionCommon : SourceFrontier.CommonReadings whole identityHalves :=
  SourceFrontier.commonReadings whole identityHalves

/-- The common children with their two original source ranges intersected. -/
private def intersected : SourceFrontier source := intersectionCommon.intersection

/-- An exact constant-one source on the same independently retained partition. -/
private def ones : SourceFrontier (fun _ => 1) :=
  SourceFrontier.ofRanges (fun _ => 1) (Unit.Normalized.ofRequest [1 / 2]) (fun _ => ⟨1, 1, le_rfl⟩)
    (fun _ _ _ _ _ => ⟨le_rfl, le_rfl⟩)

/-- Common readings of the identity and constant-one sources retain their actual discrepancies. -/
private def differingCommon : SourceFrontier.CommonReadings constructed ones :=
  SourceFrontier.commonReadings constructed ones

/-- The source replacement agrees only on the unit interval, not everywhere. -/
example : source 2 ≠ alternateSource 2 := by decide +kernel

/-- A third-unit mesh request computes four retained intervals. -/
example : (Uniform.Grid.forWidth (1 / 3)).intervals.length = 4 := by decide +kernel

/-- The concrete source request computes five cells from its quarter-width modulus response. -/
example : identityResult.frontier.cells.length = 5 := by decide +kernel

/-- Its finite source-linked integral enclosure satisfies the retained request. -/
example : (integralBound identityResult.frontier.cells).width < 1 := identityResult.accurate

/-- The constructor evaluates the actual source at its retained left-endpoint tags. -/
example : identityResult.frontier.taggedSum = (2 / 5 : Fraction.Rational) := by decide +kernel

/-- The chosen rational answer is the midpoint of the actual computed source enclosure. -/
example : identityResult.answer = (2 / 5 : Fraction.Rational) := by decide +kernel

/-- A separate request computes a different partition and rational answer. -/
example : coarseIdentityResult.frontier.cells.length = 3 ∧
    coarseIdentityResult.answer = (1 / 3 : Fraction.Rational) := by decide +kernel

/-- The two actual continuous constructions agree within their retained positive requests. -/
example : Fraction.abs (identityResult.answer - coarseIdentityResult.answer) < 1 + 2 :=
  identityResult.answer_difference_lt_of_same coarseIdentityResult (fun _ _ _ => rfl)

/-- Both actual saved continuations refine their immediately preceding enclosures. -/
example : (integralBound firstContinuation.frontier.cells).Refines (integralBound identityResult.frontier.cells) ∧
    (integralBound secondContinuation.frontier.cells).Refines (integralBound firstContinuation.frontier.cells) :=
  ⟨firstContinuation.refines_previous, secondContinuation.refines_previous⟩

/-- The second actual continuation meets its own retained request. -/
example : (integralBound secondContinuation.frontier.cells).width < 1 := secondContinuation.accurate

/-- A looser request reuses the original five-cell frontier without building another partition. -/
example : firstState.1.partition.intervals.length = 5 := by decide +kernel

/-- The exact saved branch is selected before any fresh producer result is constructed. -/
example : firstContinuation = .reused ⟨2, by decide⟩ (identityResult.accurate.trans (by decide)) :=
  SourceFrontier.Producer.advance_reused identityProducer identityResult.frontier ⟨2, by decide⟩
    (identityResult.accurate.trans (by decide))

/-- A satisfied request selects reuse for any deferred observation bank. -/
example (readBank : Unit → List (SourcePoint source)) :
    identityProducer.advanceWithBank readBank identityResult.frontier ⟨2, by decide⟩ =
      .reused ⟨2, by decide⟩ (identityResult.accurate.trans (by decide)) :=
  identityProducer.advanceWithBank_reused readBank identityResult.frontier ⟨2, by decide⟩
    (identityResult.accurate.trans (by decide))

/-- The initial history reads the carried frontier's actual cells. -/
example (actual : SourceFrontier source)
    (same : actual = identityProducer.frontier identityProducer.controller.origin) :
    identityProducer.retainedReadingsAt actual .initial same = actual.cells.map (fun cell => cell.item) := by
  rfl

/-- A subsequent satisfied request retains the very same original frontier. -/
example : secondContinuation.frontier = identityResult.frontier := by
  have first : firstContinuation.frontier = identityResult.frontier := by
    change (SourceFrontier.Producer.advance identityProducer identityResult.frontier ⟨2, by decide⟩).frontier = _
    rw [SourceFrontier.Producer.advance_reused identityProducer identityResult.frontier ⟨2, by decide⟩
      (identityResult.accurate.trans (by decide))]
    rfl
  have paid : (integralBound firstContinuation.frontier.cells).width < (1 : Fraction.Rational) := by
    rw [first]
    exact identityResult.accurate
  change (SourceFrontier.Producer.advance identityProducer firstContinuation.frontier ⟨1, by decide⟩).frontier = _
  rw [SourceFrontier.Producer.advance_reused identityProducer firstContinuation.frontier ⟨1, by decide⟩ paid]
  exact first

/-- A cursor rooted at a noninitial source history reads the supplied cache for its next Gaussian witness
and both persistent bit requests extend the word rooted at that same history. -/
example (bounds : identityProcess.State → Purelib.Data.Rat.Interval)
    (original : ∀ state, bounds state = integralBound state.1.cells) :
    let overlap := fun (left right : identityProcess.State) =>
      (SourceFrontier.commonReadings left.1 right.1).integralBounds_overlap
    let saved := identityProducer.integrationProcess.cursorOfBounds bounds original overlap firstState
    let next := saved.channel.name.process.refine firstState 1 (by decide)
    let first := saved.request 1 (by decide) 1
    let second := first.request 1 (by decide) 2
    (saved.channel.name.process.witness next).val =
      Purelib.Data.Gaussian.RationalEmbedding.realPoint (bounds next).midpoint ∧
      List.IsPrefix first.cursor.machine.emitted second.cursor.machine.emitted := by
  exact ⟨rfl, Purelib.Approximation.Gaussian.Name.Coherent.CCL.Cursor.Basic.ChannelCursor.request_word_extends _ _ _ _⟩

/-- The bound-process request refines the actual nonempty saved state and meets the new tolerance. -/
example : (identityProcess.bound secondState).Refines (identityProcess.bound firstState) ∧
    (identityProcess.bound secondState).width < 1 :=
  ⟨identityProcess.request_refines firstState 1 (by decide), identityProcess.accurate firstState 1 (by decide)⟩

/-- A later request is a certified finite split refinement of the actual saved frontier. -/
example : IntegrationFrontierRefines
    (identityIntegration.frontier (identityIntegration.request integrationState 1 (by decide)))
    (identityIntegration.frontier integrationState) :=
  identityIntegration.request_refines integrationState 1 (by decide)

/-- Compare midpoint bounds of two saved states through their original common readings. -/
private theorem savedMidpointDifference_le (left right : identityProcess.State)
    (common : SourceFrontier.CommonReadings left.1 right.1) :
    Fraction.abs ((identityProcess.bound left).midpoint - (identityProcess.bound right).midpoint) ≤
      (identityProcess.bound left).width + (identityProcess.bound right).width :=
  common.answers_difference_le_of_same (leftSource := source) (rightSource := source)
    (left := left.1) (right := right.1)
    (identityProcess.bound left).midpoint (identityProcess.bound right).midpoint
    (identityProcess.bound left).midpoint_contains (identityProcess.bound right).midpoint_contains
    (fun _ _ _ => rfl)

/-- Independently ordered saved histories compare through their actual rational source restrictions. -/
example : Fraction.abs
    ((identityProcess.bound secondState).midpoint - (identityProcess.bound divergentState).midpoint) ≤
    (identityProcess.bound secondState).width + (identityProcess.bound divergentState).width :=
  savedMidpointDifference_le secondState divergentState divergentCommon

/-- The computed tagged sum has the proved half-width error bound against the chosen answer. -/
example : Fraction.abs (identityResult.frontier.taggedSum - identityResult.answer) ≤
    (integralBound identityResult.frontier.cells).width * (1 / 2) :=
  identityResult.answer_error _ identityResult.frontier.taggedSum_contains

/-- Every actual retained interval in that computed mesh is strictly shorter than a third. -/
example (interval : Partition.Interval) (member : interval ∈ (Uniform.Grid.forWidth (1 / 3)).intervals) :
    interval.signedLength < 1 / 3 := Uniform.Grid.forWidth_interval_lt (by decide) interval member

/-- The unsplit source frontier retains exactly unit weight. -/
example : integrationWeight whole.cells = 1 := whole.totalWeight

/-- Clamping quarter intervals to the retained left parent accounts for its length exactly. -/
example : Partition.Interval.lengthSum (quarters.intervals.map
    (fun child => ⟨leftInterval.clamp child.start, leftInterval.clamp child.finish⟩)) =
    leftInterval.signedLength := quarters.clamped_lengthSum leftInterval (by
  change (0 : Fraction.Rational) ≤ 0 ∧ (0 : Fraction.Rational) < 1 / 2 ∧ (1 / 2 : Fraction.Rational) ≤ 1
  exact ⟨by decide, by decide, by decide⟩)

/-- The parent retains its two quarter lengths and assigns zero to the intervals beyond its endpoint. -/
example : quarters.intervals.map (fun child =>
    (⟨leftInterval.clamp child.start, leftInterval.clamp child.finish⟩ : Partition.Interval).signedLength) =
    [1 / 4, 1 / 4, 0, 0] := by decide +kernel

/-- The original midpoint tagged sum is contained in its source-linked range. -/
example : (integralBound whole.cells).Contains whole.taggedSum := whole.taggedSum_contains

/-- The source reading at the original midpoint is reused unchanged. -/
example : wholePoint.readAt (1 / 2) = wholePoint.reading := wholePoint.readAt_point

/-- A later mesh can retrieve a reading retained by an earlier request. -/
example : ((identityProducer.retainedReadings finerState.2).map (fun point => point.point)).contains (1 / 5) =
    true := by
  decide +kernel

/-- Looking past a different cached tag reuses the matching saved reading. -/
example : SourcePoint.readCached source
    [SourcePoint.observe source unitInterval 0 (by decide) (by decide), wholePoint] (1 / 2) =
    wholePoint.reading := by
  rw [SourcePoint.readCached_cons_ne _ _ _ (by decide)]
  change SourcePoint.readCached source [wholePoint] wholePoint.point = wholePoint.reading
  exact SourcePoint.readCached_head wholePoint []

/-- A common comparison consumes one saved reading for both original parent points. -/
example : (SourceFrontier.cachedPair [wholePoint] wholePoint
    (SourcePoint.observe source unitInterval (1 / 4) (by decide) (by decide)) (1 / 2)).val =
    (wholePoint.reading, wholePoint.reading) := by
  change (SourcePoint.readCached source [wholePoint] wholePoint.point,
    SourcePoint.readCached source [wholePoint] wholePoint.point) = _
  rw [SourcePoint.readCached_head]

/-- The actual common cells read back to the computed common interval cache. -/
example : common.cells.map (fun cell => cell.item.entry.child) = common.refinement.partition.intervals :=
  common.cells_domains

/-- The two independently constructed frontiers agree on their common tagged sum. -/
example : common.leftSum = common.rightSum := common.leftSum_eq_rightSum (fun point lower upper => by
  change point = alternateSource point
  rw [alternateSource, ite_eq_left ⟨lower, upper⟩])

/-- Equal restricted sources have zero length-weighted discrepancy at the actual common tags. -/
example : common.pointBudget = 0 := by decide +kernel

/-- Distinct sources retain their computed nonzero discrepancy rather than assuming agreement. -/
example : differingCommon.pointBudget = (3 / 4 : Fraction.Rational) := by decide +kernel

/-- The common sums are quantitatively controlled by their actual point-reading budget. -/
example : Fraction.abs (differingCommon.leftSum - differingCommon.rightSum) ≤ differingCommon.pointBudget :=
  differingCommon.sum_difference_le_pointBudget

/-- The two original enclosures bound their own tagged answers using their actual common readings. -/
example : Fraction.abs (whole.taggedSum - halves.taggedSum) ≤
    (integralBound whole.cells).width + (integralBound halves.cells).width + common.pointBudget :=
  common.answers_difference_le _ _ whole.taggedSum_contains halves.taggedSum_contains

/-- The unit-restricted source equality removes the point budget for distinct partitions and tags. -/
example : Fraction.abs (whole.taggedSum - halves.taggedSum) ≤
    (integralBound whole.cells).width + (integralBound halves.cells).width :=
  common.answers_difference_le_of_same _ _ whole.taggedSum_contains halves.taggedSum_contains (by
    intro point lower upper
    change point = alternateSource point
    rw [alternateSource, ite_eq_left ⟨lower, upper⟩])

/-- The computed common child lengths still add to exactly one. -/
example : integrationWeight common.cells = 1 := common.totalWeight

/-- Both original partitions retain their own parent occurrence at each common child. -/
example : common.readings.map (fun reading => (reading.entry.leftOwner.index, reading.entry.rightOwner.index)) =
    [(0, 0), (0, 1)] := by decide +kernel

/-- The computed shared left-endpoint tags have exact weighted sum one quarter. -/
example : common.leftSum = (1 / 4 : Fraction.Rational) := by decide +kernel

/-- Midpoint tags give a different actual common sum while retaining the same original parents. -/
example : midpointCommon.leftSum = (1 / 2 : Fraction.Rational) := by decide +kernel

/-- The independently tagged common sum is still admitted by the original frontier. -/
example : (integralBound whole.cells).Contains midpointCommon.leftSum := midpointCommon.leftSum_contains

/-- The separately supplied refinement retains all four child occurrences. -/
example : quarterCommon.readings.length = 4 := by decide +kernel

/-- Its actual four midpoint readings also remain inside the original two enclosures. -/
example : (integralBound whole.cells).Contains quarterCommon.leftSum ∧
    (integralBound halves.cells).Contains quarterCommon.rightSum :=
  ⟨quarterCommon.leftSum_contains, quarterCommon.rightSum_contains⟩

/-- The range constructor computes the two original left-endpoint tags. -/
example : constructed.cells.map (fun cell => cell.item.point) = [0, 1 / 2] := by decide +kernel

/-- Its actual cached source readings have the expected weighted sum. -/
example : constructed.taggedSum = (1 / 4 : Fraction.Rational) := by decide +kernel

/-- Source-derived intersections narrow the unsplit enclosure from width one to one half. -/
example : (integralBound intersected.cells).width = (1 / 2 : Fraction.Rational) := by decide +kernel

/-- The intersected child frontier refines each original integral enclosure. -/
example : (integralBound intersected.cells).Refines (integralBound whole.cells) ∧
    (integralBound intersected.cells).Refines (integralBound identityHalves.cells) :=
  ⟨intersectionCommon.intersection_refines_left, intersectionCommon.intersection_refines_right⟩

/-- The actual split uses the displayed child tags and sums their source readings. -/
example : weightedEvaluation SourcePoint.reading split.children = (3 / 8 : Fraction.Rational) := by decide +kernel

/-- An endpoint cut retains both children and their exact zero and unit weights. -/
example : endpointSplit.children.map (fun cell => cell.weight) = [0, 1] := by decide +kernel

/-- A second split of the actual child retains both quarter-length occurrences. -/
example : finerSplit.children.map (fun cell => cell.weight) = [1 / 4, 1 / 4] := by decide +kernel

/-- The right child reuses the parent reading when its tag is the parent's original midpoint. -/
example : (IntegrationCell.Source.rightChild wholeCell (1 / 2) (1 / 2) (by decide) (by decide)).item.reading =
    wholePoint.reading := by
  change wholePoint.readAt (1 / 2) = wholePoint.reading
  exact wholePoint.readAt_point

/-- The source-linked split's child-tagged sum lies in the original parent enclosure. -/
example : (integralBound [wholeCell]).Contains (weightedEvaluation SourcePoint.reading split.children) :=
  IntegrationCell.Source.splitAt_taggedSum_contains wholeCell (whole.admitted wholeCell List.mem_cons_self)
    (1 / 2) (1 / 4) (1 / 2)
    (by decide) (by decide) (by decide)

/-- The original frontier also bounds the retained tags through its certified split history. -/
example : (integralBound whole.cells).Contains (weightedEvaluation SourcePoint.reading split.children) := by
  apply whole.refinedTaggedSum_contains split.children
  · change IntegrationFrontierRefines ([] ++ split.children ++ []) ([] ++ [wholeCell] ++ [])
    exact IntegrationFrontierRefines.split [] [] wholeCell split
  · intro cell member
    exact IntegrationCell.Source.splitAt_child_admitted wholeCell (whole.admitted wholeCell List.mem_cons_self)
      (1 / 2) (1 / 4) (1 / 2) (by decide) (by decide) (by decide) cell member

end TestPurelib.Integration.Cell.Source
