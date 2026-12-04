module
import TestPurelib.Integration.Exponential.Program.Source
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Integration.Exponential.Program.Source.Numerical
import Purelib.Integration.Exponential.Program.Source.Observation.Runner.Numerical
import Purelib.Integration.Exponential.Program.Source.Observation.Runner.Numerical.Paired
import Purelib.Integration.Exponential.Program.Source.Observation.Runner.Numerical.Retry
import Purelib.Integration.Exponential.Program.Source.Observation.Runner.Numerical.HistoryRetry
import Purelib.Integration.Exponential.Real

/-! Mixed numerical exponential integration and interrupted continuation regressions. -/

namespace TestPurelib.Integration.Exponential.Program.Source.Numerical

open Purelib.Approximation
open Purelib.Data.Gaussian
open Purelib.Data.Nat.Schedule
open Purelib.Data.Rat
open Purelib.Integration
open Purelib.Integration.Exponential
open Purelib.Integration.Exponential.Real
open Purelib.Integration.Exponential.Real.Observation (original)
open Purelib.Integration.Exponential.Program
open Purelib.Integration.Exponential.Program.Source.Observation
open Purelib.Integration.Exponential.Program.Source.Observation.Numerical
open Purelib.Integration.Exponential.Program.Source.Observation.Runner.Numerical
open Purelib.Approximation.Gaussian.Exponential.Horner
open Purelib.CCL.Progressive.IntegrationReplay
open Purelib.Computation
open Purelib.Computation.Query.Program
open Purelib.Integration.Program.Gaussian.CCL.Replay.Observation

/-- An independently computed numerical exponential frontier. -/
private def numerical := Purelib.Integration.Exponential.Real.integrate firstRequest

/-- The common point request retains a separate positive uncertainty budget. -/
private def pointRequest : AccuracyRequest := ⟨2, by decide⟩

/-- The initial numerical history's accuracy request. -/
private def mixedNumericalRequest : AccuracyRequest := ⟨1 / 4, by decide⟩
/-- The original production and independent numerical histories for mixed comparison. -/
private def mixedInput : Runner.Numerical.Input firstPolicy secondPolicy firstSchedule secondSchedule 0 0 :=
  ⟨fullInput, Purelib.Integration.Exponential.Real.integrationProcess.initial, mixedNumericalRequest, pointRequest,
    [], []⟩
/-- The original mixed production and numerical comparison program. -/
private def mixedProgram := Runner.Numerical.computation mixedInput
/-- Original replies for the mixed comparison program. -/
private def mixedOracle := Runner.Numerical.originalReply mixedInput

/-- Original model receipts are determined by their retained program and stage index. -/
private instance {policy : Geometry.Policy} {schedule : PositiveStride} {extraDepth : Nat}
    {retained : Program.Retained policy schedule extraDepth} : DecidableEq (Runner.Model.Receipt retained) := by
  intro first second
  by_cases same : first.index = second.index
  · exact isTrue (Runner.Model.Receipt.eq_of_index first second same)
  · exact isFalse (fun equal => same (congrArg Runner.Model.Receipt.index equal))

/-- Compare the selected production receipt and its complete ordered receipt bank and occurrences. -/
private def sameProduction (first second : Runner.Full.Result mixedInput.production) : Bool :=
  first.selected.val.index == second.selected.val.index &&
    decide (first.completed.state.bank = second.completed.state.bank) &&
    decide (first.completed.state.occurrences.map (fun entry => (entry.query, entry.reply.index)) =
      second.completed.state.occurrences.map (fun entry => (entry.query, entry.reply.index)))

/-- Certified Gaussian responses have executable equality at their original request. -/
private instance (point : Real.Observation.Point)
    (request : Purelib.Approximation.Gaussian.Process.Coordinate.Observation.Request
      (Real.Observation.process point).State) :
    DecidableEq (Purelib.Approximation.Gaussian.Process.Coordinate.Observation.Response
      (Real.Observation.process point) request) := by
  cases request <;> intro first second <;> apply isTrue <;> apply Subtype.ext <;>
    exact first.property.trans second.property.symm

/-- Compare the complete replies used by the numerical-history fixtures.

An original model index determines its receipt by `Runner.Model.Receipt.eq_of_index`.
Gaussian replies retain their certified response at the original point and request. -/
private def sameHistoryReply (first second : Runner.Numerical.Reply mixedInput) : Bool :=
  match first, second with
  | .inl (.inl first), .inl (.inl second) => decide (first.index = second.index)
  | .inr (.inl first), .inr (.inl second) => decide (first = second)
  | _, _ => false

/-- Compare complete supported question/reply occurrences in their original order. -/
private def sameHistoryAttempts :
    List (Query.Basic.Exchange (Runner.Numerical.Question mixedInput) (Runner.Numerical.Reply mixedInput)) →
    List (Query.Basic.Exchange (Runner.Numerical.Question mixedInput) (Runner.Numerical.Reply mixedInput)) → Bool
  | [], [] => true
  | first :: rest, second :: tail =>
      decide (first.query = second.query) && sameHistoryReply first.reply second.reply && sameHistoryAttempts rest tail
  | _, _ => false

/-- The complete point data retained by a mixed numerical-history reply. -/
private def numericalReplyData (reply : NumericalFrontier.Continuous.Observation.Continuation.Reply
    (Runner.Numerical.Prepared mixedInput) (Runner.Numerical.NumericalBank mixedInput)
    mixedInput.numericalRequest) :
    Sum (Partition.Interval × NumericalPoint Real.source)
      (List (NumericalPoint Real.source) × Partition.Interval × NumericalPoint Real.source) :=
  match reply with
  | .inl fresh => .inl (fresh.entry.val, fresh.point.val)
  | .inr ⟨bank, common⟩ => .inr (bank, common.query.val, common.point.val.val)

/-- The completed numerical occurrence prefix retained by either finite stop. -/
private def stoppedBefore (stopped : Runner.Numerical.NumericalStop mixedInput) :
    List (NumericalFrontier.Continuous.Observation.Continuation.Query
      (Real.Observation.Progress.prepared mixedInput.numerical mixedInput.numericalRequest)) :=
  match stopped with
  | .fresh _ _ _ _ _ progress => progress.beforeTrace.map (fun exchange => exchange.query)
  | .common _ _ _ _ _ _ _ _ _ _ freshTrace progress =>
      freshTrace.map (fun exchange => exchange.query) ++ progress.beforeTrace.map (fun exchange => exchange.query)

/-- The actual failed numerical occurrence retained by either finite stop. -/
private def stoppedQuestion (stopped : Runner.Numerical.NumericalStop mixedInput) :
    NumericalFrontier.Continuous.Observation.Continuation.Query
      (Real.Observation.Progress.prepared mixedInput.numerical mixedInput.numericalRequest) :=
  match stopped with
  | .fresh _ _ _ _ _ progress => .inl progress.failed
  | .common _ _ _ effective _ fresh refinement _ commonBank _ _ progress =>
      .inr (commonBank, Real.Observation.Progress.commonEntryQuery mixedInput.numerical.1 effective
        mixedInput.numericalRequest fresh refinement progress.failed)

/-- The saved Gaussian refinement, when the stopped point reached its ball read. -/
private def stoppedRefinement (stopped : Runner.Numerical.NumericalStop mixedInput) : Option Nat :=
  match stopped with
  | .fresh _ _ _ _ _ progress => match progress.reason with
    | .initial _ => none
    | .pending pending => some pending.refined.val
  | .common _ _ _ _ _ _ _ _ _ _ _ progress => match progress.reason with
    | .initial _ => none
    | .pending pending => some pending.refined.val

example := Runner.Numerical.computation_original mixedInput
example := Runner.Numerical.computation_replay mixedInput mixedOracle

example (initial next later : HistoryRetry.Request mixedInput)
    (firstOracle secondOracle thirdOracle : Runner.Numerical.Question mixedInput → Runner.Numerical.Reply mixedInput)
    (recorded : initial.execution = ((Runner.Numerical.numericalRecording mixedInput).run firstOracle).value)
    (nextReturned : HistoryRetry.Outcome.next mixedInput
      ((HistoryRetry.computationProgress mixedInput initial).run secondOracle).value = some next)
    (laterReturned : HistoryRetry.Outcome.next mixedInput
      ((HistoryRetry.computationProgress mixedInput next).run thirdOracle).value = some later) :
    ((HistoryRetry.history mixedInput later).run (Runner.Numerical.originalReply mixedInput)).value =
      (((Real.Observation.Progress.finiteHistoryWith (Runner.Numerical.numericalHandler mixedInput)
        Runner.Numerical.NumericalSourceFailure.gaussian mixedInput.numerical mixedInput.numericalRequest).run
          (Runner.Numerical.originalReply mixedInput)).value.map fun completed =>
            ⟨.ok completed.value, completed.trace⟩) := by
  rw [Runner.Numerical.numericalRecording_value] at recorded
  have initialPrefix := initial.initial_stopped_prefix mixedInput firstOracle recorded
  have nextPrefix := HistoryRetry.computationProgress_next_stopped_prefix mixedInput initial initialPrefix
    secondOracle next nextReturned
  exact HistoryRetry.computationProgress_next_original_execution mixedInput next nextPrefix thirdOracle later
    laterReturned

example (result : Runner.Numerical.Result mixedInput) := result.recorded_difference_le_actual
example (result : Runner.Numerical.Result mixedInput) := result.pointBudget_le
example (input : Runner.Numerical.Paired.Input firstPolicy secondPolicy firstSchedule secondSchedule 0 0)
    (result : Runner.Numerical.Result input.mixed) (entry : Runner.Numerical.Paired.CommonCompleted input result) :=
  Runner.Numerical.Paired.CommonCompleted.sample_midpoint_normSq_le input result entry
example (input : Runner.Numerical.Paired.Input firstPolicy secondPolicy firstSchedule secondSchedule 0 0)
    (result : Runner.Numerical.Result input.mixed) (entry : Runner.Numerical.Paired.CommonCompleted input result) :=
  Runner.Numerical.Paired.CommonCompleted.finite_reading input result entry


example : Fraction.abs (first.stage.sample.re - numerical.answer) ≤
    (integralBound first.sourceResult.frontier.cells).width + (integralBound numerical.frontier.cells).width +
      (pointRequest.tolerance + Real.tailRadius (Selection.selection firstPolicy firstSchedule 0).depth) :=
  Program.Source.sample_answer_difference_le first numerical.frontier numerical.answer numerical.answer_contains
    pointRequest

example : (Program.Source.numericalCommon first numerical.frontier pointRequest).pointBudget ≤
    pointRequest.tolerance + Real.tailRadius (Selection.selection firstPolicy firstSchedule 0).depth :=
  Program.Source.numerical_pointBudget_le first numerical.frontier pointRequest

/-- Tighter requests for mixed point and numerical-mesh continuation. -/
private def tighterPoint : AccuracyRequest :=
  ⟨1 / ((100 : Nat) : Fraction.Rational), Fraction.Order.Field.div_pos_direct (by decide)
    (Fraction.Cast.Order.natCast_pos_direct (n := 100) (by decide))⟩
/-- A tighter numerical integration history request. -/
private def tighterNumerical : AccuracyRequest := ⟨1 / 8, by decide⟩

/-- Repeat the mixed comparison using its actual returned banks. -/
private def checkMixedRepeat (mixedResult : Runner.Numerical.Result mixedInput) : IO Unit := do
  let resumedMixedInput := Runner.Numerical.Result.continuation mixedInput mixedResult
    runnerRequest 2 firstRequest mixedNumericalRequest pointRequest
  let resumedMixed := (Runner.Numerical.computation resumedMixedInput).run
    (Runner.Numerical.originalReply resumedMixedInput)
  match resumedMixed.value with
  | .error _ => throw (IO.userError "mixed exponential continuation failed")
  | .ok result =>
      unless resumedMixed.trace.isEmpty && !result.common.readings.isEmpty &&
          decide (mixedResult.leftBank.length ≤ result.leftBank.length) &&
          decide (mixedResult.rightBank.length ≤ result.rightBank.length) do
        throw (IO.userError "adequate mixed continuation did not reuse both returned point banks")

/-- Continue a saved source at tighter accuracy and stop at a later failed source exchange. -/
private def checkSavedRefinement (mixedResult : Runner.Numerical.Result mixedInput) : IO Unit := do
  let request : AccuracyRequest := ⟨1, by decide⟩
  let input := Runner.Full.Result.continuation mixedInput.production mixedResult.production runnerRequest 2 request
  let forward := fun question : Runner.Full.Question input =>
    (Query.Protocol.query question).map fun reply => (Except.ok reply : Except Unit (Runner.Full.Reply input))
  let original := (Runner.Full.executionRecordedWith input forward).run (Runner.Full.originalReply input)
  match original.value with
    | .ok execution => match execution.value with
      | .ok _ => pure ()
      | .error _ => throw (IO.userError "saved refinement rejected original replies")
    | .error _ => throw (IO.userError "saved refinement reported a transport error")
  let saved := mixedResult.production.comparison
  let cached := (saved.left.cells.map fun cell => cell.item.point) ++
    saved.leftBank.map (fun point => point.point)
  let repeated := original.trace.any fun exchange => match exchange.query with
    | .inr ⟨_, .refine (.inl entry)⟩ => cached.contains entry.val.start
    | _ => false
  unless !repeated do
    throw (IO.userError "saved refinement repeated a cached fresh source point")
  let occurrences := original.trace.filter fun exchange => match exchange.query with
    | .inr ⟨_, .refine _⟩ => true
    | _ => false
  let (first, later) ← match occurrences with
    | first :: later :: _ => pure (first.query, later.query)
    | _ => throw (IO.userError "saved refinement has fewer than two source requests")
  unless first != later do
    throw (IO.userError "saved refinement did not expose two distinct requests")
  let before := original.trace.takeWhile fun exchange => !decide (exchange.query = later)
  let expected := (before.map fun exchange => exchange.query) ++ [later]
  let wrong (question : Runner.Full.Question input) : Runner.Full.Reply input :=
    if question = later then .inl (Runner.Model.originalReply input.retained 0)
    else Runner.Full.originalReply input question
  let failed := (Runner.Full.executionRecordedWith input forward).run wrong
  match failed.value with
  | .ok execution => match execution.value with
    | .error (.sourceOperation _ _ requested) =>
        unless decide (Sum.inr requested = later) &&
            decide (failed.trace.map (fun exchange => exchange.query) = expected) &&
            decide (execution.trace.map (fun exchange => exchange.query) = expected) do
          throw (IO.userError "saved refinement lost its later failed exchange")
    | _ => throw (IO.userError "saved refinement accepted a wrong source operation")
  | .error _ => throw (IO.userError "saved source failure became a transport error")

/-- Exercise the fresh production path with later source and common-owner failures. -/
private def checkFreshProduction : IO Unit := do
  let input := mixedInput.production
  let forward := fun question : Runner.Full.Question input =>
    (Query.Protocol.query question).map fun reply =>
      (Except.ok reply : Except Unit (Runner.Full.Reply input))
  let original := (Runner.Full.executionRecordedWith input forward).run (Runner.Full.originalReply input)
  let chosen ← match original.value with
    | .ok execution => match execution.value with
      | .ok result => pure result.toChosen
      | .error _ => throw (IO.userError "fresh production rejected original replies")
    | .error _ => throw (IO.userError "fresh production reported a transport error")
  let finiteProtocol := Runner.Full.modelObservationRecordedWith input forward
  let finiteModel := finiteProtocol.run (Runner.Full.originalReply input)
  let (observation, modelState) ← match finiteModel.value with
    | .ok (.ok observation, state) => pure (observation, state)
    | .ok (.error _, _) => throw (IO.userError "finite model replay rejected the original observation")
    | .error _ => throw (IO.userError "finite model replay rejected an original receipt")
  let expectedObservation := chosen.recorded.observation
  unless observation.selected.index == expectedObservation.selected.index &&
      observation.machine.emitted == expectedObservation.machine.emitted &&
      observation.machine.pending == expectedObservation.machine.pending &&
      modelState.occurrences.map (fun item => item.query) == chosen.recorded.trace.map (fun item => item.query) &&
      modelState.occurrences.map (fun item => item.reply.index) ==
        modelState.occurrences.map (fun item => item.query) &&
      decide (finiteModel.trace.map (fun item => item.query) = modelState.exchanges.map (fun item => item.query)) do
    throw (IO.userError "finite model replay changed its selected owner, machine bits or ordered occurrences")
  match finiteProtocol.replayExact finiteModel.trace with
  | .ok (.ok (.ok replayed, state)) =>
      unless decide (replayed.machine = observation.machine) &&
          replayed.selected.index == observation.selected.index &&
          state.occurrences.map (fun item => item.query) == modelState.occurrences.map (fun item => item.query) &&
          state.bank.map (fun receipt => receipt.index) == modelState.bank.map (fun receipt => receipt.index) &&
          decide (state.exchanges.map (fun item => item.query) = modelState.exchanges.map (fun item => item.query)) do
        throw (IO.userError "finite model replay changed its actual machine, occurrences, bank or forwarded exchanges")
  | _ => throw (IO.userError "finite model replay rejected its own recorded trace")
  let laterModel ← match finiteModel.trace.find? (fun item => match item.query with
      | .inl index => index != input.selectedIndex
      | .inr _ => false) with
    | some ⟨.inl index, _⟩ => pure index
    | _ => throw (IO.userError "finite model replay did not issue a later distinct model request")
  let target : Runner.Full.Question input := .inl laterModel
  let beforeModel := finiteModel.trace.takeWhile fun item => !decide (item.query = target)
  let throughModel := beforeModel.map (fun item => item.query) ++ [target]
  let wrongLater (question : Runner.Full.Question input) : Runner.Full.Reply input :=
    if question = target then .inl (Runner.Model.originalReply input.retained input.selectedIndex)
    else Runner.Full.originalReply input question
  let badModel := (Runner.Full.modelObservationRecordedWith input forward).run wrongLater
  match badModel.value with
  | .error (.invalid (.index requested receipt bank _) state bankEq) =>
      have : bank = state.bank := bankEq
      unless requested == laterModel && receipt.index == input.selectedIndex && !bank.isEmpty &&
          state.occurrences.length > 0 &&
          decide (badModel.trace.map (fun item => item.query) = throughModel) &&
          decide (state.exchanges.map (fun item => item.query) = throughModel) do
        throw (IO.userError "finite model replay lost its later wrong-index receipt, bank or exchange")
  | _ => throw (IO.userError "finite model replay accepted a later wrong-index receipt")
  match finiteProtocol.replayExact badModel.trace with
  | .ok (.error (.invalid (.index requested receipt bank _) state bankEq)) =>
      have : bank = state.bank := bankEq
      unless requested == laterModel && receipt.index == input.selectedIndex && !bank.isEmpty &&
          state.occurrences.length > 0 &&
          decide (state.exchanges.map (fun item => item.query) = throughModel) do
        throw (IO.userError "finite model replay changed its wrong-index failure state")
  | _ => throw (IO.userError "finite model replay changed its wrong-index failure")
  let wrongModelOperation (question : Runner.Full.Question input) : Runner.Full.Reply input :=
    if question = target then
      Runner.Full.originalReply input (.inr ⟨chosen.selected, .fresh (.common (.inl 0))⟩)
    else Runner.Full.originalReply input question
  let badOperation := (Runner.Full.modelObservationRecordedWith input forward).run wrongModelOperation
  match badOperation.value with
  | .error (.invalid (.operation requested bank) state bankEq) =>
      have : bank = state.bank := bankEq
      unless requested == laterModel && !bank.isEmpty && state.occurrences.length > 0 &&
          decide (badOperation.trace.map (fun item => item.query) = throughModel) &&
          decide (state.exchanges.map (fun item => item.query) = throughModel) do
        throw (IO.userError "finite model replay lost its later wrong-operation state or exchange")
  | _ => throw (IO.userError "finite model replay accepted a later wrong operation")
  match finiteProtocol.replayExact badOperation.trace with
  | .ok (.error (.invalid (.operation requested bank) state bankEq)) =>
      have : bank = state.bank := bankEq
      unless requested == laterModel && !bank.isEmpty && state.occurrences.length > 0 &&
          decide (state.exchanges.map (fun item => item.query) = throughModel) do
        throw (IO.userError "finite model replay changed its wrong-operation failure state")
  | _ => throw (IO.userError "finite model replay changed its wrong-operation failure")
  let rejectingModel := fun question : Runner.Full.Question input =>
    (Query.Protocol.query question).map fun reply =>
      if question = target then (Except.error () : Except Unit (Runner.Full.Reply input)) else .ok reply
  let rejectedModel := (Runner.Full.modelObservationRecordedWith input rejectingModel).run
    (Runner.Full.originalReply input)
  match rejectedModel.value with
  | .error (.transport () state) =>
      unless !state.bank.isEmpty && state.occurrences.length > 0 &&
          decide (rejectedModel.trace.map (fun item => item.query) = throughModel) &&
          decide (state.exchanges.map (fun item => item.query) = beforeModel.map (fun item => item.query)) do
        throw (IO.userError "finite model replay lost its earlier state on later transport failure")
  | _ => throw (IO.userError "finite model replay accepted a rejected later transport")
  let cachedInput : Runner.Full.Input firstPolicy secondPolicy firstSchedule secondSchedule 0 0 :=
    ⟨input.retained, modelState.bank, input.request, input.count, input.accuracy, input.right, input.saved⟩
  let cachedForward := fun question : Runner.Full.Question cachedInput =>
    (Query.Protocol.query question).map fun reply =>
      (Except.ok reply : Except Unit (Runner.Full.Reply cachedInput))
  let cachedModel := (Runner.Full.modelObservationRecordedWith cachedInput cachedForward).run
    (Runner.Full.originalReply cachedInput)
  match cachedModel.value with
  | .ok (.ok repeated, state) =>
      unless cachedModel.trace.isEmpty && state.exchanges.isEmpty &&
          repeated.selected.index == observation.selected.index &&
          repeated.machine.emitted == observation.machine.emitted &&
          repeated.machine.pending == observation.machine.pending &&
          state.occurrences.map (fun item => item.query) == modelState.occurrences.map (fun item => item.query) do
        throw (IO.userError "finite model replay did not reuse the actual completed receipt bank")
  | _ => throw (IO.userError "finite model replay failed on its returned receipt bank")
  let modelForward := fun index =>
    Query.CheckedRecording.map (fun reply => match reply with
      | .inl receipt => some receipt
      | .inr _ => none) (Query.CheckedRecording.query forward (.inl index))
  let firstModel := (Receipt.Cache.acquireRecordedUsing (Runner.Model.modelSource input.retained)
    [] modelForward input.selectedIndex).run
    (Runner.Full.originalReply input)
  let acquired ← match firstModel.value with
    | .ok execution => match execution.value with
      | .ok acquired =>
          unless acquired.receipt.index == input.selectedIndex && acquired.bank.length == 1 &&
              firstModel.trace.length == 1 && execution.trace.length == 1 do
            throw (IO.userError "model acquisition lost its selected receipt or first exchange")
          pure acquired
      | .error _ => throw (IO.userError "model acquisition rejected the original selected receipt")
    | .error _ => throw (IO.userError "model acquisition reported a transport error")
  let hit := (Receipt.Cache.acquireRecordedUsing (Runner.Model.modelSource input.retained)
    acquired.bank modelForward input.selectedIndex).run
    (Runner.Full.originalReply input)
  match hit.value with
  | .ok execution => match execution.value with
    | .ok reused =>
        unless hit.trace.isEmpty && execution.trace.isEmpty && reused.receipt.index == acquired.receipt.index &&
            reused.bank.length == acquired.bank.length do
          throw (IO.userError "model acquisition failed to reuse its actual returned bank")
    | .error _ => throw (IO.userError "model acquisition rejected a retained receipt")
  | .error _ => throw (IO.userError "retained model receipt became a transport error")
  let later := input.selectedIndex + 1
  let wrongIndex (question : Runner.Full.Question input) : Runner.Full.Reply input :=
    if question = .inl later then .inl acquired.receipt else Runner.Full.originalReply input question
  let rejectedIndex := (Receipt.Cache.acquireRecordedUsing (Runner.Model.modelSource input.retained)
    acquired.bank modelForward later).run
    wrongIndex
  match rejectedIndex.value with
  | .ok execution => match execution.value with
    | .error ⟨.index requested receipt failedBank _, _⟩ =>
        unless requested == later && receipt.index == input.selectedIndex &&
            failedBank.map (fun item => item.index) == acquired.bank.map (fun item => item.index) &&
            rejectedIndex.trace.length == 1 && execution.trace.length == 1 do
          throw (IO.userError "model acquisition lost its later wrong-index receipt or bank")
    | _ => throw (IO.userError "model acquisition accepted a wrong-index receipt")
  | .error _ => throw (IO.userError "wrong model index became a transport error")
  let wrongOperation (question : Runner.Full.Question input) : Runner.Full.Reply input :=
    if question = .inl later then
      Runner.Full.originalReply input (.inr ⟨chosen.selected, .fresh (.common (.inl 0))⟩)
    else Runner.Full.originalReply input question
  let rejectedOperation := (Receipt.Cache.acquireRecordedUsing (Runner.Model.modelSource input.retained)
    acquired.bank modelForward later).run
    wrongOperation
  match rejectedOperation.value with
  | .ok execution => match execution.value with
    | .error ⟨.operation requested failedBank, _⟩ =>
        unless requested == later &&
            failedBank.map (fun item => item.index) == acquired.bank.map (fun item => item.index) &&
            rejectedOperation.trace.length == 1 && execution.trace.length == 1 do
          throw (IO.userError "model acquisition lost its later wrong-operation exchange")
    | _ => throw (IO.userError "model acquisition accepted a wrong operation")
  | .error _ => throw (IO.userError "wrong model operation became a transport error")
  let rejecting := fun question : Runner.Full.Question input =>
    (Query.Protocol.query question).map fun reply =>
      if question = .inl later then (Except.error () : Except Unit (Runner.Full.Reply input)) else .ok reply
  let rejectedForward := fun index =>
    Query.CheckedRecording.map (fun reply => match reply with
      | .inl receipt => some receipt
      | .inr _ => none) (Query.CheckedRecording.query rejecting (.inl index))
  let stopped := (Receipt.Cache.acquireRecordedUsing (Runner.Model.modelSource input.retained)
    acquired.bank rejectedForward later).run
    (Runner.Full.originalReply input)
  match stopped.value with
  | .error () =>
      unless stopped.trace.length == 1 do
        throw (IO.userError "model acquisition lost its rejected outer exchange")
  | .ok _ => throw (IO.userError "model acquisition accepted a rejected transport")
  let rights := original.trace.filter fun exchange => match exchange.query with
    | .inr ⟨_, .fresh (.right _)⟩ => true
    | _ => false
  let (firstRight, laterRight) ← match rights with
    | first :: later :: _ => pure (first.query, later.query)
    | _ => throw (IO.userError "fresh production has fewer than two right occurrences")
  unless firstRight != laterRight do
    throw (IO.userError "fresh production right occurrences are not distinct")
  let beforeRight := original.trace.takeWhile fun exchange => !decide (exchange.query = laterRight)
  let throughRight := (beforeRight.map fun exchange => exchange.query) ++ [laterRight]
  let replyData := fun reply : Runner.Full.Reply input => match reply with
    | .inr ⟨owner, .fresh (.left point)⟩ => some (decide (owner = chosen.selected), (0 : Nat),
        point.interval.start, point.interval.finish, point.point, point.reading)
    | .inr ⟨owner, .fresh (.right point)⟩ => some (decide (owner = chosen.selected), (1 : Nat),
        point.interval.start, point.interval.finish, point.point, point.reading)
    | .inr ⟨owner, .fresh (.common (.inl point))⟩ => some (decide (owner = chosen.selected), (2 : Nat),
        point.interval.start, point.interval.finish, point.point, point.reading)
    | .inr ⟨owner, .fresh (.common (.inr point))⟩ => some (decide (owner = chosen.selected), (3 : Nat),
        point.interval.start, point.interval.finish, point.point, point.reading)
    | _ => none
  unless beforeRight.any (fun exchange => decide (exchange.query = firstRight)) do
    throw (IO.userError "fresh production lost the earlier right occurrence")
  let wrongRight (question : Runner.Full.Question input) : Runner.Full.Reply input :=
    if question = laterRight then
      match question with
      | .inr ⟨owner, .fresh (.right _)⟩ =>
          Runner.Full.originalReply input (.inr ⟨owner, .fresh (.common (.inr 0))⟩)
      | _ => Runner.Full.originalReply input question
    else Runner.Full.originalReply input question
  let rightFailure := (Runner.Full.executionRecordedWith input forward).run wrongRight
  let rightReplies := (beforeRight.map fun exchange => replyData exchange.reply) ++ [replyData (wrongRight laterRight)]
  match rightFailure.value with
  | .ok execution =>
      match execution.value, execution.trace.getLast? with
      | .error (.source _ _ owner (.operation (.right entry))), some exchange =>
          match exchange.reply with
          | .inr ⟨replyOwner, .fresh (.common (.inr point))⟩ =>
              unless decide (owner = chosen.selected) && decide (replyOwner = chosen.selected) &&
                  decide (Sum.inr ⟨owner, .fresh (.right entry)⟩ = laterRight) &&
                  decide (point.interval.start = 0) && decide (point.interval.finish = 0) &&
                  decide (point.point = 0) && decide (point.reading = input.right.source 0) &&
                  decide (rightFailure.trace.map (fun item => item.query) = throughRight) &&
                  decide (execution.trace.map (fun item => item.query) = throughRight) &&
                  rightFailure.trace.map (fun item => replyData item.reply) == rightReplies &&
                  execution.trace.map (fun item => replyData item.reply) == rightReplies do
                throw (IO.userError "fresh production lost its later right failure exchange")
          | _ => throw (IO.userError "fresh production lost its later right reply")
      | _, _ => throw (IO.userError "fresh production accepted a later wrong right operation")
  | .error _ => throw (IO.userError "fresh right operation failure became a transport error")
  let (firstEntry, laterEntry) ← match input.right.preparation.partition.intervals.attach with
    | first :: later :: _ => pure (first, later)
    | _ => throw (IO.userError "fresh right preparation has fewer than two occurrences")
  let request := Runner.Full.selectedRequest input chosen.selected
  let firstStage : StageComparison.Question request input.right := .right firstEntry
  let laterStage : StageComparison.Question request input.right := .right laterEntry
  let stageData := fun exchange : Query.Basic.Exchange
      (StageComparison.Question request input.right) (StageComparison.Reply request input.right) =>
    match exchange.query, exchange.reply with
    | .right entry, .right point => some (entry.val.start, entry.val.finish, (0 : Nat),
        point.interval.start, point.interval.finish, point.point, point.reading)
    | .right entry, .common (.inr point) => some (entry.val.start, entry.val.finish, (1 : Nat),
        point.interval.start, point.interval.finish, point.point, point.reading)
    | _, _ => none
  let rightQuestions : List (Runner.Full.Question input) :=
    [.inr ⟨chosen.selected, .fresh firstStage⟩, .inr ⟨chosen.selected, .fresh laterStage⟩]
  unless rightQuestions == [firstRight, laterRight] do
    throw (IO.userError "fresh right stage lost its original selected occurrences")
  let directRight := (Runner.Full.freshRightRecordedWith input forward chosen).run wrongRight
  let directReplies := [replyData (wrongRight firstRight), replyData (wrongRight laterRight)]
  let expectedStage := [⟨firstStage, StageComparison.originalReply request input.right firstStage⟩,
    ⟨laterStage, StageComparison.originalReply request input.right (.common (.inr 0))⟩]
  match directRight.value with
  | .ok fullExecution =>
      match fullExecution.value with
      | .ok stageExecution =>
          match stageExecution.value with
          | .error (.operation (.right entry)) =>
              unless decide (Sum.inr ⟨chosen.selected, .fresh (.right entry)⟩ = laterRight) &&
                  decide (directRight.trace.map (fun item => item.query) = rightQuestions) &&
                  decide (fullExecution.trace.map (fun item => item.query) = rightQuestions) &&
                  directRight.trace.map (fun item => replyData item.reply) == directReplies &&
                  fullExecution.trace.map (fun item => replyData item.reply) == directReplies &&
                  stageExecution.trace.map stageData == expectedStage.map stageData do
                throw (IO.userError "fresh right stage lost its later complete exchanges")
          | _ => throw (IO.userError "fresh right stage accepted the later wrong operation")
      | .error _ => throw (IO.userError "fresh right stage lost the later stage failure")
  | .error _ => throw (IO.userError "fresh right stage reported a transport error")
  let commonTarget ← match original.trace.find? (fun exchange => match exchange.query with
      | .inr ⟨_, .fresh (.common _)⟩ => true
      | _ => false) with
    | some exchange => pure exchange.query
    | none => throw (IO.userError "fresh production issued no common source request")
  let beforeCommon := original.trace.takeWhile fun exchange => !decide (exchange.query = commonTarget)
  let throughCommon := (beforeCommon.map fun exchange => exchange.query) ++ [commonTarget]
  let wrongCommon (question : Runner.Full.Question input) : Runner.Full.Reply input :=
    if question = commonTarget then
      match question with
      | .inr ⟨owner, .fresh (.common (.inl point))⟩ =>
          Runner.Full.originalReply input (.inr ⟨owner, .fresh (.common (.inr point))⟩)
      | .inr ⟨owner, .fresh (.common (.inr point))⟩ =>
          Runner.Full.originalReply input (.inr ⟨owner, .fresh (.common (.inl point))⟩)
      | _ => Runner.Full.originalReply input question
    else Runner.Full.originalReply input question
  let commonFailure := (Runner.Full.executionRecordedWith input forward).run wrongCommon
  let commonReplies := (beforeCommon.map fun exchange => replyData exchange.reply) ++
    [replyData (wrongCommon commonTarget)]
  match commonFailure.value with
  | .ok execution =>
      match execution.value with
      | .error (.source _ _ owner (.common (.owner question))) =>
          unless decide (owner = chosen.selected) &&
              decide (Sum.inr ⟨owner, .fresh (.common question)⟩ = commonTarget) &&
              decide (commonFailure.trace.map (fun item => item.query) = throughCommon) &&
              decide (execution.trace.map (fun item => item.query) = throughCommon) &&
              commonFailure.trace.map (fun item => replyData item.reply) == commonReplies &&
              execution.trace.map (fun item => replyData item.reply) == commonReplies do
            throw (IO.userError "fresh production lost its common-owner failure exchange")
      | _ => throw (IO.userError "fresh production accepted a wrong common owner")
  | .error _ => throw (IO.userError "fresh common-owner failure became a transport error")
  let wrongOperation (question : Runner.Full.Question input) : Runner.Full.Reply input :=
    if question = commonTarget then .inl (Runner.Model.originalReply input.retained 0)
    else Runner.Full.originalReply input question
  let rejected := (Runner.Full.executionRecordedWith input forward).run wrongOperation
  match rejected.value with
  | .ok execution => match execution.value with
    | .error (.sourceOperation _ _ requested) =>
        unless decide (Sum.inr requested = commonTarget) &&
            decide (rejected.trace.map (fun item => item.query) = throughCommon) &&
            decide (execution.trace.map (fun item => item.query) = throughCommon) do
          throw (IO.userError "fresh common operation failure lost its ordered exchange")
    | _ => throw (IO.userError "fresh common accepted a wrong Full operation")
  | .error _ => throw (IO.userError "fresh common operation failure became a transport error")
  let transport := fun question : Runner.Full.Question input =>
    (Query.Protocol.query question).map fun reply =>
      if question = commonTarget then (Except.error () : Except Unit (Runner.Full.Reply input)) else .ok reply
  let stopped := (Runner.Full.executionRecordedWith input transport).run (Runner.Full.originalReply input)
  match stopped.value with
  | .error () =>
      unless decide (stopped.trace.map (fun item => item.query) = throughCommon) do
        throw (IO.userError "fresh common transport failure lost its ordered exchange")
  | .ok _ => throw (IO.userError "fresh common accepted a rejected transport")

/-- Change the production stage while retaining the actual previous right frontier. -/
private def checkMixedChangedProduction (mixedResult : Runner.Numerical.Result mixedInput) : IO Unit := do
  let request : CertifiedProgram.Request := ⟨mixedResult.production.selected.val.index + 1, 1, by decide⟩
  let changedInput := Runner.Numerical.Result.continuation mixedInput mixedResult
    request 1 firstRequest mixedNumericalRequest pointRequest
  let changed := (Runner.Numerical.computation changedInput).run (Runner.Numerical.originalReply changedInput)
  match changed.value with
  | .error _ => throw (IO.userError "mixed changed-production continuation failed")
  | .ok result =>
      let oldTags := mixedResult.production.comparison.rightFrontier.cells.map fun cell => cell.item.point
      let newTags := result.production.comparison.rightFrontier.cells.map fun cell => cell.item.point
      let cachedRight := mixedResult.production.comparison.rightBank.map fun point => point.point
      let rebuiltRight := changed.trace.any fun exchange => match exchange.query with
        | .inl (.inr ⟨_, .fresh (.right _)⟩) => true
        | .inl (.inr ⟨_, .common (.inr point)⟩) => cachedRight.contains point
        | _ => false
      let builtLeft := changed.trace.any fun exchange => match exchange.query with
        | .inl (.inr ⟨_, .fresh (.left _)⟩) => true
        | _ => false
      unless result.production.selected.val.index != mixedResult.production.selected.val.index do
        throw (IO.userError "mixed changed production retained the old selected index")
      unless builtLeft do
        throw (IO.userError "mixed changed production issued no fresh left-stage request")
      unless oldTags == newTags do
        throw (IO.userError "mixed changed production changed the retained right frontier")
      unless !rebuiltRight do
        throw (IO.userError "mixed changed production rebuilt a retained right source point")
      let productionInput := changedInput.production
      let fullForward := fun question : Runner.Full.Question productionInput =>
        (Query.Protocol.query question).map fun reply =>
          (Except.ok reply : Except Unit (Runner.Full.Reply productionInput))
      let full := (Runner.Full.executionRecordedWith productionInput fullForward).run
        (Runner.Full.originalReply productionInput)
      let target ← match full.trace.find? (fun exchange => match exchange.query with
          | .inr ⟨_, .fresh (.left _)⟩ => true
          | _ => false) with
        | some exchange => pure exchange.query
        | none => throw (IO.userError "changed production did not request its left source")
      let wrong (question : Runner.Full.Question productionInput) : Runner.Full.Reply productionInput :=
        if question = target then .inl (Runner.Model.originalReply productionInput.retained 0)
        else Runner.Full.originalReply productionInput question
      let rejected := (Runner.Full.executionRecordedWith productionInput fullForward).run wrong
      let before := full.trace.takeWhile fun exchange => !decide (exchange.query = target)
      let expected := (before.map fun exchange => exchange.query) ++ [target]
      match rejected.value with
      | .ok execution =>
          match execution.value with
          | .error (.sourceOperation _ _ requested) =>
              unless decide (Sum.inr requested = target) &&
                  decide (rejected.trace.map (fun exchange => exchange.query) = expected) &&
                  decide (execution.trace.map (fun exchange => exchange.query) = expected) do
                throw (IO.userError "changed production lost its failed Full exchange")
          | _ => throw (IO.userError "changed production accepted a wrong left operation")
      | .error _ => throw (IO.userError "changed production reported an unexpected transport error")
      let wrongStage (question : Runner.Full.Question productionInput) : Runner.Full.Reply productionInput :=
        if question = target then
          match question with
          | .inr ⟨owner, .fresh (.left _)⟩ =>
              Runner.Full.originalReply productionInput (.inr ⟨owner, .fresh (.common (.inl 0))⟩)
          | _ => Runner.Full.originalReply productionInput question
        else Runner.Full.originalReply productionInput question
      let invalidStage := (Runner.Full.executionRecordedWith productionInput fullForward).run wrongStage
      match invalidStage.value with
      | .ok execution =>
          match execution.value, execution.trace.getLast? with
          | .error (.source _ _ _ (.operation (.left _))), some exchange =>
              match exchange.reply with
              | .inr ⟨_, .fresh (.common _)⟩ =>
                  unless decide (execution.trace.map (fun item => item.query) = expected) do
                    throw (IO.userError "changed production lost its wrong stage exchange")
              | _ => throw (IO.userError "changed production lost its wrong stage reply")
          | _, _ => throw (IO.userError "changed production accepted a wrong stage operation")
      | .error _ => throw (IO.userError "wrong stage operation became a transport error")
      let transport := fun question : Runner.Full.Question productionInput =>
        (Query.Protocol.query question).map fun reply =>
          if question = target then (Except.error () : Except Unit (Runner.Full.Reply productionInput))
          else .ok reply
      let stopped := (Runner.Full.executionRecordedWith productionInput transport).run
        (Runner.Full.originalReply productionInput)
      match stopped.value with
      | .error () =>
          unless decide (stopped.trace.map (fun exchange => exchange.query) = expected) do
            throw (IO.userError "changed production lost its rejected outer exchange")
      | .ok _ => throw (IO.userError "changed production accepted a rejected left transport")
      let leftExchanges := full.trace.filter fun exchange => match exchange.query with
        | .inr ⟨_, .fresh (.left _)⟩ => true
        | _ => false
      let (firstLeft, laterLeft) ← match leftExchanges with
        | first :: later :: _ => pure (first.query, later.query)
        | _ => throw (IO.userError "changed production has fewer than two left occurrences")
      unless firstLeft != laterLeft do
        throw (IO.userError "changed production did not supply distinct left occurrences")
      let earlier := full.trace.takeWhile fun exchange => !decide (exchange.query = laterLeft)
      let throughLater := (earlier.map fun exchange => exchange.query) ++ [laterLeft]
      unless earlier.any (fun exchange => decide (exchange.query = firstLeft)) do
        throw (IO.userError "changed production did not retain its earlier left occurrence")
      let laterWrongStage (question : Runner.Full.Question productionInput) : Runner.Full.Reply productionInput :=
        if question = laterLeft then
          match question with
          | .inr ⟨owner, .fresh (.left _)⟩ =>
              Runner.Full.originalReply productionInput (.inr ⟨owner, .fresh (.common (.inl 0))⟩)
          | _ => Runner.Full.originalReply productionInput question
        else Runner.Full.originalReply productionInput question
      let laterStage := (Runner.Full.executionRecordedWith productionInput fullForward).run laterWrongStage
      match laterStage.value with
      | .ok execution =>
          match execution.value, execution.trace.getLast? with
          | .error (.source _ _ chosenOwner (.operation (.left entry))), some exchange =>
              match exchange.reply with
              | .inr ⟨_, .fresh (.common _)⟩ =>
                  unless decide (Sum.inr ⟨chosenOwner, .fresh (.left entry)⟩ = laterLeft) &&
                      decide (laterStage.trace.map (fun item => item.query) = throughLater) &&
                      decide (execution.trace.map (fun item => item.query) = throughLater) do
                    throw (IO.userError "later stage failure lost its owner or ordered exchanges")
              | _ => throw (IO.userError "later stage failure lost its actual reply")
          | _, _ => throw (IO.userError "changed production accepted a later wrong stage operation")
      | .error _ => throw (IO.userError "later stage failure became a transport error")
      let laterWrongTag (question : Runner.Full.Question productionInput) : Runner.Full.Reply productionInput :=
        if question = laterLeft then
          match question with
          | .inr ⟨owner, .fresh (.left _)⟩ =>
              .inr ⟨owner, .fresh (.left (SourcePoint.observe
                (Runner.Full.selectedRequest productionInput owner).source ⟨-1, -1⟩ (-1) le_rfl le_rfl))⟩
          | _ => Runner.Full.originalReply productionInput question
        else Runner.Full.originalReply productionInput question
      let laterTag := (Runner.Full.executionRecordedWith productionInput fullForward).run laterWrongTag
      match laterTag.value with
      | .ok execution =>
          match execution.value, execution.trace.getLast? with
          | .error (.source _ _ chosenOwner (.left invalid)), some exchange =>
              match exchange.reply with
              | .inr ⟨_, .fresh (.left point)⟩ =>
                  unless decide (Sum.inr ⟨chosenOwner, .fresh (.left invalid.entry)⟩ = laterLeft) &&
                      decide (invalid.reported = (-1 : Fraction.Rational)) &&
                      decide (point.point = (-1 : Fraction.Rational)) &&
                      decide (laterTag.trace.map (fun item => item.query) = throughLater) &&
                      decide (execution.trace.map (fun item => item.query) = throughLater) do
                    throw (IO.userError "later invalid tag lost its owner or ordered exchanges")
              | _ => throw (IO.userError "later invalid tag lost its actual reply")
          | _, _ => throw (IO.userError "changed production accepted a later invalid tag")
      | .error _ => throw (IO.userError "later invalid tag became a transport error")
      let chosen := result.production.toChosen
      let selectedRequest := Runner.Full.selectedRequest productionInput chosen.selected
      let (firstEntry, laterEntry) ← match selectedRequest.preparation.partition.intervals.attach with
        | first :: later :: _ => pure (first, later)
        | _ => throw (IO.userError "selected source has fewer than two occurrences")
      let firstQuestion : Runner.Full.Question productionInput := .inr ⟨chosen.selected, .fresh (.left firstEntry)⟩
      let laterQuestion : Runner.Full.Question productionInput := .inr ⟨chosen.selected, .fresh (.left laterEntry)⟩
      unless firstQuestion == firstLeft && laterQuestion == laterLeft do
        throw (IO.userError "changed source questions lost the retained selected owner")
      let firstStage : StageComparison.Question selectedRequest productionInput.right := .left firstEntry
      let laterStageQuestion : StageComparison.Question selectedRequest productionInput.right := .left laterEntry
      let stageData := fun exchange : Query.Basic.Exchange
          (StageComparison.Question selectedRequest productionInput.right)
          (StageComparison.Reply selectedRequest productionInput.right) =>
        match exchange.query, exchange.reply with
        | .left entry, .left point => some (entry.val.start, entry.val.finish, (0 : Nat),
            point.interval.start, point.interval.finish, point.point, point.reading)
        | .left entry, .common (.inl point) => some (entry.val.start, entry.val.finish, (1 : Nat),
            point.interval.start, point.interval.finish, point.point, point.reading)
        | _, _ => none
      let fullData := fun exchange : Query.Basic.Exchange
          (Runner.Full.Question productionInput) (Runner.Full.Reply productionInput) =>
        match exchange.query, exchange.reply with
        | .inr ⟨questionOwner, .fresh (.left entry)⟩, .inr ⟨replyOwner, .fresh (.left point)⟩ =>
            some (decide (questionOwner = chosen.selected), decide (replyOwner = chosen.selected),
              entry.val.start, entry.val.finish, (0 : Nat),
              point.interval.start, point.interval.finish, point.point, point.reading)
        | .inr ⟨questionOwner, .fresh (.left entry)⟩, .inr ⟨replyOwner, .fresh (.common (.inl point))⟩ =>
            some (decide (questionOwner = chosen.selected), decide (replyOwner = chosen.selected),
              entry.val.start, entry.val.finish, (1 : Nat),
              point.interval.start, point.interval.finish, point.point, point.reading)
        | _, _ => none
      let checkDirect := fun oracle expectedReply => do
        let direct := (Runner.Full.changedLeftRecordedWith productionInput fullForward chosen).run oracle
        let expectedFull := [⟨firstQuestion, oracle firstQuestion⟩, ⟨laterQuestion, oracle laterQuestion⟩]
        let expectedStage := [⟨firstStage, StageComparison.originalReply selectedRequest productionInput.right
          firstStage⟩, ⟨laterStageQuestion, expectedReply⟩]
        unless direct.trace.map fullData == expectedFull.map fullData do
          throw (IO.userError "changed left stage changed an outer exchange")
        match direct.value with
        | .error _ => throw (IO.userError "changed left stage reported a transport failure")
        | .ok fullExecution =>
            unless fullExecution.trace.map fullData == expectedFull.map fullData do
              throw (IO.userError "changed left stage changed a Full exchange")
            match fullExecution.value with
            | .error _ => throw (IO.userError "changed left stage rejected the source operation")
            | .ok stageExecution =>
                unless stageExecution.trace.map stageData == expectedStage.map stageData do
                  throw (IO.userError "changed left stage changed its stage exchanges")
                pure stageExecution.value
      let wrongStageValue ← checkDirect laterWrongStage
        (StageComparison.originalReply selectedRequest productionInput.right (.common (.inl 0)))
      match wrongStageValue with
      | .error (.operation (.left entry)) =>
          unless decide (Sum.inr ⟨chosen.selected, .fresh (.left entry)⟩ = laterQuestion) do
            throw (IO.userError "changed left stage reported the wrong failed occurrence")
      | _ => throw (IO.userError "changed left stage accepted a later wrong operation")
      let wrongTagValue ← checkDirect laterWrongTag (.left (SourcePoint.observe selectedRequest.source
        ⟨-1, -1⟩ (-1) le_rfl le_rfl))
      match wrongTagValue with
      | .error (.left invalid) =>
          unless decide (Sum.inr ⟨chosen.selected, .fresh (.left invalid.entry)⟩ = laterQuestion) &&
              decide (invalid.reported = (-1 : Fraction.Rational)) do
            throw (IO.userError "changed left stage reported the wrong invalid tag")
      | _ => throw (IO.userError "changed left stage accepted a later invalid tag")
      let rightOriginal := (Runner.Full.freshRightRecordedWith productionInput fullForward chosen).run
        (Runner.Full.originalReply productionInput)
      let rightTarget ← match rightOriginal.trace with
        | exchange :: _ => pure exchange.query
        | [] => throw (IO.userError "fresh right stage issued no source requests")
      match rightOriginal.value with
      | .ok fullExecution =>
          match fullExecution.value with
          | .ok stageExecution =>
              match stageExecution.value with
              | .ok rightStage =>
                  unless rightStage.stage.sample == productionInput.right.stage.sample &&
                      fullExecution.trace.length == stageExecution.trace.length &&
                      rightOriginal.trace.length == stageExecution.trace.length do
                    throw (IO.userError "fresh right stage lost its supplied model or exchanges")
              | .error _ => throw (IO.userError "fresh right stage rejected original replies")
          | .error _ => throw (IO.userError "fresh right stage rejected an original Full reply")
      | .error _ => throw (IO.userError "fresh right stage reported a transport error")
      let wrongRight (question : Runner.Full.Question productionInput) : Runner.Full.Reply productionInput :=
        if question = rightTarget then
          match question with
          | .inr ⟨owner, .fresh (.right _)⟩ =>
              Runner.Full.originalReply productionInput (.inr ⟨owner, .fresh (.common (.inr 0))⟩)
          | _ => Runner.Full.originalReply productionInput question
        else Runner.Full.originalReply productionInput question
      let rightOperation := (Runner.Full.freshRightRecordedWith productionInput fullForward chosen).run wrongRight
      match rightOperation.value with
      | .ok fullExecution =>
          match fullExecution.value with
          | .ok stageExecution =>
              match stageExecution.value with
              | .error (.operation (.right entry)) =>
                  unless decide (Sum.inr ⟨chosen.selected, .fresh (.right entry)⟩ = rightTarget) &&
                      decide (rightOperation.trace.map (fun exchange => exchange.query) = [rightTarget]) &&
                      decide (fullExecution.trace.map (fun exchange => exchange.query) = [rightTarget]) &&
                      stageExecution.trace.length == 1 do
                    throw (IO.userError "fresh right operation failure lost its original exchange")
              | _ => throw (IO.userError "fresh right stage accepted a wrong operation")
          | .error _ => throw (IO.userError "fresh right stage lost its semantic operation failure")
      | .error _ => throw (IO.userError "fresh right operation failure became a transport error")
      let wrongRightTag (question : Runner.Full.Question productionInput) : Runner.Full.Reply productionInput :=
        if question = rightTarget then
          match question with
          | .inr ⟨owner, .fresh (.right _)⟩ =>
              .inr ⟨owner, .fresh (.right (SourcePoint.observe productionInput.right.source
                ⟨-1, -1⟩ (-1) le_rfl le_rfl))⟩
          | _ => Runner.Full.originalReply productionInput question
        else Runner.Full.originalReply productionInput question
      let rightTag := (Runner.Full.freshRightRecordedWith productionInput fullForward chosen).run wrongRightTag
      match rightTag.value with
      | .ok fullExecution =>
          match fullExecution.value with
          | .ok stageExecution =>
              match stageExecution.value with
              | .error (.right invalid) =>
                  unless decide (invalid.reported = (-1 : Fraction.Rational)) &&
                      decide (Sum.inr ⟨chosen.selected, .fresh (.right invalid.entry)⟩ = rightTarget) &&
                      decide (rightTag.trace.map (fun exchange => exchange.query) = [rightTarget]) &&
                      stageExecution.trace.length == 1 do
                    throw (IO.userError "fresh right stage lost its invalid-tag exchange")
              | _ => throw (IO.userError "fresh right stage accepted an invalid tag")
          | .error _ => throw (IO.userError "fresh right stage lost its invalid-tag failure")
      | .error _ => throw (IO.userError "fresh right invalid tag became a transport error")

/-- Refine the mixed point request using the returned banks. -/
private def checkMixedTighterPoints (mixedResult : Runner.Numerical.Result mixedInput) : IO Unit := do
  let tighterMixedInput := Runner.Numerical.Result.continuation mixedInput mixedResult
    runnerRequest 2 firstRequest mixedNumericalRequest tighterPoint
  let tighterMixed := (Runner.Numerical.computation tighterMixedInput).run
    (Runner.Numerical.originalReply tighterMixedInput)
  match tighterMixed.value with
  | .error _ => throw (IO.userError "tighter mixed point continuation failed")
  | .ok result =>
      unless !tighterMixed.trace.isEmpty && !result.common.readings.isEmpty &&
          decide (mixedResult.leftBank.length ≤ result.leftBank.length) &&
          decide (mixedResult.rightBank.length ≤ result.rightBank.length) do
        throw (IO.userError "tighter mixed continuation lost its supplied point banks")

/-- Refine the numerical mesh while retaining the original common banks. -/
private def checkMixedMesh (mixedResult : Runner.Numerical.Result mixedInput) : IO Unit := do
  let changedMixedInput := Runner.Numerical.Result.continuation mixedInput mixedResult
    runnerRequest 2 firstRequest tighterNumerical pointRequest
  let changedMixed := (Runner.Numerical.computation changedMixedInput).run
    (Runner.Numerical.originalReply changedMixedInput)
  match changedMixed.value with
  | .error _ => throw (IO.userError "mixed continuation with a tighter numerical mesh failed")
  | .ok result =>
      unless decide (mixedResult.numerical.state.1.cells.length < result.numerical.state.1.cells.length) &&
          decide (mixedResult.leftBank.length ≤ result.leftBank.length) &&
          decide (mixedResult.rightBank.length ≤ result.rightBank.length) do
        throw (IO.userError "changed numerical mesh lost its earlier common point banks")

/-- Retain completed common points and resume after a later wrong operation. -/
private def checkMixedFailure (mixedResult : Runner.Numerical.Result mixedInput) : IO Unit := do
  let secondTag ← match mixedResult.common.readings with
    | _ :: second :: _ => pure second.tag
    | _ => throw (IO.userError "mixed comparison did not produce two common occurrences")
  let wrongMixedOracle (question : Runner.Numerical.Question mixedInput) : Runner.Numerical.Reply mixedInput :=
    match question with
    | .inr (.inr (_, .inl point)) =>
        if point == secondTag then .inl (.inl (Runner.Model.originalReply firstRetained 0))
        else mixedOracle question
    | _ => mixedOracle question
  let rejectedMixed := mixedProgram.run wrongMixedOracle
  match rejectedMixed.value with
  | .error failure =>
      match failure with
      | .common production numerical _ failed _ leftBank _ rightBank _ =>
          unless !production.recorded.trace.isEmpty && !numerical.execution.trace.isEmpty &&
              !failed.completed.val.isEmpty && !leftBank.isEmpty && !rightBank.isEmpty do
            throw (IO.userError "mixed source failure lost its completed points or original owners")
          match Runner.Numerical.Failure.continuation mixedInput failure
              runnerRequest 2 firstRequest mixedNumericalRequest pointRequest with
          | none => throw (IO.userError "mixed source failure did not retain its continuation")
          | some retryInput =>
              let retry := (Runner.Numerical.computation retryInput).run
                (Runner.Numerical.originalReply retryInput)
              let completedTags := failed.completed.val.map fun reading => reading.tag
              let repeated := retry.trace.any fun exchange => match exchange.query with
                | .inr (.inr (_, .inl point)) => completedTags.contains point
                | .inr (.inr (_, .inr (point, _))) => completedTags.contains point.val
                | _ => false
              match retry.value with
              | .ok result =>
                  unless !result.common.readings.isEmpty && !repeated &&
                      decide (leftBank.length ≤ result.leftBank.length) &&
                      decide (rightBank.length ≤ result.rightBank.length) do
                    throw (IO.userError "mixed retry lost the partial returned point banks")
              | .error _ => throw (IO.userError "mixed retry after a wrong source operation failed")
      | _ => throw (IO.userError "mixed exponential observer returned the wrong failure")
  | _ => throw (IO.userError "mixed exponential observer accepted a wrong common-point operation")

/-- Compare the finite common-point traversal with the actual production owners. -/
private def checkFiniteCommonPoints (result : Runner.Numerical.Result mixedInput) : IO Unit := do
  let production := result.production
  let depth := production.comparison.receipt.selection.depth
  let left := Runner.Numerical.exactFrontier mixedInput production
  let right := result.numerical.state.1
  let bank := Runner.Numerical.selectedBank mixedInput production
  let finite := Points.Cached.computationProgress depth left right bank mixedInput.rightBank pointRequest
  let original (question : Points.Query) : Option (Points.Reply depth) := some (Points.original depth question)
  let observed := finite.run original
  match observed.value with
  | .error _ => throw (IO.userError "finite common points rejected original replies")
  | .ok common =>
      unless common.readings.map (fun reading => reading.tag) ==
          result.common.readings.map (fun reading => reading.tag) &&
          decide (observed.trace.map (fun exchange => exchange.query) =
            result.commonExecution.trace.map (fun exchange => exchange.query)) do
        throw (IO.userError "finite common points changed original readings or query order")
  let recorded := (Runner.Numerical.commonFinishRecorded mixedInput production result.numerical).run mixedOracle
  match recorded.value with
  | .error _ => throw (IO.userError "recorded finite common points rejected original replies")
  | .ok actual =>
      unless actual.common.readings.map (fun reading => reading.tag) ==
          result.common.readings.map (fun reading => reading.tag) &&
          actual.leftBank.length == result.leftBank.length && actual.rightBank.length == result.rightBank.length &&
          decide (actual.commonExecution.trace.map (fun exchange => exchange.query) =
            result.commonExecution.trace.map (fun exchange => exchange.query)) &&
          decide (recorded.trace.map (fun exchange => exchange.query) =
            result.commonExecution.trace.map (fun exchange =>
              Runner.Numerical.commonQuestion mixedInput production exchange.query)) do
        throw (IO.userError "recorded finite common points changed owners, banks or query order")
  let first ← match observed.trace with
    | exchange :: _ => pure exchange.query
    | [] => throw (IO.userError "finite common points did not request a point")
  let missing (question : Points.Query) : Option (Points.Reply depth) :=
    if question = first then none else original question
  let after := finite.run missing
  let target := Runner.Numerical.commonQuestion mixedInput production first
  let wrong : Runner.Numerical.Reply mixedInput := .inl (.inl (Runner.Model.originalReply firstRetained 0))
  let reject (question : Runner.Numerical.Question mixedInput) : Runner.Numerical.Reply mixedInput :=
    if question = target then wrong else mixedOracle question
  let recordedFailure := (Runner.Numerical.commonFinishRecorded mixedInput production result.numerical).run reject
  match after.value, recordedFailure.value with
  | .error expected, .error (.common _ _ execution stopped _ _ _ _ _) =>
      unless stopped.failed.val == expected.failed.val &&
          stopped.completed.val.length == expected.completed.val.length &&
          stopped.reason.leftBank.length == expected.reason.leftBank.length &&
          stopped.reason.rightBank.length == expected.reason.rightBank.length &&
          decide (execution.trace.map (fun exchange => exchange.query) =
            after.trace.map (fun exchange => exchange.query)) && recordedFailure.trace.length == 1 do
        throw (IO.userError "recorded finite failure changed the stopped occurrence or its traces")
      match execution.trace with
      | [⟨_, none⟩] => pure ()
      | _ => throw (IO.userError "recorded finite failure lost its actual missing reply")
  | _, _ => throw (IO.userError "recorded finite common points changed the missing-reply failure")
  match finite.replayExact after.trace, after.value with
  | .ok (.error replayed), .error failed => unless replayed.failed.val == failed.failed.val do
      throw (IO.userError "finite common point replay changed its failed occurrence")
  | _, _ => throw (IO.userError "finite common point failure did not replay")
  let (ball, state) ← match observed.trace.find? (fun exchange => match exchange.query with
      | .inr (_, .ball _) => true
      | _ => false) with
    | some exchange => match exchange.query with
      | .inr (_, .ball state) => pure (exchange.query, state)
      | _ => throw (IO.userError "finite common points selected a non-ball request")
    | none => throw (IO.userError "finite common points did not request a Gaussian ball")
  let missingBall (question : Points.Query) : Option (Points.Reply depth) :=
    if question = ball then none else original question
  let newBall := finite.run missingBall
  match newBall.value with
  | .error stopped =>
      match stopped.reason.reason with
      | .pending _ pending => unless pending.next.val == state && !stopped.reason.leftBank.isEmpty do
          throw (IO.userError "finite common ball failure lost its refinement or left point")
      | _ => throw (IO.userError "finite common ball failure lost its pending refinement")
  | _ => throw (IO.userError "finite common ball failure was not retained")
  let ballTarget := Runner.Numerical.commonQuestion mixedInput production ball
  let rejectBall (question : Runner.Numerical.Question mixedInput) : Runner.Numerical.Reply mixedInput :=
    if question = ballTarget then wrong else mixedOracle question
  let recordedBall := (Runner.Numerical.commonFinishRecorded mixedInput production result.numerical).run rejectBall
  match recordedBall.value with
  | .error (.common _ _ execution stopped _ _ _ _ _) =>
      unless decide (recordedBall.trace.map (fun exchange => exchange.query) =
          execution.trace.map (fun exchange => Runner.Numerical.commonQuestion mixedInput production exchange.query)) &&
          decide (execution.trace.map (fun exchange => exchange.query) =
            newBall.trace.map (fun exchange => exchange.query)) do
        throw (IO.userError "recorded finite ball failure changed its inner or outer request order")
      match stopped.reason.reason with
      | .pending _ pending => unless pending.next.val == state && !stopped.reason.leftBank.isEmpty do
          throw (IO.userError "recorded finite ball failure lost its refinement or left point")
      | _ => throw (IO.userError "recorded finite ball failure lost its pending refinement")
      match execution.trace.reverse with
      | ⟨_, none⟩ :: _ => pure ()
      | _ => throw (IO.userError "recorded finite ball failure lost its actual missing reply")
  | _ => throw (IO.userError "recorded finite ball failure was not retained")

/-- A wrong ball after a returned refinement retains and resumes that exact Gaussian state. -/
private def checkMixedPendingBall (mixedResult : Runner.Numerical.Result mixedInput) : IO Unit := do
  let input := Runner.Numerical.Result.continuation mixedInput mixedResult
    runnerRequest 2 firstRequest mixedNumericalRequest tighterPoint
  let program := Runner.Numerical.computation input
  let complete := program.run (Runner.Numerical.originalReply input)
  let result ← match complete.value with
    | .ok result => pure result
    | .error _ => throw (IO.userError "tighter mixed point run failed")
  let secondTag ← match result.common.readings with
    | _ :: second :: _ => pure second.tag
    | _ => throw (IO.userError "tighter mixed point run did not return two occurrences")
  let before := complete.trace.takeWhile fun exchange => match exchange.query with
    | .inr (.inr (_, .inr (point, .ball _))) => point.val != secondTag
    | _ => true
  let target ← match complete.trace.drop before.length with
    | exchange :: _ => pure exchange.query
    | _ => throw (IO.userError "second mixed point did not request its Gaussian ball")
  let state ← match target with
    | .inr (.inr (_, .inr (_, .ball state))) => pure state
    | _ => throw (IO.userError "wrong target in mixed ball test")
  let hadRefinement := before.any fun exchange => match exchange.query with
    | .inr (.inr (_, .inr (point, .refine _ _ _))) => point.val == secondTag
    | _ => false
  unless hadRefinement do
    throw (IO.userError "mixed ball test did not first return the original refinement")
  let failedTrace := before ++ [⟨target, .inl (.inl (Runner.Model.originalReply firstRetained 0))⟩]
  match program.replayExact failedTrace with
  | .ok (.error failure) =>
      match failure with
      | .common _ _ _ stopped _ _ _ _ _ =>
          match stopped.reason.reason with
          | .pending _ receipt =>
              unless receipt.next.val == state && !stopped.completed.val.isEmpty do
                throw (IO.userError "mixed failure lost its earlier points or exact returned refinement")
              match Runner.Numerical.Retry.ofFailure input failure with
              | none => throw (IO.userError "mixed pending ball lost its retry owner")
              | some retryOwner =>
                  let retryProgram := Runner.Numerical.Retry.computation input retryOwner
                  let retry := retryProgram.run (Runner.Numerical.originalReply input)
                  let repeatedRefinement := retry.trace.any fun exchange => match exchange.query with
                    | .inr (.inr (_, .inr (point, .refine _ _ _))) => point.val == secondTag
                    | _ => false
                  let firstIsBall := match retry.trace with
                    | first :: _ => decide (first.query = target)
                    | [] => false
                  unless firstIsBall && !repeatedRefinement do
                    throw (IO.userError "pending mixed retry repeated the saved refinement")
                  match retry.value with
                  | .error impossible => nomatch impossible
                  | .ok resumed => match resumed.value with
                    | .completed _ _ common _ =>
                        unless common.readings.length == result.common.readings.length do
                          throw (IO.userError "pending mixed retry lost its certified common prefix or suffix")
                    | _ => throw (IO.userError "pending mixed retry did not complete the common batch")
          | _ => throw (IO.userError "mixed wrong ball did not retain a pending refinement")
      | _ => throw (IO.userError "mixed wrong ball returned the wrong outer failure")
  | _ => throw (IO.userError "mixed wrong ball replay did not fail")

/-- Retry a failed numerical refinement without rerunning the completed production or history prefix. -/
private def checkMixedRefinementStop : IO Unit := do
  let execution := mixedProgram.run mixedOracle
  let original ← match execution.value with
    | .ok result => pure result
    | .error _ => throw (IO.userError "original mixed numerical history failed")
  let queries := execution.trace.filterMap fun exchange => match exchange.query with
    | .inr (.inl question) => some question
    | _ => none
  let refinement ← match queries with
    | first :: _ :: next :: _ =>
        match next.2 with
        | .refine _ _ _ =>
            if first.1.val != next.1.val then pure next
            else throw (IO.userError "mixed refinement test did not reach a second point")
        | _ => throw (IO.userError "mixed refinement test did not reach a refinement")
    | _ => throw (IO.userError "mixed refinement test did not complete an earlier point")
  let before := execution.trace.takeWhile fun exchange => match exchange.query with
    | .inr (.inl question) => decide (question ≠ refinement)
    | _ => true
  let target : Runner.Numerical.Question mixedInput := .inr (.inl refinement)
  let failedTrace := before ++ [⟨target, .inl (.inl (Runner.Model.originalReply firstRetained 0))⟩]
  let failure ← match mixedProgram.replayExact failedTrace with
    | .ok (.error failure) => pure failure
    | _ => throw (IO.userError "mixed numerical history accepted a wrong refinement")
  let stopped ← match failure with
    | .numericalStop production _ stopped _ =>
        unless !production.recorded.trace.isEmpty && !(stoppedBefore stopped).isEmpty do
          throw (IO.userError "mixed refinement failure lost its production or completed prefix")
        match stoppedRefinement stopped with
        | none => pure stopped
        | some _ => throw (IO.userError "mixed refinement failure invented a returned state")
    | _ => throw (IO.userError "mixed refinement failure changed its owner")
  let owner ← match HistoryRetry.ofFailure mixedInput failure with
    | some owner => pure owner
    | none => throw (IO.userError "mixed refinement failure lost its retry owner")
  let reject (question : Runner.Numerical.Question mixedInput) : Runner.Numerical.Reply mixedInput :=
    if question = target then .inl (.inl (Runner.Model.originalReply firstRetained 0)) else mixedOracle question
  let failedAgain := (HistoryRetry.computationProgress mixedInput owner).run reject
  let failedAgainValue ← match failedAgain.value.result with
    | .error failure => pure failure
    | .ok _ => throw (IO.userError "mixed history accepted a second wrong refinement")
  match failedAgainValue with
  | .numericalStop production _ later _ =>
      unless !production.recorded.trace.isEmpty &&
          decide (stoppedBefore later = stoppedBefore stopped) do
        throw (IO.userError "repeated mixed refinement lost the earlier prefix")
      match stoppedRefinement later with
      | none => pure ()
      | some _ => throw (IO.userError "repeated mixed refinement invented a returned state")
  | _ => throw (IO.userError "repeated mixed refinement changed its failure owner")
  unless failedAgain.trace.length == 1 &&
      decide (failedAgain.trace.map (fun exchange => exchange.query) = [target]) do
    throw (IO.userError "repeated mixed refinement changed its original query")
  let ownerAgain ← match HistoryRetry.Outcome.next mixedInput failedAgain.value with
    | some owner => pure owner
    | none => throw (IO.userError "repeated mixed refinement lost its retry owner")
  let initialTagged := failedTrace.filterMap fun exchange => match exchange.query with
    | .inr (.inl _) => some exchange.query
    | _ => none
  match ownerAgain.earlier with
  | [earlier] =>
      unless decide (earlier.trace.map (fun exchange => exchange.query) = initialTagged) &&
          decide (ownerAgain.execution.trace.map (fun exchange => exchange.query) = [target]) do
        throw (IO.userError "mixed refinement retry lost its actual tagged attempts")
  | _ => throw (IO.userError "mixed refinement retry changed its attempt history")
  let retry := (HistoryRetry.computationProgress mixedInput ownerAgain).run mixedOracle
  let repeatedProduction := retry.trace.any fun exchange => match exchange.query with
    | .inl _ => true
    | _ => false
  match retry.value.result with
  | .error _ => throw (IO.userError "mixed refinement retry did not finish")
  | .ok result =>
      unless !repeatedProduction && !result.common.readings.isEmpty &&
          decide (result.numerical.execution.trace.map (fun exchange => exchange.query) =
            original.numerical.execution.trace.map (fun exchange => exchange.query)) &&
          decide (result.numerical.execution.trace.map (fun exchange => numericalReplyData exchange.reply) =
            original.numerical.execution.trace.map (fun exchange => numericalReplyData exchange.reply)) &&
          (integralBound result.numerical.state.1.cells).lower ==
            (integralBound original.numerical.state.1.cells).lower &&
          (integralBound result.numerical.state.1.cells).upper ==
            (integralBound original.numerical.state.1.cells).upper do
        throw (IO.userError "mixed refinement retry changed the original history or answer")

/-- Retain an interrupted numerical history at the actual mixed-runner boundary. -/
private def checkMixedNumericalStop : IO Unit := do
  let execution := mixedProgram.run mixedOracle
  let original ← match execution.value with
    | .ok result => pure result
    | .error _ => throw (IO.userError "original mixed numerical history failed")
  let queries := execution.trace.filterMap fun exchange => match exchange.query with
    | .inr (.inl question) => some question
    | _ => none
  let (first, refinement, ball) ← match queries with
    | first :: _ :: refinement :: ball :: _ => pure (first, refinement, ball)
    | _ => throw (IO.userError "mixed numerical history did not request two Gaussian points")
  let state ← match refinement.2, ball.2 with
    | .refine _ _ _, .ball state =>
        if refinement.1.val == ball.1.val && first.1.val != ball.1.val then pure state
        else throw (IO.userError "mixed numerical refinement and ball have different tags")
    | _, _ => throw (IO.userError "mixed numerical history changed its original request order")
  let before := execution.trace.takeWhile fun exchange => match exchange.query with
    | .inr (.inl question) => decide (question ≠ ball)
    | _ => true
  let target : Runner.Numerical.Question mixedInput := .inr (.inl ball)
  let failedTrace := before ++ [⟨target, .inl (.inl (Runner.Model.originalReply firstRetained 0))⟩]
  let failure ← match mixedProgram.replayExact failedTrace with
    | .ok (.error failure) => pure failure
    | _ => throw (IO.userError "mixed numerical wrong ball did not retain its original history")
  let stopped ← match failure with
    | .numericalStop production _ stopped _ =>
        unless !production.recorded.trace.isEmpty && !(stoppedBefore stopped).isEmpty do
          throw (IO.userError "mixed numerical failure lost the production owner or completed history")
        pure stopped
    | _ => throw (IO.userError "mixed numerical wrong ball returned a different failure")
  match stoppedRefinement stopped with
  | none => throw (IO.userError "mixed numerical failure lost its returned refinement")
  | some retained =>
      unless retained == state do
        throw (IO.userError "mixed numerical failure changed its returned Gaussian state")
  let retryOwner ← match HistoryRetry.ofFailure mixedInput failure with
    | some owner => pure owner
    | none => throw (IO.userError "mixed numerical failure lost its retry owner")
  let rejectBall (question : Runner.Numerical.Question mixedInput) : Runner.Numerical.Reply mixedInput :=
    if question = target then .inl (.inl (Runner.Model.originalReply firstRetained 0)) else mixedOracle question
  let failedAgain := (HistoryRetry.computationProgress mixedInput retryOwner).run rejectBall
  let failedAgainValue ← match failedAgain.value.result with
    | .error failure => pure failure
    | .ok _ => throw (IO.userError "mixed numerical retry accepted a second wrong ball")
  match failedAgainValue with
  | .numericalStop production _ later _ =>
      unless !production.recorded.trace.isEmpty &&
          decide (stoppedBefore later = stoppedBefore stopped) do
        throw (IO.userError "repeated mixed ball failure lost its production or numerical prefix")
      match stoppedRefinement later with
      | some retained => unless retained == state do
          throw (IO.userError "repeated mixed ball failure changed its returned refinement")
      | none => throw (IO.userError "repeated mixed ball failure lost its returned refinement")
  | _ => throw (IO.userError "repeated mixed ball failure changed its failure owner")
  unless failedAgain.trace.length == 1 &&
      decide (failedAgain.trace.map (fun exchange => exchange.query) = [target]) do
    throw (IO.userError "repeated mixed ball failure repeated the refinement")
  let retryOwnerAgain ← match HistoryRetry.Outcome.next mixedInput failedAgain.value with
    | some owner => pure owner
    | none => throw (IO.userError "repeated mixed ball failure lost its retry owner")
  let initialTagged := failedTrace.filter fun exchange => match exchange.query with
    | .inr (.inl _) => true
    | _ => false
  match retryOwnerAgain.earlier with
  | [earlier] =>
      unless sameHistoryAttempts earlier.trace initialTagged &&
          sameHistoryAttempts retryOwnerAgain.execution.trace failedAgain.trace do
        throw (IO.userError "mixed ball retry lost its actual tagged attempts")
  | _ => throw (IO.userError "mixed ball retry changed its attempt history")
  let repeatedProgram := HistoryRetry.computationProgress mixedInput retryOwner
  let suffix : Query.Basic.Trace (Runner.Numerical.Question mixedInput) (Runner.Numerical.Reply mixedInput) :=
    [⟨target, rejectBall target⟩]
  match repeatedProgram.replay (failedAgain.trace ++ suffix) with
  | .ok (replayed, remaining) =>
      unless sameHistoryAttempts remaining suffix &&
          sameHistoryAttempts replayed.execution.trace failedAgain.value.execution.trace &&
          sameProduction replayed.previous.production retryOwner.production do
        throw (IO.userError "repeated mixed ball replay changed its owner, replies or suffix")
      match replayed.result with
      | .error (.numericalStop _ _ later _) =>
          unless decide (stoppedQuestion later = stoppedQuestion stopped) &&
              decide (stoppedBefore later = stoppedBefore stopped) do
            throw (IO.userError "repeated mixed ball replay changed its stopped prefix")
      | _ => throw (IO.userError "repeated mixed ball replay changed its failure")
  | .error _ => throw (IO.userError "repeated mixed ball attempt did not replay")
  match repeatedProgram.replayExact (failedAgain.trace ++ suffix) with
  | .error (.trailing question) => unless decide (question = target) do
      throw (IO.userError "repeated mixed ball replay reported the wrong trailing question")
  | _ => throw (IO.userError "repeated mixed ball exact replay accepted a trailing question")
  let retryProgram := HistoryRetry.computationProgress mixedInput retryOwnerAgain
  let retry := retryProgram.run mixedOracle
  let recordedRetryProgram := HistoryRetry.computationProgressRecorded mixedInput retryOwnerAgain
  let recordedRetry := recordedRetryProgram.run mixedOracle
  unless decide (recordedRetry.trace.map (fun exchange => exchange.query) =
      retry.trace.map (fun exchange => exchange.query)) && recordedRetry.value.previous.earlier.length == 1 do
    throw (IO.userError "recorded finite history retry changed its request order or earlier attempt")
  match recordedRetry.value.result with
  | .ok result => unless result.common.readings.map (fun reading => reading.tag) ==
      original.common.readings.map (fun reading => reading.tag) do
        throw (IO.userError "recorded finite history retry changed its common readings")
  | .error _ => throw (IO.userError "recorded finite history retry did not finish")
  match recordedRetryProgram.replayExact recordedRetry.trace with
  | .ok replayed => unless replayed.previous.earlier.length == 1 do
      throw (IO.userError "recorded finite history retry replay lost its earlier attempt")
  | .error _ => throw (IO.userError "recorded finite history retry trace did not replay")
  let firstIsBall := match retry.trace with
    | first :: _ => decide (first.query = target)
    | [] => false
  let repeated := retry.trace.any fun exchange => match exchange.query with
    | .inr (.inl question) => decide (question = refinement)
    | _ => false
  unless firstIsBall && !repeated do
    throw (IO.userError "mixed numerical retry repeated its returned refinement")
  let repeatedProduction := retry.trace.any fun exchange => match exchange.query with
    | .inl _ => true
    | _ => false
  match retry.value.result with
  | .error _ => throw (IO.userError "mixed numerical retry did not finish")
  | .ok result =>
      unless !repeatedProduction && !result.common.readings.isEmpty &&
          decide (result.numerical.execution.trace.map (fun exchange => exchange.query) =
            original.numerical.execution.trace.map (fun exchange => exchange.query)) &&
          decide (result.numerical.execution.trace.map (fun exchange => numericalReplyData exchange.reply) =
            original.numerical.execution.trace.map (fun exchange => numericalReplyData exchange.reply)) &&
          (integralBound result.numerical.state.1.cells).lower ==
            (integralBound original.numerical.state.1.cells).lower &&
          (integralBound result.numerical.state.1.cells).upper ==
            (integralBound original.numerical.state.1.cells).upper &&
          result.common.readings.map (fun reading => reading.tag) ==
            original.common.readings.map (fun reading => reading.tag) do
        throw (IO.userError "mixed numerical retry lost its source owners or requested accuracy")
  match retryProgram.replayExact retry.trace with
  | .ok replayed =>
      unless replayed.previous.earlier.length == 1 do
        throw (IO.userError "mixed retry replay lost its earlier tagged attempt")
      match replayed.result with
      | .error _ => throw (IO.userError "mixed retry replay changed its successful outcome")
      | .ok result =>
          unless !result.common.readings.isEmpty &&
              (integralBound result.numerical.state.1.cells).lower ==
                (integralBound original.numerical.state.1.cells).lower &&
              (integralBound result.numerical.state.1.cells).upper ==
                (integralBound original.numerical.state.1.cells).upper do
            throw (IO.userError "mixed retry replay changed the actual comparison")
  | .error _ => throw (IO.userError "mixed retry trace failed exact replay")

/-- A production-derived common-child miss retains its actual bank and pending refinement across retries. -/
private def checkMixedNumericalCommonStop : IO Unit := do
  let input := { mixedInput with numericalRequest := tighterNumerical }
  let program := Runner.Numerical.computation input
  let oracle := Runner.Numerical.originalReply input
  let original := program.run oracle
  let expected ← match original.value with
    | .ok result => pure result
    | .error _ => throw (IO.userError "common history fixture rejected original replies")
  let child ← match expected.numerical.execution.trace.find? (fun exchange => match exchange.query with
      | .inr _ => true
      | .inl _ => false) with
    | some exchange => match exchange.query with
      | .inr (_, child) => pure child
      | .inl _ => throw (IO.userError "common history selected a fresh query")
    | none => throw (IO.userError "production-derived common bank had no missing child")
  let (target, savedState) ← match original.trace.find? (fun exchange => match exchange.query with
      | .inr (.inl (point, .ball _)) => decide (point.val = child.val.start)
      | _ => false) with
    | some exchange => match exchange.query with
      | .inr (.inl (_, .ball state)) => pure (exchange.query, state)
      | _ => throw (IO.userError "common history selected a non-ball operation")
    | none => throw (IO.userError "common history miss did not request its Gaussian ball")
  let wrong : Runner.Numerical.Reply input := .inl (.inl (Runner.Model.originalReply input.production.retained 0))
  let reject (question : Runner.Numerical.Question input) : Runner.Numerical.Reply input :=
    if question = target then wrong else oracle question
  let failed := program.run reject
  let failure ← match failed.value with
    | .error failure => pure failure
    | .ok _ => throw (IO.userError "common history accepted a wrong ball")
  let (originalBank, originalChildren) ← match failure with
  | .numericalStop _ _ (.common _ _ _ _ _ _ refinement _ commonBank _ _ stopped) _ =>
      unless !commonBank.isEmpty &&
          (NumericalPoint.findSufficient commonBank stopped.failed.val.child.start tighterNumerical).isNone do
        throw (IO.userError "common history did not retain its actual missing bank entry")
      match stopped.reason with
      | .pending pending => unless pending.refined.val == savedState do
          throw (IO.userError "common history changed its returned Gaussian refinement")
      | .initial _ => throw (IO.userError "common history lost its pending refinement")
      pure (commonBank, refinement.entries.map (fun entry => entry.child))
  | _ => throw (IO.userError "common history failed outside its common stage")
  let owner ← match HistoryRetry.ofFailure input failure with
    | some owner => pure owner
    | none => throw (IO.userError "common history lost its retry owner")
  let failedAgain := (HistoryRetry.computationProgress input owner).run reject
  match failedAgain.value.result with
  | .error (.numericalStop _ _ (.common _ _ _ _ _ _ refinement _ commonBank _ _ stopped) _) =>
      unless decide (commonBank = originalBank) &&
          decide (refinement.entries.map (fun entry => entry.child) = originalChildren) do
        throw (IO.userError "repeated common failure changed its bank or refinement")
      match stopped.reason with
      | .pending pending => unless pending.refined.val == savedState do
          throw (IO.userError "repeated common failure changed its saved Gaussian refinement")
      | .initial _ => throw (IO.userError "repeated common failure lost its pending refinement")
  | _ => throw (IO.userError "repeated common failure changed its owner")
  let next ← match HistoryRetry.Outcome.next input failedAgain.value with
    | some next => pure next
    | none => throw (IO.userError "common history repeated failure lost its retry owner")
  unless failedAgain.trace.length == 1 &&
      decide (failedAgain.trace.map (fun exchange => exchange.query) = [target]) do
    throw (IO.userError "common history retry repeated its retained refinement")
  let retried := (HistoryRetry.computationProgress input next).run oracle
  match retried.value.result with
  | .error _ => throw (IO.userError "common history retry rejected original replies")
  | .ok actual =>
      let replyData (reply : NumericalFrontier.Continuous.Observation.Continuation.Reply
          (Runner.Numerical.Prepared input) (Runner.Numerical.NumericalBank input) input.numericalRequest) :
          Sum (Partition.Interval × NumericalPoint Real.source)
            (List (NumericalPoint Real.source) × Partition.Interval × NumericalPoint Real.source) :=
        match reply with
        | .inl fresh => .inl (fresh.entry.val, fresh.point.val)
        | .inr ⟨bank, common⟩ => .inr (bank, common.query.val, common.point.val.val)
      unless decide (actual.numerical.execution.trace.map (fun exchange => exchange.query) =
          expected.numerical.execution.trace.map (fun exchange => exchange.query)) &&
          decide (actual.numerical.execution.trace.map (fun exchange => replyData exchange.reply) =
            expected.numerical.execution.trace.map (fun exchange => replyData exchange.reply)) &&
          (integralBound actual.numerical.state.1.cells).lower ==
            (integralBound expected.numerical.state.1.cells).lower &&
          (integralBound actual.numerical.state.1.cells).upper ==
            (integralBound expected.numerical.state.1.cells).upper do
        throw (IO.userError "common history retry changed the original requested history")
  match (HistoryRetry.computationProgress input next).replayExact retried.trace with
  | .ok _ => pure ()
  | .error _ => throw (IO.userError "common history retry failed exact replay")

/-- A retry that reaches a later failed question retains the enlarged original prefix. -/
private def checkMixedLaterStop : IO Unit := do
  let original := mixedProgram.run mixedOracle
  let questions := original.trace.filterMap fun exchange => match exchange.query with
    | .inr (.inl question) => some question
    | _ => none
  let (first, later) ← match questions with
    | first :: _ :: later :: _ =>
        match first.2, later.2 with
        | .refine _ _ _, .refine _ _ _ =>
            if first.1.val != later.1.val then pure (first, later)
            else throw (IO.userError "later-stop fixture did not reach a distinct point")
        | _, _ => throw (IO.userError "later-stop fixture did not reach two refinements")
    | _ => throw (IO.userError "later-stop fixture did not reach two numerical points")
  let firstTarget : Runner.Numerical.Question mixedInput := .inr (.inl first)
  let laterTarget : Runner.Numerical.Question mixedInput := .inr (.inl later)
  let rejectFirst (question : Runner.Numerical.Question mixedInput) : Runner.Numerical.Reply mixedInput :=
    if question = firstTarget then .inl (.inl (Runner.Model.originalReply firstRetained 0)) else mixedOracle question
  let failed := mixedProgram.run rejectFirst
  let initial ← match failed.value with
    | .error (.numericalStop _ _ stopped _) => pure stopped
    | _ => throw (IO.userError "later-stop fixture did not fail its first numerical query")
  let owner ← match failed.value with
    | .error failure => match HistoryRetry.ofFailure mixedInput failure with
      | some retryOwner => pure retryOwner
      | none => throw (IO.userError "later-stop fixture lost the first retry owner")
    | .ok _ => throw (IO.userError "later-stop fixture accepted its first bad reply")
  let initialTagged := failed.trace.filter fun exchange => match exchange.query with
    | .inr (.inl _) => true
    | _ => false
  unless sameHistoryAttempts owner.execution.trace initialTagged do
    throw (IO.userError "later-stop initial owner changed its tagged questions or replies")
  let suffix : Query.Basic.Trace (Runner.Numerical.Question mixedInput) (Runner.Numerical.Reply mixedInput) :=
    [⟨firstTarget, rejectFirst firstTarget⟩]
  match mixedProgram.replay (failed.trace ++ suffix) with
  | .ok (.error (.numericalStop production execution stopped _), remaining) =>
      unless sameHistoryAttempts remaining suffix && sameHistoryAttempts execution.trace owner.execution.trace &&
          decide (stoppedQuestion stopped = stoppedQuestion initial) &&
          sameProduction production owner.production do
        throw (IO.userError "later-stop initial replay changed its owner, attempt or retained suffix")
  | _ => throw (IO.userError "later-stop initial attempt did not replay its numerical failure")
  match mixedProgram.replayExact (failed.trace ++ suffix) with
  | .error (.trailing question) => unless decide (question = firstTarget) do
      throw (IO.userError "later-stop initial replay reported the wrong trailing question")
  | _ => throw (IO.userError "later-stop initial exact replay accepted a trailing question")
  let rejectLater (question : Runner.Numerical.Question mixedInput) : Runner.Numerical.Reply mixedInput :=
    if question = laterTarget then .inl (.inl (Runner.Model.originalReply firstRetained 0)) else mixedOracle question
  let second := (HistoryRetry.computationProgress mixedInput owner).run rejectLater
  let stopped ← match second.value.result with
    | .error (.numericalStop _ _ stopped _) => pure stopped
    | _ => throw (IO.userError "retry did not stop at its later numerical query")
  unless decide (stoppedQuestion stopped ≠ stoppedQuestion initial) &&
      decide ((stoppedBefore initial).length < (stoppedBefore stopped).length) &&
      second.trace.any (fun exchange => decide (exchange.query = firstTarget)) &&
      second.trace.any (fun exchange => decide (exchange.query = laterTarget)) do
    throw (IO.userError "later stop lost the newly completed original prefix")
  let next ← match HistoryRetry.Outcome.next mixedInput second.value with
    | some retryOwner => pure retryOwner
    | none => throw (IO.userError "later stop did not retain its retry owner")
  unless next.earlier.length == 1 && sameHistoryAttempts next.execution.trace second.value.execution.trace &&
      sameHistoryAttempts second.trace second.value.execution.trace &&
      sameProduction next.production owner.production do
    throw (IO.userError "later stop lost its ordered tagged attempts")
  match next.earlier with
  | [saved] => unless sameHistoryAttempts saved.trace owner.execution.trace do
      throw (IO.userError "later stop changed a saved question or reply")
  | _ => throw (IO.userError "later stop changed its earlier attempts")
  let corrected := second.trace.map fun exchange => ⟨exchange.query, mixedOracle exchange.query⟩
  if sameHistoryAttempts second.trace corrected then
    throw (IO.userError "later stop did not retain its wrong reply payload")
  let secondProgram := HistoryRetry.computationProgress mixedInput owner
  match secondProgram.replay (second.trace ++ suffix) with
  | .ok (replayed, remaining) =>
      unless sameHistoryAttempts remaining suffix &&
          sameHistoryAttempts replayed.execution.trace second.value.execution.trace &&
          sameProduction replayed.previous.production owner.production do
        throw (IO.userError "later stop replay changed its attempt, owner or retained suffix")
      match replayed.result with
      | .error (.numericalStop _ _ replayedStop _) =>
          unless decide (stoppedQuestion replayedStop = stoppedQuestion stopped) &&
              decide (stoppedBefore replayedStop = stoppedBefore stopped) do
            throw (IO.userError "later stop replay changed its stopped occurrence or prefix")
      | _ => throw (IO.userError "later stop replay changed its failure")
  | .error _ => throw (IO.userError "later stop attempt did not replay")
  match secondProgram.replayExact (second.trace ++ suffix) with
  | .error (.trailing question) => unless decide (question = firstTarget) do
      throw (IO.userError "later stop replay reported the wrong trailing question")
  | _ => throw (IO.userError "later stop exact replay accepted a trailing question")
  let finished := (HistoryRetry.computationProgress mixedInput next).run mixedOracle
  match original.value, finished.value.result with
  | .ok expected, .ok actual =>
      unless decide (actual.numerical.execution.trace.map (fun exchange => exchange.query) =
          expected.numerical.execution.trace.map (fun exchange => exchange.query)) &&
          decide (actual.numerical.execution.trace.map (fun exchange => numericalReplyData exchange.reply) =
            expected.numerical.execution.trace.map (fun exchange => numericalReplyData exchange.reply)) &&
          (integralBound actual.numerical.state.1.cells).lower ==
            (integralBound expected.numerical.state.1.cells).lower &&
          (integralBound actual.numerical.state.1.cells).upper ==
            (integralBound expected.numerical.state.1.cells).upper do
        throw (IO.userError "later-stop retry changed the original history or integral bounds")
  | _, _ => throw (IO.userError "later-stop retry did not reach the final comparison")
  let finalProgram := HistoryRetry.computationProgress mixedInput next
  match finalProgram.replay (finished.trace ++ suffix) with
  | .ok (replayed, remaining) =>
      unless sameHistoryAttempts remaining suffix &&
          sameProduction replayed.previous.production next.production do
        throw (IO.userError "completed later-stop replay changed its owner or retained suffix")
      match replayed.result, finished.value.result with
      | .ok replayedResult, .ok actual =>
          unless decide (replayedResult.numerical.execution.trace.map (fun exchange => exchange.query) =
              actual.numerical.execution.trace.map (fun exchange => exchange.query)) &&
              decide (replayedResult.numerical.execution.trace.map (fun exchange => numericalReplyData exchange.reply) =
                actual.numerical.execution.trace.map (fun exchange => numericalReplyData exchange.reply)) &&
              decide (replayedResult.leftBank = actual.leftBank) &&
              decide (replayedResult.rightBank = actual.rightBank) do
            throw (IO.userError "completed later-stop replay changed its history or cached right bank")
      | _, _ => throw (IO.userError "completed later-stop replay changed its successful outcome")
  | .error _ => throw (IO.userError "completed later-stop attempt did not replay")
  match finalProgram.replayExact (finished.trace ++ suffix) with
  | .error (.trailing question) => unless decide (question = firstTarget) do
      throw (IO.userError "completed later-stop replay reported the wrong trailing question")
  | _ => throw (IO.userError "completed later-stop exact replay accepted a trailing question")

/-- A later common failure retains every earlier tagged history and common attempt. -/
private def checkMixedHistoryCommonHandoff : IO Unit := do
  let input := { mixedInput with pointRequest := tighterPoint }
  let program := Runner.Numerical.computation input
  let oracle := Runner.Numerical.originalReply input
  let original := program.run oracle
  let first ← match original.trace.find? (fun exchange => match exchange.query with
      | .inr (.inl (_, .refine _ _ _)) => true
      | _ => false) with
    | some exchange => pure exchange.query
    | none => throw (IO.userError "history/common fixture did not request a numerical refinement")
  let commonBall ← match original.trace.find? (fun exchange => match exchange.query with
      | .inr (.inr (_, .inr (_, .ball _))) => true
      | _ => false) with
    | some exchange => pure exchange.query
    | none => throw (IO.userError "history/common fixture did not request a common Gaussian ball")
  let wrong : Runner.Numerical.Reply input := .inl (.inl (Runner.Model.originalReply firstRetained 0))
  let rejectFirst (question : Runner.Numerical.Question input) : Runner.Numerical.Reply input :=
    if question = first then wrong else oracle question
  let initial := program.run rejectFirst
  let owner ← match initial.value with
    | .error failure => match HistoryRetry.ofFailure input failure with
      | some retryOwner => pure retryOwner
      | none => throw (IO.userError "history/common fixture lost its stopped numerical owner")
    | .ok _ => throw (IO.userError "history/common fixture accepted its first bad reply")
  let rejectBall (question : Runner.Numerical.Question input) : Runner.Numerical.Reply input :=
    if question = commonBall then wrong else oracle question
  let history := (HistoryRetry.computationProgress input owner).run rejectBall
  match history.value.result with
  | .error (.common _ _ _ stopped _ _ _ _ _) =>
      match stopped.reason.reason with
      | .pending _ _ => pure ()
      | _ => throw (IO.userError "history/common fixture lost the returned common refinement")
  | _ => throw (IO.userError "history retry did not reach the expected common failure")
  let commonOwner ← match HistoryRetry.CommonRequest.ofExecution input history with
    | some retryOwner => pure retryOwner
    | none => throw (IO.userError "common failure lost its preceding history outcome")
  let current := commonOwner.current
  let direct := (Runner.Numerical.Retry.source input current).run
    (Runner.Numerical.Retry.sourceOracle input current rejectBall)
  let failedQuestion ← match direct.trace with
    | exchange :: _ => pure exchange.query
    | [] => throw (IO.userError "common retry did not expose its retained point request")
  let depth := Runner.Numerical.Retry.depth input current.production
  let left := Runner.Numerical.Retry.left input current.production
  let right := current.numerical.state.1
  let effectiveLeft := Runner.Numerical.Retry.effectiveLeft input current.production
  let effectiveRight := Runner.Numerical.Retry.effectiveRight input current.numerical
  if matching : current.stopped.reason.failed = current.stopped.failed then
    match Points.Cached.pendingView depth left right effectiveLeft effectiveRight input.pointRequest
        current.savedLeft current.savedRight current.stopped.reason current.stopped.failed matching with
    | .error _ => throw (IO.userError "normalized pending view rejected the retained receipt")
    | .ok view =>
        let expected : Points.Query :=
          .inr (Points.tag depth left right current.stopped.failed, .ball view.val.next.val)
        unless decide (failedQuestion = expected) do
          throw (IO.userError "normalized pending view changed the retained ball request")
  else throw (IO.userError "common retry's retained failure named a different occurrence")
  let different ← match current.stopped.after.find? (fun index => decide (index ≠ current.stopped.failed)) with
    | some index => pure index
    | none => throw (IO.userError "common retry fixture lacks a different later occurrence")
  let mismatched := { current.stopped.reason with failed := different }
  let indexEq : DecidableEq (Points.Cached.PendingIndex depth left right) :=
    inferInstanceAs (DecidableEq (Fin (NumericalFrontier.Common.Observation.Independent.occurrences left right).length))
  match Points.Cached.pendingView depth left right effectiveLeft effectiveRight input.pointRequest
      current.savedLeft current.savedRight mismatched different rfl with
  | .error (.occurrence reported failed _) =>
      match indexEq reported current.stopped.failed, indexEq failed different with
      | .isTrue _, .isTrue _ => pure ()
      | _, _ => throw (IO.userError "pending view changed the reported or failed occurrence")
  | _ => throw (IO.userError "pending view accepted a different reported occurrence")
  let invalidReason := { current.stopped.reason with reason := .source (.owner failedQuestion) }
  let invalidStopped := { current.stopped with reason := invalidReason }
  let invalidCurrent := { current with stopped := invalidStopped }
  let invalidOwner := { commonOwner with current := invalidCurrent }
  let invalid := (HistoryRetry.commonComputation input invalidOwner).run oracle
  match invalid.value.execution.value with
  | .error impossible => nomatch impossible
  | .ok execution => match execution.value with
    | .invalid (.pending (.unavailable (.owner question))) =>
        unless decide (question = failedQuestion) && execution.trace.isEmpty && invalid.trace.isEmpty do
          throw (IO.userError "invalid common retry changed its source failure or issued a request")
    | _ => throw (IO.userError "common retry accepted a failure without a pending refinement")
  match HistoryRetry.CommonOutcome.next input invalid.value with
  | none => pure ()
  | some _ => throw (IO.userError "invalid common retry produced a continuation")
  unless decide (commonOwner.history.value.previous.execution.trace.map (fun exchange => exchange.query) =
      owner.execution.trace.map (fun exchange => exchange.query)) &&
      decide (commonOwner.history.value.execution.trace.map (fun exchange => exchange.query) =
        history.value.execution.trace.map (fun exchange => exchange.query)) &&
      decide (commonOwner.history.trace.map (fun exchange => exchange.query) =
        history.trace.map (fun exchange => exchange.query)) do
    throw (IO.userError "common retry lost its original tagged history attempts")
  match commonOwner.history.trace.find? (fun exchange => decide (exchange.query = commonBall)) with
  | some exchange => match exchange.reply with
    | .inl (.inl _) => pure ()
    | _ => throw (IO.userError "common handoff lost the actual wrong outer reply")
  | none => throw (IO.userError "common handoff lost the failed tagged request")
  let firstCommon := (HistoryRetry.commonComputation input commonOwner).run rejectBall
  match firstCommon.value.execution.value with
  | .error impossible => nomatch impossible
  | .ok execution => match execution.value with
    | .pending _ => pure ()
    | _ => throw (IO.userError "common retry did not retain the repeated ball failure")
  let next ← match HistoryRetry.CommonOutcome.next input firstCommon.value with
    | some retryOwner => pure retryOwner
    | none => throw (IO.userError "repeated common failure lost its retry owner")
  unless next.earlier.length == 1 &&
      decide (next.history.value.execution.trace.map (fun exchange => exchange.query) =
        history.value.execution.trace.map (fun exchange => exchange.query)) do
    throw (IO.userError "repeated common retry lost earlier history or common work")
  match next.earlier with
  | [⟨_, execution⟩] =>
      match execution.trace with
      | [exchange] => match exchange.reply with
        | .inl (.inl _) => pure ()
        | _ => throw (IO.userError "repeated common retry changed its wrong outer reply")
      | _ => throw (IO.userError "repeated common retry changed its tagged attempt")
  | _ => throw (IO.userError "repeated common retry lost its ordered tagged attempt")
  let finalProgram := HistoryRetry.commonComputation input next
  let final := finalProgram.run oracle
  match final.value.execution.value with
  | .error impossible => nomatch impossible
  | .ok execution => match execution.value with
    | .completed _ _ common _ =>
        let production := next.current.production
        let numerical := next.current.numerical
        let leftBound := integralBound production.comparison.left.cells
        let rightBound := integralBound numerical.state.1.cells
        unless decide (Fraction.abs (production.recorded.observation.selected.sample.re - rightBound.midpoint) ≤
            leftBound.width + rightBound.width + common.pointBudget) &&
            decide (common.pointBudget ≤ tighterPoint.tolerance +
              Real.tailRadius production.comparison.receipt.selection.depth) do
          throw (IO.userError "resumed common readings did not pay for the integral comparison")
    | _ => throw (IO.userError "common handoff did not finish the original batch")
  let laterQuestion ← match final.trace.find? (fun exchange => match exchange.query with
      | .inr (.inr (_, .inr (_, .ball _))) => decide (exchange.query ≠ commonBall)
      | _ => false) with
    | some exchange => pure exchange.query
    | none => throw (IO.userError "common retry fixture did not request a later Gaussian ball")
  let rejectLater (question : Runner.Numerical.Question input) : Runner.Numerical.Reply input :=
    if question = laterQuestion then wrong else oracle question
  let later := finalProgram.run rejectLater
  match later.value.execution.value with
  | .error impossible => nomatch impossible
  | .ok execution => match execution.value with
    | .later _ stopped =>
        unless decide (stopped.reason.failed = stopped.failed) do
          throw (IO.userError "later common stop changed its failed occurrence")
    | _ => throw (IO.userError "common retry did not retain a later stopped occurrence")
  let afterLater ← match HistoryRetry.CommonOutcome.next input later.value with
    | some retryOwner => pure retryOwner
    | none => throw (IO.userError "later common stop lost its retry owner")
  unless afterLater.earlier.length == 2 do
    throw (IO.userError "later common stop lost its earlier attempts")
  let completedLater := (HistoryRetry.commonComputation input afterLater).run oracle
  match completedLater.value.execution.value with
  | .error impossible => nomatch impossible
  | .ok execution => match execution.value with
    | .completed _ _ _ _ => pure ()
    | _ => throw (IO.userError "later common stop did not resume to completion")
  match finalProgram.replayExact final.trace with
  | .ok replayed => unless replayed.previous.earlier.length == 1 do
      throw (IO.userError "common retry replay lost its earlier actual attempt")
  | .error _ => throw (IO.userError "common handoff trace did not replay")

/-- Paired continuation keeps the actual mixed comparison and both ordered paired stages. -/
private def checkMixedPaired : IO Unit := do
  let pairedInput : Runner.Numerical.Paired.Input firstPolicy secondPolicy firstSchedule secondSchedule 0 0 :=
    ⟨mixedInput, tighterPoint, [], none⟩
  let program := Runner.Numerical.Paired.computation pairedInput
  let execution := program.run (Runner.Numerical.originalReply mixedInput)
  match execution.value with
  | .common mixed result _ frontier common =>
      unless !mixed.trace.isEmpty && !result.common.readings.isEmpty &&
          !frontier.value.completed.isEmpty && frontier.value.pending.isEmpty && frontier.value.failure.isNone &&
          !common.value.completed.isEmpty && common.value.pending.isEmpty && common.value.failure.isNone do
        throw (IO.userError "paired mixed run lost its returned comparison or completed points")
      let directCommon := Runner.Numerical.Paired.common pairedInput result []
      let directExecution := directCommon.run (Runner.Numerical.originalReply mixedInput)
      unless !directExecution.trace.isEmpty && !directExecution.value.completed.isEmpty &&
          directExecution.value.pending.isEmpty && directExecution.value.failure.isNone do
        throw (IO.userError "direct common pairing lost its returned work")
      match directCommon.replayExact directExecution.trace with
      | .ok returned =>
          unless decide (returned.completed.map (fun entry => entry.occurrence.val.rightPoint.point) =
              directExecution.value.completed.map (fun entry => entry.occurrence.val.rightPoint.point)) &&
              decide (returned.pending.map (fun entry => entry.val.rightPoint.point) =
                directExecution.value.pending.map (fun entry => entry.val.rightPoint.point)) &&
              returned.failure.isNone do
            throw (IO.userError "direct common pairing did not replay its completed work")
      | .error _ => throw (IO.userError "direct common pairing did not replay")
      match directExecution.trace, mixed.trace with
      | first :: _, mixedFirst :: _ =>
          match directCommon.replayExact [] with
          | .error (.missing expected) =>
              unless decide (expected = first.query) do
                throw (IO.userError "direct common replay missed the wrong question")
          | _ => throw (IO.userError "direct common replay accepted a missing question")
          match directCommon.replayExact [⟨mixedFirst.query, first.reply⟩] with
          | .error (.mismatch expected actual _) =>
              unless decide (expected = first.query) && decide (actual = mixedFirst.query) do
                throw (IO.userError "direct common replay reported the wrong mismatched questions")
          | _ => throw (IO.userError "direct common replay accepted a mismatched question")
          match directCommon.replayExact [⟨first.query, mixedFirst.reply⟩] with
          | .ok stopped =>
              match stopped.failure with
              | some (.operation _) =>
                  unless !stopped.pending.isEmpty do
                    throw (IO.userError "direct common failure lost its pending occurrence")
              | _ => throw (IO.userError "direct common failure lost its original operation")
          | .error _ => throw (IO.userError "direct common failure did not replay")
      | _, _ => throw (IO.userError "direct common fixture lacked source requests")
      match program.replayExact execution.trace with
      | .ok (.common replayMixed _ _ replayFrontier replayCommon) =>
          unless decide (replayMixed.trace.map (fun exchange => exchange.query) =
              mixed.trace.map (fun exchange => exchange.query)) &&
              decide (replayFrontier.trace.map (fun exchange => exchange.query) =
                frontier.trace.map (fun exchange => exchange.query)) &&
              decide (replayCommon.trace.map (fun exchange => exchange.query) =
                common.trace.map (fun exchange => exchange.query)) do
            throw (IO.userError "paired replay changed the original stage request partitions")
      | _ => throw (IO.userError "paired mixed execution did not replay")
      match mixed.trace, frontier.trace with
      | mixedFirst :: _, frontierFirst :: _ =>
          match program.replayExact mixed.trace with
          | .error (.missing expected) =>
              unless decide (expected = frontierFirst.query) do
                throw (IO.userError "paired replay missed the wrong frontier question")
          | _ => throw (IO.userError "paired replay accepted a missing frontier question")
          let malformed := mixed.trace ++ [⟨mixedFirst.query, frontierFirst.reply⟩]
          match program.replayExact malformed with
          | .error (.mismatch expected actual _) =>
              unless decide (expected = frontierFirst.query) && decide (actual = mixedFirst.query) do
                throw (IO.userError "paired replay reported the wrong mismatched questions")
          | _ => throw (IO.userError "paired replay accepted a mismatched frontier question")
          match program.replayExact (execution.trace ++ [mixedFirst]) with
          | .error (.trailing actual) =>
              unless decide (actual = mixedFirst.query) do
                throw (IO.userError "paired replay reported the wrong trailing question")
          | _ => throw (IO.userError "paired replay accepted a trailing question")
      | _, _ => throw (IO.userError "paired replay fixture lacked mixed or frontier requests")
      match Runner.Numerical.Paired.Outcome.continuation pairedInput execution.value
          runnerRequest 2 firstRequest mixedNumericalRequest pointRequest tighterPoint with
      | none => throw (IO.userError "paired mixed execution lost its continuation")
      | some next =>
          let repeated := (Runner.Numerical.Paired.computation next).run
            (Runner.Numerical.originalReply next.mixed)
          match repeated.value with
          | .common _ _ _ repeatedFrontier repeatedCommon =>
              unless repeated.trace.isEmpty && repeatedFrontier.value.failure.isNone &&
                  repeatedCommon.value.failure.isNone do
                throw (IO.userError "adequate paired continuation did not reuse the returned pair bank")
          | _ => throw (IO.userError "adequate paired continuation did not complete")
      let secondTag ← match frontier.value.completed with
        | _ :: second :: _ => pure second.occurrence.val.item.point
        | _ => throw (IO.userError "paired mixed frontier did not contain two occurrences")
      let before := frontier.trace.takeWhile fun exchange => match exchange.query with
        | .inr (.inl (point, .refine _ _ _)) => point.val != secondTag
        | _ => true
      let target ← match frontier.trace.drop before.length with
        | exchange :: _ => pure exchange.query
        | _ => throw (IO.userError "second paired point did not request an imaginary refinement")
      let failedTrace := mixed.trace ++ before ++
        [⟨target, .inl (.inl (Runner.Model.originalReply firstRetained 0))⟩]
      match program.replayExact failedTrace with
      | .ok (.frontier _ _ _ failed) =>
          match failed.value.failure with
          | some (.operation _) =>
              unless !failed.value.completed.isEmpty && !failed.value.pending.isEmpty &&
                  decide (failed.value.completed.length < failed.value.bank.length) do
                throw (IO.userError "paired failure lost its completed or partially attached state")
          | _ => throw (IO.userError "paired failure did not retain the wrong outer operation")
      | _ => throw (IO.userError "paired replay did not stop at the wrong outer operation")
      -- `before` ends immediately before the second point's imaginary refinement.
      let afterRefinement := frontier.trace.drop before.length
      let refinement ← match afterRefinement with
        | exchange :: _ => pure exchange
        | [] => throw (IO.userError "paired second point did not refine its imaginary coordinate")
      let afterFirst := afterRefinement.drop 1
      let beforeBall := afterFirst.takeWhile fun exchange => match exchange.query with
        | .inr (.inl (point, .ball _)) => point.val != secondTag
        | _ => true
      let ball ← match afterFirst.drop beforeBall.length with
        | exchange :: _ => pure exchange.query
        | _ => throw (IO.userError "paired second point did not read its refined Gaussian ball")
      let ballState ← match ball with
        | .inr (.inl (_, .ball state)) => pure state
        | _ => throw (IO.userError "paired ball test selected a different operation")
      let ballFailureTrace := mixed.trace ++ before ++ [refinement] ++ beforeBall ++
        [⟨ball, .inl (.inl (Runner.Model.originalReply firstRetained 0))⟩]
      match program.replayExact ballFailureTrace with
      | .ok failedOutcome =>
          match failedOutcome with
          | .frontier _ _ _ failed =>
              match failed.value.failure with
              | some (.pending receipt (.operation _)) =>
                  unless receipt.next.val == ballState &&
                      !failed.value.completed.isEmpty && !failed.value.pending.isEmpty do
                    throw (IO.userError "paired ball failure lost its completed and pending occurrences")
                  match Runner.Numerical.Paired.Outcome.continuation pairedInput failedOutcome
                      runnerRequest 2 firstRequest mixedNumericalRequest pointRequest tighterPoint with
                  | none => throw (IO.userError "paired ball failure lost its pending refinement")
                  | some next =>
                      let retry := (Runner.Numerical.Paired.computation next).run
                        (Runner.Numerical.originalReply next.mixed)
                      let firstIsBall := match retry.trace with
                        | first :: _ => match first.query with
                            | .inr (.inl (point, .ball state)) => point.val == secondTag && state == ballState
                            | _ => false
                        | [] => false
                      let repeated := retry.trace.any fun exchange => match exchange.query with
                        | .inr (.inl (point, .refine _ _ _)) => point.val == secondTag
                        | _ => false
                      unless firstIsBall && !repeated do
                        throw (IO.userError "paired ball retry repeated its returned imaginary refinement")
                      match retry.value with
                      | .common _ _ _ first second =>
                          unless first.value.failure.isNone && second.value.failure.isNone do
                            throw (IO.userError "paired ball retry retained a failure")
                      | _ => throw (IO.userError "paired ball retry did not finish")
              | _ => throw (IO.userError "paired ball failure lost its wrong outer operation")
          | _ => throw (IO.userError "paired ball failure stopped outside its original frontier")
      | _ => throw (IO.userError "paired ball failure trace did not replay")
  | _ => throw (IO.userError "paired mixed execution did not complete")

/-- Exercise production, numerical histories, retries and their common comparison. -/
public def run : IO Unit := do
  let mixedExecution := mixedProgram.run mixedOracle
  let mixedResult ← match mixedExecution.value with
    | .error _ => throw (IO.userError "combined production and numerical exponential observation failed")
    | .ok result => pure result
  let firstProduction ← match mixedExecution.trace with
    | ⟨.inl question, _⟩ :: _ => pure question
    | _ => throw (IO.userError "mixed observation did not begin with its production request")
  let numericalReply ← match mixedExecution.trace.find? (fun exchange => match exchange.reply with
      | .inr (.inl _) => true
      | _ => false) with
    | some ⟨_, .inr (.inl reply)⟩ => pure reply
    | _ => throw (IO.userError "mixed observation did not retain a numerical reply")
  let wrongProduction (question : Runner.Numerical.Question mixedInput) : Runner.Numerical.Reply mixedInput :=
    if question = .inl firstProduction then .inr (.inl numericalReply) else mixedOracle question
  let rejectedProduction := mixedProgram.run wrongProduction
  match rejectedProduction.value with
  | .error (.productionOperation question) =>
      unless decide (question = firstProduction) && rejectedProduction.trace.length == 1 do
        throw (IO.userError "production failure lost its first operation or issued later requests")
      match mixedProgram.replayExact rejectedProduction.trace with
      | .ok (.error (.productionOperation replayed)) =>
          unless decide (replayed = firstProduction) do
            throw (IO.userError "production failure replay changed the failed operation")
      | _ => throw (IO.userError "production failure trace did not replay")
  | _ => throw (IO.userError "mixed observation accepted a wrong production reply")
  unless !mixedResult.production.recorded.trace.isEmpty && !mixedResult.common.readings.isEmpty do
    throw (IO.userError "mixed exponential comparison lost its actual original owners or common readings")
  let exactBound := integralBound mixedResult.production.comparison.left.cells
  let numericalBound := integralBound mixedResult.numerical.state.1.cells
  unless decide (Fraction.abs (mixedResult.production.recorded.observation.selected.sample.re -
      numericalBound.midpoint) ≤ exactBound.width + numericalBound.width + mixedResult.common.pointBudget) do
    throw (IO.userError "returned common readings did not pay for the mixed integration comparison")
  unless decide (mixedResult.common.pointBudget ≤ pointRequest.tolerance +
      Real.tailRadius mixedResult.production.comparison.receipt.selection.depth) do
    throw (IO.userError "mixed exponential common budget exceeded its selected finite-tail bound")
  match mixedProgram.replayExact mixedExecution.trace with
  | .ok (.ok _) => pure ()
  | _ => throw (IO.userError "mixed exponential production/numerical trace did not replay")
  checkFreshProduction
  checkMixedRepeat mixedResult
  checkSavedRefinement mixedResult
  checkMixedChangedProduction mixedResult
  checkMixedTighterPoints mixedResult
  checkMixedMesh mixedResult
  checkFiniteCommonPoints mixedResult
  checkMixedFailure mixedResult
  checkMixedPendingBall mixedResult
  checkMixedRefinementStop
  checkMixedNumericalStop
  checkMixedNumericalCommonStop
  checkMixedLaterStop
  checkMixedHistoryCommonHandoff
  checkMixedPaired

end TestPurelib.Integration.Exponential.Program.Source.Numerical
