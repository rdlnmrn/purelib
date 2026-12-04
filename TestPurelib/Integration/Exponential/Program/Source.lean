module
import Purelib.Integration.Exponential.Program.Source
import Purelib.Integration.Exponential.Program.Source.Comparison
import Purelib.Integration.Exponential.Program.Source.Observation
import Purelib.Integration.Exponential.Program.Source.Observation.StageComparison
import Purelib.Integration.Exponential.Program.Source.Observation.Runner
public import Purelib.Integration.Exponential.Program.Source.Observation.Runner.Full
import Purelib.Integration.Exponential.Program.Source.Observation.Runner.Paired
import Purelib.Integration.Exponential.Real

/-! Original cached exponential stages retain their own source-linked enclosures. -/

namespace TestPurelib.Integration.Exponential.Program.Source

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
open Purelib.Approximation.Gaussian.Exponential.Horner
open Purelib.CCL.Progressive.IntegrationReplay
open Purelib.Computation.Query (Protocol)
open Purelib.Integration.Program.Gaussian.CCL.Replay.Observation

/-- Distinct original geometry policies and positive-stride schedules. -/
@[expose] public def firstPolicy : Geometry.Policy := Geometry.Policy.fixedCuts []
/-- A distinct geometry with one interior cut. -/
@[expose] public def secondPolicy : Geometry.Policy := Geometry.Policy.fixedCuts [1 / 2]
/-- The first exponential stage schedule. -/
@[expose] public def firstSchedule : PositiveStride := ⟨0, 0⟩
/-- The second exponential stage schedule. -/
@[expose] public def secondSchedule : PositiveStride := ⟨1, 1⟩

/-- Independent requests for the original program stages. -/
@[expose] public def firstRequest : AccuracyRequest := ⟨8, by decide⟩
/-- The accuracy request for the second stage. -/
@[expose] public def secondRequest : AccuracyRequest := ⟨4, by decide⟩
/-- The original first exponential stage and its source frontier. -/
@[expose] public def first := Program.Source.build firstPolicy firstSchedule 0 0 firstRequest
private def second := Program.Source.build secondPolicy secondSchedule 0 1 secondRequest

/-- The original selected stage with its displayed finite Taylor source reads. -/
private def firstObservation := Source.Observation.computation firstPolicy firstSchedule 0 0 firstRequest
private def firstPreparation := Source.Observation.preparation firstPolicy firstSchedule 0 firstRequest
private def firstOracle := SourceFrontier.Continuous.Observation.originalReply firstPreparation

/-- Independently retained original exponential programs for a source-linked stage comparison. -/
@[expose] public def firstRetained := Program.Retained.canonical firstPolicy firstSchedule 0
/-- The second policy's retained exponential program. -/
@[expose] public def secondRetained := Program.Retained.canonical secondPolicy secondSchedule 0
private def firstStageRequest := StageComparison.Request.make firstRetained 0 firstRequest
/-- The second retained stage and its source request. -/
@[expose] public def secondStageRequest := StageComparison.Request.make secondRetained 1 secondRequest
private def stageComparison := StageComparison.computation firstStageRequest secondStageRequest
private def stageOracle := StageComparison.originalReply firstStageRequest secondStageRequest

/-- The original finite integration observation and its source comparison. -/
@[expose] public def runnerRequest : CertifiedProgram.Request := ⟨0, 1, by decide⟩
private def runnerPrepared := Runner.prepare firstRetained runnerRequest 2
private def runnerComparison := Runner.computation runnerPrepared firstRequest secondStageRequest
private def runnerOracle := Runner.originalReply runnerPrepared firstRequest secondStageRequest

/-- The original runner and both source owners in one actual query execution. -/
@[expose] public def fullInput : Runner.Full.Input firstPolicy secondPolicy firstSchedule secondSchedule 0 0 :=
  ⟨firstRetained, [], runnerRequest, 2, firstRequest, secondStageRequest, []⟩
private def fullProgram := Runner.Full.computation fullInput
private def fullOracle := Runner.Full.originalReply fullInput
private def modelForward (question : Runner.Full.Question fullInput) :=
  (Protocol.query question).map fun reply =>
    (Except.ok reply : Except Empty (Runner.Full.Reply fullInput))
private def modelObservation := Runner.Full.modelObservationCertifiedWith fullInput modelForward

example := Runner.Full.computation_original fullInput
example := Runner.Full.computation_replay fullInput fullOracle
example := Runner.Paired.computation_original fullInput
example := Runner.Paired.computation_replay fullInput

example (result : Runner.Full.Result fullInput) :
    result.recorded.observation.selected.sample =
      result.comparison.leftAnchor.program.approximation.sample result.comparison.receipt.index :=
  Runner.Full.Result.selected_sample_approximation fullInput result

example (result : Runner.Full.Result fullInput) :
    result.recorded.observation.selected.sample =
      Sample.sample 1 (result.selected.val.selection.depth + 1) - 1 :=
  Runner.Full.Result.selected_sample_taylor fullInput result

example (result : Runner.Full.Result fullInput) :
    Gaussian.Equivalence.NamedEquivalent result.comparison.leftAnchor.program.output.name
      Exponential.Equivalence.Reference.exponentialMinusOne :=
  Runner.Full.Result.output_equivalent_existing fullInput result

example (selected : Runner.Full.Selected fullInput)
    (point : SourcePoint (Runner.Full.selectedRequest fullInput selected).source)
    (numerical : NumericalPoint Real.source) (unit : 0 ≤ numerical.point ∧ numerical.point ≤ 1)
    (paired : Paired.PointState numerical unit) (same : point.point = numerical.point) :=
  Runner.Paired.selectedSample_numerical_midpoint_normSq_le fullInput selected point numerical unit paired same

example (selected : Runner.Full.Selected fullInput) (point : SourcePoint fullInput.right.source)
    (numerical : NumericalPoint Real.source) (unit : 0 ≤ numerical.point ∧ numerical.point ≤ 1)
    (paired : Paired.PointState numerical unit) (same : point.point = numerical.point) :=
  Runner.Paired.rightSample_numerical_midpoint_normSq_le fullInput selected point numerical unit paired same

example := Runner.Full.modelObservationCertifiedWith_original fullInput modelForward fullOracle (fun _ => rfl)

example := modelObservation.replayExact_run fullOracle

example : (runnerComparison.run runnerOracle).value =
    .ok (StageComparison.canonical (Runner.stageRequest runnerPrepared firstRequest)
      secondStageRequest) :=
  Runner.computation_original runnerPrepared firstRequest secondStageRequest

example : runnerComparison.replayExact (runnerComparison.run runnerOracle).trace =
    .ok (.ok (StageComparison.canonical (Runner.stageRequest runnerPrepared firstRequest)
      secondStageRequest)) :=
  Runner.computation_replay runnerPrepared firstRequest secondStageRequest

example : (stageComparison.run stageOracle).value =
    .ok (StageComparison.canonical firstStageRequest secondStageRequest) :=
  StageComparison.computation_original firstStageRequest secondStageRequest

example : stageComparison.replayExact (stageComparison.run stageOracle).trace =
    .ok (.ok (StageComparison.canonical firstStageRequest secondStageRequest)) :=
  StageComparison.computation_replay firstStageRequest secondStageRequest

example (compared : StageComparison.Compared firstStageRequest secondStageRequest) :
    Fraction.abs (compared.leftStage.stage.sample.re - compared.rightStage.stage.sample.re) ≤
      (integralBound (StageComparison.retainedFrontier firstStageRequest
        compared.leftStage).cells).width +
        (integralBound (StageComparison.retainedFrontier secondStageRequest
          compared.rightStage).cells).width + compared.common.val.pointBudget :=
  StageComparison.Compared.samples_difference_le firstStageRequest secondStageRequest compared

example (compared : StageComparison.Compared firstStageRequest secondStageRequest) :
    compared.leftStage.stage = firstStageRequest.stage :=
  StageComparison.Compared.left_stage firstStageRequest secondStageRequest compared

example : (firstObservation.run firstOracle).value = .ok first :=
  Source.Observation.computation_original firstPolicy firstSchedule 0 0 firstRequest

example : firstObservation.replayExact (firstObservation.run firstOracle).trace = .ok (.ok first) :=
  Source.Observation.computation_replay firstPolicy firstSchedule 0 0 firstRequest

example : first.stage = first.program.stage 0 := first.stage_eq

example : second.stage = second.program.stage 1 := second.stage_eq

example : (integralBound first.sourceResult.frontier.cells).Contains first.stage.sample.re := first.sample_inside

example : (first.advanceFrontier first.sourceResult.frontier [] firstRequest).frontier =
    first.sourceResult.frontier := by
  have adequate := first.sourceResult.accurate
  rw [first.request_eq] at adequate
  rw [first.advanceFrontier_reused first.sourceResult.frontier [] firstRequest adequate]
  rfl

example : (first.advanceFrontier first.sourceResult.frontier [] secondRequest).request = secondRequest :=
  first.advanceFrontier_request first.sourceResult.frontier [] secondRequest

example : ((Source.Observation.continuation first first.sourceResult.frontier [] secondRequest).run
    (SourceFrontier.Continuous.Observation.Continuation.originalReplyAll
      (Source.Observation.preparation firstPolicy firstSchedule 0 secondRequest))).value =
        .ok (first.advanceFrontier first.sourceResult.frontier [] secondRequest) :=
  Source.Observation.continuation_original first first.sourceResult.frontier [] secondRequest

example := Source.Observation.continuation_replay first first.sourceResult.frontier [] secondRequest

example : (integralBound (first.advanceFrontier first.sourceResult.frontier [] secondRequest).frontier.cells).Contains
    first.stage.sample.re := first.advanceFrontier_sample_contains first.sourceResult.frontier [] secondRequest

example (insufficient : ¬ (integralBound first.sourceResult.frontier.cells).width < secondRequest.tolerance) :
    match first.advanceFrontier first.sourceResult.frontier [] secondRequest with
    | .reused _ _ => False
    | .refined _ retained _ _ _ _ => retained = [] :=
  first.advanceFrontier_cached first.sourceResult.frontier [] secondRequest insufficient

example : first.stage.sample.im = 0 := first.sample_im_zero

example : second.stage.sample.im = 0 := second.sample_im_zero

example : (integralBound second.sourceResult.frontier.cells).Contains second.stage.sample.re := second.sample_inside

example : Fraction.abs (first.stage.sample.re - second.stage.sample.re) ≤
    (integralBound first.sourceResult.frontier.cells).width + (integralBound second.sourceResult.frontier.cells).width +
      (Program.Source.common first second).pointBudget := Program.Source.samples_difference_le first second

example : Real.tailRadius 0 = 4 ∧ Real.tailRadius 3 = (1 / 2 : Fraction.Rational) := by decide +kernel

example : Fraction.abs (first.stage.sample.re - second.stage.sample.re) ≤
    (integralBound first.sourceResult.frontier.cells).width + (integralBound second.sourceResult.frontier.cells).width +
      (Real.tailRadius (Selection.selection firstPolicy firstSchedule 0).depth +
        Real.tailRadius (Selection.selection secondPolicy secondSchedule 1).depth) :=
  Program.Source.samples_difference_le_radii first second

/-- Return a successful finite observation or report its original failure context. -/
private def requireSuccess {Error Value : Type} (message : String) (result : Except Error Value) : IO Value :=
  match result with
  | .error _ => throw (IO.userError message)
  | .ok value => pure value

/-- Check the returned observation and ordered model readbacks against the direct subject-owned record. -/
private def checkOriginalRecord {policy rightPolicy : Geometry.Policy} {schedule rightSchedule : PositiveStride}
    {extraDepth rightExtra : Nat}
    (input : Runner.Full.Input policy rightPolicy schedule rightSchedule extraDepth rightExtra)
    (recorded : Runner.Full.Recorded input) : IO Unit := do
  let expected := Runner.prepare input.retained input.request input.count
  let actualReading := recorded.observation.selected
  let expectedReading := expected.observation.selected
  let actualTrace := recorded.trace.map fun entry => (entry.query, entry.reply.sample, entry.reply.allowance)
  let expectedTrace := expected.trace.map fun entry => (entry.query, entry.reply.sample, entry.reply.allowance)
  unless actualReading.index == expectedReading.index && actualReading.sample == expectedReading.sample &&
      actualReading.allowance == expectedReading.allowance &&
      actualReading.ball.center == expectedReading.ball.center &&
      actualReading.ball.radiusSq == expectedReading.ball.radiusSq &&
      decide (recorded.observation.machine = expected.observation.machine) && actualTrace == expectedTrace do
    throw (IO.userError "finite runner changed the original observation or ordered model readbacks")

/-- Check a recorded Full execution and its actual finite model and forwarding behavior. -/
private def checkRecordedFull {policy rightPolicy : Geometry.Policy} {schedule rightSchedule : PositiveStride}
    {extraDepth rightExtra : Nat}
    (input : Runner.Full.Input policy rightPolicy schedule rightSchedule extraDepth rightExtra)
    (oracle : Runner.Full.Question input → Runner.Full.Reply input) : IO Unit := do
  let forward := fun question : Runner.Full.Question input =>
    (Protocol.query question).map fun reply =>
      (Except.ok reply : Except Empty (Runner.Full.Reply input))
  let model := Runner.Full.modelObservationCertifiedWith input forward
  let actualModel := model.run oracle
  let plainModel := (Runner.Full.modelObservationRecordedWith input forward).run oracle
  unless decide (actualModel.trace.map (fun entry => entry.query) =
      plainModel.trace.map (fun entry => entry.query)) do
    throw (IO.userError "certified model observation changed its forwarded requests")
  match actualModel.value, plainModel.value with
  | .ok actual, .ok (value, state) =>
      unless actual.state.bank.map (fun receipt => receipt.index) == state.bank.map (fun receipt => receipt.index) &&
          actual.state.occurrences.map (fun entry => entry.query) == state.occurrences.map (fun entry => entry.query) &&
          decide (actual.state.exchanges.map (fun entry => entry.query) =
            state.exchanges.map (fun entry => entry.query)) do
        throw (IO.userError "certified model observation changed its bank or ordered occurrences")
      match outcome : actual.execution.val.value, value with
      | .ok observation, .ok original =>
          unless observation.selected.index == original.selected.index && observation.word == original.word do
            throw (IO.userError "certified model observation changed its selected stage or emitted word")
          let selected := actual.selected input observation outcome
          match actual.state.occurrences with
          | [] => throw (IO.userError "certified model observation lost its selected receipt")
          | first :: _ =>
              unless selected.val.index == first.reply.index && selected.val.index == observation.selected.index do
                throw (IO.userError "certified model observation changed its actual first receipt")
      | .error _, .error _ => pure ()
      | _, _ => throw (IO.userError "certified model observation changed its runner result")
      match model.replayExact actualModel.trace with
      | .ok (.ok replayed) =>
          unless replayed.state.bank.map (fun receipt => receipt.index) ==
              actual.state.bank.map (fun receipt => receipt.index) &&
              replayed.state.occurrences.map (fun entry => entry.query) ==
                actual.state.occurrences.map (fun entry => entry.query) do
            throw (IO.userError "certified model replay changed the bank or model occurrences")
      | _ => throw (IO.userError "certified model observation did not replay its actual trace")
  | .error (.invalid _ actual _), .error (.invalid _ expected _) =>
      unless actual.bank.map (fun receipt => receipt.index) == expected.bank.map (fun receipt => receipt.index) &&
          decide (actual.exchanges.map (fun entry => entry.query) =
            expected.exchanges.map (fun entry => entry.query)) do
        throw (IO.userError "certified model observation changed its invalid-reply state")
  | .error (.transport impossible _), _ => nomatch impossible
  | _, .error (.transport impossible _) => nomatch impossible
  | _, _ => throw (IO.userError "certified model observation changed its acquisition branch")
  let program := Runner.Full.executionRecordedWith input forward
  let observed := program.run oracle
  match observed.value with
  | .error impossible => nomatch impossible
  | .ok execution =>
      unless decide (observed.trace.map (fun exchange => exchange.query) =
          execution.trace.map (fun exchange => exchange.query)) do
        throw (IO.userError "recorded Full runner changed its ordered request traces")
      match execution.value with
      | .ok actual =>
          checkOriginalRecord input actual.recorded
          unless actual.selected.val.index == actual.recorded.observation.selected.index &&
              actual.selected.val.model.sample == actual.recorded.observation.selected.sample do
            throw (IO.userError "recorded Full runner changed its selected owner")
      | .error (.sourceOperation _ recorded _) => checkOriginalRecord input recorded
      | .error (.model _) => pure ()
      | .error _ => throw (IO.userError "recorded Full runner changed its success or failure branch")
      match program.replayExact observed.trace with
      | .ok (.ok replayed) =>
          unless decide (replayed.trace.map (fun exchange => exchange.query) =
              execution.trace.map (fun exchange => exchange.query)) do
            throw (IO.userError "recorded Full runner changed its inner replay trace")
      | _ => throw (IO.userError "recorded Full runner did not replay its actual execution")

/-- Read the ordered children, owners, tags and source readings from a common comparison. -/
private def commonSummary {leftSource rightSource : Fraction.Rational → Fraction.Rational}
    {left : SourceFrontier leftSource} {right : SourceFrontier rightSource}
    (common : SourceFrontier.CommonReadings left right) :=
  common.readings.map fun reading =>
    (reading.entry.child.start, reading.entry.child.finish, reading.entry.leftOwner.index,
      reading.entry.rightOwner.index, reading.tag, reading.leftReading, reading.rightReading)

/-- Compare the finite common execution with the actual retained refinement or changed stage. -/
private def checkFiniteCommon {policy rightPolicy : Geometry.Policy} {schedule rightSchedule : PositiveStride}
    {extraDepth rightExtra : Nat}
    (input : Runner.Full.Input policy rightPolicy schedule rightSchedule extraDepth rightExtra)
    (chosen : Runner.Full.Chosen input) : {comparison : Runner.Saved input.retained input.right} →
    Runner.Full.SourceProgress input chosen comparison → IO Bool
  | _, .refined saved _ same step retained => do
      let forward := fun question : Runner.Full.Question input =>
        (Protocol.query question).map fun reply =>
          (Except.ok reply : Except Empty (Runner.Full.Reply input))
      let finite := (Runner.Full.commonWith input forward chosen.completed chosen.recorded
        saved chosen.selected same step.val).run (Runner.Full.originalReply input)
      let recording := (Runner.Full.commonRecordedWith input forward chosen.completed chosen.recorded
        saved chosen.selected same step.val).run (Runner.Full.originalReply input)
      match finite.value, recording.value with
      | .ok actual, .ok outer =>
          match actual.value, outer.value with
          | .ok actualCommon, .ok inner =>
              match inner.value with
              | .ok recordedCommon =>
                  unless decide (finite.trace.map (fun exchange => exchange.query) =
                      recording.trace.map (fun exchange => exchange.query)) &&
                      decide (actual.trace.map (fun exchange => exchange.query) =
                        inner.trace.map (fun exchange => exchange.query)) &&
                      commonSummary actualCommon.val == commonSummary retained.val &&
                      commonSummary recordedCommon.val == commonSummary retained.val &&
                      actualCommon.val.pointBudget == retained.val.pointBudget do
                    throw (IO.userError "finite continued common comparison changed its readings or ordered requests")
              | .error _ => throw (IO.userError "recorded continued common comparison was invalid")
          | _, _ => throw (IO.userError "finite continued common comparison did not succeed")
      | _, _ => throw (IO.userError "finite continued common forwarding failed")
      pure true
  | _, .changed saved _ _ stage retained => do
      let forward := fun question : Runner.Full.Question input =>
        (Protocol.query question).map fun reply =>
          (Except.ok reply : Except Empty (Runner.Full.Reply input))
      let finite := (Runner.Full.changedCommonWith input forward chosen saved stage).run
        (Runner.Full.originalReply input)
      let recording := (Runner.Full.changedCommonRecordedWith input forward chosen saved stage).run
        (Runner.Full.originalReply input)
      match finite.value, recording.value with
      | .ok actual, .ok outer =>
          match actual.value, outer.value with
          | .ok actualCommon, .ok inner =>
              match inner.value with
              | .ok recordedCommon =>
                  unless decide (finite.trace.map (fun exchange => exchange.query) =
                      recording.trace.map (fun exchange => exchange.query)) &&
                      decide (actual.trace.map (fun exchange => exchange.query) =
                        inner.trace.map (fun exchange => exchange.query)) &&
                      commonSummary actualCommon.val == commonSummary retained.val &&
                      commonSummary recordedCommon.val == commonSummary retained.val &&
                      actualCommon.val.pointBudget == retained.val.pointBudget do
                    throw (IO.userError "finite changed common comparison changed its readings or ordered requests")
              | .error _ => throw (IO.userError "recorded changed common comparison was invalid")
          | _, _ => throw (IO.userError "finite changed common comparison did not succeed")
      | _, _ => throw (IO.userError "finite changed common forwarding failed")
      pure true
  | _, _ => pure false

/-- Exercise saved, refined and changed-stage continuations beyond the retained model prefix. -/
private def checkLateStages : IO Unit := do
  let lateRequest : CertifiedProgram.Request := ⟨64, 1, by decide⟩
  let lateInput : Runner.Full.Input firstPolicy secondPolicy firstSchedule secondSchedule 0 0 :=
    ⟨firstRetained, [], lateRequest, 1, firstRequest, secondStageRequest, []⟩
  let rejectModel := fun question : Runner.Full.Question lateInput =>
    (Protocol.query question).map fun _ =>
      (Except.error () : Except Unit (Runner.Full.Reply lateInput))
  let rejected := (Runner.Full.executionRecordedWith lateInput rejectModel).run
    (Runner.Full.originalReply lateInput)
  match rejected.value with
  | .error () =>
      unless decide (rejected.trace.map (fun entry => entry.query) = [.inl 64]) do
        throw (IO.userError "model transport failure changed its attempted request trace")
  | .ok _ => throw (IO.userError "finite model acquisition accepted a rejected transport")
  let lateProgram := Runner.Full.computation lateInput
  let lateExecution := lateProgram.run (Runner.Full.originalReply lateInput)
  checkRecordedFull lateInput (Runner.Full.originalReply lateInput)
  match lateExecution.value with
  | .error _ => throw (IO.userError "out-of-prefix exponential runner failed")
  | .ok result =>
      unless result.selected.val.index ≥ 64 &&
          result.comparison.leftAnchor.stage.sample == result.selected.val.model.sample &&
          !result.comparison.common.val.readings.isEmpty do
        throw (IO.userError "out-of-prefix exponential runner lost its actual selected stage or common readings")
      let misses := lateExecution.trace.filterMap fun exchange =>
        match exchange.query with
        | .inl index => some index
        | .inr _ => none
      let occurrences := result.recorded.trace.map fun exchange => exchange.query
      unless misses == [64] && occurrences.take 2 == [64, 64] do
        throw (IO.userError "out-of-prefix repeated model occurrence was not reused")
      let resumedInput := Runner.Full.Result.continuation lateInput result lateRequest 1 firstRequest
      let resumed := (Runner.Full.computation resumedInput).run (Runner.Full.originalReply resumedInput)
      checkRecordedFull resumedInput (Runner.Full.originalReply resumedInput)
      let resumedMisses := resumed.trace.filterMap fun exchange =>
        match exchange.query with
        | .inl index => some index
        | .inr _ => none
      match resumed.value with
      | .error _ => throw (IO.userError "out-of-prefix exponential continuation failed")
      | .ok resumedResult =>
          unless resumedMisses.isEmpty && (resumedResult.recorded.trace.map (fun exchange => exchange.query)).take 2 ==
              [64, 64] && resumed.trace.isEmpty &&
              resumedResult.completed.bank.map (fun receipt => receipt.index) == [64] do
            throw (IO.userError "continued exponential runner did not reuse its model bank and saved comparison")
          match resumedResult.progress with
          | .reused _ _ _ _ =>
              let nextInput := Runner.Full.Result.continuation resumedInput resumedResult lateRequest 1 firstRequest
              unless nextInput.saved.length == resumedInput.saved.length do
                throw (IO.userError "reusing a source comparison duplicated its retained history")
          | _ => throw (IO.userError "adequate saved source comparison was not retained")
      let savedOnlyInput := { resumedInput with bank := [] }
      let savedOnly := (Runner.Full.computation savedOnlyInput).run (Runner.Full.originalReply savedOnlyInput)
      match savedOnly.value with
      | .error _ => throw (IO.userError "saved-only exponential continuation failed")
      | .ok savedOnlyResult =>
          unless savedOnly.trace.isEmpty && savedOnlyResult.completed.bank.map (fun receipt => receipt.index) == [64] do
            throw (IO.userError "saved comparison did not supply its actual model receipt")
      let looseAccuracy : AccuracyRequest := ⟨16, by decide⟩
      let looseInput := Runner.Full.Result.continuation lateInput result lateRequest 1 looseAccuracy
      let loose := (Runner.Full.computation looseInput).run (Runner.Full.originalReply looseInput)
      match loose.value with
      | .error _ => throw (IO.userError "looser exponential source continuation failed")
      | .ok looseResult =>
          match looseResult.progress with
          | .reused _ _ _ _ =>
              unless loose.trace.isEmpty &&
                  decide ((integralBound looseResult.comparison.left.cells).width < looseAccuracy.tolerance) do
                throw (IO.userError "looser source request failed to reuse the actual saved comparison")
          | _ => throw (IO.userError "looser source request reconstructed the saved comparison")
      let tightAccuracy : AccuracyRequest := ⟨1, by decide⟩
      let tightInput := Runner.Full.Result.continuation lateInput result lateRequest 1 tightAccuracy
      let tightExecution := (Runner.Full.computation tightInput).run (Runner.Full.originalReply tightInput)
      checkRecordedFull tightInput (Runner.Full.originalReply tightInput)
      let tightResult ← requireSuccess "tighter exponential source continuation failed" tightExecution.value
      let oldTags := result.comparison.leftBank.map fun point => point.point
      let refinedTags := tightExecution.trace.filterMap fun exchange =>
        match exchange.query with
        | .inr ⟨_, .refine (.inl entry)⟩ => some entry.val.start
        | .inr ⟨_, .refine (.inr point)⟩ => some point
        | _ => none
      unless !refinedTags.isEmpty && refinedTags.all (fun point => !oldTags.contains point) &&
          decide ((integralBound tightResult.comparison.left.cells).width < tightAccuracy.tolerance) do
        throw (IO.userError "tighter source request did not reuse the saved point bank")
      unless ← checkFiniteCommon tightInput tightResult.toChosen tightResult.progress do
        throw (IO.userError "tighter source request did not retain its refined frontier")
      let changedRequest : CertifiedProgram.Request := ⟨65, 1, by decide⟩
      let changedInput := Runner.Full.Result.continuation lateInput result changedRequest 1 firstRequest
      let changed := (Runner.Full.computation changedInput).run (Runner.Full.originalReply changedInput)
      checkRecordedFull changedInput (Runner.Full.originalReply changedInput)
      match changed.value with
      | .error _ => throw (IO.userError "changed-stage exponential continuation failed")
      | .ok changedResult =>
          unless ← checkFiniteCommon changedInput changedResult.toChosen changedResult.progress do
            throw (IO.userError "changed-stage source request lost its original saved frontier")
          let rebuiltRight := changed.trace.any fun exchange => match exchange.query with
            | .inr ⟨_, .fresh (.right _)⟩ => true
            | .inr ⟨_, .common (.inr _)⟩ => true
            | _ => false
          let builtLeft := changed.trace.any fun exchange => match exchange.query with
            | .inr ⟨_, .fresh (.left _)⟩ => true
            | _ => false
          let oldRightTags := result.comparison.rightFrontier.cells.map fun cell => cell.item.point
          let newRightTags := changedResult.comparison.rightFrontier.cells.map fun cell => cell.item.point
          unless builtLeft && !rebuiltRight && oldRightTags == newRightTags do
            throw (IO.userError "changed-stage continuation rebuilt or lost the retained right source")
          let commonQuery ← match changed.trace.find? (fun exchange => match exchange.query with
              | .inr ⟨_, .common _⟩ => true
              | _ => false) with
            | some exchange => pure exchange.query
            | none => throw (IO.userError "changed-stage fixture did not request a common point")
          let wrongCommon (question : Runner.Full.Question changedInput) : Runner.Full.Reply changedInput :=
            if question = commonQuery then .inl (Runner.Model.originalReply changedInput.retained 0)
            else Runner.Full.originalReply changedInput question
          let stopped := (Runner.Full.computation changedInput).run wrongCommon
          match stopped.value with
          | .error (.sourceOperation _ _ ⟨_, .common _⟩) => checkRecordedFull changedInput wrongCommon
          | _ => throw (IO.userError "changed-stage common failure did not stop at its original operation")
          let reject := fun question : Runner.Full.Question changedInput =>
            (Protocol.query question).map fun reply =>
              if question = commonQuery then (Except.error () : Except Unit (Runner.Full.Reply changedInput))
              else .ok reply
          let transported := (Runner.Full.executionRecordedWith changedInput reject).run
            (Runner.Full.originalReply changedInput)
          match transported.value with
          | .error () =>
              let earlier := changed.trace.takeWhile fun exchange => !decide (exchange.query = commonQuery)
              unless !earlier.isEmpty && decide (transported.trace.map (fun exchange => exchange.query) =
                  (earlier.map (fun exchange => exchange.query)) ++ [commonQuery]) do
                throw (IO.userError "recorded Full transport failure changed its original request prefix")
          | .ok _ => throw (IO.userError "recorded Full runner accepted a rejected common transport")
          let backInput := Runner.Full.Result.continuation changedInput changedResult lateRequest 1 firstRequest
          let back := (Runner.Full.computation backInput).run (Runner.Full.originalReply backInput)
          match back.value with
          | .error _ => throw (IO.userError "return to a previously retained exponential stage failed")
          | .ok backResult =>
              unless back.trace.isEmpty && backResult.selected.val.index == 64 do
                throw (IO.userError "return to a previous stage rebuilt its model or source comparison")
              match backResult.progress with
              | .reused _ _ _ _ => pure ()
              | _ => throw (IO.userError "return to a previous stage lost its original source comparison")
  match lateProgram.replayExact lateExecution.trace with
  | .ok (.ok _) => pure ()
  | _ => throw (IO.userError "out-of-prefix exponential runner did not replay")

/-- Exercise saved and refined source frontiers of the same retained exponential stage. -/
public def run : IO Unit := do
  let fullExecution := fullProgram.run fullOracle
  checkRecordedFull fullInput fullOracle
  match fullExecution.value with
  | .error _ => throw (IO.userError "combined original exponential runner and sources failed")
  | .ok result =>
      let returnedModels := fullExecution.trace.filterMap fun entry =>
        match entry.query, entry.reply with
        | .inl index, .inl receipt => some (index, receipt.model.sample)
        | _, _ => none
      let logicalModels := result.recorded.trace.map fun entry => (entry.query, entry.reply.sample)
      unless !returnedModels.isEmpty && returnedModels.all (fun model => logicalModels.contains model) do
        throw (IO.userError "combined exponential execution lost a returned model from its logical trace")
      unless result.comparison.leftAnchor.stage.sample == result.recorded.observation.selected.sample &&
          !result.recorded.trace.isEmpty && !result.comparison.common.val.readings.isEmpty do
        throw (IO.userError "combined exponential execution lost its recorded selection or common readings")
      let leftBound := integralBound result.comparison.left.cells
      let rightBound := integralBound result.comparison.rightFrontier.cells
      unless decide (Fraction.abs (result.recorded.observation.selected.sample.re -
          result.comparison.rightAnchor.stage.sample.re) ≤
            leftBound.width + rightBound.width + result.comparison.common.val.pointBudget) do
        throw (IO.userError "combined exponential comparison lost its actual point budget")
  match fullProgram.replayExact fullExecution.trace with
  | .ok (.ok _) => pure ()
  | _ => throw (IO.userError "combined exponential runner and source trace did not replay")

  let wrongIndexOracle (question : Runner.Full.Question fullInput) : Runner.Full.Reply fullInput :=
    match question with
    | .inl index => .inl (Runner.Model.originalReply firstRetained (index + 1))
    | _ => fullOracle question
  let wrongIndex := fullProgram.run wrongIndexOracle
  checkRecordedFull fullInput wrongIndexOracle
  match wrongIndex.value with
  | .error (.model (.index requested receipt bank _)) =>
      unless receipt.index == requested + 1 && bank.isEmpty && wrongIndex.trace.length == 1 do
        throw (IO.userError "combined exponential runner lost its wrong model index")
  | _ => throw (IO.userError "combined exponential runner accepted a wrong model index")
  let wrongSourceOracle (question : Runner.Full.Question fullInput) : Runner.Full.Reply fullInput :=
    match question with
    | .inr _ => .inl (Runner.Model.originalReply firstRetained 0)
    | _ => fullOracle question
  let wrongSource := fullProgram.run wrongSourceOracle
  checkRecordedFull fullInput wrongSourceOracle
  match wrongSource.value with
  | .error (.sourceOperation completed recorded _) =>
      let logicalIndices := recorded.trace.map fun exchange => exchange.query
      let ordered := match wrongSource.trace.reverse with
        | last :: earlier =>
            let sourceLast := match last.query, last.reply with
              | .inr _, .inl _ => true
              | _, _ => false
            let modelEarlier := earlier.all fun exchange => match exchange.query with
              | .inl index => logicalIndices.contains index
              | .inr _ => false
            sourceLast && modelEarlier
        | [] => false
      unless !recorded.trace.isEmpty && !completed.bank.isEmpty && ordered do
        throw (IO.userError "combined exponential source failure lost its bank, model log or source order")
  | _ => throw (IO.userError "combined exponential runner accepted a wrong source operation")
  let pairedProgram := Runner.Paired.computation fullInput
  let pairedExecution := pairedProgram.run fullOracle
  let numericalPoint := NumericalPoint.observe Real.source ⟨0, 1⟩ 0 (by decide) (by decide)
    (Real.source 0).initial firstRequest
  have numericalUnit : 0 ≤ numericalPoint.point ∧ numericalPoint.point ≤ 1 := by decide
  let numericalPair ← match ((Paired.attach numericalPoint numericalUnit).run original).value with
    | .error _ => throw (IO.userError "paired numerical exponential source attachment failed")
    | .ok value => pure value
  match pairedExecution.value with
  | .error impossible => nomatch impossible
  | .ok (original, points) =>
      match original.value with
      | .error _ => throw (IO.userError "paired exponential runner lost the original successful result")
      | .ok _ => pure ()
      unless !points.isEmpty do
        throw (IO.userError "paired exponential runner lost its returned source points")
      let mut leftFound := false
      let mut rightFound := false
      let mut leftCompared := false
      let mut rightCompared := false
      for pair in points do
        match pair.1 with
        | ⟨selectedReceipt, .inl point⟩ =>
            leftFound := true
            unless pair.2.val.re == point.reading && pair.2.val.im == 0 do
              throw (IO.userError "paired exponential left source lost its actual cached reading")
            if point.point == numericalPoint.point then
              unless decide (Norm.Basic.normSq (pair.2.val - numericalPair.paired.midpoint) ≤
                  (numericalPair.paired.real.interval.width +
                    Real.tailRadius (Runner.Full.selectedRequest fullInput selectedReceipt).selection.depth) ^ 2 +
                      (numericalPair.paired.imaginary.interval.width * (1 / 2)) ^ 2) do
                throw (IO.userError "selected exponential sample exceeded its same-tag numerical bound")
              leftCompared := true
        | ⟨_, .inr point⟩ =>
            rightFound := true
            unless pair.2.val.re == point.reading && pair.2.val.im == 0 do
              throw (IO.userError "paired exponential right source lost its actual cached reading")
            if point.point == numericalPoint.point then
              unless decide (Norm.Basic.normSq (pair.2.val - numericalPair.paired.midpoint) ≤
                  (numericalPair.paired.real.interval.width + Real.tailRadius fullInput.right.selection.depth) ^ 2 +
                    (numericalPair.paired.imaginary.interval.width * (1 / 2)) ^ 2) do
                throw (IO.userError "independent exponential sample exceeded its same-tag numerical bound")
              rightCompared := true
      unless leftFound && rightFound && leftCompared && rightCompared do
        throw (IO.userError "paired exponential runner lost a source owner")
  match pairedProgram.replayExact pairedExecution.trace with
  | .ok (.ok (replayed, points)) =>
      unless decide (replayed.trace.map (fun entry => entry.query) =
          fullExecution.trace.map (fun entry => entry.query)) &&
          points.length == (Runner.Paired.pairedPoints fullInput fullExecution).length do
        throw (IO.userError "paired replay changed the original questions or returned point count")
      match replayed.value with
      | .ok _ => pure ()
      | .error _ => throw (IO.userError "paired replay changed the original successful result")
  | _ => throw (IO.userError "paired exponential runner did not replay")
  match fullExecution.trace with
  | [] => throw (IO.userError "full runner issued no query")
  | first :: rest =>
      match fullProgram.replay [], pairedProgram.replay [] with
      | .error (.missing fullExpected), .error (.missing pairedExpected) =>
          unless decide (fullExpected = first.query ∧ pairedExpected = first.query) do
            throw (IO.userError "paired replay changed the missing first query")
      | _, _ => throw (IO.userError "paired replay missed an empty-trace error")
      let wrongFirst : Runner.Full.Question fullInput :=
        match first.query with
        | .inl index => .inl (index + 1)
        | .inr _ => .inl 0
      let malformed := { first with query := wrongFirst } :: rest
      match fullProgram.replay malformed, pairedProgram.replay malformed with
      | .error (.mismatch fullExpected fullActual _), .error (.mismatch pairedExpected pairedActual _) =>
          unless decide (fullExpected = first.query ∧ pairedExpected = first.query ∧
              fullActual = wrongFirst ∧ pairedActual = wrongFirst) do
            throw (IO.userError "paired replay changed the first mismatch")
      | _, _ => throw (IO.userError "paired replay accepted a mismatched first query")
      let trailing := fullExecution.trace ++ [first]
      match fullProgram.replayExact trailing, pairedProgram.replayExact trailing with
      | .error (.trailing fullExtra), .error (.trailing pairedExtra) =>
          unless decide (fullExtra = first.query ∧ pairedExtra = first.query) do
            throw (IO.userError "paired replay changed the trailing query")
      | _, _ => throw (IO.userError "paired replay accepted a trailing query")
  let pairedWrong := pairedProgram.run wrongSourceOracle
  match pairedWrong.value with
  | .ok (original, _) =>
      match original.value with
      | .error (.sourceOperation _ recorded _) =>
          unless !recorded.trace.isEmpty do
            throw (IO.userError "paired source failure lost the original model trace")
      | _ => throw (IO.userError "paired runner did not preserve the original wrong-source failure")
  | .error impossible => nomatch impossible
  match pairedProgram.replayExact pairedWrong.trace with
  | .ok (.ok (replayed, _)) =>
      match replayed.value with
      | .error (.sourceOperation _ recorded _) =>
          unless !recorded.trace.isEmpty && decide (replayed.trace.map (fun entry => entry.query) =
              pairedWrong.trace.map (fun entry => entry.query)) do
            throw (IO.userError "paired failure replay lost the original trace")
      | _ => throw (IO.userError "paired replay changed the wrong-source failure")
  | _ => throw (IO.userError "paired runner rejected the wrong-source failure trace")
  checkLateStages
  let modelExecution := modelObservation.run fullOracle
  match modelExecution.value with
  | .error _ => throw (IO.userError "original exponential model receipt was rejected")
  | .ok verified =>
      let logical := verified.state.occurrences.map fun entry => (entry.query, entry.reply.model.sample)
      let displayed := modelExecution.trace.filterMap fun entry =>
        match entry.query, entry.reply with
        | .inl index, .inl receipt => some (index, receipt.model.sample)
        | _, _ => none
      unless !displayed.isEmpty && displayed.all (fun model => logical.contains model) do
        throw (IO.userError "exponential model lowering lost an actual returned model")
      match verified.execution.val.value with
      | .ok observation =>
          unless observation.selected.sample == runnerPrepared.observation.selected.sample &&
              decide (observation.machine = runnerPrepared.observation.machine) do
            throw (IO.userError "exponential model lowering changed the selected integration sample")
      | .error _ => throw (IO.userError "original exponential model execution failed")
  match modelObservation.replayExact modelExecution.trace with
  | .ok (.ok _) => pure ()
  | _ => throw (IO.userError "exponential model receipts did not replay")
  let badModel := modelObservation.run wrongIndexOracle
  match badModel.value with
  | .error (.invalid (.index requested receipt bank _) state _) =>
      unless receipt.index == requested + 1 && bank.isEmpty && state.bank.isEmpty &&
          state.occurrences.isEmpty && state.exchanges.length == 1 && badModel.trace.length == 1 do
        throw (IO.userError "wrong exponential model index did not retain its actual failure")
  | _ => throw (IO.userError "wrong exponential model index was accepted")
  match modelObservation.replayExact badModel.trace with
  | .ok (.error (.invalid (.index requested receipt bank _) state _)) =>
      unless receipt.index == requested + 1 && bank.isEmpty && state.bank.isEmpty &&
          state.occurrences.isEmpty && state.exchanges.length == 1 do
        throw (IO.userError "wrong exponential model index replay changed its failure state")
  | _ => throw (IO.userError "wrong exponential model index did not replay its failure")
  let runnerExecution := runnerComparison.run runnerOracle
  match runnerExecution.value with
  | .error _ => throw (IO.userError "original exponential integration comparison rejected its source replies")
  | .ok compared =>
      unless compared.leftStage.stage.sample == runnerPrepared.observation.selected.sample &&
          !runnerPrepared.trace.isEmpty && !compared.common.val.readings.isEmpty do
        throw (IO.userError "exponential integration comparison lost its recorded stage or common readings")
      let selected := Runner.stageRequest runnerPrepared firstRequest
      let leftBound := integralBound (StageComparison.retainedFrontier selected compared.leftStage).cells
      let rightBound := integralBound (StageComparison.retainedFrontier secondStageRequest compared.rightStage).cells
      unless decide (Fraction.abs (runnerPrepared.observation.selected.sample.re -
          compared.rightStage.stage.sample.re) ≤
            leftBound.width + rightBound.width + compared.common.val.pointBudget) do
        throw (IO.userError "returned common readings did not pay for the integration sample comparison")
  match runnerComparison.replayExact runnerExecution.trace with
  | .ok (.ok _) => pure ()
  | _ => throw (IO.userError "exponential integration comparison did not replay its source observations")
  let comparedExecution := stageComparison.run stageOracle
  match comparedExecution.value with
  | .error _ => throw (IO.userError "original exponential stage comparison rejected its source replies")
  | .ok compared =>
      let sameStages : Bool :=
        compared.leftStage.stage.sample == firstStageRequest.stage.sample &&
          compared.leftStage.stage.sample == first.stage.sample &&
          compared.rightStage.stage.sample == second.stage.sample && !compared.common.val.readings.isEmpty
      unless sameStages do
        throw (IO.userError "exponential stage comparison lost its actual retained stages or common readings")
  match stageComparison.replayExact comparedExecution.trace with
  | .ok (.ok _) => pure ()
  | _ => throw (IO.userError "exponential stage comparison did not replay its source observations")
  let wrongPoint := SourcePoint.observe secondStageRequest.source ⟨0, 0⟩ 0 le_rfl le_rfl
  let wrongOracle (question : StageComparison.Question firstStageRequest secondStageRequest) :
      StageComparison.Reply firstStageRequest secondStageRequest :=
    match question with
    | .left _ => .right wrongPoint
    | _ => stageOracle question
  let invalid := stageComparison.run wrongOracle
  match invalid.value with
  | .error (.operation (.left _)) =>
      unless invalid.trace.length == 1 do
        throw (IO.userError "wrong exponential stage operation did not stop at its original request")
  | _ => throw (IO.userError "wrong exponential stage operation was accepted")
  let wrongTag := SourcePoint.observe firstStageRequest.source ⟨-1, -1⟩ (-1) le_rfl le_rfl
  let wrongTagOracle (question : StageComparison.Question firstStageRequest secondStageRequest) :
      StageComparison.Reply firstStageRequest secondStageRequest :=
    match question with
    | .left _ => .left wrongTag
    | _ => stageOracle question
  let invalidTag := stageComparison.run wrongTagOracle
  match invalidTag.value with
  | .error (.left _) =>
      unless invalidTag.trace.length == 1 do
        throw (IO.userError "wrong exponential source tag did not stop at its original request")
  | _ => throw (IO.userError "wrong exponential source tag was accepted")
  let previous := first.sourceResult.frontier
  let savedProgram := Source.Observation.continuation first previous [] firstRequest
  let savedOracle := SourceFrontier.Continuous.Observation.Continuation.originalReplyAll
    (Source.Observation.preparation firstPolicy firstSchedule 0 firstRequest)
  unless (savedProgram.run savedOracle).trace.isEmpty do
    throw (IO.userError "sufficient exponential frontier made a source request")
  match first.advanceFrontier previous [] firstRequest with
  | .reused _ _ => pure ()
  | .refined _ _ _ _ _ _ => throw (IO.userError "sufficient exponential frontier was rebuilt")
  let tighter : AccuracyRequest := ⟨1, by decide⟩
  let observed := Source.Observation.continuation first previous [] tighter
  let oracle := SourceFrontier.Continuous.Observation.Continuation.originalReplyAll
    (Source.Observation.preparation firstPolicy firstSchedule 0 tighter)
  let execution := observed.run oracle
  if execution.trace.isEmpty then
    throw (IO.userError "tighter exponential request did not exercise a source observation")
  let next ← match execution.value with
  | .error _ => throw (IO.userError "original exponential source replies were rejected")
  | .ok result =>
      unless decide ((integralBound result.frontier.cells).width < tighter.tolerance) do
        throw (IO.userError "observed exponential continuation missed its request")
      pure result
  match observed.replayExact execution.trace with
  | .ok (.ok _) => pure ()
  | _ => throw (IO.userError "exponential continuation did not replay its source observations")
  match next with
  | .reused _ _ => throw (IO.userError "exponential refinement did not exercise its retained point bank")
  | .refined _ cached _ _ _ _ =>
      let available := SourceFrontier.Producer.effectiveBank previous cached
      unless cached.isEmpty && available.map (fun point => point.point) ==
          previous.cells.map (fun cell => cell.item.point) do
        throw (IO.userError "exponential refinement lost the saved source points")
  unless decide ((integralBound next.frontier.cells).width < tighter.tolerance) do
    throw (IO.userError "continued exponential frontier did not meet its request")
  match first.advanceFrontier next.frontier [] firstRequest with
  | .reused _ _ => pure ()
  | .refined _ _ _ _ _ _ => throw (IO.userError "continued exponential frontier was not reused")

end TestPurelib.Integration.Exponential.Program.Source
