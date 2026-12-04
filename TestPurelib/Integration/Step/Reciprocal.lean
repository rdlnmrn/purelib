module
import Purelib.Integration.Step.Reciprocal.Integration
import Purelib.Integration.Step.Reciprocal.Integration.Observation
import Purelib.Integration.Step.Reciprocal.Integration.Continuation
import Purelib.Integration.Cell.Source.Exceptional
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.System.IO

/-! Exact rational evaluations at and around reciprocal cut points. -/

namespace TestPurelib.Integration.Step.Reciprocal

open Purelib.Data.Rat
open Purelib.Integration.Step.Reciprocal
open Purelib.Integration
open Purelib.Integration.Step
open Purelib.Integration.SourceFrontier
open Purelib.Integration.Step.Reciprocal.Observation
open Purelib.Approximation

example : value 0 = 0 := value_zero

example : value (1 / 2) = 0 := value_at_reciprocal 2 (by decide)

example : value (1 / 3) = 1 := value_at_reciprocal 3 (by decide)

example : value (1 / 4) = 0 := value_at_reciprocal 4 (by decide)

example : value (2 / 5) = 0 := by decide

example : value (3 / 5) = 1 := by decide

example : value (2 / 7) = 1 := by decide

example : value (2 / 5) ≠ value (2 / 7) := by decide

example : cuts 3 = [1 / 2, 1 / 3, 1 / 4] := by decide

example (count : Nat) : (cuts count).length = count ∧ (cuts count).Nodup := cuts_distinct count

example : tailCount (1 / 2) = 6 := by decide

example : truncated 5 (1 / 7) = 0 ∧ value (1 / 7) = 1 := by decide

example : truncated 5 (1 / 3) = value (1 / 3) := by decide

/-- A finite exceptional construction for the original rule truncated at one fifth. -/
private def truncatedResult : SourceFrontier.Exceptional.Result (truncatedModulus 5 (by decide)) :=
  SourceFrontier.Exceptional.build (truncatedModulus 5 (by decide))
    ⟨32, Fraction.Cast.Order.natCast_pos_direct (by decide : 0 < 32)⟩

example : (integralBound truncatedResult.frontier.cells).width < 32 := truncatedResult.accurate

/-- Two positive requests select distinct reciprocal tails. -/
private def requestOne : AccuracyRequest := ⟨1, by decide⟩
private def requestTwo : AccuracyRequest := ⟨2, by decide⟩

/-- The first actual original-source integration result. -/
private def firstResult : Result := build requestOne

/-- An independently constructed result with another selected tail. -/
private def secondResult : Result := build requestTwo

/-- A coarse request whose complete reciprocal-step frontier has a small finite grid. -/
private def coarseRequest : AccuracyRequest :=
  ⟨80, Fraction.Cast.Order.natCast_pos_direct (by decide : 0 < 80)⟩

/-- The actual original-source result for the coarse request. -/
private def coarseResult : Result := build coarseRequest

/-- The actual reciprocal-step producer supplies the original persistent integration process. -/
private def process : IntegrationProcess (SourcePoint value) := producer.integrationProcess

/-- A nonempty saved history of reciprocal-step integration. -/
private def saved : process.State :=
  process.request process.initial requestTwo.tolerance requestTwo.positive

/-- A saved original reading above the first request's truncated tail. -/
private def aboveTail : SourcePoint value :=
  SourcePoint.observe value ⟨0, 1⟩ (1 / 2) (by decide) (by decide)

/-- A saved original reading inside that tail, where the sources may differ. -/
private def insideTail : SourcePoint value :=
  SourcePoint.observe value ⟨0, 1⟩ (1 / 10) (by decide) (by decide)

example : (auxiliaryCachedReadings requestOne [aboveTail, insideTail]).map (fun point => point.point) =
    [1 / 2] := by decide +kernel

example : (auxiliaryCachedReadings requestOne [aboveTail, insideTail]).map (fun point => point.reading) =
    [aboveTail.reading] := by decide +kernel

/-- The observed coarse request retains both original source owners and their ordered calls. -/
private def observedCoarse := Reciprocal.Observation.computation [] coarseRequest
private def coarseOracle := Reciprocal.Observation.originalReply coarseRequest

example := Reciprocal.Observation.computation_original [] coarseRequest
example := Reciprocal.Observation.computation_replay [] coarseRequest

/-- A wrong source operation stops the original reciprocal construction at its first call. -/
private def wrongOwner (_ : Reciprocal.Observation.Query coarseRequest) :
    Reciprocal.Observation.Reply coarseRequest := .inr insideTail

example : (match (observedCoarse.run wrongOwner).value with
    | .error (.operation _) => true
    | _ => false) = true ∧ (observedCoarse.run wrongOwner).trace.length = 1 := by decide +kernel

/-- An original truncated point on the marked initial tail. -/
private def tailOriginal : SourcePoint (truncated (tailCount coarseRequest.tolerance)) :=
  SourcePoint.observe _ ⟨0, 1⟩ 0 (by decide) (by decide)

/-- The same original point retained in one finite integration cell. -/
private def tailCell : IntegrationCell (SourcePoint (truncated (tailCount coarseRequest.tolerance))) :=
  ⟨tailOriginal, 1, by decide, 0, 1, by decide⟩

/-- The original reciprocal target point at that same tag. -/
private def tailTarget : SourcePoint value := SourcePoint.observe value ⟨0, 1⟩ 0 (by decide) (by decide)

/-- An uncached marked tail makes one target-source request; the saved target point makes none. -/
example : let endpoint := 1 / (tailCount coarseRequest.tolerance : Fraction.Rational)
    let program := Initial.Observation.cell [] endpoint unitRange (agreement coarseRequest) tailCell
    (program.run (Initial.Observation.originalReply value)).trace.length = 1 := by
  decide +kernel

example : let endpoint := 1 / (tailCount coarseRequest.tolerance : Fraction.Rational)
    let program := Initial.Observation.cell [tailTarget] endpoint unitRange (agreement coarseRequest)
      tailCell
    (program.run (Initial.Observation.originalReply value)).trace.length = 0 := by
  decide +kernel

/-- The original nonempty reciprocal history has a complete public-request observer and exact replay. -/
example := Continuation.historyComputation_original saved requestOne
example := Continuation.historyComputation_replay saved requestOne

example : tailCount requestOne.tolerance = 4 ∧ tailCount requestTwo.tolerance = 3 := by decide +kernel

example : coarseResult.frontier.cells.length = 6 ∧ coarseResult.answer = 7 / 12 := by decide +kernel

example : (integralBound firstResult.frontier.cells).width < requestOne.tolerance := firstResult.accurate

example : Fraction.abs (firstResult.answer - secondResult.answer) <
    requestOne.tolerance + requestTwo.tolerance := firstResult.answer_difference_lt secondResult

example : IntegrationFrontierRefines
    (process.frontier (process.request saved requestOne.tolerance requestOne.positive)) (process.frontier saved) :=
  process.request_refines saved requestOne.tolerance requestOne.positive

example (tolerance : Fraction.Rational) (positive : 0 < tolerance) :
    1 / (tailCount tolerance : Fraction.Rational) < tolerance / 2 := tail_width_lt tolerance positive

example (radius : Fraction.Rational) (positive : 0 < radius) :
    ∃ left right : Fraction.Rational,
      0 < left ∧ right ≤ 1 ∧ left < 1 / 2 ∧ 1 / 2 < right ∧
      1 / 2 - left < radius ∧ right - 1 / 2 < radius ∧
      ((value left = 0 ∧ value right = 1) ∨ (value left = 1 ∧ value right = 0)) :=
  jump_witnesses 0 radius positive

/-- Retain every executable field of a source-linked cell for comparison. -/
private def cellData {source : Fraction.Rational → Fraction.Rational}
    (cell : IntegrationCell (SourcePoint source)) :=
  (cell.item.interval, cell.item.point, cell.item.reading, cell.weight, cell.lower, cell.upper)

/-- Retain the original request, both ordered frontiers and the actual reciprocal answer. -/
private def resultData (result : Result) :=
  (result.request.tolerance, result.auxiliary.frontier.partition.intervals,
    result.auxiliary.frontier.cells.map cellData, result.frontier.partition.intervals,
    result.frontier.cells.map cellData, result.answer)

/-- Every expected original request is determined by the fixed preparation and marked original cells. -/
private def coarseQuestions : List (Reciprocal.Observation.Query coarseRequest) :=
  let prepared := Reciprocal.Observation.preparation coarseRequest
  let endpoint := 1 / (tailCount coarseRequest.tolerance : Fraction.Rational)
  let auxiliary := prepared.partition.intervals.attach.map fun entry =>
    (Sum.inl entry : Reciprocal.Observation.Query coarseRequest)
  let tail := (auxiliaryResult coarseRequest).frontier.cells.flatMap fun retained =>
    if retained.item.interval.start ≤ endpoint then
      [(Sum.inr retained.item.point : Reciprocal.Observation.Query coarseRequest)]
    else []
  auxiliary ++ tail

/-- Retain each original request owner and every returned source-point data field. -/
private def exchangeData (exchange : Purelib.Computation.Query.Basic.Exchange
    (Reciprocal.Observation.Query coarseRequest) (Reciprocal.Observation.Reply coarseRequest)) :=
  match exchange.reply with
  | .inl point => (exchange.query, false, point.interval, point.point, point.reading)
  | .inr point => (exchange.query, true, point.interval, point.point, point.reading)

/-- An auxiliary reply at the wrong original interval-start tag. -/
private def wrongAuxiliaryTag : Reciprocal.Observation.Query coarseRequest → Reciprocal.Observation.Reply coarseRequest
  | .inl _ => .inl (SourcePoint.observe _ ⟨1, 1⟩ 1 le_rfl le_rfl)
  | question@(.inr _) => coarseOracle question

/-- A target reply at the wrong marked-tail tag after the original auxiliary requests. -/
private def wrongTailTag : Reciprocal.Observation.Query coarseRequest → Reciprocal.Observation.Reply coarseRequest
  | question@(.inl _) => coarseOracle question
  | .inr _ => .inr (SourcePoint.observe value ⟨1, 1⟩ 1 le_rfl le_rfl)

/-- Check the fixed reciprocal construction, both source owners, failure prefixes, replay and saved-point reuse.

The expected request sequence comes from the original preparation and its
marked cells, independently of the observed trace. The coarse saved frontier
also checks the continuation's already-accurate branch without constructing a
new fine request or evaluating the process's finer initial history. -/
public def run : IO Unit := do
  let expected := coarseQuestions
  let expectedData := fun (oracle : Reciprocal.Observation.Query coarseRequest →
      Reciprocal.Observation.Reply coarseRequest)
      (questions : List (Reciprocal.Observation.Query coarseRequest)) =>
    questions.map fun question => exchangeData ⟨question, oracle question⟩
  let actual := observedCoarse.run coarseOracle
  unless decide (actual.trace.map exchangeData = expectedData coarseOracle expected) do
    throw (IO.userError "reciprocal observer changed auxiliary/tail ownership, order, tags or reply payloads")
  unless decide (coarseResult.frontier.cells.length = 6 ∧ coarseResult.answer = 7 / 12) do
    throw (IO.userError "reciprocal coarse construction changed its original cells or answer")
  match actual.value with
  | .ok result =>
      unless resultData result.val == resultData coarseResult do
        throw (IO.userError "reciprocal observer changed its complete retained original frontiers or answer")
  | .error _ => throw (IO.userError "reciprocal observer rejected its original source replies")
  match observedCoarse.replayExact actual.trace with
  | .ok (.ok result) =>
      unless resultData result.val == resultData coarseResult do
        throw (IO.userError "reciprocal replay changed its original frontiers or answer")
  | _ => throw (IO.userError "reciprocal observer rejected its complete successful replay")
  let checkFailure := fun (oracle : Reciprocal.Observation.Query coarseRequest →
      Reciprocal.Observation.Reply coarseRequest)
      (expectedPrefix : List (Reciprocal.Observation.Query coarseRequest))
      (failure : Except (Reciprocal.Observation.Failure coarseRequest)
        (Reciprocal.Observation.CertifiedResult [] coarseRequest) → Bool) => do
    let rejected := observedCoarse.run oracle
    unless decide (rejected.trace.map exchangeData = expectedData oracle expectedPrefix) do
      throw (IO.userError "reciprocal rejection changed its reply prefix or continued after failure")
    unless failure rejected.value do
      throw (IO.userError "reciprocal observer changed its typed source failure")
    match observedCoarse.replayExact rejected.trace with
    | .ok result =>
        unless failure result do
          throw (IO.userError "reciprocal replay changed its typed source failure")
    | .error _ => throw (IO.userError "reciprocal observer rejected its recorded failure prefix")
  let auxiliaryQuestions := (Reciprocal.Observation.preparation coarseRequest).partition.intervals.attach.map
    fun entry => (Sum.inl entry : Reciprocal.Observation.Query coarseRequest)
  let firstTail := (expected.drop auxiliaryQuestions.length).take 1
  checkFailure wrongOwner (auxiliaryQuestions.take 1) fun result => match result with
    | .error (.operation (.inl entry)) => entry.val.start == 0
    | _ => false
  checkFailure wrongAuxiliaryTag (auxiliaryQuestions.take 1) fun result => match result with
    | .error (.auxiliary invalid) => invalid.entry.val.start == 0 && invalid.reported == 1
    | _ => false
  checkFailure wrongTailTag (auxiliaryQuestions ++ firstTail) fun result => match result with
    | .error (.tail invalid) => invalid.requested == 0 && invalid.reported == 1
    | _ => false
  let endpoint := 1 / (tailCount coarseRequest.tolerance : Fraction.Rational)
  let pointOracle := Initial.Observation.originalReply value
  let missing := Initial.Observation.cell [] endpoint unitRange (agreement coarseRequest) tailCell
  let hit := Initial.Observation.cell [tailTarget] endpoint unitRange (agreement coarseRequest) tailCell
  let missingRun := missing.run pointOracle
  let hitRun := hit.run pointOracle
  let pointData := fun (exchange : Purelib.Computation.Query.Basic.Exchange Fraction.Rational (SourcePoint value)) =>
    (exchange.query, exchange.reply.interval, exchange.reply.point, exchange.reply.reading)
  let pointExpected := [pointData ⟨tailCell.item.point, pointOracle tailCell.item.point⟩]
  unless decide (missingRun.trace.map pointData = pointExpected) && hitRun.trace.isEmpty do
    throw (IO.userError "reciprocal tail changed its single missing request or reacquired its retained point")
  let expectedCell := Initial.cellCached [] endpoint unitRange (agreement coarseRequest) tailCell
  match missingRun.value, hitRun.value with
  | .ok missingCell, .ok retainedCell =>
      unless decide (cellData missingCell.val = cellData expectedCell ∧
          cellData retainedCell.val = cellData expectedCell) do
        throw (IO.userError "reciprocal saved-tail reuse changed its original replacement cell")
  | _, _ => throw (IO.userError "reciprocal tail rejected its matching original or saved target point")
  let continuation := Continuation.computation coarseResult.frontier [] coarseRequest
  let continued := continuation.run (Continuation.originalReply coarseRequest)
  unless continued.trace.isEmpty do
    throw (IO.userError "reciprocal adequate saved frontier made a source request")
  match continued.value with
  | .ok (.reused demand _) =>
      unless demand.tolerance == coarseRequest.tolerance do
        throw (IO.userError "reciprocal saved-frontier reuse changed its original demand")
  | _ => throw (IO.userError "reciprocal adequate saved frontier was not retained")
  match continuation.replayExact [] with
  | .ok (.ok (.reused demand _)) =>
      unless demand.tolerance == coarseRequest.tolerance do
        throw (IO.userError "reciprocal saved-frontier replay changed its original demand")
  | _ => throw (IO.userError "reciprocal adequate saved frontier failed empty replay")
  let original := coarseResult.frontier
  let refinement := Partition.Unit.Common.commonRefinement original.partition original.partition
  let questions : List (Continuation.CommonQuery coarseRequest) :=
    refinement.entries.map fun entry => .inr entry.child.start
  let outerQuestions : List (Continuation.Query coarseRequest) :=
    questions.map Sum.inr
  let oracle := Continuation.originalReply coarseRequest
  let common := Continuation.commonProgram coarseRequest [] original original
  let commonRun := common.run oracle
  let commonQuestion := fun (question : Continuation.CommonQuery coarseRequest) => match question with
    | .inl entry => (false, entry.val.start, entry.val.finish)
    | .inr point => (true, point, point)
  let outerQuestion := fun (question : Continuation.Query coarseRequest) => match question with
    | .inl (.inl entry) => (false, false, entry.val.start, entry.val.finish)
    | .inl (.inr point) => (false, true, point, point)
    | .inr question => (true, commonQuestion question)
  let outerData := fun (exchange : Purelib.Computation.Query.Basic.Exchange
      (Continuation.Query coarseRequest)
      (Continuation.Reply coarseRequest)) =>
    (outerQuestion exchange.query, match exchange.reply with
      | .inl _ => none
      | .inr point => some (point.interval, point.point, point.reading))
  unless commonRun.trace.map outerData ==
      (outerQuestions.map fun question => outerData ⟨question, oracle question⟩) do
    throw (IO.userError "reciprocal common refinement changed source ownership, order or complete replies")
  let readingData := fun (reading : CommonReading original original) =>
    (reading.entry.child.start, reading.entry.child.finish, reading.entry.leftOwner.index,
      reading.entry.rightOwner.index, reading.tag, reading.leftReading, reading.rightReading)
  let expectedReadings := (commonReadings original original).readings.map readingData
  match commonRun.value with
  | .ok execution =>
      unless execution.trace.map (fun exchange => commonQuestion exchange.query) ==
          questions.map commonQuestion do
        throw (IO.userError "reciprocal common refinement lost its ordered inner source questions")
      match execution.value with
      | .ok returned => unless returned.val.readings.map readingData == expectedReadings do
          throw (IO.userError "reciprocal common refinement changed its indexed original parents or readings")
      | .error _ => throw (IO.userError "reciprocal common refinement rejected its original source tags")
  | .error _ => throw (IO.userError "reciprocal common refinement rejected its original source operation")
  match common.replayExact commonRun.trace with
  | .ok (.ok execution) =>
      match execution.value with
      | .ok returned => unless returned.val.readings.map readingData == expectedReadings do
          throw (IO.userError "reciprocal common replay changed its original common readings")
      | .error _ => throw (IO.userError "reciprocal common replay changed its successful inner value")
  | _ => throw (IO.userError "reciprocal common refinement rejected its complete replay")

end TestPurelib.Integration.Step.Reciprocal
