module
import Purelib.Integration.Exponential.Real
import Purelib.Integration.Exponential.Real.Observation
import Purelib.Integration.Exponential.Real.Observation.Progress
import Purelib.Integration.Exponential.Real.Paired.Frontier
import Purelib.Integration.Exponential.Real.Paired.History
import Purelib.Integration.Cell.Numerical.Continuous.Observation
import Purelib.Integration.Cell.Numerical.Continuous.Observation.Continuation
import Purelib.Approximation.Gaussian.Exponential.Horner.Real.State

open Purelib.Data.Rat (AccuracyRequest)
/-! Integration of actual finite exponential point processes on the rational unit interval. -/

namespace TestPurelib.Integration.Exponential.Real

open Purelib.Approximation
open Purelib.Approximation.Gaussian.Exponential.Horner
open Purelib.Approximation.Gaussian.Process
open Purelib.Integration
open Purelib.Integration.Exponential.Real
open Purelib.Integration.NumericalFrontier.Continuous
open Purelib.Integration.Exponential.Real.Observation
open Purelib.Computation.Query

/-- Two finite requests with independent computed source frontiers. -/
private def firstRequest : AccuracyRequest := ⟨8, by decide⟩
private def secondRequest : AccuracyRequest := ⟨4, by decide⟩
private def first := integrate firstRequest
private def second := integrate secondRequest

/-- The actual preparation and its original finite point-query computation. -/
private def prepared := first.preparation
private def observation := Observation.computation prepared
private def originalReply := Observation.originalReply prepared

/-- A fallback that makes an additional actual request if it is ever called. -/
private def changedReply (_ : Unit) (entry : Observation.Entry prepared) :=
  (originalReply entry).refine ⟨1, by decide⟩

example : (integralBound first.frontier.cells).width < firstRequest.tolerance := first.accurate

example : (integralBound second.frontier.cells).width < secondRequest.tolerance := second.accurate

/-- A nonempty actual integration history and a later refinement. -/
private def process := integrationProcess
private def saved := process.request process.initial firstRequest.tolerance firstRequest.positive
private def later := process.request saved secondRequest.tolerance secondRequest.positive

/-- The complete numerical reply data retained by an observed history exchange. -/
private def numericalReplyData (prepared : NumericalFrontier.Continuous.Preparation Real.modulus)
    (cached : List (NumericalPoint Real.source)) (request : AccuracyRequest)
    (reply : NumericalFrontier.Continuous.Observation.Continuation.Reply prepared cached request) :
    Sum (Partition.Interval × NumericalPoint Real.source)
      (List (NumericalPoint Real.source) × Partition.Interval × NumericalPoint Real.source) :=
  match reply with
  | .inl fresh => .inl (fresh.entry.val, fresh.point.val)
  | .inr ⟨bank, common⟩ => .inr (bank, common.query.val, common.point.val.val)

/-- The complete returned Gaussian point, operation and state-or-ball payload. -/
private def gaussianReplyData (reply : Reply) :
    Purelib.Data.Rat.Fraction.Rational × Coordinate.Observation.Request Nat × Sum Nat Gaussian.Enclosure.Ball :=
  match reply with
  | ⟨point, ⟨operation, value⟩⟩ =>
      match operation with
      | .refine previous target positive => (point.val, .refine previous target positive, .inl value.val)
      | .ball state => (point.val, .ball state, .inr value.val)

/-- The original exponential integration history has an executable point-state observer and replay. -/
example := Observation.Continuation.historyComputation_original Real.modulus saved secondRequest

example := Observation.Continuation.historyComputation_replay Real.modulus saved secondRequest

/-- An actual exponential point state and its paired original Gaussian coordinate state. -/
private def pointState := (Real.source (1 / 2)).request (Real.source (1 / 2)).initial 2 (by decide)
private def otherPointState := (Real.source (1 / 2)).request (Real.source (1 / 2)).initial 1 (by decide)
private theorem pointUnit : 0 ≤ (1 / 2 : Purelib.Data.Rat.Fraction.Rational) ∧
    (1 / 2 : Purelib.Data.Rat.Fraction.Rational) ≤ 1 := ⟨by decide, by decide⟩
private def pairedPoint := Real.pairedState (1 / 2) pointUnit pointState

/-- The same actual point state observed through its tagged Gaussian source operations. -/
private def taggedPoint : Point := ⟨1 / 2, pointUnit⟩
private def gaussianPrevious := Real.originalState (1 / 2) pointUnit pointState

/-- Compare requests whose original state carrier is natural numbers. -/
@[inline] private abbrev sameRequest (left right : Coordinate.Observation.Request Nat) : Bool :=
  @decide (left = right) (@Coordinate.Observation.instDecidableEqRequest Nat instDecidableEqNat left right)

/-- Compare reply operations using the state decision of the original point owner. -/
@[inline] private abbrev samePointRequest (point : Point)
    (left right : Coordinate.Observation.Request (Observation.process point).State) : Bool :=
  @decide (left = right) (@Coordinate.Observation.instDecidableEqRequest
    (Observation.process point).State (processStateDecidableEq point) left right)

example := coordinateProtocol_original taggedPoint gaussianPrevious firstRequest

example := coordinateProtocol_replay taggedPoint gaussianPrevious firstRequest original

/-- Exact replay retains the complete direct execution, including its inner trace. -/
example (oracle : Query → Reply) :
    (coordinateProtocol taggedPoint gaussianPrevious firstRequest).replayExact
      ((coordinateProtocol taggedPoint gaussianPrevious firstRequest).run oracle).trace =
        .ok ((coordinateProtocol taggedPoint gaussianPrevious firstRequest).run oracle).value :=
  coordinateProtocol_replay taggedPoint gaussianPrevious firstRequest oracle

/-- Exact finite selection replay preserves the complete result for every oracle. -/
example (point : Point) (request : AccuracyRequest)
    (choice : NumericalPoint.Selection Real.source point.val request) (oracle : Query → Reply) :
    (Progress.selectionProtocol point request choice).replayExact
      ((Progress.selectionProtocol point request choice).run oracle).trace =
        .ok ((Progress.selectionProtocol point request choice).run oracle).value :=
  Progress.selectionProtocol_replay point request choice oracle

/-- Original replies complete a saved refinement without replacing its selected predecessor. -/
example (point : Point) (request : AccuracyRequest)
    (choice : NumericalPoint.Selection Real.source point.val request)
    (pending : Progress.Pending point request choice Failure) :
    ((Progress.resumeProtocol point request choice pending).run original).value =
      .ok (originalSelectionReply point request choice) :=
  Progress.resumeProtocol_original point request choice pending

/-- A first observation and the two actual cache decisions at its original rational tag. -/
private def retainedPoint := NumericalPoint.observe Real.source ⟨0, 1⟩ (1 / 2) (by decide) (by decide)
  (Real.source (1 / 2)).initial firstRequest
private def cachedSelection := NumericalPoint.selectBank Real.source [retainedPoint] (1 / 2) firstRequest
private def freshSelection := NumericalPoint.selectBank Real.source [] (1 / 2) firstRequest

example := Progress.selectionProtocol_original taggedPoint firstRequest cachedSelection

example := Progress.selectionProtocol_replay taggedPoint firstRequest freshSelection original

example : ((Progress.selectionProtocol taggedPoint firstRequest cachedSelection).run original).trace.length = 0 := by
  decide +kernel

example : ((Progress.selectionProtocol taggedPoint firstRequest freshSelection).run original).trace.length = 2 := by
  decide +kernel

/-- Original Gaussian replies complete the finite numerical history and its ordered trace. -/
example := Progress.finiteHistoryWith_original_trace
  (fun question => (Protocol.query question).map (Except.ok (ε := Failure))) id
  saved secondRequest original (fun _ => rfl)

example (state : integrationProcess.State)
    (adequate : (integralBound state.1.cells).width < firstRequest.tolerance) :
    ((Progress.finiteHistoryWith
      (fun question => (Protocol.query question).map (Except.ok (ε := Failure))) id state firstRequest).run
        original).trace = [] := by
  unfold Progress.finiteHistoryWith
  rw [dite_eq_left adequate]
  rfl

/-- A successful finite history identifies the full original state for any actual tagged oracle. -/
example (oracle : Query → Reply) (completed : Paired.History.Execution saved secondRequest)
    (success : ((Progress.finiteHistoryWith
      (fun question => (Protocol.query question).map (Except.ok (ε := Failure))) id saved secondRequest).run
        oracle).value = .ok completed) :
    completed.value = integrationProcess.request saved secondRequest.tolerance secondRequest.positive :=
  Progress.finiteHistoryWith_success_value
    (fun question => (Protocol.query question).map (Except.ok (ε := Failure))) id saved secondRequest oracle
    completed success

/-- A successful finite retry identifies that same original state without assuming all replies succeed. -/
example (stopped : Progress.FiniteHistoryStop saved secondRequest Failure) (oracle : Query → Reply)
    (completed : Paired.History.Execution saved secondRequest)
    (success : ((Progress.resumeFiniteHistoryWith
      (fun question => (Protocol.query question).map (Except.ok (ε := Failure))) id saved secondRequest stopped).run
        oracle).value = .ok completed) :
    completed.value = integrationProcess.request saved secondRequest.tolerance secondRequest.positive :=
  Progress.resumeFiniteHistoryWith_success_value
    (fun question => (Protocol.query question).map (Except.ok (ε := Failure))) id saved secondRequest stopped oracle
    completed success

example : pairedPoint.real.interval = (Real.source (1 / 2)).bound pointState :=
  Real.pairedState_real_bound (1 / 2) pointUnit pointState

example : pairedPoint.real.interval.Contains ((Real.approximation (1 / 2) pointUnit).sample pairedPoint.current).re ∧
    pairedPoint.imaginary.interval.Contains ((Real.approximation (1 / 2) pointUnit).sample pairedPoint.current).im :=
  Real.pairedState_sample_inside (1 / 2) pointUnit pointState pairedPoint.current (Nat.le_refl _)

example : Purelib.Data.Gaussian.Norm.Basic.normSq
    (pairedPoint.midpoint - (Real.pairedState (1 / 2) pointUnit otherPointState).midpoint) ≤
      (pairedPoint.real.interval.width + (Real.pairedState (1 / 2) pointUnit otherPointState).real.interval.width) ^ 2 +
        (pairedPoint.imaginary.interval.width +
          (Real.pairedState (1 / 2) pointUnit otherPointState).imaginary.interval.width) ^ 2 :=
  Real.pairedState_midpoints_normSq_le (1 / 2) pointUnit pointState otherPointState

example : IntegrationFrontierRefines (process.frontier later) (process.frontier saved) :=
  process.request_refines saved secondRequest.tolerance secondRequest.positive

example : (Real.source 0).Coherent := Real.modulus.coherent 0 (by decide) (by decide)

example : (observation.run originalReply).value.map
    (Observation.cachedCell prepared) = prepared.frontier.cells :=
  Observation.original_cells prepared

example : (observation.replayExact (observation.run originalReply).trace).map
    (List.map (Observation.cachedCell prepared)) = .ok prepared.frontier.cells :=
  Observation.replay_cells prepared

example : observation.run (Boundary.Trace.overlay (observation.run originalReply).trace
      (changedReply ())) = observation.run originalReply :=
  Observation.payload_erasure prepared () changedReply

example : (observation.run originalReply).trace.length = 3 := by decide +kernel

/-- The actual selected source predecessor, or no request for an adequate retained point. -/
private def selectedPredecessor (point : Point) (request : AccuracyRequest)
    (bank : List (NumericalPoint Real.source)) : Option Nat :=
  match NumericalPoint.selectBank Real.source bank point.val request with
  | .reuse _ _ _ => none
  | .request previous => some (Real.originalState point.val point.property previous).current

/-- Check the complete ordered point replies, rebuilt cells and finite replay boundary. -/
private def checkRecordedPoints : IO Unit := do
  let execution := observation.run originalReply
  let expected := prepared.partition.intervals.attach.map (fun entry => (entry, originalReply entry))
  let traceData := fun trace : Basic.Trace (Observation.Entry prepared) (NumericalPoint Real.source) =>
    trace.map (fun exchange => (exchange.query, exchange.reply))
  unless decide (execution.value = expected) && decide (traceData execution.trace = expected) do
    throw (IO.userError "continuous observation changed its original ordered entries or complete replies")
  let cells := execution.value.map (Observation.cachedCell prepared)
  let cellData := fun cell : IntegrationCell (NumericalPoint Real.source) =>
    (cell.item, cell.weight, cell.lower, cell.upper)
  unless decide (cells.map cellData = prepared.frontier.cells.map cellData) do
    throw (IO.userError "continuous observation changed a complete retained cell")
  match observation.replayExact execution.trace with
  | .ok replayed =>
      unless decide (replayed = execution.value) do
        throw (IO.userError "continuous observation replay changed its complete replies")
  | .error _ => throw (IO.userError "continuous observation failed exact replay")
  let overlaid := observation.run (Boundary.Trace.overlay execution.trace (changedReply ()))
  unless decide (overlaid.value = execution.value) &&
      decide (traceData overlaid.trace = traceData execution.trace) do
    throw (IO.userError "continuous observation changed under a fallback outside its trace")
  match observation.replayExact [] with
  | .error (.missing _) => pure ()
  | _ => throw (IO.userError "continuous observation did not report a missing reply")
  match observation.replayExact (execution.trace ++ execution.trace) with
  | .error (.trailing _) => pure ()
  | _ => throw (IO.userError "continuous observation accepted trailing replies")

/-- Check the direct tagged coordinate protocol on an actual exponential point and rejected replies. -/
private def checkCoordinateProtocol : IO Unit := do
  let protocol := coordinateProtocol taggedPoint gaussianPrevious firstRequest
  let execution := protocol.run original
  let inner ← match execution.value with
    | .error _ => throw (IO.userError "direct coordinate rejected the original point")
    | .ok inner => pure inner
  let state ← match inner.value with
    | .error _ => throw (IO.userError "direct coordinate rejected an original operation")
    | .ok state => pure state
  match execution.trace, inner.trace with
  | [outerRefine, outerBall], [innerRefine, innerBall] =>
      unless outerRefine.query.1.val == taggedPoint.val && outerBall.query.1.val == taggedPoint.val &&
          outerRefine.reply.1.val == taggedPoint.val && outerBall.reply.1.val == taggedPoint.val &&
          sameRequest innerRefine.query (Coordinate.Observation.refinementRequest
            gaussianPrevious firstRequest.tolerance firstRequest.positive) &&
          decide (outerRefine.query.2 = innerRefine.query) && decide (outerBall.query.2 = innerBall.query) &&
          samePointRequest outerRefine.reply.1 outerRefine.reply.2.1 innerRefine.reply.1 &&
          samePointRequest outerBall.reply.1 outerBall.reply.2.1 innerBall.reply.1 do
        throw (IO.userError "direct coordinate changed an inner or tagged outer exchange")
      match outerRefine.reply.2, innerRefine.reply, outerBall.reply.2, innerBall.reply with
      | ⟨.refine _ _ _, outerNext⟩, ⟨.refine _ _ _, innerNext⟩,
          ⟨.ball _, outerReading⟩, ⟨.ball _, innerReading⟩ =>
          unless outerNext.val == innerNext.val && decide (outerReading.val = innerReading.val) &&
              decide (innerBall.query = .ball innerNext.val) && state.val.current == innerNext.val do
            throw (IO.userError "direct coordinate changed a returned state or ball")
      | _, _, _, _ => throw (IO.userError "direct coordinate changed the ordered reply operations")
  | _, _ => throw (IO.userError "direct coordinate did not retain exactly two inner and outer exchanges")
  match protocol.replayExact execution.trace with
  | .ok (.ok replayed) =>
      match replayed.value with
      | .ok replayedState =>
          unless replayed.trace.length == inner.trace.length && replayedState.val.current == state.val.current &&
              replayedState.val.interval.lower == state.val.interval.lower &&
              replayedState.val.interval.upper == state.val.interval.upper do
            throw (IO.userError "direct coordinate replay changed its retained state or trace")
      | .error _ => throw (IO.userError "direct coordinate replay changed a successful operation")
  | _ => throw (IO.userError "direct coordinate trace failed exact replay")
  let other : Point := ⟨0, ⟨by decide, by decide⟩⟩
  -- The original trace identifies both stages; only the chosen stage receives a bad reply.
  for ballStage in [false, true] do
    let wrongPoint : Query → Reply := fun question =>
      if (match question.2 with | .ball _ => true | .refine _ _ _ => false) == ballStage then
        ⟨other, Coordinate.Observation.original
          (Observation.process other) question.2⟩
      else original question
    let pointFailure := protocol.run wrongPoint
    unless pointFailure.trace.length == (if ballStage then 2 else 1) do
      throw (IO.userError "direct coordinate repeated a request after a wrong point")
    match pointFailure.value, pointFailure.trace.getLast? with
    | .error (.point requested reported _), some last =>
        unless requested.val == taggedPoint.val && reported.val == other.val &&
            last.reply.1.val == other.val &&
            samePointRequest last.reply.1 last.reply.2.1 last.query.2 do
          throw (IO.userError "direct coordinate lost the actual wrong-point reply")
    | _, _ => throw (IO.userError "direct coordinate did not retain its wrong-point failure")
    let wrongOperation : Query → Reply := fun question =>
      match question.2 with
      | .refine _ _ _ =>
          if ballStage then original question else
            ⟨question.1, Coordinate.Observation.original
              (Observation.process question.1) (.ball (0 : Nat))⟩
      | .ball current =>
          if ballStage then
            ⟨question.1, Coordinate.Observation.original
              (Observation.process question.1) (.ball (current + 1))⟩
          else original question
    let operationFailure := protocol.run wrongOperation
    unless operationFailure.trace.length == (if ballStage then 2 else 1) do
      throw (IO.userError "direct coordinate repeated a request after a wrong operation")
    match operationFailure.value, operationFailure.trace.getLast? with
    | .ok stopped, some last =>
        match stopped.value with
        | .error invalid =>
            unless decide (invalid.requested = last.query.2) &&
                sameRequest invalid.reported last.reply.2.1 && last.reply.1.val == taggedPoint.val &&
                stopped.trace.length == (if ballStage then 2 else 1) do
              throw (IO.userError "direct coordinate lost the actual wrong-operation reply")
            match stopped.trace.getLast? with
            | some innerLast =>
                unless decide (innerLast.query = last.query.2) &&
                    samePointRequest taggedPoint innerLast.reply.1 last.reply.2.1 do
                  throw (IO.userError "direct coordinate changed the failed inner exchange")
            | none => throw (IO.userError "direct coordinate omitted the failed inner exchange")
        | .ok _ => throw (IO.userError "direct coordinate accepted a wrong operation")
    | _, _ => throw (IO.userError "direct coordinate changed the wrong-operation failure layer")
    match protocol.replayExact pointFailure.trace, protocol.replayExact operationFailure.trace with
    | .ok (.error (.point _ _ _)), .ok (.ok replayed) =>
        match replayed.value with
        | .error _ => pure ()
        | .ok _ => throw (IO.userError "direct coordinate replay accepted a wrong operation")
    | _, _ => throw (IO.userError "direct coordinate failed to replay a rejected reply")

/-- Read the actual fresh-stage stop through its retained original-bank identities. -/
private def freshHistoryStop (state : integrationProcess.State) (request : AccuracyRequest)
    (stopped : Progress.FiniteHistoryStop state request Failure) :
    IO (Progress.FreshStop (Progress.prepared state request) (Progress.bank state) request Failure
      (Progress.prepared state request).partition.intervals.attach) :=
  match stopped with
  | .fresh _ _ cached_eq effective effective_eq progress =>
      have same : effective = Progress.bank state := effective_eq.trans
        (congrArg (NumericalFrontier.Producer.effectiveBank state.1) cached_eq)
      pure (same ▸ progress)
  | .common _ _ _ _ _ _ _ _ _ _ _ _ =>
      throw (IO.userError "expected the actual fresh-stage history stop")

/-- Check finite fresh/common failures, retained refinements, assembly and suffix replay. -/
private def checkFreshCommon (demand : AccuracyRequest) (target : Query) (state : Nat)
    (rejectBall : Query → Reply) : IO Unit := do
  let finiteForward := fun question : Query => (Protocol.query question).map (Except.ok (ε := Failure))
  let freshPrepared := Progress.prepared saved demand
  let finiteFresh := Progress.freshProtocolWith finiteForward id freshPrepared (Progress.bank saved) demand
    freshPrepared.partition.intervals.attach
  let finiteFreshFailure := finiteFresh.run rejectBall
  let finiteFreshStop ← match finiteFreshFailure.value with
    | .error failure => pure failure
    | .ok _ => throw (IO.userError "finite fresh history accepted a wrong ball")
  match finiteFreshStop.reason with
  | .pending pending =>
      unless pending.refined.val == state && !finiteFreshStop.before.isEmpty do
        throw (IO.userError "finite fresh history lost its prefix or refinement")
  | .initial _ => throw (IO.userError "finite fresh history lost its returned refinement")
  match finiteFresh.replayExact finiteFreshFailure.trace with
  | .ok (.error _) => pure ()
  | _ => throw (IO.userError "finite fresh failure did not replay")
  let retryFresh := Progress.resumeFreshProtocolWith finiteForward id freshPrepared (Progress.bank saved) demand
    finiteFreshStop
  let freshFailedAgain := retryFresh.run rejectBall
  match freshFailedAgain.value with
  | .error repeated =>
      unless repeated.before.length == finiteFreshStop.before.length && freshFailedAgain.trace.length == 1 &&
          decide (freshFailedAgain.trace.map (fun exchange => exchange.query) = [target]) do
        throw (IO.userError "finite fresh retry repeated completed work or refinement")
  | .ok _ => throw (IO.userError "finite fresh retry accepted the repeated wrong ball")
  let freshResumed := retryFresh.run original
  match freshResumed.value with
  | .ok completed =>
      unless completed.value.val.length == freshPrepared.partition.intervals.length &&
          completed.trace.length > finiteFreshStop.beforeTrace.length do
        throw (IO.userError "finite fresh retry lost cells or displayed exchanges")
      let fresh : NumericalFrontier.Continuous.Observation.CertifiedResult Real.modulus
          (Progress.bank saved) demand :=
        ⟨NumericalFrontier.Continuous.Observation.resultFromCells freshPrepared (Progress.bank saved) completed.value,
          NumericalFrontier.Continuous.Observation.resultFromCells_eq Real.modulus (Progress.bank saved) demand
            completed.value⟩
      let refinement := Partition.Unit.Common.commonRefinement saved.1.partition fresh.val.frontier.partition
      let commonBank := NumericalFrontier.Continuous.Observation.Continuation.available saved.1
        (Progress.bank saved) fresh.val
      let common := Progress.commonProtocolWith finiteForward id freshPrepared saved.1 (Progress.bank saved) demand
        fresh refinement commonBank refinement.entries.attach
      let commonOriginal := common.run original
      unless commonOriginal.trace.isEmpty do
        throw (IO.userError "finite common refinement did not reuse the returned point bank")
      match commonOriginal.value with
      | .error _ => throw (IO.userError "finite common refinement rejected original replies")
      | .ok returned =>
          unless returned.value.val.length == refinement.entries.length do
            throw (IO.userError "finite common refinement lost its original children")
          let assembled := NumericalFrontier.Common.Observation.assemble commonBank saved.1 fresh.val.frontier
            demand refinement returned.value
          unless assembled.refinement.entries.length == refinement.entries.length &&
              assembled.readings.length == returned.value.val.length do
            throw (IO.userError "common assembly lost the retained refinement or returned readings")
      match common.replayExact commonOriginal.trace with
      | .ok (.ok _) => pure ()
      | _ => throw (IO.userError "finite common refinement did not replay")
      -- The same actual parents with an empty supplied bank exercise a real common miss.
      let emptyBank : List (NumericalPoint Real.source) := []
      let missingCommon := Progress.commonProtocolWith finiteForward id freshPrepared saved.1 (Progress.bank saved)
        demand fresh refinement emptyBank refinement.entries.attach
      let missingOriginal := missingCommon.run original
      let originalChildren ← match missingOriginal.value with
        | .ok returned => pure returned
        | .error _ => throw (IO.userError "uncached common refinement rejected original replies")
      let (firstCommon, failedBall, commonState) ← match missingOriginal.trace with
        | first :: second :: _ => match first.query.2, second.query.2 with
          | .refine _ _ _, .ball returned => pure (first, second.query, returned)
          | _, _ => throw (IO.userError "uncached common refinement changed its first point operations")
        | _ => throw (IO.userError "uncached common refinement did not request a point")
      let wrongCommon : Reply := ⟨failedBall.1, Coordinate.Observation.original
        (Observation.process failedBall.1) (.ball (commonState + 1))⟩
      let rejectCommon (question : Query) : Reply :=
        if question = failedBall then wrongCommon else original question
      let commonFailure := missingCommon.run rejectCommon
      let commonStop ← match commonFailure.value with
        | .error stopped => pure stopped
        | .ok _ => throw (IO.userError "uncached common refinement accepted a wrong ball")
      unless (NumericalPoint.findSufficient emptyBank commonStop.failed.val.child.start
          demand).isNone &&
          commonStop.before.isEmpty && commonStop.beforeTrace.isEmpty && commonFailure.trace.length == 2 do
        throw (IO.userError "uncached common failure lost its missing lookup or original prefix")
      match commonStop.reason with
      | .pending pending => unless pending.refined.val == commonState do
          throw (IO.userError "uncached common failure lost its returned refinement")
      | .initial _ => throw (IO.userError "uncached common failure lost its pending refinement")
      match missingCommon.replayExact commonFailure.trace with
      | .ok (.error _) => pure ()
      | _ => throw (IO.userError "uncached common failure did not replay")
      let retryCommon := Progress.resumeCommonProtocolWith finiteForward id freshPrepared saved.1
        (Progress.bank saved) demand fresh refinement emptyBank commonStop
      let commonFailedAgain := retryCommon.run rejectCommon
      unless commonFailedAgain.trace.length == 1 &&
          decide (commonFailedAgain.trace.map (fun exchange => exchange.query) = [failedBall]) do
        throw (IO.userError "uncached common retry repeated its refinement")
      match commonFailedAgain.value with
      | .error repeated => match repeated.reason with
        | .pending pending => unless pending.refined.val == commonState do
            throw (IO.userError "repeated common failure changed the saved refinement")
        | .initial _ => throw (IO.userError "repeated common failure lost its pending refinement")
      | .ok _ => throw (IO.userError "uncached common retry accepted the repeated wrong ball")
      let commonResumed := retryCommon.run original
      let resumedChildren ← match commonResumed.value with
        | .ok returned => pure returned
        | .error _ => throw (IO.userError "uncached common retry rejected original replies")
      let resumedAssembly := NumericalFrontier.Common.Observation.assemble emptyBank saved.1 fresh.val.frontier
        demand refinement resumedChildren.value
      unless resumedAssembly.refinement.entries.length == refinement.entries.length &&
          resumedAssembly.readings.length == resumedChildren.value.val.length do
        throw (IO.userError "common retry assembly lost the retained refinement or returned readings")
      let resumedOuter := firstCommon :: commonResumed.trace
      unless resumedOuter.length == missingOriginal.trace.length &&
          decide (resumedOuter.map (fun exchange => exchange.query) =
            missingOriginal.trace.map (fun exchange => exchange.query)) &&
          decide (resumedChildren.trace.map (fun exchange => exchange.query) =
            originalChildren.trace.map (fun exchange => exchange.query)) &&
          decide (resumedChildren.value.val.map (fun child => child.tag) =
            originalChildren.value.val.map (fun child => child.tag)) &&
          decide (resumedChildren.value.val.map (fun child => child.leftPoint.reading.lower) =
            originalChildren.value.val.map (fun child => child.leftPoint.reading.lower)) &&
          decide (resumedChildren.value.val.map (fun child => child.leftPoint.reading.upper) =
            originalChildren.value.val.map (fun child => child.leftPoint.reading.upper)) &&
          decide (resumedChildren.value.val.map (fun child => child.rightPoint.reading.lower) =
            originalChildren.value.val.map (fun child => child.rightPoint.reading.lower)) &&
          decide (resumedChildren.value.val.map (fun child => child.rightPoint.reading.upper) =
            originalChildren.value.val.map (fun child => child.rightPoint.reading.upper)) do
        throw (IO.userError "uncached common retry changed its requests or returned readings")
      for (actual, expected) in resumedOuter.zip missingOriginal.trace do
        unless actual.reply.1.val == expected.reply.1.val &&
            samePointRequest actual.reply.1 actual.reply.2.1 expected.reply.2.1 do
          throw (IO.userError "uncached common retry changed a returned owner or operation")
        match actual.reply.2, expected.reply.2 with
        | ⟨.refine _ _ _, returned⟩, ⟨.refine _ _ _, expectedState⟩ =>
            unless returned.val == expectedState.val do
              throw (IO.userError "uncached common retry changed a returned refinement")
        | ⟨.ball _, reading⟩, ⟨.ball _, expectedReading⟩ =>
            unless decide (reading.val = expectedReading.val) do
              throw (IO.userError "uncached common retry changed a returned ball")
        | _, _ => throw (IO.userError "uncached common retry changed a reply operation")
      match retryCommon.replayExact commonResumed.trace with
      | .ok (.ok _) => pure ()
      | _ => throw (IO.userError "uncached common retry did not replay")
  | .error _ => throw (IO.userError "finite fresh retry failed on original replies")
  match retryFresh.replayExact freshResumed.trace with
  | .ok (.ok _) => pure ()
  | _ => throw (IO.userError "finite fresh retry did not replay")

/-- Check a retained failed point's ball-only retries and complete returned reply payloads. -/
private def checkPendingPoint (point : Point) (request : AccuracyRequest)
    (choice : NumericalPoint.Selection Real.source point.val request)
    (reason : Progress.SelectionFailure point request choice Failure) (target : Query) (state : Nat)
    (tracePrefix : Basic.Trace Query Reply) (wrong : Reply) (rejectBall : Query → Reply) : IO Unit := do
  match reason with
  | .initial _ => throw (IO.userError "real history lost its returned Gaussian refinement")
  | .pending receipt =>
      unless receipt.refined.val == state && !tracePrefix.isEmpty do
        throw (IO.userError "real history lost its completed prefix or returned refinement")
      let pointProtocol := Progress.selectionProtocol point request choice
      let pointFailure := pointProtocol.run rejectBall
      let pointPending ← match pointFailure.value with
        | .error (.pending pending) => pure pending
        | _ => throw (IO.userError "finite point selection lost the second returned refinement")
      unless point.val == target.1.val && pointPending.refined.val == receipt.refined.val do
        throw (IO.userError "finite point selection changed the second point or its retained refinement")
      match pointPending.reason with
      | .operation reported invalid =>
          unless reported.val == point.val && decide (invalid.requested = target.2) &&
              sameRequest invalid.reported wrong.2.1 do
            throw (IO.userError "finite point selection changed the ball failure")
      | _ => throw (IO.userError "finite point selection changed the failure kind")
      match pointProtocol.replayExact pointFailure.trace with
      | .ok (.error (.pending replayed)) =>
          unless replayed.refined.val == pointPending.refined.val do
            throw (IO.userError "finite point replay changed the retained refinement")
      | _ => throw (IO.userError "finite point failure did not replay")
      match pointFailure.trace, tracePrefix with
      | [first, second], [_, _, expectedFirst] =>
          unless decide (first.query = expectedFirst.query) && decide (second.query = target) &&
              first.reply.1.val == expectedFirst.reply.1.val && second.reply.1.val == wrong.1.val &&
              samePointRequest first.reply.1 first.reply.2.1 expectedFirst.reply.2.1 &&
              samePointRequest second.reply.1 second.reply.2.1 wrong.2.1 do
            throw (IO.userError "finite point selection changed its ordered tagged exchanges")
          match first.reply.2, expectedFirst.reply.2, second.reply.2, wrong.2 with
          | ⟨.refine _ _ _, returned⟩, ⟨.refine _ _ _, expected⟩,
              ⟨.ball _, reading⟩, ⟨.ball _, wrongReading⟩ =>
              unless returned.val == expected.val && returned.val == pointPending.refined.val &&
                  decide (reading.val = wrongReading.val) do
                throw (IO.userError "finite point selection changed an actual reply payload")
          | _, _, _, _ => throw (IO.userError "finite point selection changed its reply operations")
      | _, _ => throw (IO.userError "finite point selection did not retain exactly two exchanges")
      let pointRetry := Progress.resumeProtocol point request choice pointPending
      let failedRetry := pointRetry.run rejectBall
      let pendingAgain ← match failedRetry.value with
        | .error pending => pure pending
        | .ok _ => throw (IO.userError "finite point retry accepted the wrong ball")
      unless pendingAgain.refined.val == pointPending.refined.val do
        throw (IO.userError "finite point retry changed its retained refinement")
      match pendingAgain.reason with
      | .operation reported invalid =>
          unless reported.val == point.val && decide (invalid.requested = target.2) &&
              sameRequest invalid.reported wrong.2.1 do
            throw (IO.userError "finite point retry changed the repeated ball failure")
      | _ => throw (IO.userError "finite point retry changed the failure kind")
      match pointRetry.replayExact failedRetry.trace with
      | .ok (.error replayed) =>
          unless replayed.refined.val == pendingAgain.refined.val do
            throw (IO.userError "finite point retry replay changed the retained refinement")
      | _ => throw (IO.userError "finite point retry failure did not replay")
      match failedRetry.trace with
      | [exchange] =>
          unless decide (exchange.query = target) && exchange.reply.1.val == wrong.1.val &&
              samePointRequest exchange.reply.1 exchange.reply.2.1 wrong.2.1 do
            throw (IO.userError "finite point retry changed its single failed ball exchange")
          match exchange.reply.2, wrong.2 with
          | ⟨.ball _, reading⟩, ⟨.ball _, expected⟩ =>
              unless decide (reading.val = expected.val) do
                throw (IO.userError "finite point retry changed the failed ball payload")
          | _, _ => throw (IO.userError "finite point retry changed its failed reply operation")
      | _ => throw (IO.userError "finite point retry repeated the refinement")
      let finalProtocol := Progress.resumeProtocol point request choice pendingAgain
      let completed := finalProtocol.run original
      match completed.trace with
      | [exchange] =>
          unless decide (exchange.query = target) && exchange.reply.1.val == target.1.val &&
              samePointRequest exchange.reply.1 exchange.reply.2.1 target.2 do
            throw (IO.userError "finite point success changed its single ball exchange")
          match exchange.reply.2, (original target).2 with
          | ⟨.ball _, reading⟩, ⟨.ball _, expected⟩ =>
              unless decide (reading.val = expected.val) do
                throw (IO.userError "finite point success changed the returned ball")
          | _, _ => throw (IO.userError "finite point success changed the ball operation")
      | _ => throw (IO.userError "finite point success repeated the refinement")
      match completed.value, finalProtocol.replayExact completed.trace with
      | .ok result, .ok (.ok replayed) =>
          let result' : (.request pendingAgain.previous :
              NumericalPoint.Selection Real.source point.val request).Reply := pendingAgain.selected ▸ result
          let replayed' : (.request pendingAgain.previous :
              NumericalPoint.Selection Real.source point.val request).Reply := pendingAgain.selected ▸ replayed
          unless (Real.originalState point.val point.property result'.1.val).current == pendingAgain.refined.val &&
              (Real.originalState point.val point.property replayed'.1.val).current == pendingAgain.refined.val &&
              result'.2.val.lower == replayed'.2.val.lower &&
              result'.2.val.upper == replayed'.2.val.upper do
            throw (IO.userError "finite point success or replay changed the retained state and reading")
      | _, _ => throw (IO.userError "finite point retry or its replay did not succeed")

/-- Check real integration's saved history, exact source-call accounting, replay and rejected replies. -/
public def run : IO Unit := do
  checkRecordedPoints
  checkCoordinateProtocol
  let demand : AccuracyRequest := ⟨1 / 4, by decide⟩
  let finiteForward := fun question : Query => (Protocol.query question).map (Except.ok (ε := Failure))
  let program := Progress.finiteHistoryWith finiteForward id saved demand
  let execution := program.run original
  let outer ← match execution.value with
    | .error _ => throw (IO.userError "original tagged Gaussian source reply was rejected")
    | .ok result => pure result
  let continued := outer.value
  unless decide ((integralBound continued.1.cells).width < demand.tolerance) do
    throw (IO.userError "continued exponential frontier missed its width request")
  if outer.trace.isEmpty then
    throw (IO.userError "tighter saved exponential request made no point requests")
  let producer := NumericalFrontier.Continuous.producer Real.modulus
  let bank := NumericalFrontier.Producer.effectiveBank saved.1 (producer.retainedReadings saved.2)
  let prepared := NumericalFrontier.Continuous.Preparation.prepare Real.modulus demand
  let originalAnswers := Observation.Continuation.originalReplyAll prepared bank demand
  unless decide (outer.trace.map (fun exchange => numericalReplyData prepared bank demand exchange.reply) =
      outer.trace.map (fun exchange => numericalReplyData prepared bank demand (originalAnswers exchange.query))) do
    throw (IO.userError "finite history changed a complete original numerical reply")
  let mut inner := execution.trace
  for exchange in outer.trace do
    let (point, predecessor) := match exchange.query with
      | .inl entry =>
          let point := preparedPoint prepared entry
          (point, selectedPredecessor point prepared.pointRequest bank)
      | .inr (bank, child) =>
          let point := commonPoint child
          (point, selectedPredecessor point demand bank)
    match predecessor with
    | none => pure ()
    | some expected =>
      match inner with
      | first :: second :: tail =>
          unless first.query.1.val == point.val && second.query.1.val == point.val &&
              first.reply.1.val == point.val && second.reply.1.val == point.val do
            throw (IO.userError "tagged Gaussian requests lost the original numerical point")
          match first.query.2, second.query.2 with
          | .refine previous target _, .ball after =>
              unless previous == expected do
                throw (IO.userError "Gaussian refinement discarded the actual selected predecessor")
              match first.reply.2, second.reply.2 with
              | ⟨.refine returnedPrevious returnedTarget _, returned⟩, ⟨.ball ballState, _⟩ =>
                  unless returnedPrevious == previous && returnedTarget == target &&
                      returned.val == after && ballState == after do
                    throw (IO.userError "ball readback did not use the same returned Gaussian state")
              | _, _ => throw (IO.userError "Gaussian replies changed the original operations")
          | _, _ => throw (IO.userError "numerical point did not refine and then read its Gaussian ball")
          inner := tail
      | _ => throw (IO.userError "missing tagged Gaussian requests")
  unless inner.isEmpty do throw (IO.userError "extra tagged Gaussian request was recorded")
  let replayed ← match program.replayExact execution.trace with
    | .ok (.ok result) => pure result
    | _ => throw (IO.userError "tagged Gaussian source trace failed exact replay")
  let replayedState := replayed.value
  unless decide (replayed.trace.map (fun exchange => exchange.query) =
      outer.trace.map (fun exchange => exchange.query)) &&
      decide (replayed.trace.map (fun exchange => numericalReplyData prepared bank demand exchange.reply) =
        outer.trace.map (fun exchange => numericalReplyData prepared bank demand exchange.reply)) &&
      (integralBound replayedState.1.cells).lower == (integralBound continued.1.cells).lower &&
      (integralBound replayedState.1.cells).upper == (integralBound continued.1.cells).upper do
    throw (IO.userError "replay changed retained point occurrences or the integral enclosure")
  unless ((Progress.finiteHistoryWith finiteForward id continued demand).run original).trace.isEmpty do
    throw (IO.userError "satisfied saved exponential request made a Gaussian call")
  unless ((Progress.selectionProtocol taggedPoint firstRequest cachedSelection).run original).trace.isEmpty do
    throw (IO.userError "sufficient cached exponential point made a Gaussian call")
  let wrongOperation : Query → Reply := fun question =>
    ⟨question.1, Coordinate.Observation.original
      (Observation.process question.1) (.ball (0 : Nat))⟩
  let invalidOperation := program.run wrongOperation
  unless invalidOperation.trace.length == 1 do
    throw (IO.userError "wrong Gaussian operation did not stop at its first request")
  let operationStop ← match invalidOperation.value with
    | .error stopped => freshHistoryStop saved demand stopped
    | .ok _ => throw (IO.userError "wrong Gaussian operation was accepted")
  match operationStop.reason with
  | .initial (.operation _ invalid) =>
      match invalid.requested with
      | .refine _ _ _ => pure ()
      | .ball _ => throw (IO.userError "wrong-operation failure lost its original request")
  | _ => throw (IO.userError "wrong Gaussian operation was not reported")
  let firstTag ← match execution.trace with
    | first :: _ => pure first.query.1
    | [] => throw (IO.userError "Gaussian trace was unexpectedly empty")
  let other : Point := if firstTag.val == 0 then ⟨1, ⟨by decide, by decide⟩⟩ else ⟨0, ⟨by decide, by decide⟩⟩
  let wrongPoint : Query → Reply := fun _ =>
    ⟨other, Coordinate.Observation.original
      (Observation.process other) (.ball (0 : Nat))⟩
  let invalidPoint := program.run wrongPoint
  unless invalidPoint.trace.length == 1 do
    throw (IO.userError "wrong Gaussian point did not stop at its first request")
  let wrongPointStop ← match invalidPoint.value with
    | .error stopped => pure stopped
    | .ok _ => throw (IO.userError "wrong Gaussian point was accepted")
  let wrongPointFresh ← freshHistoryStop saved demand wrongPointStop
  match wrongPointFresh.reason with
  | .initial (.point requested reported _) =>
      unless requested.val == firstTag.val && reported.val == other.val &&
          wrongPointFresh.beforeTrace.isEmpty do
        throw (IO.userError "history lost the wrong-point failure or its original prefix")
  | _ => throw (IO.userError "history changed the wrong-point failure")
  match wrongPointStop with
  | .fresh _ retained _ effective _ _ =>
      unless decide (retained = producer.retainedReadings saved.2) && decide (effective = bank) do
        throw (IO.userError "history lost its original saved readings or effective bank")
  | .common _ _ _ _ _ _ _ _ _ _ _ _ =>
      throw (IO.userError "first history failure changed its fresh stage")
  match program.replayExact invalidPoint.trace with
  | .ok (.error _) => pure ()
  | _ => throw (IO.userError "history did not replay its wrong-point stop")
  let finiteHandler := Progress.handlerProtocolWith finiteForward id (Progress.prepared saved demand)
    (Progress.bank saved) demand (.inl wrongPointFresh.failed)
  let finiteWrong := finiteHandler.run wrongPoint
  match finiteWrong.value with
  | .error (.initial (.point requested reported _)) =>
      unless requested.val == firstTag.val && reported.val == other.val && finiteWrong.trace.length == 1 do
        throw (IO.userError "finite handler lost the wrong-point owner or request")
  | _ => throw (IO.userError "finite handler accepted a wrong Gaussian point")
  match finiteHandler.replayExact finiteWrong.trace with
  | .ok (.error (.initial (.point requested reported _))) =>
      unless requested.val == firstTag.val && reported.val == other.val do
        throw (IO.userError "finite handler replay changed the wrong-point owners")
  | _ => throw (IO.userError "finite handler did not replay its wrong-point failure")
  let finiteOriginal := finiteHandler.run original
  match finiteOriginal.value with
  | .ok _ => pure ()
  | .error _ => throw (IO.userError "finite handler rejected the original Gaussian replies")
  match finiteHandler.replayExact finiteOriginal.trace with
  | .ok (.ok _) => pure ()
  | _ => throw (IO.userError "finite handler did not replay its original replies")
  let afterWrongPoint := (Progress.resumeFiniteHistoryWith finiteForward id saved demand wrongPointStop).run original
  match afterWrongPoint.value with
  | .error _ => throw (IO.userError "wrong-point retry did not finish")
  | .ok result =>
      unless decide (result.trace.map (fun exchange => exchange.query) =
          outer.trace.map (fun exchange => exchange.query)) &&
          decide (result.trace.map (fun exchange => numericalReplyData prepared bank demand exchange.reply) =
            outer.trace.map (fun exchange => numericalReplyData prepared bank demand exchange.reply)) do
        throw (IO.userError "wrong-point retry changed the original numerical request order")
      let resumed := result.value
      unless (integralBound resumed.1.cells).lower == (integralBound continued.1.cells).lower &&
          (integralBound resumed.1.cells).upper == (integralBound continued.1.cells).upper do
        throw (IO.userError "wrong-point retry changed the original integration answer")
  -- After one completed point, retain the next point's successful refinement
  -- when its original Gaussian ball reply identifies the wrong state.
  let progressExecution := execution
  let tracePrefix := progressExecution.trace.take 3
  let target ← match progressExecution.trace.drop 3 with
    | exchange :: _ => pure exchange.query
    | _ => throw (IO.userError "real history did not issue two refinement/ball pairs")
  let state ← match target.2 with
    | .ball state => pure state
    | _ => throw (IO.userError "real history did not read the second returned ball")
  let refinement ← match tracePrefix with
  | [first, second, third] =>
      match first.query.2, second.query.2, third.query.2, third.reply.2 with
      | .refine _ _ _, .ball _, .refine _ _ _, ⟨.refine _ _ _, returned⟩ =>
          unless first.query.1.val == second.query.1.val && first.query.1.val != target.1.val &&
              third.query.1.val == target.1.val && returned.val == state do
            throw (IO.userError "real history did not retain the second point's returned refinement")
          pure third.query
      | _, _, _, _ => throw (IO.userError "real history changed its ordered Gaussian pairs")
  | _ => throw (IO.userError "real history did not complete the earlier point")
  let wrong : Reply := ⟨target.1, Coordinate.Observation.original
    (Observation.process target.1) (.ball (state + 1))⟩
  let wrongRefinement : Reply := ⟨refinement.1, Coordinate.Observation.original
    (Observation.process refinement.1) (.ball (0 : Nat))⟩
  let failedRefinementTrace := tracePrefix.take 2 ++ [⟨refinement, wrongRefinement⟩]
  let initialStop ← match program.replayExact failedRefinementTrace with
    | .ok (.error stopped) => pure stopped
    | _ => throw (IO.userError "real history did not stop at the wrong refinement")
  let initialStopFresh ← freshHistoryStop saved demand initialStop
  match initialStopFresh.reason with
  | .initial _ => unless !initialStopFresh.beforeTrace.isEmpty do
      throw (IO.userError "failed refinement lost the earlier completed point")
  | .pending _ => throw (IO.userError "failed refinement invented a returned state")
  let rejectRefinement (question : Query) : Reply :=
    if question = refinement then wrongRefinement else original question
  let progressedFailure :=
    (Progress.resumeFiniteHistoryWith finiteForward id saved demand wrongPointStop).run rejectRefinement
  let progressedStop ← match progressedFailure.value with
    | .error stopped => pure stopped
    | .ok _ => throw (IO.userError "history retry did not stop at its later original question")
  let progressedStopFresh ← freshHistoryStop saved demand progressedStop
  unless progressedStopFresh.beforeTrace.length > wrongPointFresh.beforeTrace.length &&
      decide (progressedStopFresh.beforeTrace.map (fun exchange => exchange.query) =
        initialStopFresh.beforeTrace.map (fun exchange => exchange.query)) &&
      decide (progressedFailure.trace.map (fun exchange => exchange.query) =
        failedRefinementTrace.map (fun exchange => exchange.query)) do
    throw (IO.userError "later history failure lost its newly completed prefix")
  let progressedRetry := (Progress.resumeFiniteHistoryWith finiteForward id saved demand progressedStop).run original
  unless decide (progressedRetry.trace.map (fun exchange => exchange.query) =
      (progressExecution.trace.drop 2).map (fun exchange => exchange.query)) do
    throw (IO.userError "later history retry repeated the earlier completed point")
  match progressedRetry.value with
  | .error _ => throw (IO.userError "later history retry did not finish")
  | .ok result =>
      unless decide (result.trace.map (fun exchange => exchange.query) =
          outer.trace.map (fun exchange => exchange.query)) &&
          decide (result.trace.map (fun exchange => numericalReplyData prepared bank demand exchange.reply) =
            outer.trace.map (fun exchange => numericalReplyData prepared bank demand exchange.reply)) do
        throw (IO.userError "later history retry changed the original numerical request order")
      let resumed := result.value
      unless (integralBound resumed.1.cells).lower == (integralBound continued.1.cells).lower &&
          (integralBound resumed.1.cells).upper == (integralBound continued.1.cells).upper do
        throw (IO.userError "later history retry changed the original integration answer")
  let failedAgain := (Progress.resumeFiniteHistoryWith finiteForward id saved demand initialStop).run rejectRefinement
  let repeatedInitial ← match failedAgain.value with
    | .error stopped => pure stopped
    | .ok _ => throw (IO.userError "real history accepted the repeated wrong refinement")
  let repeatedInitialFresh ← freshHistoryStop saved demand repeatedInitial
  match repeatedInitialFresh.reason with
  | .initial _ => pure ()
  | .pending _ => throw (IO.userError "repeated wrong refinement invented a returned state")
  unless failedAgain.trace.length == 1 &&
      decide (failedAgain.trace.map (fun exchange => exchange.query) = [refinement]) &&
      decide (repeatedInitialFresh.beforeTrace.map (fun exchange => exchange.query) =
        initialStopFresh.beforeTrace.map (fun exchange => exchange.query)) do
    throw (IO.userError "repeated refinement failure lost its original request or prefix")
  let afterInitial := (Progress.resumeFiniteHistoryWith finiteForward id saved demand repeatedInitial).run original
  match afterInitial.value with
  | .error _ => throw (IO.userError "retry after a wrong refinement failed")
  | .ok result =>
      unless decide (result.trace.map (fun exchange => exchange.query) =
          outer.trace.map (fun exchange => exchange.query)) &&
          decide (result.trace.map (fun exchange => numericalReplyData prepared bank demand exchange.reply) =
            outer.trace.map (fun exchange => numericalReplyData prepared bank demand exchange.reply)) do
        throw (IO.userError "refinement retry changed the original numerical request order")
      let resumed := result.value
      unless (integralBound resumed.1.cells).lower == (integralBound continued.1.cells).lower &&
          (integralBound resumed.1.cells).upper == (integralBound continued.1.cells).upper do
        throw (IO.userError "refinement retry changed the original integration answer")
  let failedTrace := tracePrefix ++ [⟨target, wrong⟩]
  let stopped ← match program.replayExact failedTrace with
    | .ok (.error stopped) => pure stopped
    | _ => throw (IO.userError "real history did not stop at the wrong ball")
  let stoppedFresh ← freshHistoryStop saved demand stopped
  let rejectBall (question : Query) : Reply := if question = target then wrong else original question
  checkFreshCommon demand target state rejectBall
  unless !stoppedFresh.beforeTrace.isEmpty do
    throw (IO.userError "real history lost its completed numerical prefix")
  let selectedPoint := Progress.queryPoint (Progress.prepared saved demand) (Progress.bank saved) demand
    (.inl stoppedFresh.failed)
  let selectedChoice := Progress.queryChoice (Progress.prepared saved demand) (Progress.bank saved) demand
    (.inl stoppedFresh.failed)
  checkPendingPoint selectedPoint.1 selectedPoint.2 selectedChoice stoppedFresh.reason
    target state tracePrefix wrong rejectBall
  let failedBallAgain := (Progress.resumeFiniteHistoryWith finiteForward id saved demand stopped).run rejectBall
  let repeatedBall ← match failedBallAgain.value with
    | .error stopped => pure stopped
    | .ok _ => throw (IO.userError "real history accepted the repeated wrong ball")
  let repeatedBallFresh ← freshHistoryStop saved demand repeatedBall
  match repeatedBallFresh.reason with
  | .initial _ => throw (IO.userError "repeated ball failure lost its returned refinement")
  | .pending receipt =>
      unless receipt.refined.val == state do
        throw (IO.userError "repeated ball failure changed its returned refinement")
  unless failedBallAgain.trace.length == 1 &&
      decide (failedBallAgain.trace.map (fun exchange => exchange.query) = [target]) &&
      decide (repeatedBallFresh.beforeTrace.map (fun exchange => exchange.query) =
        stoppedFresh.beforeTrace.map (fun exchange => exchange.query)) do
    throw (IO.userError "repeated ball failure lost its original request or prefix")
  let retryProgram := Progress.resumeFiniteHistoryWith finiteForward id saved demand repeatedBall
  let retry := retryProgram.run original
  let firstIsBall := match retry.trace with
    | first :: _ => decide (first.query = target)
    | [] => false
  let repeated := retry.trace.any fun exchange => decide (exchange.query = refinement)
  unless firstIsBall && !repeated do
    throw (IO.userError "real history retry repeated the retained refinement")
  match retry.value with
  | .error _ => throw (IO.userError "real history retry did not finish")
  | .ok result =>
      unless decide (result.trace.map (fun exchange => exchange.query) =
          outer.trace.map (fun exchange => exchange.query)) &&
          decide (result.trace.map (fun exchange => numericalReplyData prepared bank demand exchange.reply) =
            outer.trace.map (fun exchange => numericalReplyData prepared bank demand exchange.reply)) do
        throw (IO.userError "ball retry changed the original numerical request order")
      let resumed := result.value
      unless (integralBound resumed.1.cells).lower == (integralBound continued.1.cells).lower &&
          (integralBound resumed.1.cells).upper == (integralBound continued.1.cells).upper do
        throw (IO.userError "ball retry changed the original integration answer")
  match retryProgram.replayExact retry.trace with
  | .ok (.ok replayed) =>
      unless decide (replayed.trace.map (fun exchange => exchange.query) =
          outer.trace.map (fun exchange => exchange.query)) &&
          decide (replayed.trace.map (fun exchange => numericalReplyData prepared bank demand exchange.reply) =
            outer.trace.map (fun exchange => numericalReplyData prepared bank demand exchange.reply)) do
        throw (IO.userError "ball retry replay changed the original numerical request order")
      let resumed := replayed.value
      unless (integralBound resumed.1.cells).lower == (integralBound continued.1.cells).lower &&
          (integralBound resumed.1.cells).upper == (integralBound continued.1.cells).upper do
        throw (IO.userError "ball retry replay changed the original integration answer")
  | _ => throw (IO.userError "ball retry trace failed exact replay")

/-- A finer real point request for the changed-state cache regression. -/
private def finePointRequest : AccuracyRequest := ⟨1 / 4, by decide⟩

/-- A failed imaginary request retains its already observed origin ball for a later continuation. -/
public def runPaired : IO Unit := do
  let request : AccuracyRequest := ⟨1 / 16, by decide⟩
  let failRefinement : Query → Reply := fun question =>
    match question.2 with
    | .ball _ => original question
    | .refine _ _ _ =>
        ⟨question.1, Coordinate.Observation.original
          (Observation.process question.1) (.ball (0 : Nat))⟩
  let failed := (Paired.Frontier.observeFrontier
    first.frontier request []).run failRefinement
  unless failed.trace.length == 2 do
    throw (IO.userError "paired frontier failure did not retain the origin and failed refinement calls")
  match failed.value.failure with
  | some (.operation _ _) => pure ()
  | _ => throw (IO.userError "paired frontier did not retain the typed imaginary failure")
  unless failed.value.completed.isEmpty && failed.value.pending.length == first.frontier.cells.length do
    throw (IO.userError "paired frontier failure lost its pending original occurrences")
  let saved ← match failed.value.bank with
    | [saved] => pure saved
    | _ => throw (IO.userError "paired frontier failure discarded its attached origin ball")
  let continued := (Paired.Frontier.observe saved.owner saved.unit
    failed.value.bank request).run original
  unless continued.trace.length == 2 do
    throw (IO.userError "paired continuation reread the retained origin ball")
  match continued.trace with
  | firstCall :: secondCall :: [] =>
      match firstCall.query.2, secondCall.query.2 with
      | .refine _ _ _, .ball _ => pure ()
      | _, _ => throw (IO.userError "paired continuation did not refine and read the returned ball")
  | _ => throw (IO.userError "paired continuation lost its actual Gaussian calls")
  match continued.value with
  | .ok _ => pure ()
  | .error _ => throw (IO.userError "paired continuation rejected the original source")
  let changed : NumericalPoint Real.source := NumericalPoint.refine saved.owner finePointRequest
  let previousGaussian := Real.originalState saved.owner.point saved.unit saved.owner.state
  let changedGaussian := Real.originalState changed.point saved.unit changed.state
  unless previousGaussian.current != changedGaussian.current do
    throw (IO.userError "changed-state regression did not refine the original real source state")
  let changedExecution := (Paired.Frontier.observe changed saved.unit
    failed.value.bank request).run original
  match changedExecution.trace with
  | firstCall :: secondCall :: [] =>
      match firstCall.query.2, secondCall.query.2 with
      | .refine _ _ _, .ball _ => pure ()
      | _, _ => throw (IO.userError "changed real state did not reuse its saved origin ball")
  | _ => throw (IO.userError "changed real state repeated an origin read or lost its imaginary requests")
  match changedExecution.value with
  | .ok _ => pure ()
  | .error _ => throw (IO.userError "changed real state rejected the original Gaussian source")

/-- Observe a nonempty saved integration history and replay its paired frontier. -/
public def runPairedHistory : IO Unit := do
  let imaginary : AccuracyRequest := ⟨1 / 2, by decide⟩
  let program := Paired.History.observe saved firstRequest imaginary []
  let execution := program.run original
  let result ← match execution.value with
    | .error _ => throw (IO.userError "paired history rejected the original Gaussian source")
    | .ok result => pure result
  let next := result.execution.value
  let progress := result.progress
  unless result.execution.trace.isEmpty do
    throw (IO.userError "satisfied real history made an extra numerical source request")
  unless progress.failure.isNone && progress.pending.isEmpty &&
      progress.completed.length == next.1.cells.length do
    throw (IO.userError "paired history did not retain every original frontier occurrence")
  unless !execution.trace.isEmpty do
    throw (IO.userError "paired history did not record its original Gaussian requests")
  let replayed := program.replayExact execution.trace
  match replayed with
  | .error _ => throw (IO.userError "paired history failed exact replay")
  | .ok (.error _) => throw (IO.userError "paired history replay changed a successful source result")
  | .ok (.ok _) => pure ()
  let repeated := (Paired.History.observe next firstRequest imaginary progress.bank).run original
  unless repeated.trace.isEmpty do
    throw (IO.userError "paired history repeated an adequate saved Gaussian observation")

  let demand : AccuracyRequest := ⟨1 / 4, by decide⟩
  let refining := Paired.History.observe saved demand imaginary []
  let refinedExecution := refining.run original
  let refined ← match refinedExecution.value with
    | .error _ => throw (IO.userError "paired history failed its finite numerical refinement")
    | .ok result => pure result
  let prepared := Progress.prepared saved demand
  let bank := Progress.bank saved
  let answer := Observation.Continuation.originalReplyAll prepared bank demand
  let cellData := fun cell : IntegrationCell (NumericalPoint Real.source) =>
    (cell.item, cell.weight, cell.lower, cell.upper)
  unless !refined.execution.trace.isEmpty &&
      decide ((integralBound refined.execution.value.1.cells).width < demand.tolerance) &&
      decide (refined.execution.trace.map (fun exchange => numericalReplyData prepared bank demand exchange.reply) =
        refined.execution.trace.map (fun exchange =>
          numericalReplyData prepared bank demand (answer exchange.query))) &&
      refined.progress.pending.isEmpty && refined.progress.failure.isNone &&
      decide (refined.progress.completed.map (fun entry => cellData entry.occurrence.val) =
        refined.execution.value.1.cells.map cellData) do
    throw (IO.userError "paired history changed its numerical replies or returned frontier order")
  match refining.replayExact refinedExecution.trace with
  | .ok (.ok replayed) =>
      unless decide (replayed.execution.trace.map (fun exchange => exchange.query) =
          refined.execution.trace.map (fun exchange => exchange.query)) &&
          decide (replayed.execution.trace.map (fun exchange =>
            numericalReplyData prepared bank demand exchange.reply) =
            refined.execution.trace.map (fun exchange => numericalReplyData prepared bank demand exchange.reply)) &&
          decide (replayed.progress.completed.map (fun entry => cellData entry.occurrence.val) =
            replayed.execution.value.1.cells.map cellData) do
        throw (IO.userError "paired history replay changed its ordered numerical or paired data")
  | _ => throw (IO.userError "refining paired history failed exact replay")
  let refinedReuse :=
    (Paired.History.observe refined.execution.value demand imaginary refined.progress.bank).run original
  unless refinedReuse.trace.isEmpty do
    throw (IO.userError "refined paired history repeated adequate retained observations")

  let firstQuestion ← match refinedExecution.trace with
    | first :: _ => pure first.query
    | [] => throw (IO.userError "refining paired history made no Gaussian request")
  let other : Point := if firstQuestion.1.val == 0 then ⟨1, ⟨by decide, by decide⟩⟩ else ⟨0, ⟨by decide, by decide⟩⟩
  let wrongPoint : Query → Reply := fun _ =>
    ⟨other, Coordinate.Observation.original (Observation.process other) (.ball (0 : Nat))⟩
  let failed := refining.run wrongPoint
  let stopped ← match failed.value with
    | .error stopped => pure stopped
    | .ok _ => throw (IO.userError "paired history accepted a wrong numerical point")
  unless failed.trace.length == 1 && decide (failed.trace.map (fun exchange => exchange.query) = [firstQuestion]) do
    throw (IO.userError "paired history continued pairing after its numerical stop")
  match stopped with
  | .fresh _ retained _ effective _ point =>
      let producer := NumericalFrontier.Continuous.producer Real.modulus
      unless decide (retained = producer.retainedReadings saved.2) && decide (effective = bank) &&
          point.before.isEmpty && point.beforeTrace.isEmpty do
        throw (IO.userError "paired history numerical stop lost its saved bank or actual prefix")
      match point.reason with
      | .initial (.point requested reported _) =>
          unless requested.val == firstQuestion.1.val && reported.val == other.val do
            throw (IO.userError "paired history numerical stop changed its actual point owners")
      | _ => throw (IO.userError "paired history changed its numerical failure reason")
  | .common _ _ _ _ _ _ _ _ _ _ _ _ =>
      throw (IO.userError "paired history first numerical failure changed stages")
  match refining.replayExact failed.trace with
  | .ok (.error _) => pure ()
  | _ => throw (IO.userError "paired history failed to replay its stopped numerical work")
  let finiteForward := fun question : Query => (Protocol.query question).map (Except.ok (ε := Failure))
  let retry := Progress.resumeFiniteHistoryWith finiteForward id saved demand stopped
  match (retry.run original).value with
  | .error _ => throw (IO.userError "paired history numerical stop could not resume")
  | .ok completed =>
      unless decide (completed.trace.map (fun exchange => exchange.query) =
          refined.execution.trace.map (fun exchange => exchange.query)) &&
          decide (completed.trace.map (fun exchange => numericalReplyData prepared bank demand exchange.reply) =
            refined.execution.trace.map (fun exchange => numericalReplyData prepared bank demand exchange.reply)) do
        throw (IO.userError "paired history numerical retry changed its retained ordered replies")

end TestPurelib.Integration.Exponential.Real
