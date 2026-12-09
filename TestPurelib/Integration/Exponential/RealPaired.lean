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
/-! Paired real-and-imaginary exponential integration frontier and history regressions. -/

namespace TestPurelib.Integration.Exponential.RealPaired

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

end TestPurelib.Integration.Exponential.RealPaired
